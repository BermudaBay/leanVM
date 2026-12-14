// Ported from trilitech/leanVM zk-mode (Arthur Breitman), MIT/Apache-2.0.

//! After a zk-mode walk (`doc/zk-mode-192.md`, section 2.6): the auxiliary values, the outer proof over the record, and
//! the two linear claims it leaves on the key vector.
//!
//! The key vector's entries, in order: the dummy rows `[u_1, v_1, w_1, u_2, v_2, w_2]`, the outer mask
//! `[g_c, g_00, g_01, ...]`, the hidden scalars' keys, then the auxiliary values' keys.

use super::record::{Recorder, Sym};
use super::spartan::{self, RowClaim, log_rows, mask_len};
use crate::field::E;
use crate::multilinear::eq_kernel;
use crate::transcript::Transcript;
use crate::{VerifierError, require};

/// The outer proof's dummy operands: two rows `z_0 z_1 = z_2`, `z_3 z_4 = z_5`.
pub const DUMMIES: usize = 6;

/// The record's counts, which fix the key vector's layout.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KeyShape {
    pub hidden: usize,
    pub aux: usize,
    pub rows: usize,
}

impl KeyShape {
    /// A record's counts.
    pub fn of(recorder: &Recorder) -> Self {
        Self {
            hidden: recorder.hidden(),
            aux: recorder.n_aux(),
            rows: recorder.rows().len(),
        }
    }

    /// The outer system's rows: the record's, then the two dummy rows.
    pub fn n_rows(&self) -> usize {
        self.rows + 2
    }

    /// Where the mask's coefficients start: after the dummies.
    pub const fn mask_at(&self) -> usize {
        DUMMIES
    }

    pub fn mask_len(&self) -> usize {
        mask_len(log_rows(self.n_rows()))
    }

    /// Where the hidden scalars' keys start, the auxiliary values' following them.
    pub fn keys_at(&self) -> usize {
        DUMMIES + self.mask_len()
    }

    /// The key vector's length, in `E` entries.
    pub fn entries(&self) -> usize {
        self.keys_at() + self.hidden + self.aux
    }
}

/// A linear claim on the key vector: `sum_e coefficients[e] entry_e = value`.
pub type KeyClaim = (Vec<E>, E);

/// The row claim pulled back onto the key vector: each row side is a constant or a node, each node a constant plus a
/// combination of keys, and the dummy rows' entries take their `eq(r, x)`.
pub fn row_claim(recorder: &Recorder, shape: KeyShape, claim: &RowClaim) -> KeyClaim {
    let eq = eq_kernel(&claim.point);
    let scales = [E::ONE, claim.gamma, claim.gamma * claim.gamma];
    let mut nodes = vec![E::ZERO; recorder.n_nodes()];
    let mut constant = E::ZERO;
    let mut x = 0;
    while x < recorder.rows().len() && x < eq.len() {
        let mut side = 0;
        while side < 3 {
            constant = add_side(&mut nodes, constant, recorder.rows()[x][side], eq[x] * scales[side]);
            side += 1;
        }
        x += 1;
    }
    let (keys, pulled) = recorder.pull_back(nodes);
    let (hidden, aux) = (&keys[0], &keys[1]);
    let mut weights = vec![E::ZERO; shape.entries()];
    let mut dummy_row = 0;
    while dummy_row < shape.n_rows() - shape.rows {
        let e = eq[shape.rows + dummy_row];
        let mut side = 0;
        while side < 3 {
            weights[3 * dummy_row + side] += e * scales[side];
            side += 1;
        }
        dummy_row += 1;
    }
    // The hidden scalars' weights, then the auxiliary values', from `keys_at` while the vector lasts.
    let (at, n) = (shape.keys_at(), weights.len());
    let mut j = 0;
    while j < hidden.len() && at + j < n {
        weights[at + j] += hidden[j];
        j += 1;
    }
    let mut j = 0;
    while j < aux.len() && at + hidden.len() + j < n {
        weights[at + hidden.len() + j] += aux[j];
        j += 1;
    }
    (weights, claim.value + constant + pulled)
}

/// The auxiliary values, each sent under its key, then the outer proof over the record's rows and the dummy rows.
/// Returns the row claim and the mask claim on the key vector, in that order. The record must have `shape`, the
/// counts the proof announced.
pub fn verify(tr: &mut Transcript, recorder: &mut Recorder, shape: KeyShape) -> Result<[KeyClaim; 2], VerifierError> {
    require(KeyShape::of(recorder) == shape, VerifierError::ZkShape)?;
    read_aux(tr, recorder, 0, shape.aux)?;
    let (rows, mask) = spartan::verify(tr, shape.n_rows())?;
    let mut mask_weights = vec![E::ZERO; shape.entries()];
    let mut j = 0;
    while j < mask.weight.len() {
        mask_weights[shape.mask_at() + j] = mask.weight[j];
        j += 1;
    }
    Ok([row_claim(recorder, shape, &rows), (mask_weights, mask.value)])
}

/// A row side `side` at weight `weight`: onto its node's weight, or its value onto `constant`. Returns the constant.
fn add_side(nodes: &mut [E], constant: E, side: Sym, weight: E) -> E {
    match side {
        Sym::Const(value) => constant + weight * value,
        Sym::Node(node) => {
            nodes[node as usize] += weight;
            constant
        }
    }
}

/// The auxiliary values `j..aux`, each sent under its key. Recursive, not a loop: a loop's `?` is outside Aeneas's subset.
fn read_aux(tr: &mut Transcript, recorder: &mut Recorder, j: usize, aux: usize) -> Result<(), VerifierError> {
    if j == aux {
        return Ok(());
    }
    let sent = tr.next_scalar()?;
    recorder.set_aux_sent(j, sent);
    read_aux(tr, recorder, j + 1, aux)
}

#[cfg(test)]
mod tests {
    use super::super::record::{Keys, hidden, record, require_eq, require_nonzero};
    use super::super::spartan::prover::{Writer, prove};
    use super::*;
    use crate::field::random_e;
    use crate::hash::Digest;
    use crate::multilinear::dot;

    /// A record, its auxiliary values and the outer proof: both claims hold at the key vector, and a record whose
    /// equality row fails leaves a false claim.
    #[test]
    fn outer_claims_hold_at_the_key_vector() {
        for wrong in [false, true] {
            let mut next = random_e(0x0DE5);
            let keys = Keys {
                hidden: (0..4).map(|_| next()).collect(),
                aux: (0..3).map(|_| next()).collect(),
            };
            let mut sent: Vec<E> = (0..4).map(|_| next()).collect();
            // `x_2 = x_0 x_1`, unless wrong.
            sent[2] = (sent[0] + keys.hidden[0]) * (sent[1] + keys.hidden[1])
                + keys.hidden[2]
                + if wrong { E::ONE } else { E::ZERO };
            let walk = |keys| {
                record(false, keys, || {
                    let x: Vec<Sym> = sent.iter().enumerate().map(|(i, &s)| hidden(s, i)).collect();
                    let product = (x[0] + x[1] * sent[3]) * x[2];
                    require_nonzero(product + x[3], VerifierError::BusCountZero).unwrap();
                    require_eq(x[0] * x[1], x[2], VerifierError::BytecodeValue).unwrap();
                })
                .1
            };
            let prover = walk(Some(keys.clone()));
            let shape = KeyShape::of(&prover);
            assert_eq!(
                shape,
                KeyShape {
                    hidden: 4,
                    aux: 3,
                    rows: 4
                }
            );
            let dummies: Vec<E> = (0..2)
                .flat_map(|_| {
                    let (u, v) = (next(), next());
                    [u, v, u * v]
                })
                .collect();
            let mask: Vec<E> = (0..shape.mask_len()).map(|_| next()).collect();
            let mut sides: [Vec<E>; 3] = Default::default();
            for row in prover.rows() {
                for (side, &value) in sides.iter_mut().zip(row) {
                    side.push(prover.evaluate(value));
                }
            }
            for row in dummies.as_chunks::<3>().0 {
                for (side, &value) in sides.iter_mut().zip(row) {
                    side.push(value);
                }
            }
            let mut writer = Writer::new();
            for (value, key) in prover.aux_values().into_iter().zip(&keys.aux) {
                writer.send(value + *key);
            }
            prove(&mut writer, sides, &mask);

            // The verifier's record, from the sent values alone.
            let mut verifier = walk(None);
            let mut transcript = Transcript::new(&writer.proof, Digest([1; 32]), Digest([2; 32]), true);
            let claims = verify(&mut transcript, &mut verifier, shape).unwrap();
            transcript.finish().unwrap();
            let vector: Vec<E> = [&dummies[..], &mask, &keys.hidden, &keys.aux].concat();
            let holds: Vec<bool> = claims
                .iter()
                .map(|(weights, value)| dot(weights, &vector) == *value)
                .collect();
            assert_eq!(holds, [true, !wrong]);
        }
    }
}
