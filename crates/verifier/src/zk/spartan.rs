// Ported from trilitech/leanVM zk-mode (Arthur Breitman), MIT/Apache-2.0.

//! The outer proof's verifier: a zero-knowledge Spartan over `E` (`doc/zk-mode-192.md`, section 2.6).
//!
//! The rows form the cube `{0,1}^l`, row `x = sum_i x_i 2^i`, variable 0 bound first. It proves
//! `sum_x eq(tau, x) F(x) = 0` for `F = A~ B~ + C~`, the rows' sides' multilinear extensions, in characteristic two,
//! each round sending its quadratic with `eq(tau_i, X)` factored out and its constant coefficient implied. It is zero
//! knowledge as Libra is: the mask `g(X) = g_c + sum_j (g_j0 + g_j1 X_j) X_j`, committed with the keys, has its
//! eq-weighted sum sent, and the rounds run on `F + alpha g`. The final sides `(a, b, c)` are hidden by the two dummy
//! rows. It ends in two linear claims on the key vector, which the caller discharges.

use crate::field::E;
use crate::multilinear::poly_eval;
use crate::transcript::{Transcript, grinding_bits};
use crate::{VerifierError, require};

/// The rows' claim: `sum_x eq(point, x) (A_x + gamma B_x + gamma^2 C_x) = value`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowClaim {
    pub point: Vec<E>,
    pub gamma: E,
    pub value: E,
}

/// The mask's claim: its inner product with `weight` is `value`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaskClaim {
    pub weight: Vec<E>,
    pub value: E,
}

/// The variables of a system of `n_rows` rows: at least one.
pub const fn log_rows(n_rows: usize) -> usize {
    let log = n_rows.next_power_of_two().trailing_zeros() as usize;
    if log == 0 { 1 } else { log }
}

/// The mask's coefficients over `l` variables: `[g_c, g_00, g_01, g_10, g_11, ...]`.
pub const fn mask_len(log_rows: usize) -> usize {
    1 + 2 * log_rows
}

/// `[1, r_0, r_0^2, r_1, r_1^2, ...]`: the mask's inner product with it is `g(r)`.
pub fn mask_weight(r: &[E]) -> Vec<E> {
    let mut weight = Vec::with_capacity(mask_len(r.len()));
    weight.push(E::ONE);
    for &ri in r {
        weight.extend([ri, ri.square()]);
    }
    weight
}

/// Lemma S's check on the rounds' point (`doc/zk-mode-192.md` section 4): the dummy rows, the last two of `n_rows`, have
/// nonzero and distinct weights `eq(r, row)`. Its other half, `alpha != 0`, is checked as `alpha` is drawn. The verifier
/// rejects a proof that fails it; the prover proves again.
pub fn challenges_hide(r: &[E], n_rows: usize) -> bool {
    let eq_row = |row: usize| {
        (r.iter().enumerate()).fold(E::ONE, |acc, (k, &rk)| {
            acc * if (row >> k) & 1 == 1 { rk } else { E::ONE + rk }
        })
    };
    let (e1, e2) = (eq_row(n_rows - 2), eq_row(n_rows - 1));
    e1 != E::ZERO && e2 != E::ZERO && e1 != e2
}

/// Read the outer proof of a system of `n_rows` rows: the grind and `tau`, the mask's sum, `alpha`, the rounds, the
/// final sides and `gamma`. Returns the claims the caller checks against the key commitment. `n_rows` is at least 2, the
/// two dummy rows.
pub fn verify(transcript: &mut Transcript, n_rows: usize) -> Result<(RowClaim, MaskClaim), VerifierError> {
    let l = log_rows(n_rows);
    // `tau`'s error: a nonzero multilinear in it, of total degree `l`, vanishes with probability `l / |E|`.
    transcript.grind_check(grinding_bits(l as u64))?;
    let tau = transcript.samples(l);
    let mask_sum = transcript.next_scalar()?;
    let alpha = transcript.sample();
    // Lemma S's `alpha != 0`, before the rounds: with `alpha = 0` they would send the rows' shares unmasked.
    require(alpha != E::ZERO, VerifierError::ZkHiding)?;
    // The system's sum is zero, so the claim is the mask's alone.
    let mut claim = alpha * mask_sum;
    let mut r = Vec::with_capacity(l);
    for &t in &tau {
        let coefficients = transcript.sumcheck_round_poly(3, claim, Some(t))?;
        let ri = transcript.sample();
        claim = poly_eval(&coefficients, ri);
        r.push(ri);
    }
    require(challenges_hide(&r, n_rows), VerifierError::ZkHiding)?;
    let sides = transcript.next_scalars(3)?;
    let (a, b, c) = (sides[0], sides[1], sides[2]);
    // claim = F(r) + alpha g(r), so g(r) = (claim + a b + c) / alpha.
    let mask = (claim + a * b + c) * alpha.inv();
    let gamma = transcript.sample();
    Ok((
        RowClaim {
            point: r.clone(),
            gamma,
            value: a + gamma * (b + gamma * c),
        },
        MaskClaim {
            weight: mask_weight(&r),
            value: mask,
        },
    ))
}

/// A test-only prover of the outer proof, writing what [`verify`] reads.
#[cfg(test)]
pub(crate) mod prover {
    use super::*;
    use crate::hash::Digest;
    use crate::multilinear::eq_kernel;
    use crate::transcript::Sponge;

    pub struct Writer {
        pub sponge: Sponge,
        pub proof: Vec<u8>,
    }

    impl Writer {
        pub fn new() -> Self {
            Self {
                sponge: Sponge::new(Digest([1; 32]), Digest([2; 32])),
                proof: Vec::new(),
            }
        }

        pub fn send(&mut self, value: E) {
            self.sponge.observe(value);
            self.proof.extend(value.to_bytes());
        }
    }

    fn fold_low(table: &mut Vec<E>, r: E) {
        let half = table.len() / 2;
        for k in 0..half {
            table[k] = table[2 * k] + r * (table[2 * k] + table[2 * k + 1]);
        }
        table.truncate(half);
    }

    /// Prove the rows' sides `[A, B, C]` under `mask`. Returns `r` and `gamma`.
    pub fn prove(writer: &mut Writer, sides: [Vec<E>; 3], mask: &[E]) -> (Vec<E>, E) {
        let l = log_rows(sides[0].len());
        assert_eq!(mask.len(), mask_len(l));
        let [mut az, mut bz, mut cz] = sides.map(|mut side| {
            side.resize(1 << l, E::ZERO);
            side
        });
        let (g_c, g) = (mask[0], mask[1..].as_chunks::<2>().0);
        assert_eq!(grinding_bits(l as u64), 0, "no nonce to write");
        let tau: Vec<E> = (0..l).map(|_| writer.sponge.sample()).collect();
        // `s_g = g_c + sum_j tau_j (g_j0 + g_j1)`.
        writer.send(g_c + tau.iter().zip(g).map(|(&t, &[g0, g1])| t * (g0 + g1)).sum::<E>());
        let alpha = writer.sponge.sample();
        let mut r = Vec::with_capacity(l);
        for (i, &[g0, g1]) in g.iter().enumerate() {
            // The linear and square coefficients of `A B + C + alpha g` in variable `i`; the constant is implied.
            let (mut linear, mut square) = (alpha * g0, alpha * g1);
            for (k, &e) in eq_kernel(&tau[i + 1..]).iter().enumerate() {
                let (a, b, c) = (
                    [az[2 * k], az[2 * k + 1]],
                    [bz[2 * k], bz[2 * k + 1]],
                    [cz[2 * k], cz[2 * k + 1]],
                );
                let (da, db) = (a[0] + a[1], b[0] + b[1]);
                linear += e * (a[0] * db + da * b[0] + c[0] + c[1]);
                square += e * da * db;
            }
            writer.send(linear);
            writer.send(square);
            let ri = writer.sponge.sample();
            for table in [&mut az, &mut bz, &mut cz] {
                fold_low(table, ri);
            }
            r.push(ri);
        }
        for side in [az[0], bz[0], cz[0]] {
            writer.send(side);
        }
        (r, writer.sponge.sample())
    }
}

#[cfg(test)]
mod tests {
    use super::prover::{Writer, prove};
    use super::*;
    use crate::field::random_e;
    use crate::hash::Digest;
    use crate::multilinear::{dot, eq_kernel};

    fn verify_written(writer: Writer, n_rows: usize) -> Result<(RowClaim, MaskClaim), VerifierError> {
        let mut transcript = Transcript::new(&writer.proof, Digest([1; 32]), Digest([2; 32]), true);
        let claims = verify(&mut transcript, n_rows)?;
        transcript.finish()?;
        Ok(claims)
    }

    /// The outer proof of rows that hold verifies, its claims hold against the sides and the mask, and a wrong row
    /// leaves the mask claim false.
    #[test]
    fn claims_hold_and_a_wrong_row_fails_the_mask_claim() {
        let mut next = random_e(0x5EED);
        // At least the two dummy rows: `verify` reads `n_rows >= 2` (`outer::KeyShape::n_rows`).
        for (n, wrong) in [
            (2, None),
            (3, None),
            (5, None),
            (300, None),
            (300, Some(17)),
            (5, Some(4)),
        ] {
            let a: Vec<E> = (0..n).map(|_| next()).collect();
            let b: Vec<E> = (0..n).map(|_| next()).collect();
            let mut c: Vec<E> = a.iter().zip(&b).map(|(&x, &y)| x * y).collect();
            if let Some(row) = wrong {
                c[row] += E::ONE;
            }
            let mask: Vec<E> = (0..mask_len(log_rows(n))).map(|_| next()).collect();
            let mut writer = Writer::new();
            let (r, gamma) = prove(&mut writer, [a.clone(), b.clone(), c.clone()], &mask);
            let (rows, mask_claim) = verify_written(writer, n).unwrap();
            assert_eq!((&rows.point, rows.gamma), (&r, gamma));
            let eq = eq_kernel(&r);
            let at_r: E = (0..n).map(|x| eq[x] * (a[x] + gamma * (b[x] + gamma * c[x]))).sum();
            assert_eq!(at_r, rows.value);
            assert_eq!(dot(&mask_claim.weight, &mask) == mask_claim.value, wrong.is_none());
        }
    }
}
