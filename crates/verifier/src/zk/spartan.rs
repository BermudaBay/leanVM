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
    let mut log = 1;
    while 1 << log < n_rows {
        log += 1;
    }
    log
}

/// The mask's coefficients over `l` variables: `[g_c, g_00, g_01, g_10, g_11, ...]`.
pub const fn mask_len(log_rows: usize) -> usize {
    1 + 2 * log_rows
}

/// `[1, r_0, r_0^2, r_1, r_1^2, ...]`: the mask's inner product with it is `g(r)`.
pub fn mask_weight(r: &[E]) -> Vec<E> {
    let mut weight = Vec::with_capacity(mask_len(r.len()));
    weight.push(E::ONE);
    let mut i = 0;
    while i < r.len() {
        weight.push(r[i]);
        weight.push(r[i].square());
        i += 1;
    }
    weight
}

/// Lemma S's check on the rounds' point (`doc/zk-mode-192.md` section 4): the dummy rows, the last two of `n_rows`, have
/// nonzero and distinct weights `eq(r, row)`. Its other half, `alpha != 0`, is checked as `alpha` is drawn. The verifier
/// rejects a proof that fails it; the prover proves again.
pub fn challenges_hide(r: &[E], n_rows: usize) -> bool {
    let (e1, e2) = (eq_row(r, n_rows - 2), eq_row(r, n_rows - 1));
    e1 != E::ZERO && e2 != E::ZERO && e1 != e2
}

/// `eq(r, row)`: the product over `k` of `r_k` or `1 + r_k` by bit `k` of `row`.
fn eq_row(r: &[E], row: usize) -> E {
    let mut acc = E::ONE;
    let mut k = 0;
    while k < r.len() {
        acc *= if (row >> k) & 1 == 1 { r[k] } else { E::ONE + r[k] };
        k += 1;
    }
    acc
}

/// Read the outer proof of a system of `n_rows` rows: the grind and `tau`, the mask's sum, `alpha`, the rounds, the
/// final sides and `gamma`. Returns the claims the caller checks against the key commitment. `n_rows` is at least 2, the
/// two dummy rows.
pub fn verify(tr: &mut Transcript, n_rows: usize) -> Result<(RowClaim, MaskClaim), VerifierError> {
    let l = log_rows(n_rows);
    // `tau`'s error: a nonzero multilinear in it, of total degree `l`, vanishes with probability `l / |E|`.
    tr.grind_check(grinding_bits(l as u64))?;
    let tau = tr.samples(l);
    let mask_sum = tr.next_scalar()?;
    let alpha = tr.sample();
    // Lemma S's `alpha != 0`, before the rounds: with `alpha = 0` they would send the rows' shares unmasked.
    require(alpha != E::ZERO, VerifierError::ZkHiding)?;
    // The system's sum is zero, so the claim is the mask's alone.
    let mut r = Vec::with_capacity(l);
    let claim = rounds(tr, &tau, 0, alpha * mask_sum, &mut r)?;
    require(challenges_hide(&r, n_rows), VerifierError::ZkHiding)?;
    let (a, b, c) = (tr.next_scalar()?, tr.next_scalar()?, tr.next_scalar()?);
    // claim = F(r) + alpha g(r), so g(r) = (claim + a b + c) / alpha.
    let mask = (claim + a * b + c) * alpha.inv();
    let gamma = tr.sample();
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

/// The rounds `i..` on `claim`: each reads `c_1`, `c_2` of its `c_0 + c_1 X + c_2 X^2`, `eq(tau_i, X)` factored out, has
/// `c_0` from `(1 + tau_i) c_0 + tau_i (c_0 + c_1 + c_2) = claim` (`Transcript::sumcheck_round_poly`), draws `r_i` onto
/// `r` and goes on at its value. Returns the last claim. Recursive, not a loop: a loop's `?` is outside Aeneas's subset.
fn rounds(tr: &mut Transcript, tau: &[E], i: usize, claim: E, r: &mut Vec<E>) -> Result<E, VerifierError> {
    if i == tau.len() {
        return Ok(claim);
    }
    let (c1, c2) = (tr.next_scalar()?, tr.next_scalar()?);
    let c0 = claim + (c1 + c2) * tau[i];
    let ri = tr.sample();
    r.push(ri);
    rounds(tr, tau, i + 1, c0 + ri * (c1 + ri * c2), r)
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

    /// Test vectors for the extraction's differential check (`formal/Proofs/lean_vm/scripts/aeneas/diff.sh`): outer
    /// proofs as `verify` reads them, the scalars it reads and the challenges it draws, in its order (the sponge is not
    /// extracted), and its claims; one proof cut short. Written to `$AENEAS_DIFF_DIR/spartan.txt`; run with `--ignored`.
    #[test]
    #[ignore]
    fn aeneas_vectors() {
        use std::fmt::Write;
        let Some(dir) = std::env::var_os("AENEAS_DIFF_DIR") else {
            return;
        };
        let put = |s: &mut String, x: E| (0..3).for_each(|i| write!(s, " {}", x.limb(i).0).unwrap());
        let put_v = |s: &mut String, v: &[E]| {
            write!(s, " {}", v.len()).unwrap();
            v.iter().for_each(|&x| put(s, x));
        };
        let mut next = random_e(0xAE5);
        let mut text = String::new();
        for (n, cut) in [
            (2, false),
            (3, false),
            (5, false),
            (5, true),
            (9, false),
            (64, false),
            (300, false),
        ] {
            let a: Vec<E> = (0..n).map(|_| next()).collect();
            let b: Vec<E> = (0..n).map(|_| next()).collect();
            let c: Vec<E> = a
                .iter()
                .zip(&b)
                .map(|(&x, &y)| x * y + if n == 9 { E::ONE } else { E::ZERO })
                .collect();
            let mask: Vec<E> = (0..mask_len(log_rows(n))).map(|_| next()).collect();
            let mut writer = Writer::new();
            prove(&mut writer, [a, b, c], &mask);
            if cut {
                writer.proof.truncate(writer.proof.len() - 24);
            }
            let open = || Transcript::new(&writer.proof, Digest([1; 32]), Digest([2; 32]), true);
            let l = log_rows(n);
            let (mut tr, mut sent) = (open(), Vec::new());
            let mut coins = tr.samples(l);
            sent.extend(tr.next_scalar());
            coins.push(tr.sample());
            for _ in 0..l {
                sent.extend(tr.next_scalar());
                sent.extend(tr.next_scalar());
                coins.push(tr.sample());
            }
            (0..3).for_each(|_| sent.extend(tr.next_scalar()));
            coins.push(tr.sample());
            let mut line = format!("spartan {n}");
            put_v(&mut line, &sent);
            put_v(&mut line, &coins);
            line.push_str(" |");
            match verify(&mut open(), n) {
                Ok((rows, mask)) => {
                    line.push_str(" 1");
                    put_v(&mut line, &rows.point);
                    put(&mut line, rows.gamma);
                    put(&mut line, rows.value);
                    put_v(&mut line, &mask.weight);
                    put(&mut line, mask.value);
                }
                Err(_) => line.push_str(" 0"),
            }
            text.push_str(&line);
            text.push('\n');
        }
        std::fs::write(std::path::Path::new(&dir).join("spartan.txt"), text).unwrap();
    }
}
