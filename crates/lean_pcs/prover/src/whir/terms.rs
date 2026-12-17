// Extends the level 0 of han0110's draft leanPCS implementation (branch `lean-pcs`) to window terms.
//! Level 0 of a weighted opening whose weight is a sum of window terms ([`Term`]). Each term splits at the lane bits
//! into a sum of products `L(u) M(cell)`, so level 0 folds the lanes by a sumcheck on each lane's values
//! `sum_cell M(cell) word(cell, u)`, as a point opening's level 0 does, and never builds the dense weight. The
//! transcript is [`weighted_rounds`]' on the same weight, byte for byte: both send the round polynomials of one sum.

use super::*;

/// One term of a weight on the `2^n` words, nonzero only on the aligned window `[offset, offset + 2^point.len())`.
pub enum Term {
    /// `scale eq(point, i - offset)` on word `i`.
    Window {
        offset: usize,
        point: Vec<F192>,
        scale: F192,
    },
    /// `Phi(eq(point, i - offset))` on word `i`, `Phi` the `F_2`-linear map with `phi[k]` the image of bit `k`
    /// ([`F192::unit`]). The window covers whole cells.
    Ring {
        offset: usize,
        point: Vec<F192>,
        phi: Box<[F192; 192]>,
    },
}

/// The terms with each lane's weight and value on each of their products, and the weight's value on the words.
pub struct Prepared {
    terms: Vec<Term>,
    /// `L(u)`, product by product, lane by lane.
    lane_weights: Vec<Vec<F192>>,
    /// `sum_cell M(cell) word(cell, u)`, in the same order.
    lane_values: Vec<Vec<F192>>,
    pub(crate) value: F192,
}

/// `Phi(x)` for `Phi` given by the images of the bits.
fn apply(phi: &[F192; 192], x: F192) -> F192 {
    let mut acc = F192::ZERO;
    for (limb, word) in x.to_limbs().into_iter().enumerate() {
        let mut bits = word;
        while bits != 0 {
            acc += phi[64 * limb + bits.trailing_zeros() as usize];
            bits &= bits - 1;
        }
    }
    acc
}

/// [`apply`] bit by bit, in a while loop: the twin [`products`] calls and the extraction reads
/// (`formal/Proofs/lean_vm/scripts/aeneas`). A test checks the two agree.
fn apply_seq(phi: &[F192; 192], x: F192) -> F192 {
    let limbs = x.to_limbs();
    let mut acc = F192::ZERO;
    let mut k = 0;
    while k < 192 {
        if (limbs[k / 64] >> (k % 64)) & 1 == 1 {
            acc += phi[k];
        }
        k += 1;
    }
    acc
}

/// `unit_k`, the element of the single bit `k`.
fn unit(k: usize) -> F192 {
    let mut limbs = [0u64; 3];
    limbs[k / 64] = 1 << (k % 64);
    F192::from_limbs(limbs)
}

/// The window's first cell, and its cells' `eq` table on the main coordinates of `point` (`point.len() >= fold`).
fn cell_eqs(offset: usize, point: &[F192], fold: usize) -> (usize, Vec<F192>) {
    assert!(offset.is_multiple_of(1 << point.len()), "an aligned window");
    (offset >> fold, eq_table(&point[fold..]))
}

/// Pushes each lane's weight and value on the products of `term`, product by product, on the words of `2^fold`
/// lanes. In while loops, for the extraction.
fn products(
    fold: usize,
    words: &[F64],
    term: &Term,
    lane_weights: &mut Vec<Vec<F192>>,
    lane_values: &mut Vec<Vec<F192>>,
) {
    let lanes = 1 << fold;
    match term {
        Term::Window { offset, point, scale } if point.len() >= fold => {
            let a = eq_table(&point[..fold]);
            let mut weights = Vec::new();
            let mut u = 0;
            while u < a.len() {
                weights.push(*scale * a[u]);
                u += 1;
            }
            lane_weights.push(weights);
            lane_values.push(crate::evaluate_lanes(&words[*offset..][..1 << point.len()], point, fold).0);
        }
        // A window inside one cell: the weight `eq(point, u - first)` on its lanes, the cell's words as the values.
        Term::Window { offset, point, scale } => {
            assert!(offset.is_multiple_of(1 << point.len()), "an aligned window");
            let (cell, first) = (*offset >> fold, *offset % lanes);
            let eq = eq_table(point);
            let (mut weights, mut values) = (Vec::new(), Vec::new());
            let mut u = 0;
            while u < lanes {
                weights.push(if first <= u && u - first < eq.len() {
                    *scale * eq[u - first]
                } else {
                    F192::ZERO
                });
                values.push(F192::from(words[cell * lanes + u]));
                u += 1;
            }
            lane_weights.push(weights);
            lane_values.push(values);
        }
        // `Phi(a(u) b(cell)) = sum_k bit_k(b(cell)) Phi(a(u) unit_k)`: 192 products, whose values are sums of words.
        Term::Ring { offset, point, phi } => {
            assert!(point.len() >= fold, "a ring window of whole cells");
            let (first, b) = cell_eqs(*offset, point, fold);
            let a = eq_table(&point[..fold]);
            let sums = ring_sums(words, first, &b, lanes);
            let mut k = 0;
            while k < 192 {
                let (mut weights, mut values) = (Vec::new(), Vec::new());
                let mut u = 0;
                while u < lanes {
                    weights.push(apply_seq(phi, a[u] * unit(k)));
                    values.push(F192::from(F64(sums[k * lanes + u])));
                    u += 1;
                }
                lane_weights.push(weights);
                lane_values.push(values);
                k += 1;
            }
        }
    }
}

/// A ring term's sums of words: entry `k * lanes + u` is the XOR over the window's cells `c` with bit `k` of `b[c]` set
/// of the cell's lane `u`. In parallel over chunks of cells; [`ring_sums_seq`] is its sequential reference.
fn ring_sums(words: &[F64], first: usize, b: &[F192], lanes: usize) -> Vec<u64> {
    const CELLS: usize = 1 << 10;
    parallel::map_reduce(
        b.len().div_ceil(CELLS),
        || vec![0u64; 192 * lanes],
        |t| {
            let mut acc = vec![0u64; 192 * lanes];
            for c in t * CELLS..((t + 1) * CELLS).min(b.len()) {
                let cell = &words[(first + c) * lanes..][..lanes];
                for (limb, mut bits) in b[c].to_limbs().into_iter().enumerate() {
                    while bits != 0 {
                        let k = 64 * limb + bits.trailing_zeros() as usize;
                        for (acc, word) in acc[k * lanes..][..lanes].iter_mut().zip(cell) {
                            *acc ^= word.0;
                        }
                        bits &= bits - 1;
                    }
                }
            }
            acc
        },
        |mut x, y| {
            x.iter_mut().zip(y).for_each(|(x, y)| *x ^= y);
            x
        },
    )
}

/// [`ring_sums`] sequentially, cell by cell and bit by bit, in while loops: the twin the extraction reads
/// (`formal/Proofs/lean_vm/scripts/aeneas`). A test checks the two agree.
#[doc(hidden)]
pub fn ring_sums_seq(words: &[F64], first: usize, b: &[F192], lanes: usize) -> Vec<u64> {
    let mut acc = vec![0u64; 192 * lanes];
    let mut c = 0;
    while c < b.len() {
        let limbs = b[c].to_limbs();
        let mut k = 0;
        while k < 192 {
            if (limbs[k / 64] >> (k % 64)) & 1 == 1 {
                let mut u = 0;
                while u < lanes {
                    acc[k * lanes + u] ^= words[(first + c) * lanes + u].0;
                    u += 1;
                }
            }
            k += 1;
        }
        c += 1;
    }
    acc
}

/// `eq_table` sequentially, a variable at a time, in while loops: the twin the extraction reads. A test checks the two
/// agree.
#[doc(hidden)]
pub fn eq_table_seq(r: &[F192]) -> Vec<F192> {
    let mut out = vec![F192::ZERO; 1 << r.len()];
    out[0] = F192::ONE;
    let mut k = 0;
    while k < r.len() {
        let half = 1 << k;
        let mut v = 0;
        while v < half {
            let h = r[k] * out[v];
            out[half + v] = h;
            out[v] += h;
            v += 1;
        }
        k += 1;
    }
    out
}

/// `evaluate_lanes`' lane evaluations sequentially, lane by lane and cell by cell, in while loops: the twin the
/// extraction reads. A test checks the two agree.
#[doc(hidden)]
pub fn evaluate_lanes_seq(words: &[F64], point: &[F192], fold: usize) -> Vec<F192> {
    let lanes = 1 << fold;
    let eq = eq_table_seq(&point[fold..]);
    let mut out = Vec::new();
    let mut u = 0;
    while u < lanes {
        let mut acc = F192::ZERO;
        let mut c = 0;
        while c < eq.len() {
            acc += eq[c] * F192::from(words[c * lanes + u]);
            c += 1;
        }
        out.push(acc);
        u += 1;
    }
    out
}

/// Each term's products on the committed words, and the weight's value.
pub fn prepare(committed: &Committed, terms: Vec<Term>) -> Prepared {
    prepare_on(committed.levels[0].fold, &committed.words, terms)
}

/// [`prepare`] on the words of `2^fold` lanes.
#[doc(hidden)]
pub fn prepare_on(fold: usize, words: &[F64], terms: Vec<Term>) -> Prepared {
    let (mut lane_weights, mut lane_values) = (Vec::new(), Vec::new());
    let mut t = 0;
    while t < terms.len() {
        products(fold, words, &terms[t], &mut lane_weights, &mut lane_values);
        t += 1;
    }
    let value = value(&lane_weights, &lane_values);
    Prepared {
        terms,
        lane_weights,
        lane_values,
        value,
    }
}

/// The weight's value on the words: each product's lanes' weights times their values, summed.
fn value(lane_weights: &[Vec<F192>], lane_values: &[Vec<F192>]) -> F192 {
    let mut acc = F192::ZERO;
    let mut p = 0;
    while p < lane_weights.len() {
        let (w, v) = (&lane_weights[p], &lane_values[p]);
        let mut u = 0;
        while u < w.len() {
            acc += w[u] * v[u];
            u += 1;
        }
        p += 1;
    }
    acc
}

/// Level 0 of a term opening: the committed words and the seed and mask cells, the commitment's two out-of-domain
/// points and each lane's evaluations at their main coordinates, and the terms.
pub(super) struct TermLanes<'a> {
    pub(super) words: Vec<F64>,
    pub(super) seed_mask: Vec<F64>,
    pub(super) ood: [Vec<F192>; 2],
    pub(super) ood_lane_evals: [Vec<F192>; 2],
    pub(super) prepared: &'a Prepared,
}

/// Folds level 0 from the terms and the commitment's two evaluations: [`weighted_rounds`] on the weight the terms sum
/// to. Returns the folded lane and its weight.
pub(super) fn term_rounds(
    ps: &mut ProverState,
    level: &Level,
    mask_weights: Vec<F192>,
    epsilon: F192,
    lanes: TermLanes,
) -> (Vec<F192>, Vec<F192>) {
    let TermLanes {
        words,
        seed_mask,
        ood,
        ood_lane_evals,
        prepared,
    } = lanes;
    let (fold, lanes) = (level.fold, 1 << level.fold);
    let scales = powers(epsilon, 4);
    let ood_eqs = ood.each_ref().map(|z| eq_table(&z[..fold]));
    let n_products = prepared.lane_weights.len();
    let width = n_products + 2 + level.mask_len;
    let (mut weights, mut values) = (Vec::with_capacity(width * lanes), Vec::with_capacity(width * lanes));
    for u in 0..lanes {
        weights.extend(prepared.lane_weights.iter().map(|w| scales[1] * w[u]));
        values.extend(prepared.lane_values.iter().map(|v| v[u]));
        weights.extend([scales[2] * ood_eqs[0][u], scales[3] * ood_eqs[1][u]]);
        values.extend(ood_lane_evals.each_ref().map(|v| v[u]));
        weights.extend((0..level.mask_len).map(|e| mask_weights[e * lanes + u]));
        values.extend((level.seed_len()..level.seed_mask_len()).map(|e| F192::from(seed_mask[e * lanes + u])));
    }
    let (folded, _, gammas) = product_sumcheck(ps, weights, values, width, F192::ONE);
    // The two OOD claims' folded weight. `folded_initial_weights` takes three claims; the third slot is a dummy with
    // scalar zero, since the terms add the weighted claim's own folded weight below.
    let mut main = folded_initial_weights(
        [&ood[0][fold..], &ood[1][fold..], &ood[0][fold..]],
        [folded[n_products], folded[n_products + 1], F192::ZERO],
    );
    let mut at = 0;
    for term in &prepared.terms {
        match term {
            Term::Window { offset, point, .. } if point.len() >= fold => {
                let (first, eq) = cell_eqs(*offset, point, fold);
                let scale = folded[at];
                parallel::chunks_mut(&mut main[first..][..eq.len()], 1 << 12, |c, out| {
                    for (m, &e) in out.iter_mut().zip(&eq[c << 12..]) {
                        *m += scale * e;
                    }
                });
                at += 1;
            }
            Term::Window { offset, .. } => {
                main[offset >> fold] += folded[at];
                at += 1;
            }
            Term::Ring { offset, point, .. } => {
                let (first, b) = cell_eqs(*offset, point, fold);
                let phi: &[F192; 192] = folded[at..][..192].try_into().unwrap();
                parallel::chunks_mut(&mut main[first..][..b.len()], 1 << 12, |c, out| {
                    for (m, &b) in out.iter_mut().zip(&b[c << 12..]) {
                        *m += apply(phi, b);
                    }
                });
                at += 192;
            }
        }
    }
    let weight = (main.into_iter())
        .chain(repeat_n(F192::ZERO, level.seed_len()))
        .chain(folded[n_products + 2..].iter().copied())
        .collect();
    (
        fold_initial_lanes(level, &words, &seed_mask, &eq_table(&gammas)),
        weight,
    )
}

#[cfg(test)]
mod tests {
    use lean_pcs_verifier::verify_weighted_at_rate;
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use verifier::multilinear_eval;

    use super::*;
    use crate::{commit_at_rate, open_terms_at_rate, open_weighted_at_rate, prepare_terms};

    /// The parallel ring sums are the sequential twin's, over several chunks of cells and a partial last one.
    #[test]
    fn ring_sums_are_the_sequential_twin() {
        let mut rng = StdRng::seed_from_u64(11);
        let lanes = 8;
        let cells = (1 << 11) + 5;
        let words: Vec<F64> = (0..(cells + 3) * lanes).map(|_| F64::uniform(&mut rng)).collect();
        let b: Vec<F192> = (0..cells).map(|_| F192::uniform(&mut rng)).collect();
        assert_eq!(ring_sums(&words, 3, &b, lanes), ring_sums_seq(&words, 3, &b, lanes));
    }

    #[test]
    fn eq_table_and_evaluate_lanes_are_the_sequential_twins() {
        let mut rng = StdRng::seed_from_u64(13);
        for len in [0, 1, 3, 10, 17] {
            let r: Vec<F192> = (0..len).map(|_| F192::uniform(&mut rng)).collect();
            assert_eq!(eq_table(&r), eq_table_seq(&r));
        }
        for (n, fold) in [(3, 3), (8, 3), (12, 4)] {
            let words: Vec<F64> = (0..1 << n).map(|_| F64::uniform(&mut rng)).collect();
            let point: Vec<F192> = (0..n).map(|_| F192::uniform(&mut rng)).collect();
            assert_eq!(
                crate::evaluate_lanes(&words, &point, fold).0,
                evaluate_lanes_seq(&words, &point, fold)
            );
        }
    }

    /// Seeded random cases (no proptest in the tree) at random sizes, each side of the parallel thresholds:
    /// `ring_sums`' chunks of `2^10` cells (empty, one, partial and several chunks), `eq_table`'s `EQ_PAR_LEN = 2^16`
    /// (lengths up to 17), `evaluate_lanes`' folds 3 to 6 and up to `2^12` cells. Formal side: the Lean hypotheses
    /// `RingSumsTwin`, `EqTableTwin`, `EvaluateLanesTwin`.
    #[test]
    fn twins_agree_on_random_sizes() {
        let mut rng = StdRng::seed_from_u64(0x7714);
        let element = |rng: &mut StdRng| match rng.random_range(0..8) {
            0 => F192::ZERO,
            1 => F192::ONE,
            _ => F192::uniform(rng),
        };
        for _ in 0..24 {
            let lanes = [1, 2, 3, 8, 16][rng.random_range(0..5)];
            let cells = [0, 1, 1023, 1024, 1025, 2048, 3 * 1024 + 7, rng.random_range(0..4096)][rng.random_range(0..8)];
            let first = rng.random_range(0..8);
            let words: Vec<F64> = (0..(first + cells) * lanes).map(|_| F64::uniform(&mut rng)).collect();
            let b: Vec<F192> = (0..cells).map(|_| element(&mut rng)).collect();
            assert_eq!(
                ring_sums(&words, first, &b, lanes),
                ring_sums_seq(&words, first, &b, lanes)
            );
        }
        let lens: Vec<usize> = (0..=17).chain((0..8).map(|_| rng.random_range(0..=17))).collect();
        for len in lens {
            let r: Vec<F192> = (0..len).map(|_| element(&mut rng)).collect();
            assert_eq!(eq_table(&r), eq_table_seq(&r), "eq_table, {len} variables");
        }
        for _ in 0..16 {
            let fold = rng.random_range(3..=6);
            let n = fold + rng.random_range(0..=12);
            let words: Vec<F64> = (0..1 << n).map(|_| F64::uniform(&mut rng)).collect();
            let point: Vec<F192> = (0..n).map(|_| element(&mut rng)).collect();
            assert_eq!(
                crate::evaluate_lanes(&words, &point, fold).0,
                evaluate_lanes_seq(&words, &point, fold),
                "evaluate_lanes, n = {n}, fold = {fold}"
            );
        }
    }

    /// Test vectors for the extraction's differential check (`formal/Proofs/lean_vm/scripts/aeneas/diff.sh`): the
    /// production (parallel) `eq_table`, `ring_sums`, `evaluate_lanes` and `apply`, which the Lean side compares with
    /// the extracted sequential twins, and `value`. Written to `$AENEAS_DIFF_DIR/terms.txt`; run with `--ignored`.
    #[test]
    #[ignore]
    fn aeneas_vectors() {
        use std::fmt::Write;
        let Some(dir) = std::env::var_os("AENEAS_DIFF_DIR") else {
            return;
        };
        let put = |s: &mut String, v: &[F192]| {
            write!(s, " {}", v.len()).unwrap();
            v.iter()
                .for_each(|x| x.to_limbs().iter().for_each(|l| write!(s, " {l}").unwrap()));
        };
        let put_w = |s: &mut String, v: &[F64]| {
            write!(s, " {}", v.len()).unwrap();
            v.iter().for_each(|w| write!(s, " {}", w.0).unwrap());
        };
        let mut rng = StdRng::seed_from_u64(0xAE7);
        let mut text = String::new();
        for len in [0, 1, 2, 5, 9] {
            let r: Vec<F192> = (0..len).map(|_| F192::uniform(&mut rng)).collect();
            let mut line = String::from("eq_table");
            put(&mut line, &r);
            line.push_str(" |");
            put(&mut line, &eq_table(&r));
            writeln!(text, "{line}").unwrap();
        }
        for (lanes, cells, first) in [(1, 3, 0), (2, 5, 1), (8, 17, 3), (1, 1025, 2)] {
            let words: Vec<F64> = (0..(first + cells) * lanes).map(|_| F64::uniform(&mut rng)).collect();
            let b: Vec<F192> = (0..cells).map(|_| F192::uniform(&mut rng)).collect();
            let mut line = String::from("ring_sums");
            put_w(&mut line, &words);
            write!(line, " {first}").unwrap();
            put(&mut line, &b);
            write!(line, " {lanes} |").unwrap();
            let sums = ring_sums(&words, first, &b, lanes);
            write!(line, " {}", sums.len()).unwrap();
            sums.iter().for_each(|x| write!(line, " {x}").unwrap());
            writeln!(text, "{line}").unwrap();
        }
        for (n, fold) in [(3, 3), (5, 3), (8, 4), (10, 3)] {
            let words: Vec<F64> = (0..1 << n).map(|_| F64::uniform(&mut rng)).collect();
            let point: Vec<F192> = (0..n).map(|_| F192::uniform(&mut rng)).collect();
            let mut line = String::from("evaluate_lanes");
            put_w(&mut line, &words);
            put(&mut line, &point);
            write!(line, " {fold} |").unwrap();
            put(&mut line, &crate::evaluate_lanes(&words, &point, fold).0);
            writeln!(text, "{line}").unwrap();
        }
        for _ in 0..4 {
            let phi: Box<[F192; 192]> = Box::new(std::array::from_fn(|_| F192::uniform(&mut rng)));
            let x = F192::uniform(&mut rng);
            let mut line = String::from("apply");
            put(&mut line, &phi[..]);
            put(&mut line, &[x]);
            line.push_str(" |");
            put(&mut line, &[apply(&phi, x)]);
            writeln!(text, "{line}").unwrap();
        }
        for products in [0, 1, 3] {
            let lens: Vec<usize> = (0..products).map(|p| 1 + 3 * p).collect();
            let random = |rng: &mut StdRng| -> Vec<Vec<F192>> {
                lens.iter()
                    .map(|&l| (0..l).map(|_| F192::uniform(rng)).collect())
                    .collect()
            };
            let (w, v) = (random(&mut rng), random(&mut rng));
            let mut line = String::from("value");
            for set in [&w, &v] {
                write!(line, " {}", set.len()).unwrap();
                set.iter().for_each(|x| put(&mut line, x));
            }
            line.push_str(" |");
            put(&mut line, &[value(&w, &v)]);
            writeln!(text, "{line}").unwrap();
        }
        std::fs::write(std::path::Path::new(&dir).join("terms.txt"), text).unwrap();
    }

    #[test]
    fn apply_is_the_sequential_twin() {
        let mut rng = StdRng::seed_from_u64(12);
        let phi: Box<[F192; 192]> = Box::new(std::array::from_fn(|_| F192::uniform(&mut rng)));
        for x in (0..64).map(|_| F192::uniform(&mut rng)).chain([F192::ZERO, F192::ONE]) {
            assert_eq!(apply(&phi, x), apply_seq(&phi, x));
        }
    }

    /// Windows wider and narrower than a cell, a ring window and overlaps: the term opening is the dense one's proof.
    #[test]
    fn terms_open_as_their_dense_weight() {
        let n = 16;
        for log_inv_rate in [1, 4] {
            let commit = || {
                let mut rng = StdRng::seed_from_u64(log_inv_rate as u64);
                let words = (0..1 << n).map(|_| F64::uniform(&mut rng)).collect();
                (commit_at_rate(words, log_inv_rate, &mut rng), rng)
            };
            let (committed, mut rng) = commit();
            let fold = committed.levels[0].fold;
            let terms = || {
                let mut rng = StdRng::seed_from_u64(9);
                let mut random = |k: usize| (0..k).map(|_| F192::uniform(&mut rng)).collect::<Vec<_>>();
                vec![
                    Term::Window {
                        offset: 1 << 13,
                        point: random(13),
                        scale: random(1)[0],
                    },
                    Term::Window {
                        offset: 0,
                        point: random(14),
                        scale: F192::ONE,
                    },
                    Term::Window {
                        offset: 48,
                        point: random(fold - 2),
                        scale: random(1)[0],
                    },
                    Term::Ring {
                        offset: 1 << 12,
                        point: random(12),
                        phi: random(192).try_into().unwrap(),
                    },
                ]
            };
            let mut dense = vec![F192::ZERO; 1 << n];
            for term in terms() {
                match term {
                    Term::Window { offset, point, scale } => {
                        for (d, e) in dense[offset..].iter_mut().zip(eq_table(&point)) {
                            *d += scale * e;
                        }
                    }
                    Term::Ring { offset, point, phi } => {
                        for (d, e) in dense[offset..].iter_mut().zip(eq_table(&point)) {
                            *d += apply(&phi, e);
                        }
                    }
                }
            }
            let dense: Vec<E> = dense.into_iter().map(E::from).collect();
            let (value, prepared) = prepare_terms(&committed, terms());
            let proof = open_terms_at_rate(committed, &prepared, [3; 32], &mut rng);
            let (committed, mut rng) = commit();
            let (dense_value, dense_proof) = open_weighted_at_rate(committed, &dense, [3; 32], &mut rng);
            assert_eq!((value, &proof), (dense_value, &dense_proof), "rate {log_inv_rate}");
            let (committed, _) = commit();
            let mle = |r: &[E]| multilinear_eval(&dense, r).unwrap();
            let commitment = committed.commitment();
            assert!(verify_weighted_at_rate(&commitment, n, log_inv_rate, &mle, value, [3; 32], &proof).is_ok());
        }
    }
}
