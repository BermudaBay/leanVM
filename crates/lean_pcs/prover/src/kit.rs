// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
//! The PCS parts leanPCS reads that the prover's `pcs` crate keeps to itself, in their plain form: the Merkle tree
//! with every level, the dense fold rounds, the query sampling, the induction of query weights onto a lane's
//! coefficients and the product sumcheck.

use fiat_shamir_prover::ProverState;
use primitives::field::{Acc8, F64, F64x8, F192, F192x8, Prod8, msg_lone8_ext, msg_terms8_ext};
use verifier::Subspace;

/// Elements a task takes at a time.
const CHUNK: usize = 1 << 12;

/// `len` values written by the pool `N` at a time, `chunk(k)` giving values `N k..N k + N`, those past `len` dropped.
pub(crate) fn collect_chunks<T: Send, const N: usize>(len: usize, chunk: impl Fn(usize) -> [T; N] + Sync) -> Vec<T> {
    let mut v = parallel::map_collect(len.div_ceil(N), chunk).into_flattened();
    v.truncate(len);
    v
}

/// `n` copies of `value`, written by the pool.
pub(crate) fn filled<T: Copy + Send + Sync>(n: usize, value: T) -> Vec<T> {
    collect_chunks(n, |_| [value; 64])
}

/// `sum_i a_i b_i`.
pub(crate) fn dot(a: &[F192], b: &[F192]) -> F192 {
    assert_eq!(a.len(), b.len());
    let ((a8, a_r), (b8, b_r)) = (a.as_chunks::<8>(), b.as_chunks::<8>());
    let mut acc = Acc8::ZERO;
    for (a, b) in a8.iter().zip(b8) {
        acc ^= msg_lone8_ext(a, b);
    }
    for (&a, &b) in a_r.iter().zip(b_r) {
        acc ^= Acc8::from(a.mul_unreduced(b));
    }
    acc.reduce()
}

/// [`dot`] with the pool.
pub(crate) fn dot_par(a: &[F192], b: &[F192]) -> F192 {
    assert_eq!(a.len(), b.len());
    let chunk = |t: usize| t * CHUNK..((t + 1) * CHUNK).min(a.len());
    parallel::map_reduce(
        a.len().div_ceil(CHUNK),
        || F192::ZERO,
        |t| dot(&a[chunk(t)], &b[chunk(t)]),
        |a, v| a + v,
    )
}

/// The pairs `2q..2q + 16` of `v`, zeros past its end, split into their first and second elements.
fn pairs8(v: &[F192], q: usize) -> ([F192; 8], [F192; 8]) {
    let at = |i: usize| v.get(i).copied().unwrap_or(F192::ZERO);
    (
        core::array::from_fn(|j| at(2 * (q + j))),
        core::array::from_fn(|j| at(2 * (q + j) + 1)),
    )
}

/// `x[2q] + r (x[2q] + x[2q + 1])` for every pair.
fn fold_pairs(x: &[F192], r: F192) -> Vec<F192> {
    let r = F192x8::splat(r);
    collect_chunks(x.len() / 2, |k| {
        let (lo, hi) = pairs8(x, 8 * k);
        let lo = F192x8::from_array(&lo);
        (lo + r * (lo + F192x8::from_array(&hi))).to_array()
    })
}

/// The per-lane products of eight weights and eight words.
pub(crate) fn mul_base8(e: F192x8, k: &[F64; 8]) -> Prod8 {
    e.mul_base_unreduced(F64x8::from_array(k))
}

/// A deeper level's polynomial and weight in the clear, a round's lanes their low index bits: a round's pair `q` is
/// `(f[2q], f[2q + 1])` under the weights `(w[2q], w[2q + 1])`. Round `j` binds lane variable `j`: the lanes `2m` and
/// `2m + 1` become `(1 + alpha) v_2m + alpha v_(2m+1)`, and so does the weight.
pub(crate) struct Dense {
    pub(crate) f: Vec<F192>,
    pub(crate) w: Vec<F192>,
}

impl Dense {
    /// The round polynomial of the weight times the lanes, summed over the pairs: its value at zero and its
    /// coefficient of `X^2`.
    fn message(&self) -> [F192; 2] {
        let pairs = self.f.len() / 2;
        parallel::map_reduce(
            pairs.div_ceil(CHUNK),
            || [F192::ZERO; 2],
            |t| {
                let mut acc = [Acc8::ZERO; 2];
                for q in (t * CHUNK..((t + 1) * CHUNK).min(pairs)).step_by(8) {
                    let ((f0, f1), (w0, w1)) = (pairs8(&self.f, q), pairs8(&self.w, q));
                    let (zero, infinity) = msg_terms8_ext(&w0, &w1, &f0, &f1);
                    acc[0] ^= zero;
                    acc[1] ^= infinity;
                }
                acc.map(Acc8::reduce)
            },
            |a, b| [a[0] + b[0], a[1] + b[1]],
        )
    }
}

/// A proof of work of `bits` bits before the next challenge. Zero bits is nothing.
pub(crate) fn grind(ps: &mut ProverState, bits: u32) {
    if bits > 0 {
        tracing::info_span!("Grind").in_scope(|| ps.grind(bits));
    }
}

/// Level `level`'s `k` fold rounds: each round's polynomial, a grind of `bits`, then its challenge. Returns the
/// challenges.
pub(crate) fn fold_rounds(ps: &mut ProverState, dense: &mut Dense, level: usize, k: usize, bits: u32) -> Vec<F192> {
    let round = |round| {
        let _span = tracing::info_span!("Fold round", level, round).entered();
        let [zero, infinity] = dense.message();
        ps.add_round_poly(&[zero, F192::ZERO, infinity], false);
        grind(ps, bits);
        let alpha = ps.sample();
        (dense.f, dense.w) = (fold_pairs(&dense.f, alpha), fold_pairs(&dense.w, alpha));
        alpha
    };
    (0..k).map(round).collect()
}

/// `count` query positions in `0..block_len` in transcript order, duplicates kept: each challenge `c_0 + c_1 y +
/// c_2 y^2`, as the integer `c_0 + 2^64 c_1 + 2^128 c_2`, gives `floor(192 / log_2(block_len))` of them, its runs of
/// `log_2(block_len)` bits from the low end, as `verifier`'s `whir.rs` reads them.
pub(crate) fn sample_queries(ps: &mut ProverState, block_len: usize, count: usize) -> Vec<usize> {
    let d = block_len.trailing_zeros() as usize;
    let mut out = Vec::with_capacity(count);
    while out.len() < count {
        let limbs = ps.sample().to_limbs();
        for j in 0..(192 / d).min(count - out.len()) {
            let (limb, shift) = (j * d / 64, j * d % 64);
            let high = limbs.get(limb + 1).map_or(0, |&l| u128::from(l) << 64);
            let window = (u128::from(limbs[limb]) | high) >> shift;
            out.push(window as usize & (block_len - 1));
        }
    }
    out
}

/// `basis[j] = sum_i w_i X_j(q_i)` over the first `len <= 2^log_msg_cols` coefficients `j` of the LCH novel basis over
/// `K`: the queries' column weights, batched by `weights`.
///
/// `X_j` is the product of `What_k` over the bits `k` of `j`, so it splits into a factor `L(j_lo)` on the low bits
/// and `H(j_hi)` on the high ones, and a run of coefficients that share `j_hi` is `sum_i (w_i H_i(j_hi)) L_i(j_lo)`.
pub(crate) fn induce_prefix(log_msg_cols: usize, len: usize, queries: &[usize], weights: &[F192]) -> Vec<F192> {
    assert_eq!(queries.len(), weights.len());
    let lo = log_msg_cols / 2;
    let subspace = Subspace::new(log_msg_cols);
    let tables = parallel::map_collect(queries.len(), |i| {
        let what: Vec<F64> = subspace
            .at(verifier::K(queries[i] as u64))
            .into_iter()
            .map(|k| F64(k.0))
            .collect();
        let mut low = tensor(&what[..lo]);
        // Whole lanes of eight, zero past the table.
        low.resize(low.len().next_multiple_of(8), F64::ZERO);
        (low, tensor(&what[lo..log_msg_cols]))
    });
    let mut basis = filled(len, F192::ZERO);
    parallel::chunks_mut(&mut basis, 1 << lo, |j_hi, out| {
        let mut acc = vec![Prod8::ZERO; out.len().div_ceil(8)];
        for ((low, high), &w) in tables.iter().zip(weights) {
            let scale = F192x8::splat(w.mul_base(high[j_hi]));
            for (acc, low) in acc.iter_mut().zip(low.as_chunks::<8>().0) {
                *acc ^= mul_base8(scale, low);
            }
        }
        for (o, acc) in out.chunks_mut(8).zip(acc) {
            o.copy_from_slice(&acc.reduce_lanes().to_array()[..o.len()]);
        }
    });
    basis
}

/// `t[j] = prod_k s[k]^(bit k of j)`.
fn tensor(s: &[F64]) -> Vec<F64> {
    let mut t = vec![F64::ONE];
    for &x in s {
        t.extend_from_within(..);
        let half = t.len() / 2;
        t[half..].iter_mut().for_each(|v| *v *= x);
    }
    t
}

/// A Merkle tree with every level kept, the leaf digests first and the root last. Its nodes are `N` bytes.
pub(crate) struct MerkleTree<const N: usize> {
    levels: Vec<Vec<[u8; N]>>,
}

impl<const N: usize> MerkleTree<N> {
    /// The tree over its leaf digests, a node the hash of its two children: `hash_many(data, len, out)` writes to `out`
    /// the `N`-byte hash of each `len`-byte input of `data`.
    pub(crate) fn from_leaves_with(leaves: Vec<[u8; N]>, hash_many: impl Fn(&[u8], usize, &mut [u8]) + Sync) -> Self {
        assert!(leaves.len().is_power_of_two());
        let mut levels = vec![leaves];
        while let Some(children) = levels.last().filter(|level| level.len() > 1) {
            let mut parents = vec![[0u8; N]; children.len() / 2];
            parallel::chunks_mut(&mut parents, 1 << 10, |i, out| {
                let children = &children[2 * i * (1 << 10)..][..2 * out.len()];
                hash_many(children.as_flattened(), 2 * N, out.as_flattened_mut());
            });
            levels.push(parents);
        }
        Self { levels }
    }

    pub(crate) fn root(&self) -> [u8; N] {
        self.levels[self.levels.len() - 1][0]
    }

    /// The opening of `positions`, with `row(q)` the row at `q`.
    pub(crate) fn open<'a>(&self, positions: &[usize], row: impl Fn(usize) -> &'a [F64]) -> Vec<u8> {
        let node = |level: usize, i: usize| self.levels[level][i];
        let row = |q| row(q).iter().map(|word| word.0);
        fiat_shamir_prover::merkle::open(self.levels[0].len(), positions, node, row)
    }
}

/// The sumcheck of `scale * sum of a * b` over the row index, rows of `width`, its lowest variable first, down to one
/// row of each: returns those rows and the point. A round sends its constant and `X^2` coefficients, the running claim
/// fixing the linear one, then grinds `bits` before its challenge.
pub(crate) fn product_sumcheck(
    ps: &mut ProverState,
    mut a: Vec<F192>,
    mut b: Vec<F192>,
    width: usize,
    scale: F192,
    bits: u32,
) -> (Vec<F192>, Vec<F192>, Vec<F192>) {
    let fold = |t: &[F192], r: F192| -> Vec<F192> {
        t.chunks_exact(2 * width)
            .flat_map(|pair| (0..width).map(move |j| pair[j] + r * (pair[j] + pair[width + j])))
            .collect()
    };
    let mut point = Vec::new();
    while a.len() > width {
        let (mut zero, mut infinity) = (F192::ZERO, F192::ZERO);
        for (a, b) in a.chunks_exact(2 * width).zip(b.chunks_exact(2 * width)) {
            for j in 0..width {
                zero += a[j] * b[j];
                infinity += (a[j] + a[width + j]) * (b[j] + b[width + j]);
            }
        }
        ps.add_round_poly(&[scale * zero, F192::ZERO, scale * infinity], false);
        grind(ps, bits);
        let challenge = ps.sample();
        point.push(challenge);
        a = fold(&a, challenge);
        b = fold(&b, challenge);
    }
    (a, b, point)
}
