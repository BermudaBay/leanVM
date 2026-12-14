//! Opens the committed polynomial by ZOOK Construction 11.1. Level `i` is stage `i + 1`.
//!
//! A lane is what ZOOK calls a row of the interleaved code. A Merkle leaf holds the values of all lanes at one domain
//! point, which ZOOK calls a column. Each level sends the mask sum and folds its lanes by sumcheck (steps 1 to 3,
//! [`first_rounds`] and [`level_rounds`]). Before the last level, [`code_switch`] commits to the next message and
//! batches the next claim (step 4). At the last level, [`base_case`] discloses the masked folded lane and closes the
//! claim with a sumcheck over its main cells (step 5).

use std::ops::Add;

use lean_pcs_verifier::{EXT_DEG, ZkLevel, mask_weight, ood_points};
use pcs::ntt::{self, AdditiveNttF64};
use pcs::{Dense, MerkleTree, collect_chunks, dot_par, fold_rounds, induce_prefix, sample_queries};
use primitives::field::{Acc8, F64, F64x8, F192, F192x8, dot, powers};
use primitives::hash::{OUT_LEN, hash_many};
use primitives::multilinear::{eq_table, product_sumcheck};
use primitives::transcript::ProverState;
use rand::{CryptoRng, Rng};
use verifier::{E, K, QUERY_GRINDING_BITS};

use crate::Committed;

pub(crate) mod terms;

/// A field whose elements the prover draws uniformly, for the seed, mask and pad cells.
pub(crate) trait Uniform: Copy + Add<Output = Self> {
    fn uniform(rng: &mut impl CryptoRng) -> Self;
}

impl Uniform for F64 {
    fn uniform(rng: &mut impl CryptoRng) -> Self {
        Self(rng.random())
    }
}

impl Uniform for F192 {
    fn uniform(rng: &mut impl CryptoRng) -> Self {
        Self::new(rng.random(), rng.random(), rng.random())
    }
}

/// The mask class of lane `u` of `2^fold` lanes (ZOOK Definition 6.1, `X_1` the lowest lane bit), each `k < fold` for
/// which bit `k` of `u` and all bits above it are one.
fn mask_class(fold: usize, u: usize) -> impl Iterator<Item = usize> {
    (0..fold).filter(move |&k| u >> k == (1 << (fold - k)) - 1)
}

/// The mask cells `s_u` of the lanes of `level`, the sum of `sigma_fold` and the `sigma_k` of the mask class of `u`.
///
/// Each `sigma_k` is a vector of `mask` uniform cells (ZOOK Definition 6.1). At fold 4 the masks of the 16 lanes are
///
/// ```text
/// lane     mask
/// 0..7     sigma_4
/// 8..11    sigma_4 + sigma_3
/// 12, 13   sigma_4 + sigma_3 + sigma_2
/// 14       sigma_4 + sigma_3 + sigma_2 + sigma_1
/// 15       sigma_4 + sigma_3 + sigma_2 + sigma_1 + sigma_0
/// ```
fn mask_cells<T: Uniform>(level: &ZkLevel, rng: &mut impl CryptoRng) -> Vec<T> {
    let lanes = 1 << level.fold;
    let sigma: Vec<Vec<T>> = (0..=level.fold)
        .map(|_| (0..level.mask).map(|_| T::uniform(rng)).collect())
        .collect();
    (0..level.mask * lanes)
        .map(|k| {
            let (e, u) = (k / lanes, k % lanes);
            mask_class(level.fold, u).fold(sigma[level.fold][e], |s, j| s + sigma[j][e])
        })
        .collect()
}

/// The seed cells `r_u` of the lanes of `level`, which each lane draws on its own.
fn seed_cells<T: Uniform>(level: &ZkLevel, rng: &mut impl CryptoRng) -> Vec<T> {
    (0..level.seeds() << level.fold).map(|_| T::uniform(rng)).collect()
}

/// The seed cells followed by the mask cells `[ r_u | s_u ]` of the lanes of `level`, cell `e` of lane `u` at
/// `e 2^fold + u`.
pub(crate) fn seed_mask_cells<T: Uniform>(level: &ZkLevel, rng: &mut impl CryptoRng) -> Vec<T> {
    [seed_cells(level, rng), mask_cells(level, rng)].concat()
}

/// The oracle `f_i`, one Merkle leaf of `leaf_words` words per domain point.
pub(crate) struct Oracle {
    codeword: Vec<F64>,
    leaf_words: usize,
    pub(crate) tree: MerkleTree,
    /// The base-case mask `g`, which ends each leaf of the last level. It is empty at the other levels.
    base_case_mask: Vec<F192>,
}

impl Oracle {
    /// The oracle of the lanes of `level` with `leaf_words` words at each domain point. `cells(w, out)` writes the
    /// words from `w` of the cells of the lanes, `leaf_words` words per cell.
    fn encode(level: &ZkLevel, leaf_words: usize, cells: impl Fn(usize, &mut [F64]) + Sync) -> Self {
        let (log_domain, log_dimension) = (level.log_domain(), level.log_dimension());
        let (main, aux) = (1 << level.main_vars, level.offset() + (1 << level.main_vars));
        // The encoding `[ r_u | s_u | f_u | v_u ]` as runs `(first index, first cell)`, zero up to the index
        // `2^log_dimension`.
        let runs = [
            (0, Some(main)),
            (level.offset(), Some(0)),
            (aux, Some(aux)),
            (level.dimension(), None),
            (1 << log_dimension, None),
        ];
        let mut leaves = parallel::filled(1 << log_domain, [0u8; OUT_LEN]);
        let codeword = tracing::info_span!("NTT", log_domain, leaf_words).in_scope(|| {
            // The transform starts from cyclic copies of the encoding.
            let period = leaf_words << log_dimension;
            let mut data = ntt::written(leaf_words << log_domain, |w, mut out| {
                let mut at = w % period;
                while !out.is_empty() {
                    let k = runs.partition_point(|&(start, _)| start * leaf_words <= at);
                    let ((start, cell), end) = (runs[k - 1], runs[k].0);
                    let n = out.len().min(end * leaf_words - at);
                    let (piece, rest) = std::mem::take(&mut out).split_at_mut(n);
                    match cell {
                        Some(cell) => cells(cell * leaf_words + at - start * leaf_words, piece),
                        None => piece.fill(F64::ZERO),
                    }
                    (out, at) = (rest, (at + piece.len()) % period);
                }
            });
            AdditiveNttF64::standard(log_domain).transform(
                &mut data,
                leaf_words,
                log_domain - log_dimension,
                &mut leaves,
                |block, out| hash_many(primitives::cast_slice(block), 8 * leaf_words, out.as_flattened_mut()),
            );
            data
        });
        let tree = tracing::info_span!("Merkle").in_scope(|| MerkleTree::from_leaves(leaves));
        Self {
            codeword,
            leaf_words,
            tree,
            base_case_mask: Vec::new(),
        }
    }

    /// The oracle of level 0. The cells of its lanes are the input words followed by the seed and mask cells.
    pub(crate) fn first(level: &ZkLevel, words: &[F64], seed_mask: &[F64]) -> Self {
        Self::encode(level, 1 << level.fold, |w, out| {
            for (word, k) in out.iter_mut().zip(w..) {
                *word = match k.checked_sub(words.len()) {
                    None => words[k],
                    Some(e) => seed_mask[e],
                };
            }
        })
    }

    /// Commits to the cells `[ cell 0 of each lane | cell 1 of each lane | ... ]` of the lanes of a later level. At the
    /// last level each leaf ends with the base-case mask `g(x)`.
    fn next(level: &ZkLevel, lanes: &[F192], base_case_mask: Vec<F192>) -> Self {
        let words: &[F64] = primitives::cast_slice(lanes);
        let cells_with_mask: Vec<F64> = (words.chunks_exact(EXT_DEG << level.fold))
            .zip(
                primitives::cast_slice::<_, F64>(&base_case_mask)
                    .as_chunks::<EXT_DEG>()
                    .0,
            )
            .flat_map(|(lane_cells, mask_cell)| [lane_cells, mask_cell].concat())
            .collect();
        let cells = if cells_with_mask.is_empty() {
            words
        } else {
            &cells_with_mask
        };
        let leaf_words = cells.len() / level.dimension();
        let oracle = Self::encode(level, leaf_words, |w, out| {
            out.copy_from_slice(&cells[w..][..out.len()])
        });
        Self {
            base_case_mask,
            ..oracle
        }
    }

    /// The leaf at the domain point `v`.
    fn leaf(&self, v: usize) -> &[F64] {
        &self.codeword[v * self.leaf_words..][..self.leaf_words]
    }

    /// The Merkle opening of the leaves at `queries`, without the base-case mask that ends a leaf of the last level,
    /// which the verifier computes.
    fn open(&self, queries: &[usize]) -> Vec<u8> {
        let mask_words = if self.base_case_mask.is_empty() { 0 } else { EXT_DEG };
        self.tree
            .open(queries, |v| &self.leaf(v)[..self.leaf_words - mask_words])
    }
}

/// The folded lane and its weight after step 3 (equation (12)).
///
/// ```text
/// lane    [ fbar | rbar | sbar           | vbar ]
/// weight  [ c'   | 0    | sl_U(gamma, m) | d'   ]
/// ```
struct Folded {
    lane: Vec<F192>,
    weight: Vec<F192>,
}

/// Sends `mu~ = sum_u <sl_U(u, m), s_u>` and samples `epsilon` (steps 1 and 2). The mask cells and their weights have
/// cell `e` of lane `u` at `e 2^fold + u`.
fn mask_sum<T: Copy + Into<F192>>(ps: &mut ProverState, level: &ZkLevel, masks: &[T]) -> (Vec<F192>, F192) {
    let lanes = 1 << level.fold;
    let lane_weights: Vec<Vec<E>> = (0..lanes)
        .map(|u: usize| {
            // On a Boolean lane index, the coordinate sum in Definition 6.1 is its parity in `K`.
            let parity = E::from(K(u64::from(u.count_ones() % 2)));
            mask_weight(level.mask, parity)
        })
        .collect();
    let mask_weights: Vec<F192> = (0..level.mask * lanes)
        .map(|k| F192::from(lane_weights[k % lanes][k / lanes]))
        .collect();
    let mask_sum: F192 = (mask_weights.iter().zip(masks))
        .map(|(&weight, &cell)| weight * cell.into())
        .sum();
    ps.add_scalar(mask_sum);
    (mask_weights, ps.sample())
}

/// The folded lane `sum_u eq_u (f_u, r_u, s_u)` of level 0, each cell the dot of the lane values of that cell
/// with `eqs`, eight lanes at a time with the kernel of `pcs`'s `dot_block`.
fn fold_lanes(committed: &Committed, eqs: &[F192]) -> Vec<F192> {
    let level = &committed.levels[0];
    let (lanes, main_words) = (eqs.len(), committed.words.len());
    let eqs: Vec<F192x8> = eqs.as_chunks().0.iter().map(F192x8::from_array).collect();
    collect_chunks((1 << level.main_vars) + level.seed_mask_aux_len(), |k| {
        std::array::from_fn::<_, 8, _>(|t| {
            let w = (8 * k + t) * lanes;
            let cell = match w.checked_sub(main_words) {
                None => &committed.words[w..][..lanes],
                Some(e) => committed.seed_mask.get(e..).unwrap_or_default(),
            };
            let mut acc = Acc8::ZERO;
            for (eq, words) in eqs.iter().zip(cell.as_chunks::<8>().0) {
                acc += eq.mul_base_unreduced(F64x8::from_array(words));
            }
            acc.sum()
        })
    })
}

/// The weight `sum_t weight[t] eq(points[t], .)` on the `2^main_vars` main cells of a lane, each point of `main_vars`
/// coordinates. Each `eq` splits into a low and a high table on the cell's bits, and a run of cells that share the high
/// bits takes eight cells at a time, with the kernel of `induce_prefix`.
fn main_weight(points: [&[F192]; 3], weight: [F192; 3]) -> Vec<F192> {
    let main_vars = points[0].len();
    let lo = main_vars / 2;
    let tables = points.map(|z| (eq_table(&z[..lo]), eq_table(&z[lo..])));
    let mut out = parallel::filled(1 << main_vars, F192::ZERO);
    parallel::chunks_mut(&mut out, 1 << lo, |k, out| {
        let mut acc = vec![Acc8::ZERO; out.len() / 8];
        for ((low, high), weight) in tables.iter().zip(weight) {
            let scale = F192x8::splat(weight * high[k]);
            for (acc, low) in acc.iter_mut().zip(low.as_chunks::<8>().0) {
                *acc += scale.mul_unreduced(F192x8::from_array(low));
            }
        }
        for (out, acc) in out.as_chunks_mut::<8>().0.iter_mut().zip(acc) {
            *out = acc.reduce().to_array();
        }
    });
    out
}

/// The caller's claim on the words.
pub(crate) enum Main<'a> {
    /// A point and each level-0 lane's value at its main coordinates.
    Point(&'a [F192], &'a [F192]),
    /// A dense weight, entry `i` on word `i`.
    Weight(&'a [F192]),
    /// A weight of window terms.
    Terms(&'a terms::Prepared),
}

/// Folds level 0 from the caller's claim and the commitment's two evaluations (steps 1 to 3).
fn first_rounds(ps: &mut ProverState, committed: &Committed, main: &Main) -> Folded {
    match *main {
        Main::Point(point, lane_values) => point_rounds(ps, committed, point, lane_values),
        Main::Weight(weight) => weighted_rounds(ps, committed, weight),
        Main::Terms(prepared) => terms::term_rounds(ps, committed, prepared),
    }
}

/// Folds level 0 from the three evaluations of each lane, at the caller's point and at the commitment's two points.
/// Each `eq` of the main weight splits at the lane bits, so only [`fold_lanes`] reads the main cells.
fn point_rounds(ps: &mut ProverState, committed: &Committed, point: &[F192], lane_values: &[F192]) -> Folded {
    let level = &committed.levels[0];
    let (fold, lanes, seed_mask) = (level.fold, 1 << level.fold, &committed.seed_mask);
    let [z_0, z_1] = ood_points((level.main_vars + fold) as u8, &committed.commitment.root)
        .map(|z| z.into_iter().map(F192::from).collect::<Vec<_>>());
    let (points, values_at) = (
        [point, &z_0, &z_1],
        [
            lane_values,
            &committed.ood_lane_values[0],
            &committed.ood_lane_values[1],
        ],
    );
    let (mask_weights, epsilon) = mask_sum(ps, level, &seed_mask[level.seeds() * lanes..]);
    let lane_eqs = points.map(|z| eq_table(&z[..fold]));
    // Level 0 batches the evaluations as `mu = value + epsilon ood_0 + epsilon^2 ood_1`. Step 3 takes
    // `mask_sum + epsilon mu`, so evaluation `k` has weight `epsilon^(k + 1)`.
    let scales = powers(epsilon, 4);
    // Lane `u` gives the sumcheck the weights of its three evaluations and of its mask cells.
    let (mut weights, mut values) = (Vec::new(), Vec::new());
    for u in 0..lanes {
        weights.extend((0..3).map(|k| scales[k + 1] * lane_eqs[k][u]));
        weights.extend((0..level.mask).map(|e| mask_weights[e * lanes + u]));
        values.extend(values_at.map(|lane_values| lane_values[u]));
        values.extend((level.seeds()..level.offset()).map(|e| F192::from(seed_mask[e * lanes + u])));
    }
    let (weight, _, gammas) = product_sumcheck(ps, weights, values, 3 + level.mask, F192::ONE);
    Folded {
        lane: fold_lanes(committed, &eq_table(&gammas)),
        weight: main_weight(points.map(|z| &z[fold..]), [weight[0], weight[1], weight[2]])
            .into_iter()
            .chain(std::iter::repeat_n(F192::ZERO, level.seeds()))
            .chain(weight[3..].iter().copied())
            .collect(),
    }
}

/// Folds level 0 with the dense weight `epsilon weight + epsilon^2 eq(z_0, .) + epsilon^3 eq(z_1, .)` on the words, as
/// [`level_rounds`] folds a later level. A dense weight need not split at the lane bits.
fn weighted_rounds(ps: &mut ProverState, committed: &Committed, weight: &[F192]) -> Folded {
    let level = &committed.levels[0];
    let (lanes, seed_mask) = (1 << level.fold, &committed.seed_mask);
    let (mask_weights, epsilon) = mask_sum(ps, level, &seed_mask[level.seeds() * lanes..]);
    let scales = powers(epsilon, 4);
    let n = level.main_vars + level.fold;
    let lo = n / 2;
    let eqs = ood_points(n as u8, &committed.commitment.root).map(|z| {
        let z: Vec<F192> = z.into_iter().map(F192::from).collect();
        (eq_table(&z[..lo]), eq_table(&z[lo..]))
    });
    let mut w = parallel::map_collect(weight.len(), |i| {
        let ood = |(low, high): &(Vec<F192>, Vec<F192>)| low[i % low.len()] * high[i >> lo];
        scales[1] * weight[i] + scales[2] * ood(&eqs[0]) + scales[3] * ood(&eqs[1])
    });
    w.extend(std::iter::repeat_n(F192::ZERO, level.seeds() * lanes).chain(mask_weights));
    let words = committed.words.iter().chain(seed_mask);
    let mut dense = Dense {
        f: words.map(|&word| F192::from(word)).collect(),
        w,
    };
    fold_rounds(ps, &mut dense, 0, level.fold);
    Folded {
        lane: dense.f,
        weight: dense.w,
    }
}

/// Folds the lanes and their weights together at level `i >= 1` (steps 1 to 3), with `pcs::fold_rounds`. The weight
/// covers the next message, the main and aux cells of the lanes.
fn level_rounds(ps: &mut ProverState, i: usize, level: &ZkLevel, lanes: Vec<F192>, weight: Vec<F192>) -> Folded {
    let (main, seeds) = (1 << (level.main_vars + level.fold), level.seeds() << level.fold);
    let masks = &lanes[main + seeds..][..level.mask << level.fold];
    let (mask_weights, epsilon) = mask_sum(ps, level, masks);
    let mut weights = parallel::map_collect(weight.len(), |k| epsilon * weight[k]);
    drop(weight);
    weights.splice(main..main, std::iter::repeat_n(F192::ZERO, seeds).chain(mask_weights));
    let mut dense = Dense { f: lanes, w: weights };
    fold_rounds(ps, &mut dense, i, level.fold);
    Folded {
        lane: dense.f,
        weight: dense.w,
    }
}

/// Sends `y_i = <eq(z_i, .), [ main | cells ]> + <beta_i, pad>` with `carried = [ cells | pad ]` (equation (14)).
fn ood_claim(ps: &mut ProverState, level: &ZkLevel, main: &[F192], carried: &[F192]) -> (Vec<F192>, Vec<F192>) {
    let z = ps.sample_vec(level.log_dimension());
    let betas = ps.sample_vec(level.pad);
    assert!(betas.iter().any(|beta| !beta.is_zero()), "a nonzero pad weight");
    let eq_z = eq_table(&z);
    let (cells, pad) = carried.split_at(carried.len() - level.pad);
    let ood_value =
        dot_par(&eq_z[..main.len()], main) + dot(&eq_z[main.len()..][..cells.len()], cells) + dot(&betas, pad);
    ps.add_scalar(ood_value);
    (eq_z, betas)
}

/// The grind, then the `t_i` queries of the oracle of `level`.
fn sample_level_queries(ps: &mut ProverState, level: &ZkLevel) -> Vec<usize> {
    tracing::info_span!("Grind").in_scope(|| ps.grind(QUERY_GRINDING_BITS));
    sample_queries(ps, 1 << level.log_domain(), level.queries)
}

/// Adds the out-of-domain and query weights to the folded weight (step 4). The out-of-domain claim has weight `lambda`,
/// ZOOK's `rho_i`. Query `q` has weight `lambda^(q + 2)` and reads cell `e` at the coefficient index `position(e)`. The
/// pad has weight `lambda beta` and no query term.
fn next_weight(
    level: &ZkLevel,
    weight: Vec<F192>,
    eq_z: Vec<F192>,
    betas: &[F192],
    queries: &[usize],
    lambda: F192,
) -> Vec<F192> {
    let scalars = powers(lambda, queries.len() + 2).split_off(2);
    let query = tracing::info_span!("Induce")
        .in_scope(|| induce_prefix(level.log_dimension(), level.dimension(), queries, &scalars));
    let mut next = parallel::map_collect(weight.len(), |k| {
        weight[k] + lambda * eq_z[k] + query[level.position(k)]
    });
    next.extend(betas.iter().map(|&beta| lambda * beta));
    next
}

/// The next level's oracle and the input of its rounds.
struct Switched {
    oracle: Oracle,
    /// The cells of the next level's lanes, the main cells, the seed and mask cells, then the aux cells.
    lanes: Vec<F192>,
    /// The weight on the cells of the next message.
    weight: Vec<F192>,
}

/// Commits to the next message and batches the new claims (step 4).
///
/// Equation (13) gives `f_(i+1) = fbar_i` and `v_(i+1) = (vbar_i, sbar_i, rbar_i, r_ood,i)`. The cells are here in the
/// order of the coefficients, `v_(i+1) = (rbar_i, sbar_i, vbar_i, r_ood,i)`.
fn code_switch(
    ps: &mut ProverState,
    level: &ZkLevel,
    next: &ZkLevel,
    folded: Folded,
    oracle: &Oracle,
    rng: &mut impl CryptoRng,
) -> Switched {
    let mut lanes = folded.lane;
    lanes.extend((0..level.pad).map(|_| F192::uniform(rng)));
    let main = 1 << level.main_vars;
    lanes.splice(main..main, seed_mask_cells::<F192>(next, rng));
    // The last level has no pad.
    let base_case_mask: Vec<F192> = match next.pad {
        0 => (0..next.dimension()).map(|_| F192::uniform(rng)).collect(),
        _ => Vec::new(),
    };
    let next_oracle = Oracle::next(next, &lanes, base_case_mask);
    ps.add_root(&next_oracle.tree.root());
    let (eq_z, betas) = ood_claim(ps, level, &lanes[..main], &lanes[main + (next.offset() << next.fold)..]);
    let queries = sample_level_queries(ps, level);
    let lambda = ps.sample();
    ps.add_merkle_opening(oracle.open(&queries));
    Switched {
        oracle: next_oracle,
        lanes,
        weight: next_weight(level, folded.weight, eq_z, &betas, &queries, lambda),
    }
}

/// Discloses the masked folded lane and proves its weight (step 5).
fn base_case(ps: &mut ProverState, level: &ZkLevel, folded: Folded, oracle: &Oracle) {
    let _span = tracing::info_span!("Base case").entered();
    let Folded { lane, weight } = folded;
    let mu_star = dot(&weight, &oracle.base_case_mask);
    ps.add_scalar(mu_star);
    let gamma_star = ps.sample();
    // The answer is `g + gamma_star lane`. Only the disclosed cells enter the final sumcheck.
    let answer: Vec<F192> = (oracle.base_case_mask.iter())
        .zip(lane)
        .map(|(&s, m)| s + gamma_star * m)
        .collect();
    ps.add_scalars(&answer);
    let queries = sample_level_queries(ps, level);
    ps.add_merkle_opening(oracle.open(&queries));
    // A sumcheck of `<c'_L, f*>`, the tail of leanVM's opening, lets the verifier evaluate the main weight at one
    // point.
    let main_len = 1 << level.main_vars;
    let (weight, main) = (weight[..main_len].to_vec(), answer[..main_len].to_vec());
    product_sumcheck(ps, weight, main, 1, F192::ONE);
}

/// Runs the levels up to the last level's rounds on the caller's claim and the commitment's two, batched by `epsilon`.
/// Returns the last level's folded lane and oracle.
fn fold_levels(ps: &mut ProverState, committed: &Committed, main: &Main, rng: &mut impl CryptoRng) -> (Folded, Oracle) {
    let mut folded = tracing::info_span!("Level", level = 0).in_scope(|| first_rounds(ps, committed, main));
    let mut oracle = None;
    for (i, pair) in committed.levels.windows(2).enumerate() {
        let (level, next) = (&pair[0], &pair[1]);
        let switched = tracing::info_span!("Code switch", level = i).in_scope(|| {
            code_switch(
                ps,
                level,
                next,
                folded,
                oracle.as_ref().unwrap_or(&committed.oracle),
                rng,
            )
        });
        folded = tracing::info_span!("Level", level = i + 1)
            .in_scope(|| level_rounds(ps, i + 1, next, switched.lanes, switched.weight));
        oracle = Some(switched.oracle);
    }
    (folded, oracle.expect("two levels"))
}

/// Opens the caller's claim and the commitment's two in one proof.
pub(crate) fn open(ps: &mut ProverState, committed: &Committed, main: &Main, rng: &mut impl CryptoRng) {
    let (folded, oracle) = fold_levels(ps, committed, main, rng);
    base_case(ps, &committed.levels[committed.levels.len() - 1], folded, &oracle);
}

#[cfg(test)]
mod tests {
    use lean_pcs_verifier::{LOG_INV_RATE, PcsClaim, verify_at_rate, zk_levels};
    use rand::{SeedableRng, rngs::StdRng};
    use verifier::{Subspace, VerifierError, keccak_hash, novel_eval};

    use crate::whir::*;
    use crate::{commit, lane_values};

    /// The prover changes one cell of the last folded lane before the base case. A changed main cell fails the final
    /// sumcheck, and a changed seed cell, of weight zero, fails the Merkle paths of the queries.
    #[test]
    fn the_base_case_checks_reject() {
        let levels = zk_levels(17, LOG_INV_RATE).unwrap();
        let last = &levels[levels.len() - 1];
        for (cell, error) in [
            (0, VerifierError::WhirTerminal),
            (1 << last.main_vars, VerifierError::MerkleRootMismatch),
        ] {
            let mut rng = StdRng::seed_from_u64(7);
            let committed = commit((0..1 << 17).map(|_| F64::uniform(&mut rng)).collect(), &mut rng);
            let point: Vec<F192> = (0..17).map(|_| F192::uniform(&mut rng)).collect();
            let (lane_values, value) = lane_values(&committed.words, &point, levels[0].fold);
            let claim = PcsClaim {
                commitment: committed.commitment,
                point: point.iter().map(|&x| E::from(x)).collect(),
                value: E::from(value),
            };
            let mut ps = ProverState::new(keccak_hash(&claim.encode()).words(), [0; 4]);
            let (mut folded, oracle) = fold_levels(&mut ps, &committed, &Main::Point(&point, &lane_values), &mut rng);
            folded.lane[cell] += F192::ONE;
            base_case(&mut ps, last, folded, &oracle);
            assert_eq!(verify_at_rate(&claim, LOG_INV_RATE, &ps.into_proof()), Err(error));
        }
    }

    /// Compares the committed leaves with direct evaluation in the novel basis, the last level's mask lane included.
    #[test]
    fn the_oracle_evaluates_the_lanes() {
        let mut rng = StdRng::seed_from_u64(3);
        for (n, rate) in [(16, 1), (16, 2), (17, 4)] {
            let levels = zk_levels(n, rate).unwrap();
            for (i, level) in levels.iter().enumerate() {
                let lanes = 1 << level.fold;
                let dimension = level.dimension();
                let last = i + 1 == levels.len();
                let count = lanes + usize::from(last);
                let cells: Vec<F192> = (0..count * dimension)
                    .map(|_| {
                        if i == 0 {
                            F192::from(F64::uniform(&mut rng))
                        } else {
                            F192::uniform(&mut rng)
                        }
                    })
                    .collect();
                let interleaved: Vec<F192> = (0..dimension)
                    .flat_map(|c| (0..lanes).map(move |u| c + u * dimension))
                    .map(|k| cells[k])
                    .collect();
                let oracle = if i == 0 {
                    let words: Vec<F64> = interleaved.iter().map(|&x| F64(E::from(x).c0)).collect();
                    let (main, rest) = words.split_at(lanes << level.main_vars);
                    Oracle::first(level, main, rest)
                } else {
                    Oracle::next(level, &interleaved, cells[lanes * dimension..].to_vec())
                };
                let subspace = Subspace::new(level.log_domain());
                for v in [0, 1, 77, (1 << level.log_domain()) - 1] {
                    let leaf = oracle.leaf(v);
                    let words: Vec<K> = leaf.iter().map(|&w| K(w.0)).collect();
                    let values: Vec<E> = if i == 0 {
                        words.into_iter().map(E::from).collect()
                    } else {
                        verifier::ext_row(&words)
                    };
                    assert_eq!(values.len(), count);
                    for (u, &value) in values.iter().enumerate() {
                        let mut polynomial = vec![E::ZERO; dimension];
                        for c in 0..dimension {
                            polynomial[level.position(c)] = E::from(cells[u * dimension + c]);
                        }
                        assert_eq!(
                            value,
                            novel_eval(&polynomial, &subspace.at(K(v as u64))),
                            "level {i}, v {v}, lane {u}"
                        );
                    }
                }
            }
        }
    }
}
