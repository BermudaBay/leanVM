//! Evaluates the query weights in leanVM's novel basis (Annex D, `lem:colweight`). The pad has no weight in a query of
//! the old oracle.

use verifier::{E, K};

use crate::whir::{Rounds, ZkLevel};

/// `X_index(x)` from `what = What_b(x)`.
pub(crate) fn novel(index: usize, what: &[K]) -> K {
    (0..what.len())
        .filter(|b| index >> b & 1 == 1)
        .map(|b| what[b])
        .reduce(|a, b| a * b)
        .unwrap_or(K::ONE)
}

/// Evaluates `sum_j eq(challenges, j) X_(offset + j)(x)` at a query `x`, the weight of `lem:colweight` shifted by
/// the seed and mask lengths. Each bit of the coefficient index then depends on the carry from the lower bits.
pub(crate) fn shift_weight(offset: usize, challenges: &[E], what: &[K]) -> E {
    assert!(offset < 1 << challenges.len(), "an offset below the main cells");
    // Read the bits of `j` from the highest. `state[c]` sums the products of the equality and basis
    // factors of the bits already read, given carry `c` into their lowest bit. A carry above the highest
    // bit contributes `What_b(x)` at `b = challenges.len()`.
    let mut state = [E::ONE, E::from(what[challenges.len()])];
    for (b, &g) in challenges.iter().enumerate().rev() {
        let shifted = state[0] * what[b];
        state = if offset >> b & 1 == 0 {
            [state[0] + g * (state[0] + shifted), shifted + g * (shifted + state[1])]
        } else {
            let carried = state[1] * what[b];
            [shifted + g * (shifted + state[1]), state[1] + g * (state[1] + carried)]
        };
    }
    state[0]
}

/// Evaluates `sum_j c_j X_j(x)` for the coefficients `c`, split at the highest bit by `X_(2^b + j) = What_b(x) X_j`.
pub(crate) fn dense_eval(coefficients: &[E], what: &[K]) -> E {
    match coefficients.len() {
        0 => E::ZERO,
        1 => coefficients[0],
        len => {
            let b = (len - 1).ilog2() as usize;
            let (low, high) = coefficients.split_at(1 << b);
            dense_eval(low, what) + dense_eval(high, what) * what[b]
        }
    }
}

/// For each query `x`, `sum_k next.fold_transpose_at(aux_answer, k) X_position(2^main_vars + k)(x)` over the seed,
/// mask and aux cells of this level.
///
/// Cell `k = row lanes + u` lies in lane `u` at row `row`. On a row whose cells are of one kind, let `c_row` be 1 for
/// seed and mask cells, `What_main_vars(x)` for aux cells and 0 for pad cells. Each factor is then a row part times a
/// lane part.
///
/// ```text
/// fold_transpose_at(aux_answer, k) = aux_answer[row] * eq(gamma, u)
/// X_position(2^main_vars + k)(x)   = c_row X_(row lanes)(x) * X_u(x)
/// sum over the cells of these rows = (sum_row c_row aux_answer[row] X_(row lanes)(x)) * (sum_u eq(gamma, u) X_u(x))
/// ```
///
/// A query thus costs one sum over the rows, one product over the lane bits, and the corrections for the rows with
/// cells of two kinds.
pub(crate) fn aux_query_weights(level: &ZkLevel, aux_answer: &[E], next: &Rounds, whats: &[Vec<K>]) -> Vec<E> {
    // The class of a cell `k` is the factor on `X_k` in its weight. A seed or mask cell sits at the index `k` and has
    // the class 1, the factor 1. An aux cell sits at `2^main_vars + k`, with
    // `X_(2^main_vars + k) = What_main_vars X_k`, and has the class 2, the factor `What_main_vars`. A pad cell has no
    // weight and the class 0. A row of the cells `k = row lanes + u` takes the class of most of its cells and gives
    // `aux_answer[row] X_(row lanes)` times `sum_u eq(gamma, u) X_u`. Each other cell of the row corrects it by the
    // sum of the two classes' factors, which `factors` holds at the XOR of the classes.
    let (fold, lanes) = (next.gammas.len(), next.eqs.len());
    let class = |k: usize| usize::from(k < level.seed_mask_aux_len()) << usize::from(k >= level.offset());
    let rows: Vec<usize> = (0..aux_answer.len())
        .map(|row| (0..3).max_by_key(|&c| (row * lanes..(row + 1) * lanes).filter(|&k| class(k) == c).count()))
        .map(|c| c.expect("a class"))
        .collect();
    let ones = rows.partition_point(|&c| c == 1);
    let twos: Vec<usize> = (ones..rows.len()).filter(|&row| rows[row] == 2).collect();
    let corrections: Vec<(usize, E, usize)> = (0..aux_answer.len() * lanes)
        .filter(|&k| class(k) != rows[k / lanes])
        .map(|k| (k, next.fold_transpose_at(aux_answer, k), class(k) ^ rows[k / lanes]))
        .collect();
    (whats.iter())
        .map(|what| {
            let what_top = what[level.main_vars];
            let factors = [K::ZERO, K::ONE, what_top, K::ONE + what_top];
            let lane_sum = (next.gammas.iter().zip(what))
                .map(|(&g, &w)| E::ONE + g + g * w)
                .reduce(|a, b| a * b)
                .expect("a lane variable");
            let row_what = &what[fold..];
            let twos: E = (twos.iter())
                .map(|&row| aux_answer[row] * (novel(row, row_what) * what_top))
                .sum();
            let corrections: E = (corrections.iter())
                .map(|&(k, cell, factor)| match factor {
                    1 => cell * novel(k, what),
                    _ => cell * (novel(k, what) * factors[factor]),
                })
                .sum();
            lane_sum * (dense_eval(&aux_answer[..ones], row_what) + twos) + corrections
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use crate::whir::{Rounds, ZkLevel, eq_at, next_aux_weight, zk_levels};
    use crate::whir_weights::*;
    use crate::{MAX_VARIABLES, MIN_VARIABLES};
    use std::array::from_fn;
    use verifier::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE, Subspace, eq_kernel};

    fn generator() -> impl FnMut() -> E {
        let mut state = 0x2545_F491_4F6C_DD1Du64;
        move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let [c0, c1, c2] = from_fn(|b| state.rotate_left(23 * b as u32));
            E::new(c0, c1, c2)
        }
    }

    /// Each code switch of each `n` and rate, as its level and the fold of the next level.
    fn switches() -> Vec<(ZkLevel, usize)> {
        let rates = MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE;
        let shapes = rates.flat_map(|log_inv_rate| (MIN_VARIABLES..=MAX_VARIABLES).map(move |n| (n, log_inv_rate)));
        shapes
            .flat_map(|(n, log_inv_rate)| {
                let levels = zk_levels(n, log_inv_rate).unwrap();
                levels
                    .windows(2)
                    .map(|pair| (pair[0], pair[1].fold))
                    .collect::<Vec<_>>()
            })
            .collect()
    }

    /// Compares each query weight with `sum_k cell(k) X_position(2^main_vars + k)(x)` over the seed, mask and aux cells
    /// `k` of `level`. The aux answer of the next level is random, and `cell(k)` is its fold transpose by `gammas`.
    fn check_aux_query_weights(level: &ZkLevel, gammas: &[E], next: &mut impl FnMut() -> E) {
        let lanes = 1 << gammas.len();
        let carried = level.seed_mask_aux_len() + level.pad;
        assert_eq!(carried % lanes, 0, "the carried cells fill the aux rows");
        let aux_answer: Vec<E> = (0..carried / lanes).map(|_| next()).collect();
        // Cell `k` lies in lane `k mod lanes` at position `k / lanes`.
        let cell = |k: usize| aux_answer[k / lanes] * eq_at(gammas, k % lanes);
        let subspace = Subspace::new(level.log_dimension() - 1);
        let whats: Vec<Vec<K>> = (0..level.queries as u64)
            .map(|q| subspace.at(K(q * 0x9E37_79B9 % (1 << level.log_domain()))))
            .collect();
        let rounds = Rounds {
            epsilon: E::ONE,
            gammas: gammas.to_vec(),
            eqs: eq_kernel(gammas),
        };
        let weights = aux_query_weights(level, &aux_answer, &rounds, &whats);
        for (what, weight) in whats.iter().zip(weights) {
            let direct: E = (0..level.seed_mask_aux_len())
                .map(|k| cell(k) * novel(level.position((1 << level.main_vars) + k), what))
                .sum();
            assert_eq!(weight, direct, "{level:?}, gammas {gammas:?}");
        }
    }

    /// The aux query weight matches its direct sum at each switch of each `n` and rate, and at small switches whose
    /// rows cross the borders between the seed, mask, aux and pad cells.
    #[test]
    fn the_aux_query_weight_matches_the_direct_sum() {
        let mut next = generator();
        for (level, fold) in switches() {
            let mut gammas: Vec<E> = (0..fold).map(|_| next()).collect();
            check_aux_query_weights(&level, &gammas, &mut next);
            (gammas[0], gammas[fold - 1]) = (E::ZERO, E::ONE);
            check_aux_query_weights(&level, &gammas, &mut next);
        }
        for fold in 1..=4 {
            let mut level = ZkLevel {
                fold: 4,
                log_inv_rate: 1,
                main_vars: 5,
                queries: 3,
                mask: 2,
                aux: 1,
                pad: 0,
            };
            let aux = (level.seed_mask_aux_len() + 1).div_ceil(1 << fold);
            level.pad = (aux << fold) - level.seed_mask_aux_len();
            let gammas: Vec<E> = (0..fold).map(|_| next()).collect();
            check_aux_query_weights(&level, &gammas, &mut next);
        }
    }

    /// The aux weight after each code switch matches its direct sum. Carried cell `e` weighs
    /// `w[e] + lambda eq(z, 2^main_vars + e)`, and pad cell `j` weighs `lambda beta_j`.
    #[test]
    fn the_next_aux_weight_matches_the_direct_sum() {
        let mut next = generator();
        for (level, _) in switches() {
            let z: Vec<E> = (0..level.log_dimension()).map(|_| next()).collect();
            let betas: Vec<E> = (0..level.pad).map(|_| next()).collect();
            let output_weight: Vec<E> = (0..level.seed_mask_aux_len()).map(|_| next()).collect();
            let lambda = next();
            let carried = (output_weight.iter().enumerate())
                .map(|(e, &weight)| weight + lambda * eq_at(&z, (1 << level.main_vars) + e));
            let direct: Vec<E> = carried.chain(betas.iter().map(|&beta| lambda * beta)).collect();
            assert_eq!(
                next_aux_weight(&level, &output_weight, &z, &betas, lambda),
                direct,
                "{level:?}"
            );
        }
    }

    /// The carry recurrence matches the direct sum at small offsets and at each switch with at most 22 main variables.
    #[test]
    fn the_shift_weight_matches_the_direct_sum() {
        let mut next = generator();
        let check = |offset: usize, challenges: &[E], what: &[K]| {
            let eqs = eq_kernel(challenges);
            let direct: E = (0..eqs.len()).map(|j| eqs[j] * novel(offset + j, what)).sum();
            assert_eq!(shift_weight(offset, challenges, what), direct, "offset {offset}");
        };
        let what = Subspace::new(10).at(K(0x9E37_79B9_7F4A_7F15 % (1 << 10)));
        let mut challenges: Vec<E> = (0..7).map(|_| next()).collect();
        for offset in [0, 1, 5, 7, 13, 31, 45, 100] {
            check(offset, &challenges, &what);
            challenges[5] = E::ZERO;
            check(offset, &challenges, &what);
        }
        for log_inv_rate in MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE {
            for n in MIN_VARIABLES..=MAX_VARIABLES {
                let levels = zk_levels(n, log_inv_rate).unwrap();
                for level in levels[..levels.len() - 1].iter().filter(|level| level.main_vars <= 22) {
                    let what = Subspace::new(level.log_domain()).at(K(next().c0 % (1 << level.log_domain())));
                    let mut challenges: Vec<E> = (0..level.main_vars).map(|_| next()).collect();
                    for first in [None, Some(E::ZERO), Some(E::ONE)] {
                        if let Some(first) = first {
                            (challenges[0], challenges[level.main_vars - 1]) = (first, E::ONE);
                        }
                        check(level.offset(), &challenges, &what);
                    }
                }
            }
        }
    }
}
