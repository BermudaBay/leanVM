//! Prover of leanPCS. [`commit`] commits to `2^n` words of `K`. [`open`] proves a claim on them, the value of their
//! multilinear extension at a point of `E^n`. The crate `lean_pcs_verifier` states the claim.

mod whir;

#[cfg(test)]
mod tests;

use lean_pcs_verifier::{Commitment, LOG_INV_RATE, PcsClaim, ZkLevel, ood_points, weighted_seed, zk_levels};
use primitives::field::{Acc8, F64, F64x8, F192, F192x8, dot};
use primitives::multilinear::eq_table;
use primitives::transcript::ProverState;
use rand::CryptoRng;
use verifier::{Digest, E, keccak_hash};
pub use whir::terms::{Prepared, Term};
use whir::{Main, Oracle, seed_mask_cells};

/// The committed words and the prover's state for [`open`].
pub struct Committed {
    commitment: Commitment,
    levels: Vec<ZkLevel>,
    words: Vec<F64>,
    /// The words `[ r_u | s_u ]` of the level-0 lanes, word `e` of lane `u` at `seed_mask[e * lanes + u]`.
    seed_mask: Vec<F64>,
    /// Each level-0 lane's value at the main coordinates of each of the commitment's points.
    ood_lane_values: [Vec<F192>; 2],
    oracle: Oracle,
}

impl Committed {
    /// Returns the public commitment.
    pub fn commitment(&self) -> Commitment {
        self.commitment
    }
}

/// Evaluates each level-0 lane at the main coordinates `point[fold..]`, then the polynomial at the full point. Word
/// `i` is cell `i >> fold` of lane `i mod 2^fold`. The `eq` of the main coordinates splits into a low and a high table
/// on the cell's bits, as in `main_weight`. The sums take eight lanes at a time, with the kernel of `induce_prefix`.
fn lane_values(words: &[F64], point: &[F192], fold: usize) -> (Vec<F192>, F192) {
    let lanes = 1 << fold;
    let lo = (point.len() - fold) / 2;
    let (low, high) = (eq_table(&point[fold..][..lo]), eq_table(&point[fold + lo..]));
    let values = parallel::map_reduce(
        high.len(),
        || vec![F192::ZERO; lanes],
        |k| {
            let mut acc = vec![Acc8::ZERO; lanes / 8];
            for (j, &eq) in low.iter().enumerate() {
                let (cell, scale) = (&words[(k << lo | j) * lanes..][..lanes], F192x8::splat(eq));
                for (acc, cell) in acc.iter_mut().zip(cell.as_chunks::<8>().0) {
                    *acc += scale.mul_base_unreduced(F64x8::from_array(cell));
                }
            }
            let sums = acc.into_iter().flat_map(|acc| acc.reduce().to_array());
            sums.map(|sum| high[k] * sum).collect()
        },
        |x, y| x.iter().zip(&y).map(|(&a, &b)| a + b).collect(),
    );
    let value = dot(&values, &eq_table(&point[..fold]));
    (values, value)
}

/// Commits to `2^n` words at rate `1/2`, for `16 <= n <= 32`.
///
/// Use fresh randomness for each commitment. The honest-verifier zero-knowledge statement does not hide the number of
/// words or the commitment's two evaluations.
///
/// # Panics
///
/// If the length is not an admitted power of two.
pub fn commit(words: Vec<F64>, rng: &mut impl CryptoRng) -> Committed {
    commit_at_rate(words, LOG_INV_RATE, rng)
}

/// Commits at rate `2^-log_inv_rate` with the randomness requirements of [`commit`].
///
/// # Panics
///
/// If the size or rate is unsupported.
#[doc(hidden)]
pub fn commit_at_rate(words: Vec<F64>, log_inv_rate: usize, rng: &mut impl CryptoRng) -> Committed {
    let _span = tracing::info_span!("Commit").entered();
    assert!(words.len().is_power_of_two(), "2^n words");
    let n = words.len().trailing_zeros() as u8;
    let levels = zk_levels(n.into(), log_inv_rate).expect("a supported number of words");
    let level = &levels[0];
    let seed_mask: Vec<F64> = seed_mask_cells(level, rng);
    let oracle = Oracle::first(level, &words, &seed_mask);
    let root = Digest(oracle.tree.root());
    // The root fixes the two out-of-domain points.
    let evaluations = tracing::info_span!("OOD").in_scope(|| {
        ood_points(n, &root).map(|z| {
            let z: Vec<F192> = z.into_iter().map(F192::from).collect();
            lane_values(&words, &z, level.fold)
        })
    });
    let ood = evaluations.each_ref().map(|&(_, value)| E::from(value));
    Committed {
        commitment: Commitment { root, ood },
        levels,
        words,
        seed_mask,
        ood_lane_values: evaluations.map(|(values, _)| values),
        oracle,
    }
}

/// Opens the committed polynomial at `point` and returns the evaluation claim and its proof.
///
/// Use fresh randomness for each opening. The opening takes the commitment by value, because the honest-verifier
/// zero-knowledge statement covers one opening per commitment.
///
/// # Panics
///
/// If `point` does not have `n` coordinates or all the pad weights of a code switch are zero.
pub fn open(committed: Committed, point: &[E], rng: &mut impl CryptoRng) -> (PcsClaim, Vec<u8>) {
    let level = &committed.levels[0];
    let n = level.main_vars + level.fold;
    assert_eq!(point.len(), n, "a point of n coordinates");
    let claim_point = point.to_vec();
    let point: Vec<F192> = point.iter().map(|&x| F192::from(x)).collect();
    let (lane_values, value) =
        tracing::info_span!("Lanes").in_scope(|| lane_values(&committed.words, &point, level.fold));
    let claim = PcsClaim {
        commitment: committed.commitment,
        point: claim_point,
        value: E::from(value),
    };
    let mut ps = ProverState::new(keccak_hash(&claim.encode()).words(), [0; 4]);
    whir::open(&mut ps, &committed, &Main::Point(&point, &lane_values), rng);
    (claim, ps.into_proof())
}

/// Opens `value = sum_i weight[i] word_i` and returns `value` and its proof, which `verify_weighted_at_rate` checks.
/// `binding` must fix `weight`. Use fresh randomness, as for [`open`].
///
/// # Panics
///
/// If `weight` does not have `2^n` entries or all the pad weights of a code switch are zero.
#[doc(hidden)]
pub fn open_weighted_at_rate(
    committed: Committed,
    weight: &[E],
    binding: [u8; 32],
    rng: &mut impl CryptoRng,
) -> (E, Vec<u8>) {
    assert_eq!(weight.len(), committed.words.len(), "a weight on each word");
    let weight: Vec<F192> = weight.iter().map(|&x| F192::from(x)).collect();
    let value: F192 = (weight.iter().zip(&committed.words))
        .map(|(&w, &word)| w * F192::from(word))
        .sum();
    let n = committed.words.len().trailing_zeros() as usize;
    let value = E::from(value);
    let seed = weighted_seed(&committed.commitment, n, binding, value);
    let mut ps = ProverState::new(seed.words(), [0; 4]);
    whir::open(&mut ps, &committed, &Main::Weight(&weight), rng);
    (value, ps.into_proof())
}

/// The value on the committed words of the weight `terms` sum to, and what [`open_terms_at_rate`] opens.
#[doc(hidden)]
pub fn prepare_terms(committed: &Committed, terms: Vec<Term>) -> (E, Prepared) {
    let prepared = whir::terms::prepare(committed, terms);
    (E::from(prepared.value), prepared)
}

/// [`open_weighted_at_rate`] on the weight `prepared`'s terms sum to, with the same proof, without its dense weight.
#[doc(hidden)]
pub fn open_terms_at_rate(
    committed: Committed,
    prepared: &Prepared,
    binding: [u8; 32],
    rng: &mut impl CryptoRng,
) -> Vec<u8> {
    let n = committed.words.len().trailing_zeros() as usize;
    let seed = weighted_seed(&committed.commitment, n, binding, E::from(prepared.value));
    let mut ps = ProverState::new(seed.words(), [0; 4]);
    whir::open(&mut ps, &committed, &Main::Terms(prepared), rng);
    ps.into_proof()
}
