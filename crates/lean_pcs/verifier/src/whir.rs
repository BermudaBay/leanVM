//! Verifies ZOOK Construction 11.1, one level at a time. Level `i` is stage `i + 1`.
//!
//! A lane is what ZOOK calls a row of the interleaved code. A Merkle leaf holds the values of all lanes at one domain
//! point, which ZOOK calls a column. The verifier carries the aux weight through the rounds and defers the main weight
//! and the queries' part of the aux weight to the base case.

use std::iter::{once, repeat_n};

use verifier::{
    Digest, E, INITIAL_FOLDING_FACTOR, K, MAX_LOG_INV_RATE, MIN_LOG_INV_RATE, QUERY_GRINDING_BITS, RESIDUAL_MAX_LOG,
    RS_DOMAIN_INITIAL_REDUCTION_FACTOR, RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR, SUBSEQUENT_FOLDING_FACTOR, Subspace,
    Transcript, VerifierError, dot, eq_eval, eq_kernel, ext_row, multilinear_eval, require, sample_queries, sumcheck,
};

use crate::EXT_DEG;
use crate::whir_weights::{aux_query_weights, dense_eval, shift_weight};

/// The least number of variables `n`.
pub const MIN_VARIABLES: usize = 16;
/// The largest number of variables `n`.
pub const MAX_VARIABLES: usize = 32;

/// The query counts per rate and `n`, pinned by the test `whir_table` against its search.
#[rustfmt::skip]
const ZK_WHIR_QUERIES: [[&[usize]; MAX_VARIABLES - MIN_VARIABLES + 1]; MAX_LOG_INV_RATE - MIN_LOG_INV_RATE + 1] = [
    [&[244,62,46], &[244,62,46], &[244,62,46], &[233,59,39], &[228,58,36,34], &[226,57,34,30], &[225,56,33,27], &[224,56,33,25], &[224,56,33,24,23], &[224,56,32,23,21], &[224,56,32,23,20], &[225,56,32,23,19], &[225,56,32,23,18,17], &[225,56,32,23,18,16], &[226,56,32,23,18,16], &[226,56,32,23,18,15], &[227,56,32,23,18,15,14]],
    [&[114,48,37], &[114,48,37], &[114,48,37], &[113,46,33], &[112,46,31,29], &[112,45,30,26], &[112,45,29,24], &[112,45,29,23], &[112,45,28,22,20], &[112,45,28,21,19], &[112,45,28,21,18], &[112,45,28,21,17], &[112,45,28,21,17,16], &[113,45,28,21,17,15], &[113,45,28,21,17,15], &[113,45,28,21,17,14], &[113,45,29,21,17,14,13]],
    [&[75,39,31], &[75,39,31], &[75,39,31], &[75,38,28], &[75,38,27,25], &[75,38,26,23], &[75,38,26,21], &[75,38,25,20], &[75,38,25,20,19], &[75,38,25,19,17], &[75,38,25,19,17], &[75,38,25,19,16], &[75,38,25,19,16,15], &[75,38,25,19,16,14], &[75,38,25,19,16,14], &[75,38,25,19,16,14], &[75,38,25,19,16,13,13]],
    [&[56,33,27], &[56,33,27], &[56,33,27], &[56,33,25], &[56,33,24,23], &[56,32,23,21], &[56,32,23,20], &[56,32,23,19], &[56,32,23,18,17], &[56,32,23,18,16], &[56,32,23,18,16], &[56,32,23,18,15], &[56,32,23,18,15,14], &[57,32,23,18,15,14], &[57,33,23,18,15,13], &[57,33,23,18,15,13], &[57,33,23,18,15,13,12]],
];

/// One level of ZOOK Construction 11.1, with `2^fold` lanes of `dimension()` cells.
///
/// A lane has four parts. The sumcheck reads them in the order `lane`, and the novel basis encodes them in the order
/// `encoding` (`def:enc`).
///
/// ```text
/// lane      [ f_u, 2^main_vars main cells | r_u, queries + 1 seed cells | s_u, mask cells | v_u, aux cells ]
/// encoding  [ r_u | s_u | f_u | v_u ]
/// ```
///
/// The fold of the lanes gives one lane of the same length. Its main cells are the main cells of the next level. Its
/// seed, mask and aux cells, with `pad` new cells, are the aux cells of the next level.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkLevel {
    /// `k_i`, the lane variables.
    pub fold: usize,
    /// `R_i`, for the domain of `2^(main_vars + R_i)` points.
    pub log_inv_rate: usize,
    /// The main variables of a lane, which has `2^main_vars` main cells.
    pub main_vars: usize,
    /// `t_i`, the number of queries.
    pub queries: usize,
    /// `p`, the mask cells per lane.
    pub mask: usize,
    /// `a_i`, the aux cells per lane, zero at level 0.
    pub aux: usize,
    /// The length of the pad `r_ood,i` of the next message, zero at the last level.
    pub pad: usize,
}

impl ZkLevel {
    /// The `r_i = t_i + 1` seed cells. The extra seed allows unsalted Merkle leaves (ZOOK Section 11, Merkle
    /// commitments, and Appendix B).
    pub fn seeds(&self) -> usize {
        self.queries + 1
    }

    /// `r_i + p`, the index of the first main cell in the encoding.
    pub fn offset(&self) -> usize {
        self.seeds() + self.mask
    }

    /// `r_i + p + a_i`, the cells of a lane after the main ones.
    pub fn seed_mask_aux_len(&self) -> usize {
        self.aux + self.mask + self.seeds()
    }

    /// `2^main_vars + r_i + p + a_i`, the length of a lane.
    pub fn dimension(&self) -> usize {
        (1 << self.main_vars) + self.seed_mask_aux_len()
    }

    /// The log of the code length `m_i`. The domain is `K(v)` for `v < m_i`.
    pub fn log_domain(&self) -> usize {
        self.main_vars + self.log_inv_rate
    }

    /// The bits needed to index the seed, mask, aux and pad cells carried by a code switch.
    fn carried_vars(&self) -> usize {
        (self.seed_mask_aux_len() + self.pad).next_power_of_two().ilog2() as usize
    }

    /// The log of `dimension()`, rounded up. A lane is a polynomial in as many variables, and the out-of-domain point
    /// `z_i` of the code switch has as many coordinates.
    pub fn log_dimension(&self) -> usize {
        self.dimension().next_power_of_two().ilog2() as usize
    }

    /// The index in the encoding of cell `e` of the lane.
    pub fn position(&self, cell: usize) -> usize {
        let main = 1 << self.main_vars;
        if cell < main {
            self.offset() + cell
        } else if cell < main + self.offset() {
            cell - main
        } else {
            cell
        }
    }
}

/// Derives the levels with `queries[i]` queries at level `i`.
///
/// Level 0 folds `min(n - 12, INITIAL_FOLDING_FACTOR)` variables, leanVM's fold capped so that a lane keeps `2^12`
/// main cells. In a shorter lane the aux, mask and seed cells take a larger share, which lowers the rate and adds
/// queries, and the proof for `n` variables can then be larger than the proof for `n + 1`.
///
/// The search can supply more query counts than there are levels.
///
/// # Panics
///
/// If `n < 12`, or the inputs give too few counts, a lane not shorter than its domain, or carried cells above the main
/// cells.
#[doc(hidden)]
pub fn levels_with_queries(n: usize, log_inv_rate: usize, queries: &[usize]) -> Vec<ZkLevel> {
    let first = (n - 12).min(INITIAL_FOLDING_FACTOR);
    let (mut folds, mut log_inv_rates) = (vec![first], vec![log_inv_rate]);
    let mut remaining = n - first;
    while remaining > RESIDUAL_MAX_LOG {
        let reduction = if folds.len() == 1 {
            first + RS_DOMAIN_INITIAL_REDUCTION_FACTOR - INITIAL_FOLDING_FACTOR
        } else {
            RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR
        };
        log_inv_rates.push(log_inv_rates[log_inv_rates.len() - 1] + folds[folds.len() - 1] - reduction);
        let fold = SUBSEQUENT_FOLDING_FACTOR.min(remaining);
        remaining -= fold;
        folds.push(fold);
    }
    assert!(queries.len() >= folds.len(), "a query count per level");
    let (mut levels, mut main_vars, mut aux) = (Vec::new(), n, 0);
    for (i, ((&fold, &log_inv_rate), &queries)) in folds.iter().zip(&log_inv_rates).zip(queries).enumerate() {
        main_vars -= fold;
        // `p = 2 d_M`, with the `EXT_DEG` generators of `E` over `K` at level 0 and the one generator of `E` after.
        let mask = if i == 0 { 2 * EXT_DEG } else { 2 };
        let seed_mask_aux_len = aux + mask + queries + 1;
        let (next_aux, pad) = folds.get(i + 1).map_or((0, 0), |&next| {
            // Equation (13) carries `(vbar, sbar, rbar, r_ood)` into the next aux cells, with at least one pad cell.
            // The cells are here in the order of the coefficients, `(rbar, sbar, vbar, r_ood)`.
            let next_aux = (seed_mask_aux_len + 1).div_ceil(1 << next);
            (next_aux, (next_aux << next) - seed_mask_aux_len)
        });
        let level = ZkLevel {
            fold,
            log_inv_rate,
            main_vars,
            queries,
            mask,
            aux,
            pad,
        };
        assert!(
            level.dimension() < 1 << level.log_domain(),
            "a lane shorter than the domain"
        );
        // `next_aux_weight` and `aux_query_weights` index the carried cells with at most `main_vars` bits.
        assert!(
            pad == 0 || level.carried_vars() <= main_vars,
            "carried cells below the main cells"
        );
        levels.push(level);
        aux = next_aux;
    }
    levels
}

/// Derives the levels for `2^n` words at rate `2^-log_inv_rate`, or returns `None` for an unsupported shape.
pub fn zk_levels(n: usize, log_inv_rate: usize) -> Option<Vec<ZkLevel>> {
    let queries = ZK_WHIR_QUERIES
        .get(log_inv_rate.checked_sub(MIN_LOG_INV_RATE)?)?
        .get(n.checked_sub(MIN_VARIABLES)?)?;
    let levels = levels_with_queries(n, log_inv_rate, queries);
    assert_eq!(queries.len(), levels.len(), "a query count per level");
    Some(levels)
}

/// The generators `m = (1, y, y^2)` of `E` over `K`.
const BASIS: [E; EXT_DEG] = [E::new(1, 0, 0), E::new(0, 1, 0), E::new(0, 0, 1)];

/// The mask weight `sl_U(gamma, m)` of ZOOK Definition 6.1 on `p = mask` cells, `sum = gamma_1 + .. + gamma_k`. Cell
/// `u` weighs `m_u` and cell `p / 2 + u` weighs `m_u sum`.
pub fn mask_weight(mask: usize, sum: E) -> Vec<E> {
    let generators = &BASIS[..mask / 2];
    let summed = generators.iter().map(|&y| y * sum);
    generators.iter().copied().chain(summed).collect()
}

/// The target `mu_i = <c_i, f_i> + <d_i, v_i>` or the output `mu'_i` of the lane sumcheck. After the rounds,
/// `aux_weight` also includes the mask weight of equation (12).
#[derive(Default)]
struct Claim {
    value: E,
    aux_weight: Vec<E>,
}

/// `terms[0] + epsilon terms[1] + epsilon^2 terms[2]`, the batching of the three evaluations of level 0. Step 3
/// multiplies each by `epsilon` again.
fn input_batched(epsilon: E, terms: [E; 3]) -> E {
    (terms.into_iter().rev()).fold(E::ZERO, |sum, term| sum * epsilon + term)
}

/// The batching challenge `epsilon_i` and the lane challenges `gamma_i`.
pub(crate) struct Rounds {
    pub(crate) epsilon: E,
    pub(crate) gammas: Vec<E>,
    /// `eq(gamma_i, u)` for each lane `u`.
    pub(crate) eqs: Vec<E>,
}

impl Rounds {
    /// `sum_u eq(gamma_i, u) w[e lanes + u]` for each `e < a`, the fold of the weight `w` on lanes of `a` cells.
    pub(crate) fn fold(&self, weight: &[E], a: usize) -> impl Iterator<Item = E> {
        let lanes = self.eqs.len();
        (0..a).map(move |e| dot(&self.eqs, &weight[e * lanes..(e + 1) * lanes]))
    }

    /// The transpose of [`Self::fold`] at cell `k`, which lies in lane `k mod lanes` at row `k / lanes`.
    ///
    /// ```text
    /// fold_transpose_at(answer, k) = eq(gamma_i, k mod lanes) answer[k / lanes]
    /// ```
    ///
    /// With `fold_transpose(answer)` the vector of these cells,
    ///
    /// ```text
    /// <fold(w), answer> = <w, fold_transpose(answer)>
    /// ```
    ///
    /// The right side needs the weight `w` of each cell alone, and no folded weight.
    pub(crate) fn fold_transpose_at(&self, answer: &[E], k: usize) -> E {
        let lanes = self.eqs.len();
        answer[k / lanes] * self.eqs[k % lanes]
    }
}

/// Checks the lane sumcheck with target `mask_sum + epsilon_i mu_i`, lowest lane bit first (step 3). The output weight
/// on the seed, mask and aux cells is `(0, sl_U(gamma_i, m), epsilon_i d_i(gamma_i, .))`.
fn sumcheck_rounds(
    transcript: &mut Transcript,
    level: &ZkLevel,
    mask_sum: E,
    epsilon: E,
    claim: &Claim,
) -> Result<(Rounds, Claim), VerifierError> {
    let (gammas, value) = sumcheck(transcript, mask_sum + epsilon * claim.value, 3, &vec![None; level.fold])?;
    let rounds = Rounds {
        epsilon,
        eqs: eq_kernel(&gammas),
        gammas,
    };
    let folded = rounds.fold(&claim.aux_weight, level.aux).map(|weight| epsilon * weight);
    let aux_weight = repeat_n(E::ZERO, level.seeds())
        .chain(mask_weight(level.mask, rounds.gammas.iter().sum()))
        .chain(folded)
        .collect();
    Ok((rounds, Claim { value, aux_weight }))
}

/// The query grind and the `t_i` queries of `level`, points of its domain.
fn sample_level_queries(transcript: &mut Transcript, level: &ZkLevel) -> Result<Vec<u64>, VerifierError> {
    transcript.grind_check(QUERY_GRINDING_BITS)?;
    Ok(sample_queries(transcript, level.log_domain(), level.queries))
}

/// Authenticates the queried leaves and returns the values of the lanes at each query, lane `u` at index `u`.
/// A level-0 leaf holds one `K` word a lane. A later leaf holds one element of `E` a lane.
fn open_leaves(
    transcript: &mut Transcript,
    root: Digest,
    level: &ZkLevel,
    queries: &[u64],
    first: bool,
) -> Result<Vec<Vec<E>>, VerifierError> {
    let leaf_words = if first { 1 } else { EXT_DEG } << level.fold;
    let leaves = transcript.merkle(root, level.log_domain(), queries, leaf_words, leaf_words)?;
    let lanes_of = |leaf: &[K]| -> Vec<E> {
        if first {
            leaf.iter().map(|&word| E::from(word)).collect()
        } else {
            ext_row(leaf)
        }
    };
    Ok(leaves.iter().map(|leaf| lanes_of(leaf)).collect())
}

/// `What_b(x)` for `b < log_dimension` at each query `x` of `level`.
fn whats_at(level: &ZkLevel, queries: &[u64]) -> Vec<Vec<K>> {
    let subspace = Subspace::new(level.log_dimension() - 1);
    queries.iter().map(|&query| subspace.at(K(query))).collect()
}

/// The fold `fbar_i(x) = sum_u eq(gamma_i, u) f_i(x)_u` of the lanes of an opened leaf.
fn fold_leaf(lanes: &[E], rounds: &Rounds) -> E {
    dot(&lanes[..rounds.eqs.len()], &rounds.eqs)
}

/// `lambda ood + sum_q lambda^(q + 2) queries[q]`, the batching of a code switch.
fn glued_sum(lambda: E, ood: E, queries: impl DoubleEndedIterator<Item = E>) -> E {
    let queries = queries
        .rev()
        .reduce(|sum, query| sum * lambda + query)
        .expect("a query");
    lambda * (ood + lambda * queries)
}

/// `eq(point, index)`, the bits of `index` lowest first.
pub(crate) fn eq_at(point: &[E], index: usize) -> E {
    (point.iter().enumerate())
        .map(|(b, &z)| if index >> b & 1 == 1 { z } else { E::ONE + z })
        .product()
}

/// The aux weight `d_(i+1)` without the queries' part, after the code switch of `level`, on
/// `v_(i+1) = (rbar, sbar, vbar, r_ood)`. Cell `e` of `rbar, sbar, vbar` weighs `w[e] + lambda eq(z, 2^main_vars + e)`,
/// with `w = (0, sl_U(gamma_i, m), d'_i)` the output claim's aux weight, and pad cell `j` weighs `lambda beta_j`.
pub(crate) fn next_aux_weight(level: &ZkLevel, output_weight: &[E], z: &[E], betas: &[E], lambda: E) -> Vec<E> {
    // `2^main_vars + e` has the bits of `e` below `carried_vars`, bit `main_vars` set and no other.
    let vars = level.carried_vars();
    let high = eq_at(&z[vars..], 1 << (level.main_vars - vars));
    (output_weight.iter().zip(eq_kernel(&z[..vars])))
        .map(|(&weight, eq)| weight + lambda * high * eq)
        .chain(betas.iter().map(|&beta| lambda * beta))
        .collect()
}

/// The claims glued at one code switch, `lambda` being ZOOK's `rho_i`.
struct GluedClaim {
    level: ZkLevel,
    z: Vec<E>,
    lambda: E,
    /// `What_b(x_q)` of each query `x_q`.
    whats: Vec<Vec<K>>,
}

impl GluedClaim {
    /// `lambda eq(z, (P, 0)) + sum_q lambda^(q + 2) shift_weight(offset, P, What_b(x_q))`, the weight on the main
    /// cells at their point `P`.
    fn main_weight(&self, point: &[E]) -> E {
        let main_vars = point.len();
        let ood = eq_eval(&self.z[..main_vars], point) * eq_at(&self.z[main_vars..], 0);
        let queries = (self.whats.iter()).map(|what| shift_weight(self.level.offset(), point, what));
        glued_sum(self.lambda, ood, queries)
    }

    /// Weighs the transposed aux answer by the queries, starting at `lambda^2`.
    fn aux_weight(&self, next: &Rounds, aux_answer: &[E]) -> E {
        let queries = aux_query_weights(&self.level, aux_answer, next, &self.whats);
        glued_sum(self.lambda, E::ZERO, queries.into_iter())
    }
}

/// Batches the output claim, the out-of-domain answer and the folded queries (step 4).
///
/// `mu_(i+1) = mu'_i + lambda y_i + sum_q lambda^(q + 2) fbar_i(x_q)`.
fn code_switch(
    transcript: &mut Transcript,
    level: &ZkLevel,
    first: bool,
    root: Digest,
    rounds: &Rounds,
    output: Claim,
) -> Result<(Claim, GluedClaim, Digest), VerifierError> {
    let next_root = transcript.next_digest()?;
    let z = transcript.samples(level.log_dimension());
    let betas = transcript.samples(level.pad);
    let ood_value = transcript.next_scalar()?;
    let queries = sample_level_queries(transcript, level)?;
    let lambda = transcript.sample();
    let leaves = open_leaves(transcript, root, level, &queries, first)?;
    let folds = leaves.iter().map(|lanes| fold_leaf(lanes, rounds));
    let value = output.value + glued_sum(lambda, ood_value, folds);
    let aux_weight = next_aux_weight(level, &output.aux_weight, &z, &betas, lambda);
    let glued = GluedClaim {
        level: *level,
        z,
        lambda,
        whats: whats_at(level, &queries),
    };
    Ok((Claim { value, aux_weight }, glued, next_root))
}

/// `sum_i epsilon_i .. epsilon_L terms[i]` over the levels `i` of `rounds`.
fn batched(rounds: &[Rounds], terms: impl Iterator<Item = E>) -> E {
    (rounds.iter().zip(terms)).fold(E::ZERO, |sum, (rounds, term)| (sum + term) * rounds.epsilon)
}

/// The multilinear extension of a claim's weight on the words, `eq(point, .)` for a point claim.
pub(crate) type Weight<'a> = &'a dyn Fn(&[E]) -> E;

/// The weights of the three claims and the challenges needed to recover the deferred weights in step 5.
struct Opening<'a> {
    weights: [Weight<'a>; 3],
    rounds: Vec<Rounds>,
    glued: Vec<GluedClaim>,
}

impl Opening<'_> {
    /// `c'_L(r) = sum_i epsilon_i .. epsilon_L c_i(gamma_i, .., gamma_L, r)`, with
    /// `c_0` the batching of the three claims' weights and `c_(i+1)` the main weight of the claims glued at code
    /// switch `i`.
    fn main_weight(&self, r: &[E]) -> E {
        let gammas = self.rounds.iter().flat_map(|rounds| &rounds.gammas);
        let point: Vec<E> = gammas.chain(r).copied().collect();
        let input_weight = input_batched(self.rounds[0].epsilon, self.weights.map(|weight| weight(&point)));
        let glued = (self.glued.iter()).map(|glued| glued.main_weight(&point[point.len() - glued.level.main_vars..]));
        batched(&self.rounds, once(input_weight).chain(glued))
    }

    /// The queries' part of `<d'_L, v*>`, from the answer's aux cells `v*` and no weight vector.
    ///
    /// Query `x_q` of code switch `i` weighs the carried cells of level `i` by the basis values
    /// `X(x_q)[k] = X_position(2^main_vars + k)(x_q)`, zero at a pad cell `k`. With `fold` and `fold_transpose` those
    /// of level `i + 1`, and `v_(i+1)` from the recurrence below, the term of the code switch has two equal forms.
    ///
    /// ```text
    /// term_i = <fold(sum_q lambda_i^(q + 2) X(x_q)), v_(i+1)>              the weight goes forward
    ///        = sum_q lambda_i^(q + 2) <X(x_q), fold_transpose(v_(i+1))>    the answer goes back
    /// ```
    ///
    /// The second form is the one computed. On the rows whose cells are of one kind, `X(x_q)` and
    /// `fold_transpose(v_(i+1))` are each a row part times a lane part, so [`aux_query_weights`] gets their dot from
    /// one row sum and one lane sum, and it corrects the other rows cell by cell. In the first form the sum over the
    /// queries has in general no such split.
    ///
    /// Level `L` is the last. The vector goes back one level for each code switch, to the `a_i` aux cells of level
    /// `i`, which follow its `r_i + p` seed and mask cells.
    ///
    /// ```text
    /// v_L                   = v*
    /// v_i[e]                = fold_transpose(v_(i+1))[r_i + p + e]     for e < a_i, from i = L - 1 down to 1
    /// aux_answer_weight(v*) = sum_(i < L) epsilon_(i+1) * .. * epsilon_L * term_i
    /// ```
    fn aux_answer_weight(&self, aux_answer: &[E]) -> E {
        let (mut aux_answer, mut terms) = (aux_answer.to_vec(), Vec::new());
        for (glued, next) in self.glued.iter().zip(&self.rounds[1..]).rev() {
            terms.push(glued.aux_weight(next, &aux_answer));
            aux_answer = (glued.level.offset()..glued.level.seed_mask_aux_len())
                .map(|k| next.fold_transpose_at(&aux_answer, k))
                .collect();
        }
        batched(&self.rounds[1..], terms.into_iter().rev())
    }
}

/// Checks the weight of the disclosed answer, and its encoding at each query through the Merkle paths (step 5).
fn base_case(
    transcript: &mut Transcript,
    level: &ZkLevel,
    root: Digest,
    opening: &Opening,
    output: &Claim,
) -> Result<(), VerifierError> {
    let mu_star = transcript.next_scalar()?;
    let gamma_star = transcript.sample();
    let answer = transcript.next_scalars(level.dimension())?;
    let queries = sample_level_queries(transcript, level)?;
    // `<c'_L, f*> + <d'_L, v*> + <sl_U(gamma_L, m), s*> = mu_star + gamma_star mu'_L`.
    // In characteristic two, adding the aux and mask terms to the target leaves the main sum.
    let (main, rest) = answer.split_at(1 << level.main_vars);
    let main_sum = mu_star
        + gamma_star * output.value
        + opening.aux_answer_weight(&rest[level.offset()..])
        + dot(&output.aux_weight, rest);
    let (r, claim) = sumcheck(transcript, main_sum, 3, &vec![None; level.main_vars])?;
    require(
        opening.main_weight(&r) * multilinear_eval(main, &r)? == claim,
        VerifierError::WhirTerminal,
    )?;
    // `(f*, r*, s*, v*)` at each query `x` is `g(x) + fbar_L(x) gamma_star`, `g` the mask lane that ends the leaf. The
    // proof does not carry `g(x)`. It completes the leaf, so the Merkle path checks the answer at `x`.
    let rounds = &opening.rounds[opening.rounds.len() - 1];
    let coefficients = [&rest[..level.offset()], main, &rest[level.offset()..]].concat();
    let (subspace, row_words) = (Subspace::new(level.log_dimension() - 1), EXT_DEG << level.fold);
    transcript.merkle_with(root, level.log_domain(), &queries, row_words, row_words, |x, leaf| {
        let mask = dense_eval(&coefficients, &subspace.at(K(x))) + gamma_star * fold_leaf(&ext_row(leaf), rounds);
        leaf.extend([mask.c0, mask.c1, mask.c2].map(K));
    })?;
    Ok(())
}

/// Verifies the caller's claim and the commitment's two evaluations in one opening.
pub(crate) fn verify_whir(
    transcript: &mut Transcript,
    levels: &[ZkLevel],
    mut root: Digest,
    claims: [(Weight, E); 3],
) -> Result<(), VerifierError> {
    let values = claims.map(|(_, value)| value);
    let mut opening = Opening {
        weights: claims.map(|(weight, _)| weight),
        rounds: Vec::new(),
        glued: Vec::new(),
    };
    let mut claim = Claim::default();
    for (i, level) in levels.iter().enumerate() {
        // Steps 1 and 2, the mask sum and the batching challenge `epsilon_i`.
        let mask_sum = transcript.next_scalar()?;
        let epsilon = transcript.sample();
        if i == 0 {
            claim.value = input_batched(epsilon, values);
        }
        let (rounds, output) = sumcheck_rounds(transcript, level, mask_sum, epsilon, &claim)?;
        opening.rounds.push(rounds);
        if i == levels.len() - 1 {
            return base_case(transcript, level, root, &opening, &output);
        }
        let (next_claim, glued, next_root) = code_switch(transcript, level, i == 0, root, &opening.rounds[i], output)?;
        opening.glued.push(glued);
        (claim, root) = (next_claim, next_root);
    }

    Err(VerifierError::WhirNoTerminalLevel)
}

#[cfg(test)]
mod tests {
    use crate::whir::*;

    /// Every `n` and rate has levels, the first fold `min(n - 12, 6)`, level 1 at rate `2^-(log_inv_rate + 3)`.
    #[test]
    fn every_shape_has_levels() {
        for log_inv_rate in MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE {
            for n in MIN_VARIABLES..=MAX_VARIABLES {
                let levels = zk_levels(n, log_inv_rate).unwrap();
                assert!(levels.len() >= 2);
                assert_eq!(
                    (levels[0].fold, levels[1].log_inv_rate),
                    ((n - 12).min(6), log_inv_rate + 3)
                );
                assert_eq!(
                    levels.iter().map(|level| level.fold).sum::<usize>() + levels[levels.len() - 1].main_vars,
                    n
                );
                for pair in levels.windows(2) {
                    assert!(pair[0].pad >= 1);
                    assert_eq!(pair[0].seed_mask_aux_len() + pair[0].pad, pair[1].aux << pair[1].fold);
                }
            }
        }
        assert_eq!(zk_levels(MIN_VARIABLES - 1, 1), None);
        assert_eq!(zk_levels(MAX_VARIABLES + 1, 1), None);
    }
}
