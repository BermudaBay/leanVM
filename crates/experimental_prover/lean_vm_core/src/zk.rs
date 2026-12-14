// The outer Spartan's prover is ported from trilitech/leanVM zk-mode (Arthur Breitman), MIT/Apache-2.0.
//! A zk-mode proof (`doc/zk-mode-192.md`): the plain reductions under one-time pads, over a leanPCS commitment of the
//! stack with mask words, a leanPCS commitment of the keys, the record's outer proof and the two weighted openings.

use isa::{Program, Stats};
use lean_pcs_prover::{Committed, Term, commit_at_rate, open_terms_at_rate, open_weighted_at_rate, prepare_terms};
use lean_pcs_verifier::ood_points;
use leanvm_zk::{
    MASK_WORDS, ZkRandomness, key_stack, key_word_weights, masks_full_rank, prover_record, zk_fiat_shamir_iv, zk_stack,
};
use primitives::field::{F64, F192};
use primitives::multilinear::eq_table;
use verifier::zk::outer::{DUMMIES, KeyShape, row_claim};
use verifier::zk::record::Keys;
use verifier::zk::spartan::{RowClaim, log_rows, mask_weight};
use verifier::{E, read_shape};

use crate::cpu::{
    ProveError, Witness, announce_public, from_scalar, prove_reductions, public_input_bytes, to_scalar, witness_of,
};
use crate::pcs;
use crate::transcript::ProverState;
/// leanPCS's word type.
use stable_primitives::field::{F64 as PcsWord, F192 as PcsScalar};

/// Attempts before [`prove_zk`] gives up on challenges that fail a hiding check (`doc/zk-mode-192.md` section 4.1).
pub const MAX_ZK_ATTEMPTS: usize = 8;

/// The prover's randomness as the `rand` traits leanPCS draws from.
struct Rng<'a>(&'a mut dyn ZkRandomness);

impl rand::RngCore for Rng<'_> {
    fn next_u32(&mut self) -> u32 {
        self.0.next_word() as u32
    }

    fn next_u64(&mut self) -> u64 {
        self.0.next_word()
    }

    fn fill_bytes(&mut self, dst: &mut [u8]) {
        for chunk in dst.chunks_mut(8) {
            chunk.copy_from_slice(&self.0.next_word().to_le_bytes()[..chunk.len()]);
        }
    }
}

impl rand::CryptoRng for Rng<'_> {}

/// `eq(z, i)`: the weight of word `i` in the evaluation at `z`.
fn eq_at(z: &[E], i: u64) -> E {
    (z.iter().enumerate()).fold(E::ONE, |acc, (k, &zk)| {
        acc * if (i >> k) & 1 == 1 { zk } else { E::ONE + zk }
    })
}

/// The two OOD answers' weights on the mask words at `at`, the first rows of Lemma E's matrix.
fn ood_mask_weights(n: usize, committed: &Committed, at: u64) -> Vec<Vec<E>> {
    ood_points(n as u8, &committed.commitment().root)
        .iter()
        .map(|z| (0..MASK_WORDS as u64).map(|j| eq_at(z, at + j)).collect())
        .collect()
}

/// Send a leanPCS commitment: its root, then its two OOD answers.
fn send_commitment(ps: &mut ProverState, committed: &Committed) {
    let commitment = committed.commitment();
    ps.add_root(&commitment.root.0);
    ps.add_scalars(&commitment.ood.map(from_scalar));
}

/// The key vector in its documented draw order: the dummy operands `u_1, v_1, u_2, v_2` (each pair's product after
/// it), the outer mask, the hidden scalars' keys, the auxiliary values'.
struct KeyVector {
    dummies: Vec<E>,
    mask: Vec<E>,
    keys: Keys,
}

impl KeyVector {
    fn draw(shape: KeyShape, rng: &mut dyn ZkRandomness) -> Self {
        let mut dummies = Vec::with_capacity(DUMMIES);
        for _ in 0..2 {
            let (u, v) = (rng.next_e(), rng.next_e());
            dummies.extend([u, v, u * v]);
        }
        let mask = (0..shape.mask_len()).map(|_| rng.next_e()).collect();
        let hidden = (0..shape.hidden).map(|_| rng.next_e()).collect();
        let aux = (0..shape.aux).map(|_| rng.next_e()).collect();
        Self {
            dummies,
            mask,
            keys: Keys { hidden, aux },
        }
    }

    /// The committed words: entry `e` at words `4e..4e + 3`, its limbs, then the mask words at `at`, zero to `2^n`.
    fn words(&self, n: usize, at: u64, masks: &[u64]) -> Vec<PcsWord> {
        let entries = (self.dummies.iter().chain(&self.mask))
            .chain(&self.keys.hidden)
            .chain(&self.keys.aux);
        let mut words: Vec<PcsWord> = entries.flat_map(|e| [e.c0, e.c1, e.c2, 0].map(PcsWord)).collect();
        words.resize(at as usize, PcsWord(0));
        words.extend(masks.iter().map(|&m| PcsWord(m)));
        words.resize(1 << n, PcsWord(0));
        words
    }
}

/// Lemma S's predicate (`doc/zk-mode-192.md` section 4): `alpha != 0`, and the dummy rows, the last two of `n_rows`,
/// have nonzero and distinct weights `eq(r, row)`.
pub fn spartan_challenges_ok(alpha: E, r: &[E], n_rows: usize) -> bool {
    let (e1, e2) = (eq_at(r, n_rows as u64 - 2), eq_at(r, n_rows as u64 - 1));
    alpha != E::ZERO && e1 != E::ZERO && e2 != E::ZERO && e1 != e2
}

/// Bind a table's lowest variable to `r`.
fn fold_low(table: &mut Vec<F192>, r: F192) {
    let half = table.len() / 2;
    for k in 0..half {
        table[k] = table[2 * k] + r * (table[2 * k] + table[2 * k + 1]);
    }
    table.truncate(half);
}

/// The outer Spartan's prover (`verifier::zk::spartan`): the rows' sides, which satisfy `a b = c` row by row, and the
/// mask. Returns `alpha`, the sumcheck's point and `gamma`.
fn prove_spartan(ps: &mut ProverState, sides: [Vec<F192>; 3], mask: &[F192]) -> (E, Vec<E>, E) {
    let l = log_rows(sides[0].len());
    assert_eq!(mask.len(), 1 + 2 * l, "a mask of the system's size");
    let [mut az, mut bz, mut cz] = sides.map(|mut side| {
        side.resize(1 << l, F192::ZERO);
        side
    });
    let (g_c, g) = (mask[0], mask[1..].as_chunks::<2>().0);
    ps.grind(verifier::grinding_bits(l as u64));
    let tau = ps.sample_vec(l);
    // sum_j tau_j (g_j0 + g_j1): the mask's share of the variables still free.
    let mut suffix = (tau.iter().zip(g)).fold(F192::ZERO, |acc, (&t, &[g0, g1])| acc + t * (g0 + g1));
    ps.add_scalar(g_c + suffix);
    let alpha = ps.sample();
    // g_c + sum_(j < i) (g_j0 + g_j1 r_j) r_j: the mask's share of the variables bound.
    let mut prefix = g_c;
    let mut r = Vec::with_capacity(l);
    for (i, &[g0, g1]) in g.iter().enumerate() {
        suffix += tau[i] * (g0 + g1);
        let eq = eq_table(&tau[i + 1..]);
        let mut coeffs = [F192::ZERO; 3];
        for (k, &e) in eq.iter().enumerate() {
            let (a, b, c) = (
                [az[2 * k], az[2 * k + 1]],
                [bz[2 * k], bz[2 * k + 1]],
                [cz[2 * k], cz[2 * k + 1]],
            );
            // The pair's line in the variable, A B + C at X: constant, linear and square coefficients.
            let (da, db) = (a[0] + a[1], b[0] + b[1]);
            coeffs[0] += e * (a[0] * b[0] + c[0]);
            coeffs[1] += e * (a[0] * db + da * b[0] + c[0] + c[1]);
            coeffs[2] += e * da * db;
        }
        coeffs[0] += alpha * (prefix + suffix);
        coeffs[1] += alpha * g0;
        coeffs[2] += alpha * g1;
        ps.add_round_poly(&coeffs, true);
        let ri = ps.sample();
        prefix += (g0 + g1 * ri) * ri;
        for table in [&mut az, &mut bz, &mut cz] {
            fold_low(table, ri);
        }
        r.push(to_scalar(&ri));
    }
    ps.add_scalars(&[az[0], bz[0], cz[0]]);
    (to_scalar(&alpha), r, to_scalar(&ps.sample()))
}

/// Prove `program` on `public_input` and `witness` in zk mode at the rate `2^-log_inv_rate`, drawing every random
/// word from `rng`. Returns the proof and the run's [`Stats`].
///
/// The proof reveals the run's shape: `log_memory`, each table's height and the rate. Only the witness is hidden.
/// `rng` is [`leanvm_zk::ZkStream::from_os`] in production.
pub fn prove_zk(
    program: &Program,
    witness: &[(String, Vec<Vec<E>>)],
    public_input: [E; 2],
    log_inv_rate: usize,
    rng: &mut dyn ZkRandomness,
) -> Result<(Vec<u8>, Stats), ProveError> {
    let witness: Vec<(String, Vec<Vec<F192>>)> = (witness.iter())
        .map(|(name, entries)| {
            let entries = entries.iter().map(|e| e.iter().map(|&c| from_scalar(c)).collect());
            (name.clone(), entries.collect())
        })
        .collect();
    let public_input = public_input.map(from_scalar);
    if !(pcs::MIN_LOG_INV_RATE..=pcs::MAX_LOG_INV_RATE).contains(&log_inv_rate) {
        return Err(ProveError::InvalidRate { log_inv_rate });
    }
    // The witness is built once; an attempt rejected after its reductions consumed it builds it again.
    let (w, stats) = witness_of(program, &witness, public_input)?;
    let mut kept = Some(Box::new(w));
    for _ in 0..MAX_ZK_ATTEMPTS {
        let w = match kept.take() {
            Some(w) => *w,
            None => witness_of(program, &witness, public_input)?.0,
        };
        match attempt(program, w, public_input, log_inv_rate, rng) {
            Ok(proof) => return Ok((proof, stats)),
            Err(back) => kept = back,
        }
    }
    Err(ProveError::ZkChallengesRejected)
}

/// One attempt on the witness `w`. If its challenges fail a hiding check it gives the witness back, unless its
/// reductions consumed it.
fn attempt(
    program: &Program,
    w: Witness,
    public_input: [F192; 2],
    log_inv_rate: usize,
    rng: &mut dyn ZkRandomness,
) -> Result<Vec<u8>, Option<Box<Witness>>> {
    let bytecode = program.bytecode();
    let pi = public_input_bytes(&public_input);
    let iv = zk_fiat_shamir_iv(&bytecode.fiat_shamir_iv());
    let mut ps = ProverState::new(verifier::Digest(iv).words(), verifier::Digest(pi).words());
    announce_public(&mut ps, w.log_mem, w.layout.rows, log_inv_rate);
    let announced = ps.snapshot();
    let shape = leanvm_zk::dry_shape(bytecode, &pi, &announced).expect("the dry walk of an honest shape");
    ps.add_scalars(&[shape.hidden, shape.aux, shape.rows].map(|c| F192::new(c as u64, 0, 0)));

    // The layout the verifier rebuilds, for the zk stack's size and mask place.
    let mut replay = verifier::Transcript::new(&announced, verifier::Digest(iv), verifier::Digest(pi), false);
    let (layout, _, _) = read_shape(bytecode, &mut replay).expect("the prover's own shape");
    let (zk_log, mask_at) = zk_stack(&layout);
    let (key_log, key_mask_at) = key_stack(shape);

    // The draws, in order: the stack's mask, the key vector, the key commitment's mask, then leanPCS's own.
    let stack_mask: Vec<u64> = (0..MASK_WORDS).map(|_| rng.next_word()).collect();
    let vector = KeyVector::draw(shape, rng);
    let key_mask: Vec<u64> = (0..MASK_WORDS).map(|_| rng.next_word()).collect();
    // One allocation of the zk stack's size.
    let mut words: Vec<PcsWord> = Vec::with_capacity(1 << zk_log);
    words.extend(w.q.iter().map(|&F64(x)| PcsWord(x)));
    words.resize(1 << zk_log, PcsWord(0));
    for (j, &m) in stack_mask.iter().enumerate() {
        words[mask_at as usize + j] = PcsWord(m);
    }
    let stack = crate::stage!("Commit", || commit_at_rate(words, log_inv_rate, &mut Rng(rng)));
    send_commitment(&mut ps, &stack);
    let keys = commit_at_rate(
        vector.words(key_log, key_mask_at, &key_mask),
        log_inv_rate,
        &mut Rng(rng),
    );
    send_commitment(&mut ps, &keys);
    let stack_ood = ood_mask_weights(zk_log, &stack, mask_at);
    if !masks_full_rank(&stack_ood) || !masks_full_rank(&ood_mask_weights(key_log, &keys, key_mask_at)) {
        return Err(Some(Box::new(w)));
    }

    // The hidden section: the reductions and the mask's value, under the pads.
    let pads: Vec<F192> = (vector.keys.hidden.iter().chain(&vector.keys.aux))
        .map(|&k| from_scalar(k))
        .collect();
    ps.set_keys(&pads);
    ps.set_hiding(true);
    let (slots, ring, _) = prove_reductions(&mut ps, program, w);
    // The stack weight (section 2.5): the ring switch's map, the mask's point and value, then one batching challenge
    // whose powers go to the ring claims, the point claims and the mask, in that order.
    let phi = ::pcs::zk::ring_map(&mut ps);
    let mask_point = ps.sample_vec(4);
    let mask_eq = eq_table(&mask_point);
    let mu = (mask_eq.iter().zip(&stack_mask)).fold(F192::ZERO, |acc, (&e, &m)| acc + e.mul_base(F64(m)));
    ps.add_scalar(mu);
    ps.set_hiding(false);
    let lambdas = primitives::field::powers(ps.sample(), ring.claims.len() + slots.len() + 1);
    let last = lambdas[lambdas.len() - 1];
    let lift = |x: &F192| PcsScalar::from(to_scalar(x));
    let lift_all = |xs: &[F192]| xs.iter().map(lift).collect::<Vec<_>>();
    let rings = (ring.claims.iter().zip(&lambdas)).map(|(claim, &lambda)| Term::Ring {
        offset: ring.offset,
        point: lift_all(&claim.suffix_point),
        phi: Box::new(phi.map(|w| lift(&(lambda * w)))),
    });
    let points = (slots.iter().zip(&lambdas[ring.claims.len()..])).map(|(slot, lambda)| {
        let pcs::StackClaim::Point { offset, low_point, .. } = slot;
        Term::Window {
            offset: *offset,
            point: lift_all(low_point),
            scale: lift(lambda),
        }
    });
    let mask_term = Term::Window {
        offset: mask_at as usize,
        point: lift_all(&mask_point),
        scale: lift(&last),
    };
    let (target, prepared) = crate::stage!("PCS terms", || {
        prepare_terms(&stack, rings.chain(points).chain([mask_term]).collect())
    });
    ps.add_scalar(from_scalar(target));
    let claim_mask: Vec<E> = mask_eq.iter().map(|&e| to_scalar(&(last * e))).collect();
    if !masks_full_rank(&[stack_ood[0].clone(), stack_ood[1].clone(), claim_mask]) {
        return Err(None);
    }
    let stack_binding = binding(&mut ps);

    // The record of the walk so far, the auxiliary values under their keys, and the outer proof.
    let (_, recorder) = prover_record(bytecode, &pi, &ps.snapshot(), vector.keys.clone()).expect("an honest walk");
    assert_eq!(
        KeyShape::of(&recorder),
        shape,
        "the record has the shape the dry walk counted"
    );
    ps.set_hiding(true);
    for (i, value) in recorder.aux_values().into_iter().enumerate() {
        #[cfg(feature = "zk-test-hooks")]
        let value = if i == 0 && hooks::PERTURB_AUX.get() {
            value + E::ONE
        } else {
            value
        };
        let _ = i;
        ps.add_scalar(from_scalar(value));
    }
    ps.set_hiding(false);
    assert_eq!(ps.keys_used(), pads.len(), "every key pads one scalar");
    let mut sides: [Vec<F192>; 3] = Default::default();
    let rows = recorder.rows().iter().map(|row| row.map(|v| recorder.evaluate(v)));
    for row in rows.chain(vector.dummies.as_chunks::<3>().0.iter().copied()) {
        for (side, value) in sides.iter_mut().zip(row) {
            side.push(from_scalar(value));
        }
    }
    let mask: Vec<F192> = vector.mask.iter().map(|&m| from_scalar(m)).collect();
    let (alpha, r, gamma) = prove_spartan(&mut ps, sides, &mask);
    if !spartan_challenges_ok(alpha, &r, shape.n_rows()) {
        return Err(None);
    }
    let (row_entries, _) = row_claim(
        &recorder,
        shape,
        &RowClaim {
            point: r.clone(),
            gamma,
            value: E::ZERO,
        },
    );
    let delta = to_scalar(&ps.sample());
    let mut entries = row_entries;
    for (entry, &m) in entries[shape.mask_at()..].iter_mut().zip(&mask_weight(&r)) {
        *entry += delta * m;
    }
    let key_binding = binding(&mut ps);
    let mut key_weight = key_word_weights(&entries);
    key_weight.resize(1 << key_log, E::ZERO);

    let mut proof = ps.into_proof();
    let stack_proof = crate::stage!("PCS open", || {
        open_terms_at_rate(stack, &prepared, stack_binding, &mut Rng(rng))
    });
    let (_, key_proof) = open_weighted_at_rate(keys, &key_weight, key_binding, &mut Rng(rng));
    let lengths = [stack_proof.len(), key_proof.len()].map(|n| (n as u64).to_le_bytes());
    proof.extend(stack_proof.iter().chain(&key_proof).chain(lengths.as_flattened()));
    Ok(proof)
}

/// A challenge's bytes, which bind an opening's transcript to the walk's (`leanvm_zk`'s `binding`).
fn binding(ps: &mut ProverState) -> [u8; 32] {
    leanvm_zk::binding_bytes(to_scalar(&ps.sample()))
}

/// Test hooks: a dishonest prover, to check that the verifier rejects it.
#[cfg(feature = "zk-test-hooks")]
#[doc(hidden)]
pub mod hooks {
    use std::cell::Cell;

    thread_local! {
        /// Send the first auxiliary value plus one, the outer proof made on the true values; this thread's proofs only.
        pub static PERTURB_AUX: Cell<bool> = const { Cell::new(false) };
    }
}
