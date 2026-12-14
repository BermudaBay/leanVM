//! The zk-mode walk (`doc/zk-mode-192.md` section 2): the plain reductions over [`Sym`] in the hidden section, the
//! stack's weighted claim, the record's outer proof, and the two leanPCS openings.

use lean_pcs_verifier::{Commitment, MIN_VARIABLES, verify_weighted_at_rate};
use verifier::layout::Layout;
use verifier::zk::outer::{self, KeyShape};
use verifier::zk::record::{Recorder, Sym, record};
use verifier::{
    Bytecode, Digest, E, Placement, StackClaim, Transcript, Value, VerifierError, batch_claims, eq_eval, eq_kernel,
    powers, read_shape, require, verify_bytecode_claim, verify_reductions,
};

use crate::{MASK_WORDS, zk_fiat_shamir_iv};

/// Variables of the mask claim's point: the mask words are `2^4` aligned words.
const MASK_VARS: usize = 4;
const _: () = assert!(MASK_WORDS == 1 << MASK_VARS);

/// Where the zk stack puts its mask words: past every placement's window, in a stack one variable larger if the plain
/// one has no room. Returns the zk stack's variables and the mask's first word.
pub fn zk_stack(layout: &Layout) -> (usize, u64) {
    let end = (layout.placements.iter().flatten())
        .map(|p| p.index + (1 << p.variables))
        .max()
        .unwrap_or(0);
    let at = end.next_multiple_of(MASK_WORDS as u64);
    if at + MASK_WORDS as u64 <= 1 << layout.stack_log {
        (layout.stack_log, at)
    } else {
        (layout.stack_log + 1, 1 << layout.stack_log)
    }
}

/// The key commitment's variables and its mask's first word: entry `e` at words `4e..4e + 3`, then the mask.
pub fn key_stack(shape: KeyShape) -> (usize, u64) {
    let at = (4 * shape.entries()).next_multiple_of(MASK_WORDS) as u64;
    let words = at + MASK_WORDS as u64;
    (
        MIN_VARIABLES.max(words.next_power_of_two().trailing_zeros() as usize),
        at,
    )
}

/// A key-vector claim's weight on the words: entry `e` weighs `(c_e, c_e y, c_e y^2, 0)` on words `4e..4e + 4`.
pub fn key_word_weights(entries: &[E]) -> Vec<E> {
    let (y, y2) = (E::new(0, 1, 0), E::new(0, 0, 1));
    entries.iter().flat_map(|&c| [c, c * y, c * y2, E::ZERO]).collect()
}

/// [`key_word_weights`]'s multilinear extension at `x`: word `4e + j` has `eq(x, 4e + j) = eq(x_0 x_1, j) eq(x_2.., e)`,
/// so the sum runs over the entries alone.
pub fn key_weight(entries: &[E], x: &[E]) -> E {
    let (low, high) = x.split_at(2);
    let limbs = eq_kernel(low);
    let entry = limbs[0] + limbs[1] * E::new(0, 1, 0) + limbs[2] * E::new(0, 0, 1);
    let eq = eq_kernel(&high[..entries.len().next_power_of_two().trailing_zeros() as usize]);
    let rest: E = high[entries.len().next_power_of_two().trailing_zeros() as usize..]
        .iter()
        .fold(E::ONE, |acc, &h| acc * (E::ONE + h));
    entry * rest * entries.iter().zip(&eq).map(|(&c, &e)| c * e).sum::<E>()
}

/// The mask claim's weight on a stack point `x`: `eq(p, .)` on the mask words at `at`.
fn mask_weight(p: &[E], at: u64, x: &[E]) -> E {
    let window = Placement {
        variables: MASK_VARS,
        index: at,
    };
    eq_eval(p, &x[..MASK_VARS]) * window.eq_above(x)
}

/// What a walk reads before the hidden section.
pub struct Front<'a> {
    pub layout: Layout<'a>,
    pub table_rows: Vec<u64>,
    pub log_inv_rate: usize,
    pub shape: KeyShape,
    pub stack: Commitment,
    pub keys: Commitment,
}

fn commitment(transcript: &mut Transcript) -> Result<Commitment, VerifierError> {
    let root = transcript.next_digest()?;
    let ood = transcript.next_scalars(2)?;
    Ok(Commitment {
        root,
        ood: [ood[0], ood[1]],
    })
}

/// The shape, the record's counts and the two commitments.
pub fn read_front<'a>(bytecode: &'a Bytecode, transcript: &mut Transcript) -> Result<Front<'a>, VerifierError> {
    let (layout, table_rows, log_inv_rate) = read_shape(bytecode, transcript)?;
    let counts = transcript.next_scalars(3)?;
    require(
        counts.iter().all(|c| c.c1 == 0 && c.c2 == 0 && c.c0 < 1 << 32),
        VerifierError::AnnouncedHighLimb,
    )?;
    let shape = KeyShape {
        hidden: counts[0].c0 as usize,
        aux: counts[1].c0 as usize,
        rows: counts[2].c0 as usize,
    };
    let stack = commitment(transcript)?;
    let keys = commitment(transcript)?;
    Ok(Front {
        layout,
        table_rows,
        log_inv_rate,
        shape,
        stack,
        keys,
    })
}

/// The stack's opening claim: the batch's scales, its claims (the reductions', then the mask claim), the value `T`
/// sent and the binding the opening's transcript starts from.
pub struct StackOpening {
    pub scales: Vec<E>,
    pub claims: Vec<StackClaim<'static, Sym>>,
    pub value: E,
    pub binding: [u8; 32],
}

/// A challenge's bytes, which bind an opening's transcript to the walk's.
fn binding(transcript: &mut Transcript) -> [u8; 32] {
    let mut bytes = [0; 32];
    bytes[..24].copy_from_slice(&transcript.sample().to_bytes());
    bytes
}

/// The hidden section, recorded: the reductions, the mask value `mu`, the batch, `T` and its row, and the bytecode
/// claim. Runs inside [`record`].
pub fn hidden_section(
    front: &Front,
    public_input: Digest,
    transcript: &mut Transcript,
) -> Result<StackOpening, VerifierError> {
    let (zk_log, mask_at) = zk_stack(&front.layout);
    let plain_log = front.layout.stack_log;
    transcript.set_hiding(true);
    let reduced = verify_reductions::<Sym>(&front.layout, public_input, transcript)?;
    let p = transcript.samples(MASK_VARS);
    let mu = transcript.next_value::<Sym>()?;
    transcript.set_hiding(false);

    // A plain claim lies in the plain stack: in a larger zk stack its weight vanishes on the top half.
    let mut claims: Vec<StackClaim<'static, Sym>> = reduced
        .stack_claims
        .into_iter()
        .map(|(weight, value)| -> StackClaim<'static, Sym> {
            if zk_log == plain_log {
                (weight, value)
            } else {
                (
                    Box::new(move |x: &[E]| weight(&x[..plain_log]) * (E::ONE + x[plain_log])),
                    value,
                )
            }
        })
        .collect();
    claims.push((Box::new(move |x: &[E]| mask_weight(&p, mask_at, x)), mu));
    let scales = powers(transcript.sample(), claims.len());
    let (_, target) = batch_claims(&scales, &claims);
    let value = transcript.next_scalar()?;
    Sym::require_eq(target, Sym::from(value), VerifierError::WhirTerminal)?;
    let binding = binding(transcript);
    verify_bytecode_claim(
        &front.layout,
        transcript,
        &reduced.bytecode_point,
        reduced.bytecode_value,
    )?;
    Ok(StackOpening {
        scales,
        claims,
        value,
        binding,
    })
}

/// A zk proof's parts: the walk's transcript, then the two leanPCS openings, their lengths in the last 16 bytes.
pub fn split(proof: &[u8]) -> Result<[&[u8]; 3], VerifierError> {
    let (rest, lengths) = proof.split_last_chunk::<16>().ok_or(VerifierError::ProofExhausted)?;
    let [stack, keys] = [&lengths[..8], &lengths[8..]].map(|b| u64::from_le_bytes(b.try_into().unwrap()) as usize);
    let at = rest
        .len()
        .checked_sub(stack.checked_add(keys).ok_or(VerifierError::ProofExhausted)?)
        .ok_or(VerifierError::ProofExhausted)?;
    let (walk, openings) = rest.split_at(at);
    let (stack_proof, key_proof) = openings.split_at(stack);
    Ok([walk, stack_proof, key_proof])
}

/// The record's counts for a shape: a dry walk of the announced shape, then zeros.
pub fn dry_shape(bytecode: &Bytecode, public_input: &[u8; 32], announced: &[u8]) -> Result<KeyShape, VerifierError> {
    let iv = Digest(zk_fiat_shamir_iv(&bytecode.fiat_shamir_iv()));
    let mut transcript = Transcript::dry(announced, iv, Digest(*public_input));
    let (result, recorder) = record(true, None, || -> Result<(), VerifierError> {
        let front = read_front(bytecode, &mut transcript)?;
        hidden_section(&front, Digest(*public_input), &mut transcript).map(drop)
    });
    result.map(|()| KeyShape::of(&recorder))
}

/// The prover's record of its own proof so far: the walk up to the bytecode claim, with the keys, whose nodes it
/// evaluates.
pub fn prover_record(
    bytecode: &Bytecode,
    public_input: &[u8; 32],
    prefix: &[u8],
    keys: verifier::zk::record::Keys,
) -> Result<(StackOpening, Recorder), VerifierError> {
    let iv = Digest(zk_fiat_shamir_iv(&bytecode.fiat_shamir_iv()));
    let mut transcript = Transcript::dry(prefix, iv, Digest(*public_input));
    let (result, recorder) = record(false, Some(keys), || {
        let front = read_front(bytecode, &mut transcript)?;
        hidden_section(&front, Digest(*public_input), &mut transcript)
    });
    result.map(|opening| (opening, recorder))
}

/// The public facts a zk proof leaves: the shape it announced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkSummary {
    pub log_memory: usize,
    pub table_rows: Vec<u64>,
    pub log_inv_rate: usize,
}

/// Verify a zk-mode proof that `bytecode` runs on `public_input`.
pub fn verify_execution_zk(
    bytecode: &Bytecode,
    public_input: &[u8; 32],
    proof: &[u8],
) -> Result<ZkSummary, VerifierError> {
    let [walk, stack_proof, key_proof] = split(proof)?;
    let iv = Digest(zk_fiat_shamir_iv(&bytecode.fiat_shamir_iv()));
    let mut transcript = Transcript::new(walk, iv, Digest(*public_input), true);
    let front = read_front(bytecode, &mut transcript)?;
    let (opening, mut recorder) = record(false, None, || {
        hidden_section(&front, Digest(*public_input), &mut transcript)
    });
    let opening = opening?;
    let [rows, mask] = outer::verify(&mut transcript, &mut recorder, front.shape)?;
    let delta = transcript.sample();
    let entries: Vec<E> = rows.0.iter().zip(&mask.0).map(|(&r, &m)| r + delta * m).collect();
    let key_value = rows.1 + delta * mask.1;
    let key_binding = binding(&mut transcript);
    transcript.finish()?;

    let (zk_log, _) = zk_stack(&front.layout);
    let claims: Vec<StackClaim<'static, E>> = opening
        .claims
        .into_iter()
        .map(|(weight, _)| -> StackClaim<'static, E> { (weight, E::ZERO) })
        .collect();
    let (weight, _) = batch_claims(&opening.scales, &claims);
    verify_weighted_at_rate(
        &front.stack,
        zk_log,
        front.log_inv_rate,
        &weight,
        opening.value,
        opening.binding,
        stack_proof,
    )?;

    let (key_log, _) = key_stack(front.shape);
    let key_weight = |x: &[E]| key_weight(&entries, x);
    verify_weighted_at_rate(
        &front.keys,
        key_log,
        front.log_inv_rate,
        &key_weight,
        key_value,
        key_binding,
        key_proof,
    )?;
    Ok(ZkSummary {
        log_memory: front.layout.log_memory,
        table_rows: front.table_rows,
        log_inv_rate: front.log_inv_rate,
    })
}
