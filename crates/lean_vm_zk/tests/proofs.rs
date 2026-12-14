//! Zk-mode proofs of the prover (`doc/zk-mode-192.md`): they verify only in their mode, every byte is
//! bound, a seed fixes the proof, what they send looks uniform past their shape, and challenges that fail a hiding
//! check are retried by the prover and rejected by the verifier.

use isa::Program;
use lean_vm_core::{cpu, zk::prove_zk};
use lean_vm_zk::{ZkStream, split, verify_execution_zk};
use std::collections::BTreeMap;
use verifier::E;
use zkdsl_compiler::{compile, parse_with_replacements};

const STEPS: usize = 2_048;

// The program of the stable prover's verifier fixture: a two-block Keccak and a loop of field arithmetic.

const SOURCE: &str = r#"
from snark_lib import *

LOOP_STEPS = LOOP_STEPS_PLACEHOLDER
A = A_PLACEHOLDER

def mix(value, tag):
    # A JUMP condition is K-valued (a g-power here), never an arbitrary word.
    if tag == 0:
        return value
    return value * GEN + value

def main():
    # 160 bytes: two blocks, the second read in the odd layout.
    digest = StackBuf(2)
    keccak_cells([A, 7, A, 7, A, 7, A, 7, A, 7], digest)

    chain = HeapBuf(LOOP_STEPS + 1)
    chain[1] = digest[0]
    for index in mul_range(1, GEN ** LOOP_STEPS):
        chain[index * GEN] = mix(chain[index] + index, index) + index

    public = GEN ** 0
    public[1] = chain[GEN ** LOOP_STEPS]
    public[GEN] = mix(digest[1], GEN ** 0)
    return
"#;

/// The program at `loop_steps` loop steps, and the public input it computes.
fn chain(loop_steps: usize) -> (Program, [E; 2]) {
    chain_of(loop_steps, 5)
}

/// The program at `loop_steps` loop steps on the message word `a`: its shape does not depend on `a`.
fn chain_of(loop_steps: usize, a: u64) -> (Program, [E; 2]) {
    let replacements = BTreeMap::from([
        ("LOOP_STEPS_PLACEHOLDER".to_string(), loop_steps.to_string()),
        ("A_PLACEHOLDER".to_string(), a.to_string()),
    ]);
    let ast = parse_with_replacements(SOURCE, &replacements).expect("parse zkDSL program");
    let message: Vec<u8> = [a, 7]
        .repeat(5)
        .into_iter()
        .flat_map(|v| [v, 0])
        .flat_map(u64::to_le_bytes)
        .collect();
    let (low, high) = verifier::keccak_hash(&message).halves();
    let generator = cpu::to_scalar(&primitives::field::g_pow(1).into());
    let (mut value, mut index) = (low, E::ONE);
    for _ in 0..loop_steps {
        let candidate = value + index;
        let product = candidate * generator;
        value = (if product == E::ZERO {
            candidate
        } else {
            product + candidate
        }) + index;
        index *= generator;
    }
    (Program::from(compile(&ast)), [value, high * generator + high])
}

fn zk_proof(steps: usize, seed: u8) -> (Program, [u8; 32], Vec<u8>) {
    zk_proof_of(chain(steps), seed)
}

fn zk_proof_of((program, public_input): (Program, [E; 2]), seed: u8) -> (Program, [u8; 32], Vec<u8>) {
    let (proof, _) = prove_zk(&program, &[], public_input, 1, &mut ZkStream::new([seed; 32])).unwrap();
    (
        program,
        cpu::public_input_bytes(&public_input.map(cpu::from_scalar)),
        proof,
    )
}

#[test]
fn a_zk_proof_verifies_only_in_zk_mode() {
    let (program, public_input, proof) = zk_proof(STEPS, 1);
    verify_execution_zk(program.bytecode(), &public_input, &proof).expect("an honest zk proof verifies");
    assert!(verifier::verify_execution(program.bytecode(), &public_input, &proof).is_err());
    let (plain, _) = cpu::prove(&program, &[], chain(STEPS).1.map(cpu::from_scalar), 1).unwrap();
    assert!(verify_execution_zk(program.bytecode(), &public_input, &plain).is_err());
    // Another public input fails.
    let mut other = public_input;
    other[0] ^= 1;
    assert!(verify_execution_zk(program.bytecode(), &other, &proof).is_err());
}

#[test]
fn a_seed_fixes_the_proof_and_seeds_differ() {
    let (_, _, a) = zk_proof(STEPS, 2);
    let (_, _, b) = zk_proof(STEPS, 2);
    let (_, _, c) = zk_proof(STEPS, 3);
    assert_eq!(a, b);
    assert_ne!(a, c);
    // The walk's length is the shape's; the openings' vary with their queries' overlaps.
    assert_eq!(split(&a).unwrap()[0].len(), split(&c).unwrap()[0].len());
}

/// A flipped bit anywhere fails: in the walk's scalars and digests, in both openings and in the lengths.
#[test]
fn every_part_of_a_zk_proof_is_bound() {
    let (program, public_input, proof) = zk_proof(STEPS, 4);
    let [walk, stack, keys] = split(&proof).unwrap();
    let parts = [
        0,
        walk.len() / 2,
        walk.len() - 1,
        walk.len() + stack.len() / 2,
        walk.len() + stack.len() + keys.len() / 2,
    ];
    for at in parts.into_iter().chain([proof.len() - 1, proof.len() - 9]) {
        let mut tampered = proof.clone();
        tampered[at] ^= 0x10;
        assert!(
            verify_execution_zk(program.bytecode(), &public_input, &tampered).is_err(),
            "a flip at byte {at} of {}",
            proof.len()
        );
    }
}

/// Two proofs of one statement from their own seeds: past the shape and the counts, no word the walk sends repeats at
/// its place, and the sent bits are balanced.
#[test]
fn zk_proofs_look_uniform_past_their_shape() {
    let (_, _, a) = zk_proof(STEPS, 5);
    let (_, _, b) = zk_proof(STEPS, 6);
    let ([wa, ..], [wb, ..]) = (split(&a).unwrap(), split(&b).unwrap());
    assert_eq!(wa.len(), wb.len());
    assert_eq!(wa[..ANNOUNCED], wb[..ANNOUNCED], "the shape and the counts are public");
    let (sa, sb) = (wa[ANNOUNCED..].chunks(8), wb[ANNOUNCED..].chunks(8));
    let same = sa.clone().zip(sb).filter(|(x, y)| x == y).count();
    assert!(same <= 2, "{same} words repeat at their place");
    let ones: u32 = wa[ANNOUNCED..].iter().map(|b| b.count_ones()).sum();
    let bits = 8.0 * (wa.len() - ANNOUNCED) as f64;
    let bias = (f64::from(ones) - bits / 2.0).abs() / (bits / 4.0).sqrt();
    assert!(bias < 6.0, "{ones} ones in {bits} bits: {bias:.1} sigma");
}

/// The bytes before the hidden section: the shape and the record's counts.
const ANNOUNCED: usize = 24 * (1 + verifier::layout::N_TABLES + 1 + 3);

/// Two witnesses at one shape (`doc/zk-mode-192.md` Lemma Rec): one record shape, one walk length, one announced
/// prefix, and the proofs differ past it.
#[test]
fn zk_proofs_of_two_witnesses_have_one_shape() {
    let (pa, ia, a) = zk_proof_of(chain_of(STEPS, 5), 7);
    let (pb, ib, b) = zk_proof_of(chain_of(STEPS, 6), 7);
    assert_ne!(ia, ib, "two statements");
    verify_execution_zk(pa.bytecode(), &ia, &a).expect("a verifies");
    verify_execution_zk(pb.bytecode(), &ib, &b).expect("b verifies");
    let ([wa, ..], [wb, ..]) = (split(&a).unwrap(), split(&b).unwrap());
    assert_eq!(wa.len(), wb.len());
    assert_eq!(wa[..ANNOUNCED], wb[..ANNOUNCED]);
    assert_ne!(wa[ANNOUNCED..], wb[ANNOUNCED..]);
}

/// A prover that sends one hidden value off by one, the outer proof made on the true values, is rejected.
#[test]
fn a_perturbed_hidden_value_is_rejected() {
    use lean_vm_core::zk::hooks::PERTURB_AUX;
    PERTURB_AUX.set(true);
    let (program, public_input, proof) = zk_proof(STEPS, 8);
    PERTURB_AUX.set(false);
    assert!(verify_execution_zk(program.bytecode(), &public_input, &proof).is_err());
}

/// Attempts whose challenges fail Lemma E's check are proved again, and the proof kept verifies: it is the first
/// attempt that passes, so it differs from the unforced proof of the same seed.
#[test]
fn a_rejected_attempt_is_proved_again() {
    use lean_vm_core::zk::hooks::REJECT_ATTEMPTS;
    let (_, _, first) = zk_proof(STEPS, 9);
    REJECT_ATTEMPTS.set(2);
    let (program, public_input, proof) = zk_proof(STEPS, 9);
    assert_eq!(REJECT_ATTEMPTS.get(), 0);
    assert_ne!(proof, first);
    verify_execution_zk(program.bytecode(), &public_input, &proof).expect("a retried proof verifies");
}

/// The verifier rejects an honest proof once its claim weight on the masks is rank-deficient (the mask claim's point
/// taken as zero), and accepts it otherwise.
#[test]
fn a_rank_deficient_claim_weight_is_rejected() {
    use lean_vm_zk::hooks::ZERO_MASK_POINT;
    let (program, public_input, proof) = zk_proof(STEPS, 10);
    verify_execution_zk(program.bytecode(), &public_input, &proof).expect("an honest zk proof verifies");
    ZERO_MASK_POINT.set(true);
    let rejected = verify_execution_zk(program.bytecode(), &public_input, &proof);
    ZERO_MASK_POINT.set(false);
    assert_eq!(rejected, Err(verifier::VerifierError::ZkHiding));
}
