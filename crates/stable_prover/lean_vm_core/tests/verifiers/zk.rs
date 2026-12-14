//! Zk-mode proofs (`doc/zk-mode-192.md`): they verify only in their mode, every byte is bound, a seed fixes the proof,
//! and what they send looks uniform past their shape.

use crate::fixture::{chain, fixture};
use lean_vm_core::zk::prove_zk;
use leanvm_zk::{ZkStream, split, verify_execution_zk};

const STEPS: usize = 2_048;

fn zk_proof(steps: usize, seed: u8) -> (isa::Program, [u8; 32], Vec<u8>) {
    let (program, public_input) = chain(steps);
    let public_e = public_input.map(|v| lean_vm_core::cpu::to_scalar(&v));
    let (proof, _) = prove_zk(&program, &[], public_e, 1, &mut ZkStream::new([seed; 32])).unwrap();
    let bytes = lean_vm_core::cpu::public_input_bytes(&public_input);
    (program, bytes, proof)
}

#[test]
fn a_zk_proof_verifies_only_in_zk_mode() {
    let (program, public_input, proof) = zk_proof(STEPS, 1);
    verify_execution_zk(program.bytecode(), &public_input, &proof).expect("an honest zk proof verifies");
    assert!(verifier::verify_execution(program.bytecode(), &public_input, &proof).is_err());
    let plain = fixture();
    assert!(verify_execution_zk(plain.program.bytecode(), &plain.public_input_bytes, &plain.proof).is_err());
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
    let announced = 24 * (1 + verifier::layout::N_TABLES + 1 + 3);
    assert_eq!(wa[..announced], wb[..announced], "the shape and the counts are public");
    let (sa, sb) = (wa[announced..].chunks(8), wb[announced..].chunks(8));
    let same = sa.clone().zip(sb).filter(|(x, y)| x == y).count();
    assert!(same <= 2, "{same} words repeat at their place");
    let ones: u32 = wa[announced..].iter().map(|b| b.count_ones()).sum();
    let bits = 8.0 * (wa.len() - announced) as f64;
    let bias = (f64::from(ones) - bits / 2.0).abs() / (bits / 4.0).sqrt();
    assert!(bias < 6.0, "{ones} ones in {bits} bits: {bias:.1} sigma");
}
