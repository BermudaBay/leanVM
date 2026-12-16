//! Test-only: one honest zk proof's view, with its masks and keys from a fixed seed, for the Lean model's
//! cross-check (`formal/Proofs/lean_vm/cli/ZkViewCheck.lean`). Not a proof: a check that the model's formulas give
//! what the Rust sends on one run.
//!
//! It is the review branch's test (`zk-mode-114ddac`, 1bdcfd3): copy it to `crates/zk/tests/view_dump.rs` there and
//! run `ZK_VIEW_DUMP=<file> cargo test --release -p leanvm_zk --test view_dump -- --ignored`
//! (`formal/Proofs/lean_vm/scripts/zk-view/run.sh` does both).

use experimental_lean_vm_core::{cpu, zk::prove_zk};
use isa::Program;
use lean_pcs_verifier::ood_points;
use leanvm_zk::{
    MASK_WORDS, ZkRandomness, ZkStream, hidden_section, key_stack, prover_record, read_front, split,
    verify_execution_zk, zk_fiat_shamir_iv,
};
use std::collections::BTreeMap;
use std::fmt::Write;
use verifier::zk::outer;
use verifier::zk::record::{Keys, Sym, record};
use verifier::zk::spartan::log_rows;
use verifier::{Digest, E, Transcript, grinding_bits};
use zkdsl_compiler::{compile, parse_with_replacements};

/// The program of `tests/proofs.rs`, at few steps.
const SOURCE: &str = r#"
from snark_lib import *

LOOP_STEPS = LOOP_STEPS_PLACEHOLDER
A = A_PLACEHOLDER

def mix(value, tag):
    if tag == 0:
        return value
    return value * GEN + value

def main():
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

const LOOP_STEPS: usize = 64;
const A: u64 = 5;
const SEED: [u8; 32] = [0x5A; 32];

fn chain() -> (Program, [E; 2]) {
    let replacements = BTreeMap::from([
        ("LOOP_STEPS_PLACEHOLDER".to_string(), LOOP_STEPS.to_string()),
        ("A_PLACEHOLDER".to_string(), A.to_string()),
    ]);
    let ast = parse_with_replacements(SOURCE, &replacements).expect("parse zkDSL program");
    let message: Vec<u8> = [A, 7].repeat(5).into_iter().flat_map(|v| [v, 0]).flat_map(u64::to_le_bytes).collect();
    let (low, high) = verifier::keccak_hash(&message).halves();
    let generator = cpu::to_scalar(&experimental_primitives::field::g_pow(1).into());
    let (mut value, mut index) = (low, E::ONE);
    for _ in 0..LOOP_STEPS {
        let candidate = value + index;
        let product = candidate * generator;
        value = (if product == E::ZERO { candidate } else { product + candidate }) + index;
        index *= generator;
    }
    (Program::from(compile(&ast)), [value, high * generator + high])
}

/// One line: a name, then values, an `E` as its three limbs in hex joined by `.`.
fn line(out: &mut String, name: &str, values: &[E]) {
    write!(out, "{name}").unwrap();
    for v in values {
        write!(out, " {:x}.{:x}.{:x}", v.c0, v.c1, v.c2).unwrap();
    }
    out.push('\n');
}

fn words(out: &mut String, name: &str, values: &[u64]) {
    line(out, name, &values.iter().map(|&w| E::new(w, 0, 0)).collect::<Vec<_>>());
}

#[test]
#[ignore = "writes the zk view dump to $ZK_VIEW_DUMP"]
fn zk_view_dump() {
    let path = std::env::var("ZK_VIEW_DUMP").expect("ZK_VIEW_DUMP");
    let (program, public_input) = chain();
    let (proof, _) = prove_zk(&program, &[], public_input, 1, &mut ZkStream::new(SEED)).unwrap();
    let pi = cpu::public_input_bytes(&public_input.map(cpu::from_scalar));
    let bytecode = program.bytecode();
    verify_execution_zk(bytecode, &pi, &proof).expect("an honest zk proof verifies");

    // The walk as the verifier reads it, to the outer proof's end.
    let [walk, ..] = split(&proof).unwrap();
    let iv = Digest(zk_fiat_shamir_iv(&bytecode.fiat_shamir_iv()));
    let mut t = Transcript::new(walk, iv, Digest(pi), true);
    let front = read_front(bytecode, &mut t).unwrap();
    let shape = front.shape;
    let (opening, _) = record(false, None, || hidden_section(&front, Digest(pi), &mut t));
    opening.unwrap();
    let aux_sent = t.next_scalars(shape.aux).unwrap();
    // The hidden scalars as sent: a dry walk's reads, which finish anywhere.
    let mut dry = Transcript::dry(walk, iv, Digest(pi));
    let dry_front = read_front(bytecode, &mut dry).unwrap();
    let before = dry.scalars_read();
    record(false, None, || hidden_section(&dry_front, Digest(pi), &mut dry)).0.unwrap();
    let hidden_sent = dry.finish().unwrap().scalars[before..before + shape.hidden].to_vec();
    // The verifier's key claim value (`verify_execution_zk`).
    let mut v = Transcript::new(walk, iv, Digest(pi), true);
    let v_front = read_front(bytecode, &mut v).unwrap();
    let (_, mut v_record) = record(false, None, || hidden_section(&v_front, Digest(pi), &mut v));
    let [rows_claim, mask_claim] = outer::verify(&mut v, &mut v_record, shape).unwrap();
    let delta = v.sample();
    let key_value = rows_claim.1 + delta * mask_claim.1;
    // `spartan::verify`, keeping `tau`, `alpha` and the messages.
    let l = log_rows(shape.n_rows());
    t.grind_check(grinding_bits(l as u64)).unwrap();
    let tau = t.samples(l);
    let mask_sum = t.next_scalar().unwrap();
    let alpha = t.sample();
    let mut claim = alpha * mask_sum;
    let (mut r, mut messages) = (Vec::new(), Vec::new());
    for &ti in &tau {
        let c = t.sumcheck_round_poly(3, claim, Some(ti)).unwrap();
        let ri = t.sample();
        claim = c.iter().rev().fold(E::ZERO, |acc, &x| acc * ri + x);
        messages.extend([c[1], c[2]]);
        r.push(ri);
    }
    let sides = t.next_scalars(3).unwrap();
    let gamma = t.sample();

    // The seed's draws in the prover's documented order (`zk.rs`, `attempt`, `KeyVector::draw`): the first attempt's.
    let mut rng = ZkStream::new(SEED);
    let stack_mask: Vec<u64> = (0..MASK_WORDS).map(|_| rng.next_word()).collect();
    let mut dummies = Vec::new();
    for _ in 0..2 {
        let (u, v) = (rng.next_e(), rng.next_e());
        dummies.extend([u, v]);
    }
    let mask: Vec<E> = (0..shape.mask_len()).map(|_| rng.next_e()).collect();
    let hidden: Vec<E> = (0..shape.hidden).map(|_| rng.next_e()).collect();
    let aux: Vec<E> = (0..shape.aux).map(|_| rng.next_e()).collect();
    let key_mask: Vec<u64> = (0..MASK_WORDS).map(|_| rng.next_word()).collect();

    // The prover's record of its own walk, under these keys: the honest rows and auxiliary values.
    let keys = Keys { hidden: hidden.clone(), aux: aux.clone() };
    let (_, recorder) = prover_record(bytecode, &pi, walk, keys).unwrap();
    let rows: Vec<E> = recorder.rows().iter().flat_map(|row| row.map(|v| recorder.evaluate(v))).collect();
    // Each row side as an affine form in the padded scalars' values `sent + key`: `pull_back` onto the keys, its
    // constant less the sent values' share.
    let sent: Vec<E> = hidden_sent.iter().chain(&aux_sent).copied().collect();
    let mut sides_affine = String::new();
    for row in recorder.rows() {
        for side in row {
            let (constant, terms) = match *side {
                Sym::Const(c) => (c, Vec::new()),
                Sym::Node(n) => {
                    let mut weights = vec![E::ZERO; recorder.n_nodes()];
                    weights[n as usize] = E::ONE;
                    let ([h, a], c) = recorder.pull_back(weights);
                    let w: Vec<E> = h.into_iter().chain(a).collect();
                    let c = (w.iter().zip(&sent)).fold(c, |acc, (&w, &x)| acc + w * x);
                    let terms = (w.iter().enumerate()).filter(|(_, w)| **w != E::ZERO);
                    (c, terms.flat_map(|(i, &w)| [E::new(i as u64, 0, 0), w]).collect())
                }
            };
            line(&mut sides_affine, "side", &[&[constant][..], &terms].concat());
        }
    }

    let (key_log, key_mask_at) = key_stack(shape);
    let mut out = String::from("leanvm-zk-view 1\n");
    words(&mut out, "shape", &[shape.hidden, shape.aux, shape.rows].map(|c| c as u64));
    words(&mut out, "key_stack", &[key_log as u64, key_mask_at]);
    words(&mut out, "stack_mask", &stack_mask);
    line(&mut out, "dummies", &dummies);
    line(&mut out, "outer_mask", &mask);
    line(&mut out, "keys_hidden", &hidden);
    line(&mut out, "keys_aux", &aux);
    words(&mut out, "key_mask", &key_mask);
    let [z0, z1] = ood_points(key_log as u8, &front.keys.root);
    line(&mut out, "key_ood_z0", &z0);
    line(&mut out, "key_ood_z1", &z1);
    line(&mut out, "key_ood", &front.keys.ood);
    line(&mut out, "aux_values", &recorder.aux_values());
    line(&mut out, "aux_sent", &aux_sent);
    line(&mut out, "hidden_sent", &hidden_sent);
    line(&mut out, "rows", &rows);
    line(&mut out, "tau", &tau);
    line(&mut out, "alpha", &[alpha]);
    line(&mut out, "r", &r);
    line(&mut out, "outer_sum", &[mask_sum]);
    line(&mut out, "outer_rounds", &messages);
    line(&mut out, "outer_sides", &sides);
    line(&mut out, "gamma_delta", &[gamma, delta]);
    line(&mut out, "key_value", &[key_value]);
    out.push_str(&sides_affine);
    std::fs::write(path, out).unwrap();
}
