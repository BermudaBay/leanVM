# Proposal: a zero-knowledge mode for leanVM over GF(2^192), on leanPCS

Base: main `114ddac89` plus the draft leanPCS implementation (han0110, branch `lean-pcs`, head `72bc6402f`). The
draft's nine commits are applied in order onto that main; its merge of main is dropped, since main already holds it.
The seven commits on top are this proposal: five of code, one of Lean statements and one of documents. The design
note is `doc/zk-mode-192.md`.

## What the change is

An opt-in zk mode, beside the plain one:

- `experimental_lean_vm_core::zk::prove_zk(program, witness, public_input, log_inv_rate, randomness)` and
  `leanvm_zk::verify_execution_zk(bytecode, public_input, proof)`.
- The proof reveals the statement and the run's shape (`log_memory`, each table's height, the rate), nothing of the
  witness. An application that proves private data runs at a shape that does not depend on it.
- The zk prover is behind the `zk` feature of `experimental_lean_vm_core`, off in the CPU tiers and the bindings. Its
  randomness defaults to the OS (`ZkStream::from_os`).
- Plain proofs are unchanged byte for byte (`identical_proofs` IDP), and the plain path draws no randomness. leanPCS's
  point openings are unchanged byte for byte too: its pinned-proof test passes.

How (VEIL's padded-transcript compiler):

1. **Hiding commitment and openings: leanPCS.** The stack and 16 mask words are committed with leanPCS (leanVM's PCS
   plus ZOOK). The proposal adds a *weighted* claim, `<W, f> = v` for any weight the verifier can evaluate at the end
   point, with the public claim format unchanged.
2. **Pads and the record.** Every hidden scalar travels as `x + k` under a one-time key. The verifier's reductions are
   generic over a `Value`: plain `E`, or a symbol of a record whose rows are the relations the walk checks.
3. **Outer proof.** A Libra-masked Spartan shows the keys satisfy the record. The keys are committed with leanPCS,
   and one dense weighted opening discharges Spartan's claims.

## What upstream already had

The VEIL stack `zk-stack/1-spec` to `zk-stack/6-rec-zk-leaves` (Thomas Coratger, with Kevaundray Wedderburn,
2026-10). It covers the spec annex, one-time-pad messages, a hiding PCS, the outer proof, zk leaves and recursion over
them. It sits on the `riscv-exploration` line (it branches from it at "flock: a bit pass leaves every worker tasks on a
small circuit") and was never merged into main. It targets the older core: flock, the two-limb field and the affine
WHIR combiner, with its own hiding PCS ("four uniform lanes" for the `K`-rank). main has since moved to
`E = GF(2^192)` and plain WHIR, so none of it applies as is.

## What trilitech did

trilitech's `zk-mode` (Arthur Breitman, MIT/Apache-2.0, head `1505813f0`) carried the same three stages to a later
main:

- **Stage 1:** a hiding PCS argued on the affine combiner and the two-limb field. This proposal replaces it.
- **Stage 2:** pads over the hidden scalars, the verifier generic over `Value` and its recording mode.
- **Stage 3:** the Libra-masked Spartan outer proof with dummy rows, and the rejection of degenerate challenges.

It was never merged either.

## What is new here

- **Stages 2 and 3 ported** onto GF(2^192), plain WHIR and the current verifier: bus, Keccak reduction, ring switch (in
  the record only, Horner form in squarings: 63 rows instead of 672; the plain verifier keeps main's form), layout.
  trilitech is credited as co-author on the ported commits.
- **Stage 1 rebuilt on leanPCS** (ZOOK's HVZK), not on a bespoke hiding PCS. New here: the weighted claim
  (`open_weighted_at_rate` / `verify_weighted_at_rate`), the stack weight's mask claim, and the 16 mask words
  (evaluation masking: Lemma E).
- **The weighted claim on the draft's level states.** The draft's prover keeps a `WhirState` (oracle and lanes) before
  each level's rounds and a `Folded` after them, and sends the mask sum and `epsilon` before each level. A weighted
  opening differs only at level 0: two more lane kinds, `Lanes::Weighted` (a dense weight) and `Lanes::Terms`, take the
  same mask sum and `epsilon` and hand the same `Folded` to the draft's code switch. The verifier's claims carry a
  weight evaluator (`WeightAt`) in place of a point.
- **The weight as terms** (`prepare_terms` / `open_terms_at_rate`). The stack's weight is a sum of `eq` and
  `Phi(eq)` windows. Level 0 folds the lanes by a sumcheck on each lane's term values, as the point opening does, so
  the prover never holds the `2^27`-word dense weight. The proof is the dense path's byte for byte (tested), so the
  verifier and the security argument are unchanged.
- **The zk prover on the experimental prover.** It reuses the experimental prover's witness and reductions
  (`cpu::prove` split into `witness_of` and `prove_reductions`). The stable prover is untouched.

## Security status

- **Soundness** (`doc/zk-mode-192.md` section 3): every plain message keeps its error and grind. The leanPCS weighted
  claim is a linear constraint, so it falls under the same WHIR analysis as a point claim. The outer proof's terms are
  trilitech's over a 192-bit field. No new grind.
- **HVZK** (section 4): argued as a chain of lemmas, each with its basis:
  - Z: proved in Lean for leanPCS's specification, for point openings and for weighted openings (below).
  - P: VEIL's pads.
  - Rec: VEIL Lemma 4.3, tested.
  - S: Libra's mask lemma, plus trilitech's dummy-row lemma.
  - E: evaluation masking with a public rank check.
- **Proved (Lemma Z).** In the random-permutation model, within `zeroKnowledgeBound Q`, axioms `propext`,
  `Classical.choice` and `Quot.sound` only:
  - point openings: `LeanPcs.Zk.zeroKnowledge_holds`, upstream branch `lean-pcs-security`, head `15b58dda6`. It covers
    the draft's six adaptations of ZOOK.
  - weighted openings: `LeanPcs.Zk.weightedZeroKnowledge_holds`, branch `nubia/lean-pcs-zk-weighted` of
    `BermudaBay/leanVM`, commit `c7c2fdf39`, one commit on `15b58dda6`. The distinguisher chooses `W` and the binding,
    and the simulator gets the shape, the commitment's two OOD values and `<W, words>`.
  - The weighted statement is in this branch, on the draft's specification: the opening on a public weight
    (`formal/Spec/Schemes/LeanPcsWeighted.lean`) and `LeanPcs.WeightedZeroKnowledge`
    (`formal/Security/LeanPcsZeroKnowledgeWeighted.lean`). Both build, and the statement checks pass.
  - The proof is not. It is on `nubia/lean-pcs-zk-weighted`, against the specification at `15b58dda6`, and needs
    `lean-pcs-security`'s proof tree, which is not yet on the draft's head `72bc6402f`. The draft's split of each
    level's state (`WhirState`, `Folded`) changes no proof byte. The proof will be checked again against this
    statement once `lean-pcs-security` moves onto the draft's head.
  - The statement uses three things from `lean-pcs-security`'s statement files: the honest prover's coins,
    `proverFuel` and `zeroKnowledgeBound`. They are copied unchanged, and two helpers of the random-permutation
    model (`QueryCostWithin`, `liftCoins`) come with them. All go back to that branch's files when it is
    rebased.
- **Still open** (section 4.2):
  - Lemma S: trilitech's dummy-row argument, unproven formally.
  - The composition: Lemma Z for the stack, then the outer proof, then Lemma Z for the keys, written as hybrids, not
    proved.
  - That the Rust matches the specification: Lemma Z is about the Lean specification. For weighted openings the match
    is checked by reading only, and the terms opening only through its byte-identical proof (a test).
  - Lemmas E and Rec are argued and tested, not formalized.
- **Draft dependency.** The leanPCS implementation is itself a draft. Unaudited.

## Measured costs

Measured on this branch: the `chain` fixture at 131,072 steps, `stack_log` 27, rate 1/16, 16 threads
(`RAYON_NUM_THREADS=16`), x86-64-v4 with GFNI (`target-cpu=native`), `cargo +stable` release. Times are medians: 7
proofs, 101 verifications of one proof. Peak RSS is the process's. The machine was shared (load 8 to 10 on 16 cores),
so the prover times vary by up to 20 %.

| | plain | zk | ratio |
|---|---:|---:|---:|
| prove (experimental prover) | 9.7 s | 12.8 s | 1.3 |
| prover peak RSS | 9.7 GB | 26.5 GB | 2.7 |
| proof bytes | 198,152 | 283,440 | 1.43 |
| native verify | 4.8 ms | 10.1 ms | 2.1 |
| verifier Keccak permutations | 4,082 | 5,880 | 1.44 |
| verifier `E` multiplications | 80,111 | 139,596 | 1.74 |

- With the dense weight (before the terms), the zk prover took 20.9 s and 41.5 GB on the previous base.
- Most of the remaining cost is leanPCS's: it encodes every lane of the stack, and its code switches.
- Rate trades prover memory for proof size (on the previous base): a `2^25`-word stack proves natively in 1.10 s / 9.2
  GB at rate 1/16, 0.73 s / 5.0 GB at rate 1/8 (proof +11 %) and 0.57 s / 3.0 GB at rate 1/4 (+31 %); leanPCS derives
  its query counts per rate, so each is 128-bit. The peak is leanPCS's level-0 and level-1 codewords at the first code
  switch.

## Tests

Rust `stable` 1.100.1 (`cargo +stable test --release --locked`); `cargo +nightly-2026-01-15 fmt --all --check` and
`cargo +stable clippy --all-targets -- -D warnings` on the crates below (and on `experimental_lean_vm_core` with
`zk-test-hooks`) are clean. The Lean statement builds (`lake build Spec.Schemes.LeanPcsWeighted`,
`Security.LeanPcsZeroKnowledgeWeighted`), and `statement-scan`, `escape-scan`, `import-scan` and `lakefile-scan` pass.

| crate | passed | ignored |
|---|---:|---:|
| `leanvm_zk` (unit 3, `tests/proofs.rs` 6) | 9 | 0 |
| `lean_pcs_prover` (with `the_bytes_are_pinned` and the weighted openings) | 12 | 0 |
| `lean_pcs_verifier` (unit 4, `whir_table` 1) | 5 | 2 |
| `verifier` (unit 24, `whir_table` 3) | 27 | 2 |
| `experimental_lean_vm_core` | 28 | 0 |
| `experimental_pcs` | 28 | 0 |
| `stable_pcs` | 14 | 0 |
| `fiat_shamir_prover` | 7 | 0 |
| `leanvm-bench` `identical_proofs` (plain proofs byte for byte) | 8 | 0 |

The ignored tests are the `whir_table` manual parameter reports, as on main.

## Diff

`git diff --stat 4ecae2a65..`, i.e. past the leanPCS draft's commits (47 files, +3,827 / -244, this file aside):

| files | count | lines |
|---|---:|---:|
| new files (`crates/zk`, `verifier/src/zk`, `value.rs`, the zk provers, `whir/terms.rs`, the note) | 14 | +2,589 |
| main's files (verifier reductions, `cpu/mod.rs` split, transcript, Cargo) | 14 | +483 / -191 |
| the CPU tiers' manifests (the `zk` feature declared), their generator and the lockfile | 9 | +46 |
| the Lean statement (`formal/`) | 5 | +396 / -3 |
| the leanPCS draft's files (the weighted claim) | 5 | +313 / -50 |

Commits:

1. `lean_pcs`: hidden weighted claims (dense and as terms), on the draft's level states.
2. `verifier`: the reductions generic over `Value`; a zk walk's record (ported).
3. `zk`: the outer proof and the zk verifier (ported).
4. `zk`: the zk prover on the experimental prover, behind the `zk` feature.
5. Tests.
6. `formal`: the weighted opening's specification and its zero-knowledge statement.
7. This file and the design note.
