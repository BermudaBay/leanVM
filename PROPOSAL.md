# Proposal: a zero-knowledge mode for leanVM over GF(2^192), on leanPCS

Base: main `029b584a0` plus the draft leanPCS implementation (han0110, branch `lean-pcs`, head `ae4399b15`, "160 bits
of security"). The draft's ten commits are applied in order onto that main; its merge of main is dropped, since main
already holds it. They are ported onto the one prover tree: the stable prover is gone, so leanPCS's prover runs on
`crates/prover`'s `pcs`, `primitives` and `fiat_shamir_prover`, with the plain parts it read from the stable PCS (the
Merkle tree with every level, the dense fold rounds, query sampling and induction, the product sumcheck) in its own
`kit.rs`; its Reed-Solomon encode is `pcs`'s, which the first commit exposes as `AdditiveNttF64::encode_rows`,
hashing the leaves while each block is in cache. Its proofs are unchanged (the pinned-proof test passes).
The 160-bit commit's changes to the stable PCS go to `kit.rs`: its Merkle tree takes any node length and hash, and its
fold rounds and product sumcheck grind before each challenge.

On the 160-bit draft the zk path follows leanPCS: a weighted opening's seed is the SHAKE256-320 hash of its bytes (now
with the 40-byte root), laid out as a point claim's; its level-0 rounds, dense or from terms, grind before each
`alpha` as a point opening's do; and the walk sends each commitment's root as two scalars (`root_scalars`,
`next_root`), as leanPCS sends a code switch's. The proof of work is leanPCS's, unchanged.
The seven commits on top are this proposal: five of code, one of Lean statements and one of documents. The design
note is `doc/zk-mode-192.md`.

## What the change is

An opt-in zk mode, beside the plain one:

- `lean_vm_core::zk::prove_zk(program, witness, public_input, log_inv_rate, randomness)` and
  `lean_vm_zk::verify_execution_zk(bytecode, public_input, proof)`.
- The proof reveals the statement and the run's shape (`log_memory`, each table's height, the rate), nothing of the
  witness. An application that proves private data runs at a shape that does not depend on it.
- The zk prover is behind the `zk` feature of `lean_vm_core`, off in the CPU tiers and the bindings. Its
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
- **The zk prover in `crates/prover`.** It reuses the prover's witness and reductions
  (`cpu::prove` split into `build_witness` and `prove_reductions`).

## Security status

- **Soundness** (`doc/zk-mode-192.md` section 3): every plain message keeps its error and grind. The leanPCS weighted
  claim is a linear constraint, so it falls under the same WHIR analysis as a point claim. The outer proof's terms are
  trilitech's over a 192-bit field. No new grind.
- **HVZK** (section 4): argued as a chain of lemmas, each with its basis:
  - Z: proved in Lean for leanPCS's specification, for point openings and for weighted openings (below).
  - P: VEIL's pads.
  - Rec: VEIL Lemma 4.3, tested.
  - S: Libra's mask lemma, plus trilitech's dummy-row lemma.
  - E: evaluation masking. Its `K`-rank conditions are checked by the verifier, which rejects challenges that fail
    them (public rejection sampling, section 4.1), so the bound is `epsilon_S + epsilon_K + 2^-192` with no `delta`
    term. The prover retries; an attempt fails with probability about `2^-58`. `alpha != 0` is checked as `alpha` is
    drawn, before the outer proof's rounds, which would carry the rows' shares unmasked at `alpha = 0`: a given-up
    attempt then never absorbs them.
- **Proved (Lemma Z).** In the random-permutation model, within `zeroKnowledgeBound Q`, axioms `propext`,
  `Classical.choice` and `Quot.sound` only:
  - point openings: `LeanPcs.Zk.zeroKnowledge_holds`, upstream branch `lean-pcs-security`, head `15b58dda6`. It covers
    the draft's six adaptations of ZOOK.
  - weighted openings: `LeanPcs.Zk.weightedZeroKnowledge_holds`, fork branch zk-mode-proofs of
    BermudaBay/leanVM, head 36371ac92, on `15b58dda6`. The distinguisher chooses `W` and the binding,
    and the simulator gets the shape, the commitment's two OOD values and `<W, words>`.
  - The weighted statement is in this branch, on the draft's specification: the opening on a public weight
    (`formal/Spec/Schemes/LeanPcsWeighted.lean`) and `LeanPcs.WeightedZeroKnowledge`
    (`formal/Security/LeanPcsWeightedZeroKnowledge.lean`). Both build, and the statement checks pass.
  - The proof is not. It is on the fork branch zk-mode-proofs of BermudaBay/leanVM, head 36371ac92,
    against the specification at `15b58dda6`, and needs
    `lean-pcs-security`'s proof tree, which is not yet on the draft's head `ae4399b15`. The draft's split of each
    level's state (`WhirState`, `Folded`) changes no proof byte. The proof will be checked again against this
    statement once `lean-pcs-security` moves onto the draft's head.
  - The weighted Lean proofs on zk-mode-proofs target the previous draft. The 160-bit head `ae4399b15` changes the
    specification's protocol (SHAKE256-320 digests, roots as two scalars, a grind before each fold challenge and
    `gamma*`), so they no longer match it.
  - The statement uses three things from `lean-pcs-security`'s statement files: the honest prover's coins,
    `proverFuel` and `zeroKnowledgeBound`. They are copied unchanged, and two helpers of the random-permutation
    model (`QueryCostWithin`, `liftCoins`) come with them. All go back to that branch's files when it is
    rebased.
- **Proved (the zk mode).** Zero knowledge of the non-interactive proof in the random-permutation model, the
  transcript in the Rust's order message by message: `ZkMode.zeroKnowledge_holds`
  (`formal/Proofs/lean_vm/LeanVM/ZkMode/Hybrid.lean`), on the fork branch zk-mode-proofs of BermudaBay/leanVM, head
  36371ac92.
  - The bound: `zkModeBound Q n = (Q + n 2^35)^2 / 2^508 + 2n (Q + n 2^36) / 2^188 + n / 2^192`, for at most `n`
    attempts of at most `A` calls each and a distinguisher of `Q_D` calls, `Q = n A + Q_D`.
  - The precondition is `FsSecret.Accepts`: the witness is an accepting execution of the plain verifier walk, and
    `FsSecret.valid_of_accepts` proves the relation `FsSecret.Valid` from it (`record_holds`, with the pull-back
    invariant `affOf_node_eval`).
  - It covers Lemmas Z, E, S, Rec and P, the rejection (section 4.1), and the multi-opening environment: Lemma Z is
    proved inside the zk proof (`LeanPcs.Zk.envZeroKnowledge`), not assumed.
  - The model is the Rust's by Aeneas extraction: the recorder, the outer proof's verifier (Spartan and `outer.rs`),
    the hiding checks (the rank by `masks_full_rank`, `masks_hide`, the mask weights), the prover's padding and
    leanPCS's term weights. The Rust is written in Aeneas's subset for this (methods for the recorder, while loops,
    sequential twins of the parallel functions with tests that they agree); the proofs it makes are unchanged.
  - Still modelled: that the parallel functions equal their sequential twins (seeded randomized Rust tests across the
    parallel thresholds; no Kani, which models neither the threads nor the field's intrinsics); Keccak (the OOD
    points, the sponge, the seed's stream) as the random permutation and uniform words; the field arithmetic, pending
    a proof of the field's products; the recorder's thread-local wrappers and operator impls; and Charon and Aeneas,
    checked differentially (151 vectors agree), not proved. Assumed: the call bounds
    `A` and `Q_D`.
  - Like the weighted proof it is on `lean-pcs-security`'s proof tree, and re-checks once that branch moves onto the
    draft's head. Its statement is not in this branch: its predicates are ranks of `K`-matrices and its sums are
    Mathlib's, and `formal/Security` admits only Lean's core and `Spec`.
- **Still open** (section 4.2):
  - That the Rust matches the specification: Lemma Z is about the Lean specification. For weighted openings the match
    is checked by reading only, and the terms opening only through its byte-identical proof (a test).
- **Draft dependency.** The leanPCS implementation is itself a draft. Unaudited.

## Measured costs

Measured on this branch (main `029b584a0`, leanPCS at `ae4399b15`): the `chain` fixture at 131,072 steps, `log_mem` 22,
`stack_log` 27, rate 1/16, 16 threads (`parallel::set_num_threads(16)`, 16 cores without SMT), AMD EPYC 9454P with
`target-cpu=native`, `cargo +stable` release, under the host's heavy-job lock. Times are medians: 7 proofs, 101
verifications of one proof. Peak RSS is the process's. Other light jobs ran (load up to 8.7 on 16 cores).

| | plain | zk | ratio |
|---|---:|---:|---:|
| prove | 6.45 s | 13.05 s | 2.02 |
| prover peak RSS | 9.8 GB | 28.0 GB | 2.9 |
| proof bytes | 198,152 | 379,808 | 1.92 |
| native verify | 4.72 ms | 10.83 ms | 2.29 |

The zk proof is the walk 69,432, the stack opening 214,472 and the key opening 95,888 bytes. On the previous draft
(`72bc6402f`, main `1dc254984`) it was 283,440 bytes (stack 148,344, keys 65,680), 11.97 s to prove and 10.07 ms to
verify; the 160-bit openings carry 40-byte digests at the 160-bit parameters, and grind more. The verifier's operation counts
were measured on the previous draft and not again: 4,082 / 5,966 Keccak permutations and 80,111 / 139,831 `E`
multiplications, plain / zk.

On the previous draft, the public hiding checks (section 4.1 of the note) cost the zk verifier 225 `E` multiplications,
987 `K` multiplications and 86 Keccak permutations (recomputing the four OOD points), about 53 us of the 10.07 ms:
without them it does 139,606 `E` multiplications and 5,880 permutations, in about 10.02 ms. Lemma S's check adds two
`eq` products over the outer proof's 10 variables, about 20 `E` multiplications, in both counts.

- On an earlier base (main `114ddac89`, the same method, a busier machine) the table read 9.7 s / 12.8 s to prove and
  4.8 ms / 10.1 ms to verify; the counts and proof bytes are unchanged. With the dense weight (before the terms), the
  zk prover took 20.9 s and 41.5 GB on main `bc52cb9`.
- Most of the remaining cost is leanPCS's: it encodes every lane of the stack, and its code switches.
- Rate trades prover memory for proof size (on the previous base): a `2^25`-word stack proves natively in 1.10 s / 9.2
  GB at rate 1/16, 0.73 s / 5.0 GB at rate 1/8 (proof +11 %) and 0.57 s / 3.0 GB at rate 1/4 (+31 %); leanPCS derives
  its query counts per rate, so each is 128-bit. The peak is leanPCS's level-0 and level-1 codewords at the first code
  switch.

## Tests

Rust `stable` 1.100.1, the toolchain upstream's CI installs (`dtolnay/rust-toolchain@stable`), for everything:
`cargo test --release`; CI's `cargo fmt --all -- --check` and `cargo clippyall`
(`clippy --release --workspace --all-targets -- -D warnings`, which builds `lean_vm_core` with `zk-test-hooks` and
`lean_vm_zk` with its own `zk-test-hooks`) are clean on every commit of this proposal (the
draft's bench copy builds from the next commit, as on its branch). The Lean statement builds (`lake build
Spec.Schemes.LeanPcsWeighted Security.LeanPcsWeightedZeroKnowledge`).

| crate | passed | ignored |
|---|---:|---:|
| `lean_vm_zk` (unit 3, `tests/proofs.rs` 8, with the hiding-check tests) | 11 | 0 |
| `lean_pcs_prover` (with `the_bytes_are_pinned`, the weighted openings and the sequential twins) | 16 | 0 |
| `lean_pcs_verifier` (unit 7, `whir_table` 2) | 9 | 2 |
| `verifier` (unit 25, `whir_table` 3) | 28 | 2 |
| `lean_vm_core` (all features, with the zk test hooks: unit 35, `verifiers` 4) | 39 | 0 |
| `pcs` | 28 | 0 |
| `primitives` | 27 | 0 |
| `parallel` | 17 | 0 |
| `keccak_gkr` | 18 | 0 |
| `fiat_shamir_prover` | 7 | 0 |
| `leanvm-bench` `identical_proofs` | 8 | 0 |

The ignored tests are the `whir_table` manual parameter reports, as on main. Plain proofs are main's byte for byte:
the 82 proofs `identical_proofs` makes (the aggregation leaves and nodes, every compiler program at each rate, the
hand-assembled `DEREF` and `KECCAK` programs) hash the same on this branch and on main `029b584a0`.

## Diff

`git diff --stat` past the leanPCS draft's commits (49 files, +4,484 / -267, this file aside):

| files | count | lines |
|---|---:|---:|
| new files (`crates/lean_vm_zk`, `verifier/src/zk`, `value.rs`, the zk provers, `whir/terms.rs`, the note) | 14 | +3,127 |
| main's files (verifier reductions, `cpu/mod.rs` split, transcript, Cargo) | 14 | +562 / -203 |
| the CPU tiers' manifests (the `zk` feature declared), their generator and the lockfile | 9 | +46 |
| the Lean statement (`formal/`) | 5 | +398 / -3 |
| the leanPCS draft's files (the weighted claim, the root's two scalars) | 7 | +351 / -61 |

Commits:

1. `lean_pcs`: hidden weighted claims (dense and as terms), on the draft's level states.
2. `verifier`: the reductions generic over `Value`; a zk walk's record (ported).
3. `zk`: the outer proof and the zk verifier (ported), with the public hiding checks.
4. `zk`: the zk prover in `lean_vm_core`, behind the `zk` feature.
5. Tests.
6. `formal`: the weighted opening's specification and its zero-knowledge statement.
7. This file and the design note.
