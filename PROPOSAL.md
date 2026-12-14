# Proposal: a zero-knowledge mode for leanVM over GF(2^192), on leanPCS

Base: main `bc52cb9` plus the draft leanPCS implementation (han0110, branch `lean-pcs`, head `bc46fecb2`, its seven
commits rebased onto `bc52cb9`). The six commits on top are this proposal. The design note is `doc/zk-mode-192.md`.

## What the change is

An opt-in zk mode, beside the plain one:

- `experimental_lean_vm_core::zk::prove_zk(program, witness, public_input, log_inv_rate, randomness)` and
  `leanvm_zk::verify_execution_zk(bytecode, public_input, proof)`.
- The proof reveals the statement and the run's shape (each table's height, the rate), nothing of the witness.
- Plain proofs are unchanged byte for byte (`identical_proofs` 7/7), and the plain path draws no randomness.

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

- **Stages 2 and 3 ported** onto GF(2^192), plain WHIR and the current verifier: bus, Keccak reduction, ring switch
  (Horner form in squarings: 63 rows instead of 672), layout. trilitech is credited as co-author on the ported
  commits.
- **Stage 1 rebuilt on leanPCS** (ZOOK's HVZK), not on a bespoke hiding PCS. New here: the weighted claim
  (`open_weighted_at_rate` / `verify_weighted_at_rate`), the stack weight's mask claim, and the 16 mask words
  (evaluation masking: Lemma E).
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
  - Z: ZOOK's theorem.
  - P: VEIL's pads.
  - Rec: VEIL Lemma 4.3, tested.
  - S: Libra's mask lemma, plus trilitech's dummy-row lemma.
  - E: evaluation masking with a public rank check.
- **Not established** (section 4.2):
  - Lemma Z for the draft's six adaptations of ZOOK and for the weighted claim.
  - Formal proofs of Lemmas E, Rec and S.
  - The full composition.
- **Draft dependency.** The leanPCS implementation is itself a draft and states its HVZK without a proof of its
  adaptations. Unaudited.

## Measured costs

The `chain` fixture at 131,072 steps, `stack_log` 27, rate 1/16, 16 threads, x86-64-v4:

| | plain | zk | ratio |
|---|---:|---:|---:|
| prove (experimental prover) | 6.8 s | 11.3 s | 1.7 |
| prover peak RSS | 9.7 GB | 31.0 GB | 3.2 |
| proof bytes | 197,936 | 282,080 | 1.43 |
| native verify | 5.9 ms | 10.3 ms | 1.7-1.9 |
| verifier Keccak permutations | 4,080 | 5,843 | 1.43 |
| verifier `E` multiplications | 84,897 | 145,878 | 1.72 |

- With the dense weight (before the terms), the zk prover took 20.9 s and 41.5 GB.
- Most of the remaining cost is leanPCS's: it encodes every lane of the stack (4.1 s), and its code switches take
  2.5 s.

- Rate trades prover memory for proof size: a `2^25`-word stack proves natively in 1.10 s / 9.2 GB at rate 1/16,
  0.73 s / 5.0 GB at rate 1/8 (proof +11 %) and 0.57 s / 3.0 GB at rate 1/4 (+31 %); leanPCS derives its query counts per
  rate, so each is 128-bit. The peak is leanPCS's level-0 and level-1 codewords at the first code switch.
- Compiled to wasm64 with a thread spawner (not in this branch), that stack at rate 1/8 proves in 20.4 s with 4.5 GB of
  wasm memory (Node, 16 threads) and in 28.5 s in headless Chromium (10 threads).

## Diff

`git diff --stat bc52cb9..` minus the leanPCS draft's own commits, i.e. `28a2df6..` (34 files, +3,157 / -257, this file aside):

| files | count | lines |
|---|---:|---:|
| new files (`crates/zk`, `verifier/src/zk`, `value.rs`, the zk provers, `whir/terms.rs`, the note) | 14 | +2,387 |
| main's files (verifier reductions, `cpu/mod.rs` split, transcript, Cargo) | 15 | +507 / -206 |
| the leanPCS draft's files (the weighted claim) | 5 | +263 / -51 |

Commits:

1. `lean_pcs`: hidden weighted claims (dense and as terms).
2. `verifier`: the reductions generic over `Value`; a zk walk's record (ported).
3. `zk`: the outer proof and the zk verifier (ported).
4. `zk`: the zk prover on the experimental prover.
5. Tests.
6. This file and the design note.
