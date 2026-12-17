# Zero-knowledge mode over GF(2^192): design note

This note designs an opt-in zero-knowledge mode for leanVM on main since the move to `E = GF(2^192)` (plain WHIR,
128-bit security). It has three parts:

- **Stage 1.** The hiding commitment and opening come from leanPCS, leanVM's PCS plus ZOOK [ZOOK], in han0110's draft
  leanPCS implementation (branch `lean-pcs`) [leanPCS draft]. Its zero knowledge is proved in Lean for point openings
  on upstream branch `lean-pcs-security`: `LeanPcs.Zk.zeroKnowledge_holds` from commit `e4a310462`,
  `LeanPcs.theorems_hold` (extraction, completeness, zero knowledge) from `5851bdb96`, branch head `15b58dda6`.
  The fork branch zk-mode-proofs of BermudaBay/leanVM, head 36371ac92 (on `15b58dda6`), extends it to the
  weighted opening of section 2.5: `LeanPcs.Zk.weightedZeroKnowledge_holds` (section 4, Lemma Z). Its statement is in
  this branch, on the draft's specification (`formal/Spec/Schemes/LeanPcsWeighted.lean`,
  `formal/Security/LeanPcsWeightedZeroKnowledge.lean`); its proof is not (section 4.2). The same
  branch proves the zk mode zero knowledge in the random-permutation model (`ZkMode.zeroKnowledge_holds`, section 4).
- **Stages 2 and 3.** These come from trilitech's zk mode (`trilitech/leanVM` branch `zk-mode`, head `1505813f0`, by
  Arthur Breitman, MIT/Apache-2.0): one-time pads over the hidden scalars, the verifier's recording mode, and the
  Libra-masked Spartan outer proof [VEIL, Libra, Spartan].

trilitech's own stage 1 is replaced. Its hiding PCS and Lemmas U, R, L and K1 to K3 are arguments about the affine
WHIR combiner and the two-limb field that the move to GF(2^192) removed.

**Pins.**

- Main at `029b584a0d74aa62dd1868b7aabda2a5ed406f16`: one prover crate tree, `crates/prover`.
- The draft leanPCS implementation at `ae4399b15bf5648ef5c266b813b355cfe938924d` ("160 bits of security": SHAKE256-320
  digests of 40 bytes, a root sent as two scalars, a grind before each fold challenge and `gamma*`), its commits applied
  in order onto that main (the draft's merge of main dropped). Its 160-bit parameters are still being tuned. Its reworks
  of 2026-12-15 and 2026-12-16 keep the protocol of `5222cf4`: the verifier folds the queries' aux weight forward, and
  each level's state is split in two (`WhirState` before the rounds, `Folded` after), with the mask sum and `epsilon`
  sent before each level. The pinned proof bytes and the query table are unchanged.
- The draft is a draft and will move. Each change of its protocol needs this note's section 3 checked again.

Plain proofs are unchanged byte for byte. The zk mode runs only through its own entry points (`verify_execution_zk`,
`lean_vm_core::zk::prove_zk`), and the plain path draws no randomness. The zk prover reuses the prover's witness and
reductions and is not CPU-tier dispatched: a build for speed sets `-C target-cpu`. leanPCS's prover runs on the
prover's `pcs`, `primitives` and `fiat_shamir_prover` crates.

## 1. What has to be hidden

A plain proof is a deterministic function of the statement and the witness, so a guessed witness confirms itself. In
transcript order it leaks:

- the stack's root and its OOD answer;
- the round messages and final evaluations of every reduction: bus GKR, bytecode share, table sumcheck, Keccak
  reduction and ring switch;
- the opening's level-0 rows and everything derived from the folded stack.

These are trilitech's three kinds (their `doc/zk-mode.md` section 1):

1. linear functionals of the stack, from the commitment and the opening;
2. sumcheck round messages;
3. final evaluations used in nonlinear checks.

The shape is public: `log_memory`, the table heights and the rate. An application that proves private data runs at a
shape that does not depend on it.

## 2. The protocol

### 2.1 The mode, the randomness, the counts

- **The IV.** `iv_zk = Keccak-256("leanvm-zk-192-v1" || iv)`. No challenge of a zk proof is one of a plain proof, and a
  proof of one mode fails as the other.
- **The randomness.** The prover draws every random word from one stream (`ZkRandomness`, uniform 64-bit words) before
  any parallel work, so a seed reproduces a proof at any thread count. Production seeds the stream from the OS
  (`ZkStream::from_os`, the default); `ZkStream::new(seed)` is for tests and reproduction.
- **The counts.** The record's counts `hidden`, `aux` and `rows` (section 2.4) are three scalars sent after the shape.
  They are functions of the shape alone. The prover finds them with a dry recording walk, and the verifier refuses
  counts that differ from its own walk's.

### 2.2 The stack commitment

The zk stack is the plain stack with `MASK_WORDS = 16` uniform `K` words at the first 16-aligned word past every
placement's window. If the plain stack has no room there, `stack_log` grows by one, the masks go at `2^stack_log` and
every plain claim's weight is multiplied by `1 + x_top` (`lean_vm_zk::zk_stack`). Unit tests cover the growth and the
lifted weight (`the_masks_grow_a_full_stack`, `a_lifted_claim_keeps_its_value`); the `chain` fixture leaves an eighth of
its stack free at every size tried (1,024 to 65,536 steps), so no end-to-end test grows the stack.

The prover commits it with leanPCS at the proof's rate (`lean_pcs_prover::commit_at_rate`). The commitment is the root
and two OOD answers, `f(z^(0))` and `f(z^(1))`, at points the root fixes. The transcript absorbs the root and both
answers before any challenge. This replaces the plain commitment and its OOD sample: the two answers are leanPCS's
binding (EIP draft, "Absorb the whole commitment").

### 2.3 The key commitment

The key vector is a list of `E` entries, as in trilitech section 4.4 with their order:

1. the two dummy rows `(u_1, v_1, w_1, u_2, v_2, w_2)` with `w = u v`;
2. the outer mask `g_c, g_00, g_01, …` (`1 + 2l` entries);
3. one key per hidden scalar;
4. one key per auxiliary value.

Entry `e` occupies words `4e`, `4e + 1` and `4e + 2`, which hold its limbs `c0`, `c1` and `c2`. Word `4e + 3` is zero.
`MASK_WORDS` uniform words follow, then zeros up to `2^n_K` words, with `n_K >= MIN_VARIABLES = 16`.

The key commitment is a leanPCS commitment, absorbed before the bus as the stack's is. A linear claim
`sum_e c_e entry_e` is the word claim with weights `(c_e, c_e y, c_e y^2, 0)` on words `4e .. 4e + 3`.

### 2.4 The hidden section, the pads and the record

The hidden section runs from the bus's first message to the stack's mask value `mu` (section 2.5). It covers:

- the bus GKR: roots, rounds, layer values and leaf column values;
- the bytecode share and its sumcheck;
- the table sumcheck: rounds and column values;
- the Keccak reduction: claims, rounds, layer values and slices;
- `mu`.

Every scalar of `E` sent there is sent as `x + k_i`, with `k_i` the `i`-th hidden key, so a scalar's three limbs are
XORed with the key's. Grinding nonces are not scalars and are never padded. The sponge absorbs the sent bytes, so
every challenge is a function of what was sent.

The verifier's checks are generic over a `Value` trait (trilitech section 4.3, ported):

- **Over `E`** they are the plain verifier's checks, unchanged.
- **Over `Sym`** they record. A `Sym` is a public constant, or a node of a linear graph over the key vector:
  - a hidden read is `sent + key(i)`;
  - a product of two non-constant values is an auxiliary value `z_j`, with the row `a * b = z_j`;
  - `require_nonzero(v)` is the auxiliary value `v^-1`, with the row `v * v^-1 = 1`;
  - `require_eq` is a linear row.

  Checks on public values (grinding, Merkle paths) run as in a plain proof.

Over `Sym` the ring switch's target is computed with trilitech's Horner form in squarings, which takes 63 product rows
instead of 672. Over `E` the plain verifier keeps main's slice-by-slice form (`Value::ring_target`).

### 2.5 The stack's opening

The plain verifier batches the stack claims into one weight with powers of `lambda`: the ring switch's claim, then
the point claims. The zk mode keeps that weight, drops the plain OOD claim (leanPCS's answers replace it), and adds a
mask claim, in this order:

1. The verifier samples `p`, a point on the mask words.
2. The prover sends `mu = <eq(p, .), mask words>` as a hidden scalar.
3. The verifier samples `lambda`.
4. The claim is `W = sum_(i < J) lambda^i w_i + lambda^J eq_mask(p, .)`, with target
   `T = sum_(i < J) lambda^i v_i + lambda^J mu`. `T` is a node, since the `v_i` and `mu` are hidden.
5. The prover sends `T` in the clear. The record takes the linear row `T_node = T`, and `T` becomes the value of the
   leanPCS claim on the stack with weight `W`.

The leanPCS opening proof is appended to the proof (section 2.8). Its claim also binds the leanVM sponge's state at
that point: the state hash is a word of the claim the opening transcript starts from. That state fixes `W`'s
challenges.

**leanPCS change.** The draft leanPCS opens a claim at one point: the weight is `eq(point, .)`. Its verifier uses a
claim's weight only through its multilinear extension at the end point (`GluedClaim::weight_at`), and its prover only
through level 0's rounds (`Lanes::Initial`). The weighted opening adds two level-0 lanes, `Lanes::Weighted` (a dense
weight, folded as a later level's lanes) and `Lanes::Terms` (below); the levels after it are the point opening's. The zk
mode adds a hidden entry point, `open_weighted_at_rate` / `verify_weighted_at_rate`. It takes the dense weight table on
the prover side and the weight's evaluator on the verifier side, `Fn(&[E]) -> E`, as plain leanVM's `evaluate_basis`
does. The public claim format is unchanged.

**The stack's weight as terms.** `W` is a sum of window terms: each point claim is `lambda^i eq(point, .)` on its
aligned window, each ring claim `Phi(eq(point, .))` on `q_keccak`'s, the mask claim `lambda^J eq(p, .)` on the mask
words. A word `i` is cell `i >> k` of lane `i mod 2^k` at level 0, so a window term splits into products
`L(lane) M(cell)`: one for an `eq` window, 192 for a ring window (`Phi(a b) = sum_j bit_j(b) Phi(a y_j)`, `Phi` being
`F_2`-linear). Level 0's fold rounds are a sumcheck over the lanes of `sum_lane sum_cell W f`, so the prover
(`open_terms_at_rate`) runs them on each lane's values `sum_cell M(cell) f(cell, lane)`, as the draft's point opening
does, and never holds `W` densely. The round polynomials are those of the same sum, so the proof is the dense path's
byte for byte (`terms_open_as_their_dense_weight`): the verifier, the transcript and the HVZK argument (Lemma Z's
weighted theorem) are unchanged, and no new lemma is needed.

### 2.6 The auxiliary values and the outer proof

After the opening's claim, the walk records the bus's bytecode check. The prover then sends each auxiliary value
under its key. The outer proof is trilitech's (section 4.5), ported:

- the record's rows plus the two dummy rows, `n = rows + 2` on `{0,1}^l`;
- a grind of `grinding_bits(l)` bits, then `tau`;
- `s_g`, then `alpha`;
- `l` rounds of the eq-factored sumcheck of `F + alpha g`;
- `a`, `b`, `c`, then `gamma`.

Two claims on the key vector remain, both with public values: the row claim, pulled back through the record's graph,
and the mask claim.

### 2.7 The key commitment's opening

The verifier samples `delta`. The row claim plus `delta` times the mask claim is one linear claim on the key words,
with a public value. It is opened with leanPCS's weighted opening, which hides the key vector given that public value.

### 2.8 The proof

```text
proof = leanVM transcript || stack opening || key opening
```

Each opening is a leanPCS weighted opening whose transcript starts from a 32-byte binding, a challenge of the walk:
its seed is the SHAKE256-320 hash of `"leanPCS-weighted" || VERSION || n || root (40 bytes) || ood || binding || value`,
laid out as a point claim's (`weighted_seed`). Its level-0 rounds grind before each `alpha` as a point opening's do.
The walk sends each commitment as its root, two scalars (`root_scalars`), then its two OOD answers.
The proof's last 16 bytes are the two openings' lengths, little-endian `u64`s (`lean_vm_zk::split`). The walk is read
with the plain front and back cursors.

## 3. Soundness

- **Plain messages.** Every plain message keeps its plain error and grind.
- **Binding.** Both commitments take their two OOD answers before any challenge, so after them each is bound to one
  polynomial of its list. The bound is `C(L, 2) (n / |E|)^2` per root, below `2^-300` at `L = 2^16`, as in the EIP
  draft. Every later challenge then faces one stack `f*` and one key vector `k*`. A hidden value is the fixed
  `sent - k*_i` from the moment it is sent.
- **leanPCS openings.** Their terms are leanPCS's own, derived and pinned by `crates/lean_pcs/verifier/tests/whir_table`
  at leanPCS's `SECURITY_BITS` (160 on the draft's head), with its grinds. A weighted claim is a linear constraint, so
  the WHIR analysis is the one for a point claim with a different weight.
- **The batching `lambda`.** At most `(J + 1) L / |E|`, as plain, with one more claim.
- **The record.** Its rows hold at `(k*, aux)` exactly when the plain checks pass at the values.
- **The outer proof.** Its terms are trilitech's section 4.8 over a 192-bit field: `tau` is `l / |E|` after
  `grinding_bits(l)`, `alpha` and `gamma` are `2 / |E|` each, and each round is `3 / |E|`.
- **`delta`.** `2 / |E|`.

No term needs a grind beyond the plain ones and `grinding_bits(l)`.

## 4. Honest-verifier zero knowledge: the argument and its basis

The target is HVZK of the public-coin protocol at the public shape, hashes in the random-permutation model. The
Fiat-Shamir proof is then simulated by programming the sponge at the challenges. The argument is a chain of lemmas,
each labelled with what it rests on:

| lemma | statement | basis |
| --- | --- | --- |
| **Z (leanPCS openings)** | Given the claim (commitment, weight, value), one opening of a fresh commitment is simulatable. | **Proved in Lean** for leanPCS's Lean specification, in the random-permutation model, within `(Q + 2^52) / 2^128 + (Q + 2^82)^2 / 2^508` for `Q` permutation calls (`zeroKnowledgeBound`), axioms `propext`, `Classical.choice`, `Quot.sound` only. Point openings: `LeanPcs.Zk.zeroKnowledge_holds` (upstream branch `lean-pcs-security`, commit `e4a310462`; `LeanPcs.theorems_hold` from `5851bdb96`; head `15b58dda6`), which covers the draft's six adaptations of ZOOK (novel basis, no empty-lane skipping, aux-cell order, base-field seeds and masks with extension-field challenges, multilinear OOD points, the tail sumcheck). Weighted openings: `LeanPcs.Zk.weightedZeroKnowledge_holds` (fork branch zk-mode-proofs of BermudaBay/leanVM, head 36371ac92), of the statement `LeanPcs.WeightedZeroKnowledge` that this branch holds, the distinguisher choosing `W` and the binding, the simulator given the shape, the commitment's two OOD values and `<W, words>`. Both are one proof over a distinguisher that asks either. ZOOK's HVZK theorem for Construction 11.1 is the paper argument they formalize. |
| **E (evaluation masking)** | Each commitment reveals three `E` values of its polynomial: two OOD answers and the claim value, which is `T` for the stack and the public key claim for the key vector. With 16 fresh uniform `K` words that the rest of the view depends on only through padded messages (the leanPCS opening's, which Lemma Z simulates), the values are uniform and independent of the data whenever the `9 x 16` `K`-matrix of the three weights restricted to those words has rank 9 (for the key commitment, rank 6 on the two OOD weights, since its claim value is public anyway). The ranks are over `K`, so on uniform challenges they fail with probability up to `delta ~ 60 / 2^64`; the verifier rejects such challenges, so the lemma is used only where it holds. | **New**, elementary linear algebra; it is the masking rule of the leanPCS EIP draft's security considerations. The verifier checks the ranks and rejects on failure; the prover re-proves (section 4.1). Proved in Lean of the model (below). |
| **P (pads)** | `x + k`, with `k` a fresh uniform key used for no other scalar and appearing nowhere else in the view, is uniform and independent of `x`. | **VEIL [DHRR26]**, the padded-transcript compiler. The keys appear only in the outer proof (Lemma S) and the key opening (Lemma Z given Lemma E). |
| **Rec (the record)** | The recorder over `Sym` records exactly the plain verifier's checks; the counts depend on the shape alone. | **VEIL [DHRR26] Lemma 4.3**, for the recording interpretation. Tested (`zk_proofs_of_two_witnesses_have_one_shape`, record-at-keys tests), and proved in Lean of the recorder Aeneas extracts from `record.rs` (below). |
| **S (outer proof)** | `s_g`, the round coefficients and `a`, `b` are uniform, and `c` is within `1/|E|` of uniform, when `alpha != 0` (checked as `alpha` is drawn), `e_1, e_2 != 0` and `e_1 != e_2`. | **Libra's mask lemma [XZZPS19]** for `s_g` and the rounds. The dummy-row argument for `a`, `b`, `c` is **trilitech's Lemma S** (a short counting argument, their section 4.9), proved in Lean of the model (below). |
| **M (roots)** | The roots and paths are simulatable. | Inside Lemma Z, and proved with it (its Merkle hybrids): ZOOK's seeds give unsalted leaves their min-entropy (ZOOK section 11, Appendix B, which the draft follows). |

**zk mode: proved in the random-permutation model.** `ZkMode.zeroKnowledge_holds` (`Hybrid.lean`), on the fork
branch zk-mode-proofs of BermudaBay/leanVM, head 36371ac92, in `formal/Proofs/lean_vm/LeanVM/ZkMode/`. It is zero
knowledge of the non-interactive proof: the transcript is the Rust's, message by message. Each attempt commits the
masked stack, runs the walk, which reads each padded scalar `x + k` between its challenges, sends the auxiliary
values, runs the outer proof per message (`tau`, the mask's sum, `alpha`, each round's message then `r_i`, the sides,
`gamma`, each challenge a call of `pi` on the transcript so far), commits the masked key vector, reads `delta` and
opens both commitments. The honest prover's world (`zkReal`) makes at most `n` attempts and gives up an attempt when a
predicate of section 4.1 fails; the simulator (`zkSim`) is given the public side alone and programs `pi`. The one
hypothesis on the witness is that it is an accepting execution, `FsSecret.Accepts`: at every walk, the walk's record
is the prover's record of a program whose plain verifier walk accepts the hidden values read, the auxiliary values its
products and inverses. `FsSecret.valid_of_accepts` derives the relation `FsSecret.Valid` (the record holds at the
padded scalars' values) from it, by `record_holds` and the pull-back invariant `affOf_node_eval`. For a distinguisher of `Q_D` calls of `pi` and `pi^-1` and attempts of at most `A`
calls, the two worlds are within

    zkModeBound Q n = (Q + n 2^35)^2 / 2^508 + 2n (Q + n 2^36) / 2^188 + n / 2^192,    Q = n A + Q_D,

axioms `propext`, `Classical.choice` and `Quot.sound` only, and no hypothesis of Lemma Z: Lemma Z is proved inside
the zk proof's multi-opening environment (`LeanPcs.Zk.envZeroKnowledge`, at most `2n` commitments). The proof covers
Lemmas Z, E (the ranks 6 and 9 at the OOD and claim weights), S (the outer proof, `1/2^192` an attempt, each round's
mask drawn as the round is read), Rec, P (each padded scalar's key fresh at its read) and the rejection (section 4.1:
the real and the simulated attempts give up on the same public predicates).

The model is tied to the Rust by extraction: Charon and Aeneas extract the Rust (the extraction pins this branch's
code) and Lean proves the extracted functions the model's:

- the recorder (`record.rs`): each operation, and the walk's record as the extracted recorder's run;
- the outer proof's verifier (`spartan.rs`, `outer.rs`): `alpha != 0` at its draw, Lemma S's predicate on `e_1, e_2`,
  the mask's and the rows' claims, the key vector's layout and the auxiliary values' reads;
- the hiding checks (`lean_vm_zk`): `masks_full_rank` decides the rank, `masks_hide` is the model's rank conditions
  on the stack's three weights and the key's two, and `ood_mask_weights` and `claim_mask_weights` are the model's
  weights on the mask words;
- the prover's padding (`Pads::pad`): the hidden scalars are the model's `v + k`, every key used once;
- leanPCS's term weights (`whir/terms.rs`): `prepare_on`, `products`, `value` and the sequential twins
  `ring_sums_seq`, `eq_table_seq`, `evaluate_lanes_seq` and `apply_seq` give the stack claim's weight.

Still modelled (the branch's `ZkMode/README.md`):

- the parallel functions equal their sequential twins: `EqTableTwin`, `EvaluateLanesTwin` and `RingSumsTwin`, named
  hypotheses; evidence is Rust tests, fixed cases and seeded random sizes on each side of the parallel thresholds, and
  a differential check against the extracted twins; no bounded model check, as Kani models neither the thread pool nor the field's
  carry-less multiplication intrinsics;
- Keccak: `ood_points`, the transcript's sponge and the seed's stream (`ZkStream`), taken as the model's `pi` (the
  random permutation) and as uniform, independent words;
- the field arithmetic: `E`'s and `K`'s operations are the statement's by definition, pending a proof of the field's
  products;
- the recorder's thread-local wrappers and operator impls, one call each into the extracted methods (a thread-local is
  outside Aeneas's subset);
- the extraction itself: Charon and Aeneas, trusted; checked differentially (the Rust's test vectors run through the
  extracted functions, 151 vectors agree), not proved.

The other assumptions are the call bounds `A` and `Q_D`. The proof is on upstream's `lean-pcs-security` proof tree
(`15b58dda6`), not on the draft's head, so it re-checks once `lean-pcs-security` moves onto the draft's head. Its
statement is not in this branch: the attempt's predicates are ranks of `K`-matrices and its sums are Mathlib's, while
`formal/Security` admits only Lean's core and `Spec`.

**The simulator.** Given the statement and the shape, it:

1. samples every challenge;
2. samples every hidden scalar and auxiliary value uniformly (Lemma P);
3. samples `T` and the stack's two OOD answers uniformly (Lemma E);
4. runs leanPCS's simulator for the stack opening on the claim `(W, T)` (Lemma Z);
5. samples the outer proof's messages as in Lemma S, and derives the key claim's value as the verifier does;
6. samples the key commitment's OOD answers uniformly (Lemma E) and runs leanPCS's simulator for the key opening.

**The hybrids.** Their distances add:

- `epsilon_Z`, once per opening: `zeroKnowledgeBound Q`, Lemma Z's Lean bound in the random-permutation model;
- `1 / |E|` for Lemma S: `c`'s distance from uniform, its conditions being checked;
- zero for Lemmas P and E, on the accepted transcripts.

The distance is `epsilon_S + epsilon_K + 2^-192`, `epsilon_S` and `epsilon_K` the stack's and the keys' openings'.
There is no `delta` term: the rank conditions are part of acceptance (section 4.1).

### 4.1 Rejected challenges: public rejection sampling

The rank conditions of Lemma E and the conditions of Lemma S are functions of public values alone: the roots' OOD
points, the mask's place, the mask claim's point and batching power, `alpha` and `r`.

- **Verifier.** After drawing the challenges, it checks them and rejects the proof if one fails:
  - the stack's `9 x 16` `K`-matrix (the two OOD weights and `lambda^J eq(p, .)` on the mask words) has rank 9;
  - the key commitment's `6 x 16` matrix (its two OOD weights) has rank 6;
  - `alpha != 0`, as soon as `alpha` is drawn, before the outer proof's rounds;
  - `e_1 != 0`, `e_2 != 0` and `e_1 != e_2`, `e_i` the dummy rows' weights `eq(r, row)` (`challenges_hide`).
- **Prover.** It checks the same predicates and, on a failure, proves again from the stream's next words, at most
  `MAX_ZK_ATTEMPTS = 8` times, as in trilitech section 4.9. The OOD ranks are known at commit time, the claim
  weight's after `lambda`, `alpha != 0` at its draw, the dummy rows' weights after the rounds. An attempt fails with probability about `2^-58`, so the
  expected number of attempts is `1 + 2^-58`.
- **Zero knowledge.** The real and the simulated views are conditioned on the same public event: the simulator
  rejects as the verifier does, so `delta` drops out of the bound. No random-oracle query repeats across attempts,
  since each attempt's roots hash fresh seeds.
- **Why `alpha` at its draw.** With `alpha = 0` the rounds carry the rows' shares unmasked. Checked after the rounds,
  an attempt given up on `alpha = 0` had already absorbed them into its sponge. Checked at the draw, the prover gives
  up and the verifier rejects before any round, so a given-up attempt absorbs only public values and padded scalars,
  and the model's attempts give up at the same point. Accepted proofs are the same either way (`identical_proofs`).
- **Soundness.** Unaffected: the verifier only adds rejections, and any prover may re-randomize anyway.
- **Cost.** The verifier computes five rows of 16 weights (each `eq(z, at + j)` is one high-variable product times
  `eq_kernel` of four variables), and eliminates a `9 x 16` and a `6 x 16` matrix over `K`. Measured in section 5.

### 4.2 What is not established

- **Lemma Z: the proof is on an older specification.** The theorems are about the Lean specification at `15b58dda6`. The
  draft's `72bc6402f` refactors it (`Spec/Schemes/LeanPcsProver.lean`, `Spec/Schemes/LeanPcsVerifier.lean`: each level's
  state split into `WhirState` and `Folded`, the mask sum and `epsilon` sent before each level) with the proof bytes
  unchanged. `lean-pcs-security`'s proof tree is not yet on it. This branch holds the weighted statement on the draft's
  specification: the opening (`formal/Spec/Schemes/LeanPcsWeighted.lean`) and `LeanPcs.WeightedZeroKnowledge`
  (`formal/Security/LeanPcsWeightedZeroKnowledge.lean`), with the honest prover's coins, `proverFuel` and
  `zeroKnowledgeBound` copied unchanged from `lean-pcs-security`'s statement files. The proof,
  `LeanPcs.Zk.weightedZeroKnowledge_holds`, is on the fork branch zk-mode-proofs of BermudaBay/leanVM, head 36371ac92,
  against `15b58dda6`. It will be checked again against this statement once `lean-pcs-security` moves onto the draft's
  head. The draft's head `ae4399b15` changes the specification's protocol: SHAKE256-320 digests (`Digest320`) for the
  Merkle tree, the claim seed and the OOD points, a root sent as two scalars, and a grind before each fold challenge and
  `gamma*`. The weighted Lean proofs on zk-mode-proofs (head 36371ac92) target the previous draft and no longer match
  this specification; `proverFuel` and `zeroKnowledgeBound` are the previous draft's too.
- **Lemma Z: the specification, not the code.** That the Rust computes the specification is not proved. For
  weighted openings it is checked by reading only: `weighted_seed` against `weightedBytes`, the three claims against
  `weightedClaims` (`formal/Spec/Schemes/LeanPcsWeighted.lean`). The specification takes `W` as a
  table, so the verifier's `weight` callback must be its multilinear extension, which the Rust leaves to the caller.
  The terms opening is covered through its byte-identical proof (`terms_open_as_their_dense_weight`), a test. Each
  theorem covers one opening of one fresh commitment.
- **Lemmas E, Rec and S, the composition.** Proved of the Lean model of the zk mode (`ZkMode.zeroKnowledge_holds`,
  section 4), on `lean-pcs-security`'s tree, not on the draft's head. The model is tied to the Rust by Aeneas
  extraction, except for the still-modelled items of section 4. The statement is not in this branch.

## 5. Cost model

The zk verifier does the plain verifier's work over `Sym`, plus:

- the pull-back of the row claim, one pass over the record's graph;
- the outer proof, which is small;
- two leanPCS openings. leanPCS costs +18 % to +49 % native verify over the plain PCS (the draft's tables). The key
  opening is a second, smaller WHIR.

On trilitech's line, zk native verification cost 1.9x to 2.5x plain. A recursive verifier's cost is linear in Keccak
permutations and `E` multiplications, so the zk verifier's operation counts below are its cost model.

Measured on this branch (main `029b584a0`, leanPCS at `ae4399b15`): the `chain` fixture at 131,072 steps, `log_mem` 22,
`stack_log` 27, rate 1/16, 16 threads (`parallel::set_num_threads(16)`, 16 cores without SMT), AMD EPYC 9454P with
`target-cpu=native`, `cargo +stable` release, under the host's heavy-job lock. Times are medians: 7 proofs, 101
verifications of one proof. Peak RSS is the process's. Other light jobs ran (load up to 8.7 on 16 cores).

| | plain | zk | ratio |
|---|---:|---:|---:|
| native verify | 4.72 ms | 10.83 ms | 2.29 |
| proof bytes (walk, stack, keys) | 198,152 | 379,808 (69,432, 214,472, 95,888) | 1.92 |
| prove | 6.45 s | 13.05 s | 2.02 |
| prover peak RSS | 9.8 GB | 28.0 GB | 2.9 |

The 160-bit leanPCS makes the two openings larger (stack 148,344 to 214,472 bytes, keys 65,680 to 95,888: 40-byte
digests and the 160-bit parameters) and adds their grinds to the prover; the walk grows by 32 bytes, its two roots sent as two
scalars each. The plain proof is unchanged. On the previous draft (`72bc6402f`, main `1dc254984`) the same method read
283,440 proof bytes, 11.97 s to prove and 10.07 ms to verify, and the operation counts below; they were not counted
again on this draft.

| on the previous draft | plain | zk | ratio |
|---|---:|---:|---:|
| verifier Keccak permutations | 4,082 | 5,966 | 1.46 |
| verifier `E` multiplications | 80,111 | 139,831 | 1.75 |

On the previous draft, the public hiding checks (section 4.1) cost the zk verifier 225 `E` multiplications, 987 `K`
multiplications and 86 Keccak permutations (recomputing the four OOD points), about 53 us of the 10.07 ms: without them
it does 139,606 `E` multiplications and 5,880 permutations, in about 10.02 ms. Lemma S's check adds two `eq` products
over the outer proof's 10 variables, about 20 `E` multiplications, in both counts.

The record has 2,291 hidden scalars, 536 auxiliary values and 578 rows. Most of the zk prover's extra time is leanPCS's:
its commitment encodes every lane of the whole `2^27`-word stack at rate 1/16 (the plain PCS encodes only the lanes that
hold data), and its code switches. With the dense weight the zk prover took 20.9 s and 41.5 GB on main `bc52cb9`
(the draft at `bc46fecb2`); on main `114ddac89` this table read 9.7 s / 12.8 s to prove.

## References

- [ZOOK] Zero-Knowledge IOPPs for Constrained Interleaved Codes, ePrint 2026/391; reference implementation
  `WizardOfMenlo/zo0k`.
- [leanPCS draft] han0110, the draft leanPCS implementation, branch `lean-pcs`, head `ae4399b15`.
- leanPCS zero knowledge in Lean: branch `lean-pcs-security`, head `15b58dda6`; its weighted extension and
  the zk mode's zero knowledge, fork branch zk-mode-proofs of BermudaBay/leanVM, head 36371ac92; this branch
  holds the weighted statement.
- [DHRR26] VEIL, the zero-knowledge compiler of a padded transcript, as cited by trilitech's `doc/zk-mode.md`.
- [XZZPS19] Libra: succinct zero-knowledge proofs with optimal prover computation (masked sumcheck).
- [Set20] Spartan.
- trilitech zk mode: `trilitech/leanVM` branch `zk-mode`, `doc/zk-mode.md`, Arthur Breitman, MIT/Apache-2.0. Sections
  2.1, 2.3, 2.4 and 2.6 of this note port its sections 3.1, 3.2, 4.2 to 4.5 and 4.9.
- leanPCS EIP draft, `soispoke/leanPCS` branch `eip-field-192`: the claim format and the evaluation-masking rule.
