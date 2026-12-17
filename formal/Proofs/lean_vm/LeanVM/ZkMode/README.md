# zk mode: the model and the Rust

`zeroKnowledge_holds` (`Hybrid.lean`) is proved of a model of the review branch's Rust
(`zk-mode-114ddac`, 1bdcfd3; the Fiat–Shamir order below against `zk-mode-1dc2549`). This note says
what ties the model to the Rust and what stays modelled. Paths below are the review branch's.

## The theorem

The zk proof is an environment of Lemma Z (`Fs.lean`): at most `n` attempts, each committing the
masked stack, reading the walk's, the outer proof's and `δ`'s challenges by calls of `π`
(`Proto.walk`, `Proto.outer`, `Proto.final`: any computations of the model), sending the padded
scalars and the outer proof, committing the masked key vector and opening both commitments; an
attempt gives up when a predicate of `Run.Good` fails. The simulator (`simAttempt`, `zkSim`) is given
the public side `Proto` alone and programs `π`. For a distinguisher of `Q_D` calls, the two worlds are
within

  `zkModeBound (n A + Q_D) n = (Q + n 2^35)^2 / 2^508 + 2 n (Q + n 2^36) / 2^188 + n / 2^192`,

`Q = n A + Q_D`, `A = p.attemptCalls = 2 n_S + walk + outer + 2 n_K + final` the calls of one attempt
(`attempt_calls`: the stack's and the key's OOD coordinates, the stages' calls, which `Proto` bounds;
commitments and openings are the environment's, counted by Lemma Z): Lemma Z inside the environment (`envZeroKnowledge`, `2 n` commitments), then per
attempt (`attempt_close`, `Hybrid.lean`) the hybrids A (the key claim's value the verifier's,
completeness), B (the key's OOD answers, rank 6), S (the outer proof, `1/2^192`), P (the padded
scalars) and the joint step (the stack's OOD answers by rank 6 at its points, then `T` by rank 9 at
each walk). The one hypothesis on the witness is its validity, `FsSecret.Valid`: the record holds
at the padded scalars' values at every walk the walk stage returns. (It replaced `RowsHold`, which
asked it of every `Walk`, a record `1 · 1 = 0` among them, and so held of no witness.)

## Lemma Rec, the prover's side (`Rec.lean`)

`crates/verifier/src/zk/record.rs` transcribed: `Sym` (`Const`/`Node`), `Node::Var`/`Node::Lin`,
`push`, `aux`, `hidden`, `require_eq`, `require_nonzero`, `Add`/`Mul` on `Sym`, `pull_back`. A walk
is a straight-line program (`Instr`) over the values it made.

* `run_shape`, `shape_eq`: an accepted walk's shape (nodes without constants, rows, auxiliary values,
  hidden reads) is `srun` of its program: no sent value, key, node value or `dry` enters it.
* `run_dry_isSome`: the dry walk accepts.
* `srun_counts`: the counts and rows' tags depend on the program's Const/Node tags alone, not on its
  challenges or public constants: the dry count over zeros is the proof's.
* `pull_keys`, `keys_eq`: the keys' weights in the pull-back are the shape's, no constant enters.
* `keyPlace_eq`: the key vector's layout and mask place are the counts'.
* `rows_hold` (validity): if the plain walk (`prun`, the verifier's code over the values) accepts the
  hidden scalars `x`, the prover's record of the same program, each sent as `x + k`, has every row
  holding at its node values (`run_inv`, step by step: `x + k + k = x`, a product's or inverse's row,
  `require_eq`'s row `(a + b) · 1 = 0`).

## Padded scalars: `x + k` (Lemma P)

In characteristic two `+` is XOR. The prover's `ProverState::add_scalar`
(`crates/fiat_shamir_prover/src/transcript.rs`, `Pads::pad`) sends a scalar while hiding as
`x ^ keys[next]` and advances `next` (`:97`, `:99`). Its keys (`set_keys`, `:48`) are the key
vector's hidden keys then its auxiliary keys (`crates/experimental_prover/lean_vm_core/src/zk.rs:263-266`),
the entries the key commitment holds in that order (`KeyVector::words`, `zk.rs:98-100`), each drawn
once from the stream (`KeyVector::draw`, `zk.rs:81-94`) between the stack mask and the key mask
(`zk.rs:239-241`). Hiding covers the reductions and `mu` (`zk.rs:267-276`), then the auxiliary values
(`zk.rs:316-327`); `assert_eq!(ps.keys_used(), pads.len())` (`zk.rs:328`): each key pads one scalar.

The verifier's `Transcript::next_value` (`crates/verifier/src/transcript.rs:162-168`) gives a hidden
read the next key index; `Sym::read` (`crates/verifier/src/value.rs:80-81`) makes it
`record::hidden(sent, key)` (`record.rs:239`), the node `sent + key_i` (a prover's value,
`record.rs:126`). An auxiliary value's sent value is read after the walk (`outer.rs:103-104`,
`set_aux_sent`, `record.rs:195`), the node `sent' + key'_j`; a prover's constant is its value plus
its key (`record.rs:150`).

So padded scalar `i` travels as `x_i + k_i`, `k_i` its own fresh key: the model's
`s.values mS + keys`, `keys ← uniformFn uniformElement r.padded`, `padded = hidden + aux`. At fixed
challenges `x_i` is the witness's and the stack mask's (`mu`, `zk.rs:274`), an auxiliary value a
product or inverse of node values, which are the `x`'s: no key enters it.

## The cross-check (`cli/ZkViewCheck.lean`, `scripts/zk-view/`)

A check of one run, not a proof, like nubia's `zk-spec-check`. `scripts/zk-view/run.sh <dump>`
copies the test-only `view_dump.rs` into a scratch worktree of the review branch, which proves one
program at a fixed seed and writes the seed's masks and keys, the record's sides as affine forms
(`pull_back`), the challenges and what the proof sends; `zk-view-check` builds the model's `Run` and
`Secret` from it and compares their definitions with the proof: the key vector's place, the rows at
the values (`Secret.RowsHold`), the padded scalars (`values + keys`), the key OOD answers
(`Run.keyOodOf` of `Run.keyWords`), the outer proof (`Secret.outer`), the key claim (`Run.keyClaimOf`
and `⟨Run.keyWeight, words⟩` against the verifier's value), and Lemma S's predicate.

## Extracted

* `record.rs` is no longer transcribed: Charon and Aeneas extract its recorder
  (`Extracted/Verifier`, `scripts/aeneas/extract.sh`, which `check-all.sh aeneas` reruns against the
  Rust it pins), and `Extracted/Rec.lean` proves each operation `Rec`'s when it returns (`push`, `aux`,
  `read_hidden`, `add`, `scale`, `mul`, `require_eq`, `require_nonzero`, `pull_back`), under
  `U32` bounds on the counts. The Rust is the review branch plus a refactor
  (`nubia/zk-mode-1dc2549-aeneas`): the recorder's operations as `Recorder` methods, `spartan.rs`
  and `outer.rs` in index loops (a loop's `?` as recursion, `rounds` and `read_aux`), `α ≠ 0`
  checked as it is drawn.
* `spartan.rs` is extracted too, and `Extracted/Spartan.lean` proves its verifier the model's:
  `eq_row` is `eqk`, `challenges_hide` Lemma S's predicate on `e₁, e₂`, `mask_weight`
  `Run.maskEntry`'s weights, `log_rows` the least `l ≥ 1` with `n ≤ 2^l`, and `verify`, when it
  accepts, checked `α ≠ 0` before the rounds and returns `Run.maskValue` (`verify_maskValue`) and
  the row claim `a + γ(b + γc)`. Modelled there, outside what the extraction covers: the transcript
  (`transcript.Transcript`: the scalars sent, the challenges drawn; the sponge is Keccak and the
  challenges are the model's `π` anyway), a grind of `grinding_bits = 0` bits (every `u64` degree
  gives 0, `(log2_ceil + 128) - 192` saturating), and `eq_kernel` as `eqk`'s table (its products go
  through `Scaled`, the field's table multiplication, `r` itself as `E`'s arithmetic is; `eq_kernel`'s
  while loops are extracted, `Extracted/EqKernel.lean`, `eq_kernel_ok`). `outer.rs`
  is extracted, and `Extracted/Outer.lean` proves `KeyShape`'s layout `Rec.entries`/`Run.keysAt`
  (`keys_at_refines`, `entries_refines`, `of_refines`), `row_claim` the model's row claim
  (`row_claim_refines`: weights `Run.rowEntry`, value `Run.rowValue`, for the `Run` whose rows are the
  record's as affine forms, `affOf` by `Rec.pull`, which is linear, `pull_add`/`pull_smul`), and
  `verify`'s mask placement `Run.maskEntry` (`mask_weights_refines`). Hypotheses there: the key
  nodes carry their variable's sent value and are in range (`SentBy`, from the walk), and
  the `Run`'s `rounds = log_rows(rows + 2)`. `Extracted/Verify.lean` proves `read_aux` sets each
  auxiliary value's node to the next sent value (`set_aux_sent_refines`, `read_aux_refines`,
  `readAux`) and composes `outer::verify` (`outer_verify_refines`): the shape checked, Lemma S's
  `α, e₁, e₂` conditions, the row claim `Run.rowEntry`/`Run.rowValue` and the mask claim
  `Run.maskEntry`/`Run.maskValue` on the transcript's challenges and the scalars after the auxiliary
  values, for any sent values the read record's key nodes carry (`SentBy`). `Extracted/Walk.lean`
  discharges `SentBy` from the whole walk (`outer_verify_walk`): the verifier's walk (`Rec.run`, keys
  absent) keeps each hidden node's constant its sent value and each auxiliary node at `aux[j].1`
  with constant `0` (`walkInv_run`), so after `read_aux` the key nodes carry `sentVar sH sent`
  (`sentBy_of_walkInv`). `read_aux` keeps every side's affine form (`affOf_readAux`: it changes only
  the key nodes' constants, which `affOf` reads without, `zeroVar`, and the key weights never read,
  `Rec.pull_keys`), so the `Run`'s record is given on the walk's record (`hrec` on `lift r`). What
  stays: the walk as `Rec.run` of the extracted recorder (`lift r`).
* `lean_vm_zk::masks_full_rank` (Lemma E's check, refactored into while loops and an explicit swap)
  is extracted (`Extracted/Zk`, the verifier crate opaque: `K`'s arithmetic and `E::limb` the
  statement's), and `Extracted/Masks.lean` proves it returns `true` exactly when
  `(maskMatrix m c 0).rank = 3r` on `r` weights of length `m` (`masks_full_rank_refines`): the
  elimination keeps `rank M = rank + rank(rows rank..)`, those rows zero before the column.
  `masks_hide` (on the stack's weights `[ood0, ood1, claim]` and the key's two, no clone) is
  extracted too, and `Extracted/Hide.lean` proves that on the model's weights on the mask words
  (`OnMask`, `HideWeights`) it accepts exactly when the stack's rank is 9 and `KeyGood` holds
  (`masks_hide_good`), i.e. `StackGood ∧ KeyGood` with the public rest (`masks_hide_iff_good`), and
  then Lemma E's uniformity of both commitments' revealed values (`masks_hide_uniform`); the prover's
  early check on the stack's OOD weights is `OodGood`'s rank (`masks_full_rank_ood`). `ood_mask_weights` and
  `claim_mask_weights` are extracted too (`eq_on_mask` and the scaling in while loops), and
  `Extracted/MaskWeights.lean` proves them the model's: each OOD answer's `oodWeight n z` on the mask
  words at an aligned `at` (`ood_mask_weights_refines`, `eq_on_mask_ok`), the claim's `scale · eq(p, j)`
  (`claim_mask_weights_refines`), `claimWeight`'s on the mask at `scale = λ^J`
  (`claim_mask_weights_onMask`). The statements hold for any points `ood_points` returns, of length `n`.
* The prover's pads (`Pads::pad`, `ProverState::add_scalar`'s hiding branch) are extracted
  (`Extracted/Pads`, `primitives` opaque: `F192` is `E`), and `Extracted/Pad.lean` proves that the
  hidden scalars sent in turn from the first key, every key used (`keys_used() == pads.len()`), are
  the model's `v + k` (`pads_refine`). Modelled: the prover's calls between `set_hiding(true)` and
  `set_hiding(false)` as one sequence (`padAll`). lean_pcs `terms.rs`: `Terms.lean` models a
  term opening's weight (`Term.weight`: a window's `scale · eq(point, i - offset)`, a ring's
  `Φ(eq(point, i - offset))`, `applyPhi` on the bits; `termsWeight`), and proves the stack claim's
  `claimWeight` a term weight (`claimWeight_terms`), its mask window `claim_mask_weights`' entries
  (`window_weight_mask`). The ring term's sums run in parallel (`ring_sums`, `parallel::map_reduce`);
  its sequential twin `ring_sums_seq` (while loops, a Rust test checks they agree) is extracted
  (`Extracted/Terms`, `primitives` opaque but `F64`) and proved the model's `ringSum`
  (`Extracted/RingSums.lean`, `ring_sums_seq_refines`). `products`, `prepare_on` (`prepare` on level
  0's fold and words) and `value` are extracted (while loops; `products` calls `apply`'s sequential
  twin `apply_seq`, which a Rust test checks; `eq_table`, the parallel `ring_sums` and
  `evaluate_lanes` opaque). `Extracted/Prepare.lean` proves `apply_seq` is `applyPhi`
  (`apply_seq_ok`), `value` the products' `prodValue` (`value_ok`), and `prepare_on`'s value the sum
  of the values of the blocks each `products` call appends (`prepare_on_value`, `Appends`).
  `Extracted/Products.lean` proves each arm's block (`appends_window`: the cell-wide window by
  `eqk_append` at the lane bits, the narrower one on its cell, whose alignment the Rust now asserts;
  `appends_ring`: `Φ(a b) = Σ_k bit_k(b) Φ(a unit_k)`, `bit_decomp`, `applyPhi_mul_bits`,
  `ring_math`), so `prepare_on`'s value is `Σ_(i<N) termsWeight(i) · word(i)` (`prepare_on_weight`),
  and the stack claim's value reveals `r.stackWeight` when the prover's terms are the `Run`'s
  (`prepare_on_stackWeight`). `eq_table` and `evaluate_lanes` have sequential twins `eq_table_seq`
  and `evaluate_lanes_seq` (extracted, `eq_table_seq_ok`, `evaluate_lanes_seq_ok`). The parallel
  functions are their twins by three named hypotheses (below).
* The stack claim's weight is its terms': the `Run` (and the `Walk`) carries its terms
  (`stackTerms : List Term`, `Terms.lean` below `Compose.lean`), `Run.stackWeight` is their
  `termsWeight`, and `Run.Matches.stackTerms` asks them the claim's (`claimTerms`: the plain claims'
  terms scaled by `λ^t`, the mask's window), so `r.stackWeight` is `claimWeight`
  (`Run.stackWeight_claim`). `stack_extracted` (`Extracted/Products.lean`) composes
  `hideWeights_of_extracted` (`HideWeights` from the extracted `ood_mask_weights` and
  `claim_mask_weights`), `masks_hide_iff_good` and `prepare_on_stackWeight`: when the prover's terms
  are the `Run`'s stack terms and the claim's, the extracted `masks_hide` is `StackGood ∧ KeyGood` with
  the public rest (`Run.Good`'s ranks, which `zeroKnowledge_holds`' attempts check) and `prepare_on`'s
  value reveals `r.stackWeight`.

## Hypotheses and scope

* `FsSecret.Valid` (the witness valid: the plain walk accepts it, see `Rec.rows_hold`); it follows
  from `Rec.rows_hold` once the pull-back's forms evaluate to the node values
  (`Recorder::pull_back`'s invariant, `Σ w_i v_i + c` kept, not proved here). `Secret.values` is a
  function of the stack mask. Giving up adds no `δ`: the predicates are public, the simulator checks
  the same. `δ` bounds how often an attempt gives up (`pr_not_good_le`, `retry_terminates`), for
  uniform challenges.
* The stages' calls and the key's largest variables are `Proto`'s fields (`walkCalls`, `outerCalls`,
  `finalCalls`, `keyVarsMax`, with their bounds): the stages are any computations of the model.
* The walk is a straight-line program over `Sym` (`Rec.Instr`): the Rust's generic code sees a value
  only through `Value`, which has no comparison; the walk is `Rec.run` of the extracted recorder.
* Not cross-checked: the stack's three revealed values (the plain stack is not reachable from a
  test); the hidden scalars' values only through the rows, which are the verifier's checks on them.

## Still modelled

* The parallel functions equal their sequential twins (each a Rust test): `EqTableTwin`,
  `EvaluateLanesTwin` (`eq_table_and_evaluate_lanes_are_the_sequential_twins`) and `RingSumsTwin`
  (`ring_sums_are_the_sequential_twin`).
* Keccak: `ood_points` (opaque, Keccak of the root), with the transcript's sponge and the seed's
  stream (`ZkStream`), taken as the model's `π` and as uniform, independent words
  (`LeanPcs.uniformWord`, `uniformElement`).
* The field arithmetic: `E`'s and `K`'s operations are the statement's by definition
  (`Extracted/*/FunsExternal.lean`).
* The thread-local wrappers and operator impls of the recorder, one call each into the extracted
  methods (a thread-local is outside Aeneas's subset).
* The extraction itself: Charon and Aeneas, trusted.
* The Fiat–Shamir order (`zk-mode-1dc2549`). The Rust absorbs every scalar it reads, the hidden
  ones as `x + k`, as it reads them (`Transcript::next_scalar`, `crates/verifier/src/transcript.rs:232`),
  between the walk's challenges, and the outer proof's challenges follow its messages: `τ`, the
  mask's sum, `α`, each round's polynomial then `r_i`, the sides, then `γ`
  (`crates/verifier/src/zk/spartan.rs:67-88`). The model reads the walk's challenges on the stack's
  commitment (`Proto.walk`), sends the padded scalars after it, and reads all of `τ, α, r, γ` in one
  stage on the sent scalars (`Proto.outer`), before the outer proof. The challenges see the sent
  scalars, as in the Rust, but not interleaved. Not modelled because each interleaving needs the
  hybrids per message, on a stage that sends and calls `π` in turn: Lemma P per scalar (its key is
  fresh) and Lemma S per round (each round's Libra mask is fresh, `libraMessages`), with the sides
  last. The adaptive forms are proved per message on a stage that reads messages between its
  challenges (`Adaptive.lean`): `padded_adaptive` (each `x(ctx) + k`, its key fresh) and
  `rounds_adaptive` (each round, its mask pair fresh, where `α ≠ 0`); `zeroKnowledge_holds` does
  not use them yet: its stages still read in the coarse order. Two steps remain to use them:
  (1) the prover's value of a hidden scalar as a function of the walk's context, not of the finished
  walk (`FsSecret.values`), and the walk stage an `MComp`; (2) for the rounds, the Libra mask drawn
  whole before the mask sum must be drawn a pair per round (a lazy-sampling exchange past the
  stage's calls, after hybrid B leaves the mask only in the messages; the mask sum is uniform by
  `g_c`). `α ≠ 0` is known before the rounds are absorbed, as `rounds_adaptive`'s `ReadsOn` asks:
  the Rust's verifier rejects, and its prover gives up the attempt, as `α` is drawn
  (`verify_refines`: an accepted proof has `α ≠ 0` before the rounds are read), and
  `challenges_hide` checks `e₁, e₂` after them (`challenges_hide_refines`).
