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
the public side `Proto` alone and programs `π`. For a distinguisher of `Q_D` calls and attempts of
`A` calls, the two worlds are within

  `zkModeBound (n A + Q_D) n = (Q + n 2^35)^2 / 2^508 + 2 n (Q + n 2^36) / 2^188 + n / 2^192`,

`Q = n A + Q_D`: Lemma Z inside the environment (`envZeroKnowledge`, `2 n` commitments), then per
attempt (`attempt_close`, `Hybrid.lean`) the hybrids A (the key claim's value the verifier's,
completeness), B (the key's OOD answers, rank 6), S (the outer proof, `1/2^192`), P (the padded
scalars) and the joint step (the stack's OOD answers by rank 6 at its points, then `T` by rank 9 at
each walk). The one hypothesis on the witness is `FsSecret.RowsHold`.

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

## Padded scalars: `x + k` (Lemma P)

In characteristic two `+` is XOR. The prover's `ProverState::add_scalar`
(`crates/fiat_shamir_prover/src/transcript.rs:94-104`) sends a scalar while hiding as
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

## Still modelled

* The walk is a straight-line program over `Sym` (`Rec.Instr`): the Rust's generic code sees a value
  only through `Value`, which has no comparison; this is read off the code, not extracted.
* `Rec.lean` transcribes `record.rs` by hand; `Run.record` is its pull-back, cross-checked on one run.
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
  last. The model's Lemmas are stated at fixed challenges, so this is their adaptive form, not
  proved here.
* The seed's stream (`ZkStream`, Keccak in counter mode) is uniform and independent
  (`LeanPcs.uniformWord`, `uniformElement`).
* `Run.stackWeight` is abstract (the stack claim's weight); `Secret.values` is a function of the
  stack mask, what the reductions compute is not modelled.
* `FsSecret.RowsHold` (the plain walk's completeness). Giving up adds no `δ`: the predicates are
  public, the simulator checks the same. `δ` bounds how often an attempt gives up
  (`pr_not_good_le`, `retry_terminates`), for uniform challenges.
* The attempts' calls `A`: a hypothesis on `attempt` (`hA`), the walk's and the stages' calls of `π`.
* Not cross-checked: the stack's three revealed values (the plain stack is not reachable from a
  test); the hidden scalars' values only through the rows, which are the verifier's checks on them.
