# zk mode: the model and the Rust

`zeroKnowledge_holds` (`Reject.lean`, over `Compose.lean`) is proved of a model of the review
branch's Rust (`zk-mode-114ddac`, 1bdcfd3). This note says what ties the model to the Rust and what stays
modelled. Paths below are the review branch's.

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
* Public-coin challenges: the hybrids fix the challenges (`Run`); Fiat-Shamir is not modelled.
* The seed's stream (`ZkStream`, Keccak in counter mode) is uniform and independent
  (`LeanPcs.uniformWord`, `uniformElement`).
* `Run.stackWeight` is abstract (the stack claim's weight); `Secret.values` is a function of the
  stack mask, what the reductions compute is not modelled.
* The openings (`Opening.Zk`, Lemma Z) and `Secret.RowsHold` (the plain walk's completeness). With
  rejection (`zeroKnowledge_holds`) no `δ` enters; it does in `zeroKnowledge_of_bad_le`.
* Not cross-checked: the stack's three revealed values (the plain stack is not reachable from a
  test); the hidden scalars' values only through the rows, which are the verifier's checks on them.
