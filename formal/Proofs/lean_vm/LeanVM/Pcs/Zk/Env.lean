module

public import LeanVM.Pcs.Zk.Simulator

/-!
# Openings inside an environment

The game of Lemma Z for a whole zk-mode proof: one distinguisher, one random permutation, any number
of leanPCS commitments and openings in any order. A zk proof commits the stack, then the key vector,
runs the walk (its Fiat–Shamir challenges are calls of `π`), opens the stack on a weight whose
binding is a challenge of the walk, runs more of the walk, and opens the key vector
(`doc/zk-mode-192.md` §2.2–2.8): an `EnvComp` with two `commit` and two `prove` calls.

* `EnvComp`: a computation that asks coins, `π` and `π⁻¹` (`base`), commitments to words of its
  choice (`commit`, answered by a handle's commitment), and one opening of a committed handle on a
  point or a weight (`prove`).
* `realEnv`: the honest prover answers `commit` and `prove` over the model's `π`, with fresh coins.
* `idealEnv`: `zkSimulator`'s steps answer everything on one shared state: `π` and `π⁻¹`, the root
  of each commitment (its lazy tree of level `0` kept with the handle), and each opening, from the
  claim alone (the shape, the commitment and the claim's value).
* `EnvZeroKnowledge`: the two worlds' probabilities of `true` are within `envZeroKnowledgeBound Q k`
  for an environment of at most `Q` calls of `π` and `π⁻¹` and at most `k` commitments.

A handle opens at most once (a second `prove` of it answers none on both sides): one opening of one
fresh commitment per handle, the case `zeroKnowledge_holds` covers, now several on one permutation.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The environment -/

/-- **A call of an environment**: one of the model's, a commitment to words, or the opening of the
commitment of handle `handle` (the `handle`-th `commit`) at a point or on a weight. -/
inductive EnvQuery where
  | base (q : Rpm.Query)
  | commit (shape : Shape) (words : Vector K (2 ^ shape.n))
  | prove (handle : Nat) (n : Nat) (ask : Ask n)

/-- The answers: the model's, the commitment (none at an invalid shape), the proof. -/
@[reducible] def EnvQuery.Answer : EnvQuery → Type
  | .base q => q.Answer
  | .commit _ _ => Option Commitment
  | .prove _ _ _ => Option Proof

/-- **An environment**: a computation asking the model's calls, commitments and openings. -/
abbrev EnvComp := Rpm.Free EnvQuery EnvQuery.Answer

/-- A call of `π` or `π⁻¹` costs one. -/
def EnvQuery.callCost : EnvQuery → Nat
  | .base q => Rpm.permutationCallCost q
  | _ => 0

/-- A commitment costs one. -/
def EnvQuery.commitCost : EnvQuery → Nat
  | .commit _ _ => 1
  | _ => 0

/-- At most `Q` calls of `π` and `π⁻¹` on every path, the honest prover's not counted. -/
def EnvComp.CallsAtMost {α : Type} (env : EnvComp α) (Q : Nat) : Prop :=
  env.QueryCostAtMost EnvQuery.callCost Q

/-- At most `k` commitments on every path. -/
def EnvComp.CommitsAtMost {α : Type} (env : EnvComp α) (k : Nat) : Prop :=
  env.QueryCostAtMost EnvQuery.commitCost k

/-! ## The real world -/

/-- A handle of the honest prover: its committed words while unopened. -/
abbrev RealHandle : Type := Option ((shape : Shape) × LeanPcs.Prover.Committed shape)

section With

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)
  (lift : ∀ {α : Type}, Rpm.Comp α → m α)

/-- **The honest prover's answers, its hash and permutation given**, in any monad: a commitment
with fresh coins at a valid shape (`Prover.commitWithHash`), the opening of an unopened handle with
fresh coins (`Prover.proveWithHash`), which closes the handle. -/
def realAnswerWith : (q : EnvQuery) → StateT (List RealHandle) m q.Answer
  | .base q => StateT.lift (lift (Rpm.Free.ask q))
  | .commit shape words => fun handles ↦
    if shape.Valid then do
      let randomness ← lift (Rpm.liftCoins (sampleCommitRandomness shape))
      match ← LeanPcs.Prover.commitWithHash H F shape words randomness with
      | none => pure (none, handles ++ [none])
      | some committed => pure (some committed.commitment, handles ++ [some ⟨shape, committed⟩])
    else pure (none, handles ++ [none])
  | .prove handle n ask => fun handles ↦
    match handles[handle]? with
    | some (some ⟨shape, committed⟩) =>
      if h : n = shape.n then do
        let coins ← lift (Rpm.liftCoins (sampleProveRandomness shape))
        let proof ← LeanPcs.Prover.proveWithHash H F committed (h ▸ ask) coins proverFuel
        pure (proof, handles.set handle none)
      else pure (none, handles)
    | _ => pure (none, handles)

/-- The real world of an environment, its hash and permutation given. -/
def realEnvWith (env : EnvComp Bool) : m Bool :=
  (env.interp (realAnswerWith H F lift)).run' []

end With

/-- **The real world of an environment**: the honest prover with Keccak-256 over the model's `π`,
over the lazily sampled permutation. -/
abbrev realEnv (env : EnvComp Bool) : Rpm.Comp Bool :=
  realEnvWith (keccak256With Rpm.queryPermutation) Rpm.queryPermutation (fun c ↦ c) env

/-! ## The ideal world -/

/-- A handle of the simulator, while unopened: the shape, the words (for the claim's value only),
the commitment, and the levels of its lazy tree of level `0`. -/
structure IdealEntry where
  shape : Shape
  words : Vector K (2 ^ shape.n)
  commitment : Commitment
  levels : Array (Array Digest256)

/-- **`zkSimulator`'s answers on one shared state**: a call of the model as `zkSimulator.handle`; a
commitment as `zkSimulator.commit`, its out-of-domain values from the words at the points the root
fixes over the simulator's `π`, the tree's levels kept with the handle (the state's own left as
they were); an opening as
`zkSimulator`'s on the claim, from the handle's levels, which closes the handle. -/
noncomputable def idealAnswer :
    (q : EnvQuery) → StateT (SimWorld × List (Option IdealEntry)) Rpm.Coins q.Answer
  | .base q => fun s ↦ (fun r ↦ (r.1, (r.2, s.2))) <$> zkSimulator.handle q s.1
  | .commit shape words => fun s ↦
    if shape.Valid then do
      let r ← zkSimulator.commit s.1 shape
      let o ← (oodPointsWith zkSimulator.permutation shape r.1).run r.2
      let table := words.toList.map ofK
      let commitment : Commitment :=
        ⟨r.1, (multilinearEval table o.1.1, multilinearEval table o.1.2)⟩
      pure (some commitment, ({ o.2 with firstLevels := s.1.firstLevels },
        s.2 ++ [some ⟨shape, words, commitment, r.2.firstLevels⟩]))
    else pure (none, (s.1, s.2 ++ [none]))
  | .prove handle n ask => fun s ↦
    match s.2[handle]? with
    | some (some e) =>
      if h : n = e.shape.n then do
        let r ← SimWorld.prove { s.1 with firstLevels := e.levels } e.shape e.commitment
          ⟨h ▸ ask, (h ▸ ask).valueOf e.words⟩
        pure (r.1, ({ r.2 with firstLevels := s.1.firstLevels }, s.2.set handle none))
      else pure (none, s)
    | _ => pure (none, s)

/-- **The ideal world of an environment**: every call answered by `zkSimulator`'s steps on one
state, from `SimWorld.start`. -/
noncomputable def idealEnv (env : EnvComp Bool) : Rpm.Coins Bool :=
  (env.interp idealAnswer).run' (SimWorld.start, [])

/-! ## The statement -/

/-- **The bound for `k` openings and `Q` calls**: each opening's Merkle-lazy and words' errors at
the calls of everything around it, the other openings' honest calls (`2^82` each, `HonestCalls`)
included, and one transfer for all the calls:
`k ((Q + k 2^82) + 2^52) / 2^128 + (Q + k 2^82)² / 2^508`. -/
def envZeroKnowledgeBound (Q k : Nat) : Rat :=
  k * (((Q : Rat) + k * 2 ^ 82 + 2 ^ 52) / 2 ^ 128) + ((Q : Rat) + k * 2 ^ 82) ^ 2 / 2 ^ 508

/-- **Lemma Z inside an environment**: for every environment of at most `Q` calls of `π` and `π⁻¹`
and at most `k` commitments, the real and ideal worlds output `true` with probabilities within
`envZeroKnowledgeBound Q k`, both ways. -/
def EnvZeroKnowledge : Prop :=
  ∀ (env : EnvComp Bool) (Q k : Nat), env.CallsAtMost Q → env.CommitsAtMost k →
    Rpm.Pr (Rpm.run (realEnv env)) (· = true) - Rpm.Pr (idealEnv env) (· = true) ≤
        envZeroKnowledgeBound Q k ∧
      Rpm.Pr (idealEnv env) (· = true) - Rpm.Pr (Rpm.run (realEnv env)) (· = true) ≤
        envZeroKnowledgeBound Q k

end LeanPcs.Zk

end
