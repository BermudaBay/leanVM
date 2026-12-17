module

public import Security.LeanPcsZeroKnowledge
public import Spec.Schemes.LeanPcsWeighted

/-!
# leanPCS: zero knowledge of an opening on a public weight

`LeanPcs.ZeroKnowledge` (`LeanPcsZeroKnowledge.lean`) for the honest opening on a public weight
(`Prover.proveWeighted`, `Spec/Schemes/LeanPcsWeighted.lean`) in the place of the opening at a
point, `LeanPcs.WeightedZeroKnowledge`.

A distinguisher chooses a shape and `2^n` words, sees the honest commitment to them, chooses a
weight `W` of `2^n` entries of `E` and 32 bytes `binding`, sees the honest weighted opening, and
outputs a bit; it queries `π` and `π⁻¹` throughout. In the ideal world the simulator is given the
shape, the commitment's two values and the weighted claim: `W`, `binding` and `⟨W, words⟩`, which
the words fix. The bound is `zeroKnowledgeBound`. The statement covers one opening of a
commitment.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The distinguisher -/

/-- **A distinguisher's choice**: a shape and the words; from the commitment, the weight with its
binding and how to decide from the opening, `none` when the honest prover made no proof. -/
structure WeightedZeroKnowledgeChoice where
  shape : Shape
  words : Vector K (2 ^ shape.n)
  chooseWeight : Commitment →
    Rpm.Comp ((Vector E (2 ^ shape.n) × Vector UInt8 32) × (Option Proof → Rpm.Comp Bool))

/-- A distinguisher in the random-permutation model: a computation of the model that outputs its
choice. -/
abbrev WeightedZeroKnowledgeDistinguisher : Type := Rpm.Comp WeightedZeroKnowledgeChoice

/-- **The distinguisher makes at most `Q` calls of `π` and `π⁻¹` on every path**, over its three
phases together. -/
def WeightedZeroKnowledgeDistinguisher.CallsAtMost
    (distinguisher : WeightedZeroKnowledgeDistinguisher) (Q : Nat) : Prop :=
  distinguisher.QueryCostWithin Rpm.permutationCallCost Q fun choice rest ↦
    ∀ commitment, (choice.chooseWeight commitment).QueryCostWithin Rpm.permutationCallCost rest
      fun (_, decide) left ↦ ∀ proof, (decide proof).QueryCostAtMost Rpm.permutationCallCost left

/-! ## The real world -/

/-- **The real world**: `realWorld` with the honest weighted opening of the distinguisher's weight
and binding. False for an invalid shape. -/
def weightedRealWorld (distinguisher : WeightedZeroKnowledgeDistinguisher) : Rpm.Comp Bool := do
  let choice ← distinguisher
  if choice.shape.Valid then
    let randomness ← Rpm.liftCoins (sampleCommitRandomness choice.shape)
    match ← Prover.commit Rpm.queryPermutation choice.shape choice.words randomness with
    | none => pure false
    | some committed =>
      let ((weight, binding), decide) ← choice.chooseWeight committed.commitment
      let coins ← Rpm.liftCoins (sampleProveRandomness choice.shape)
      decide (← Prover.proveWeighted Rpm.queryPermutation committed weight binding coins
        proverFuel)
  else
    pure false

/-! ## The ideal world -/

/-- **A simulator**, as `Simulator`, whose `prove` makes the opening proof of a weighted claim on a
commitment. It never sees the words. -/
structure WeightedSimulator where
  State : Type
  start : State
  answer : State → Rpm.PermutationQuery → Rpm.Coins (KeccakState × State)
  commit : State → Shape → Rpm.Coins (Digest256 × State)
  prove : State → (shape : Shape) → Commitment → WeightedClaim shape.n →
    Rpm.Coins (Option Proof × State)

/-- The ideal world's queries: a coin flipped, a call of `π` or `π⁻¹` answered by the simulator. -/
def WeightedSimulator.handle (simulator : WeightedSimulator) :
    (q : Rpm.Query) → StateT simulator.State Rpm.Coins q.Answer
  | .coin n => StateT.lift (Rpm.coin n)
  | .permutation q => fun state ↦ simulator.answer state q

/-- `π` as the simulator answers it. -/
def WeightedSimulator.permutation (simulator : WeightedSimulator) (x : KeccakState) :
    StateT simulator.State Rpm.Coins KeccakState :=
  fun state ↦ simulator.answer state (.forward x)

/-- **The ideal world**: `idealWorld` with the simulator's proof of the weighted claim of the
distinguisher's weight and binding, its value `⟨W, words⟩`. False for an invalid shape. -/
def weightedIdealWorld (simulator : WeightedSimulator)
    (distinguisher : WeightedZeroKnowledgeDistinguisher) : Rpm.Coins Bool :=
  let run : StateT simulator.State Rpm.Coins Bool := do
    let choice ← distinguisher.interp simulator.handle
    if choice.shape.Valid then
      let root ← fun state ↦ simulator.commit state choice.shape
      let oodPoints ← oodPointsWith simulator.permutation choice.shape root
      let table := choice.words.toList.map ofK
      let commitment : Commitment :=
        ⟨root, (multilinearEval table oodPoints.1, multilinearEval table oodPoints.2)⟩
      let ((weight, binding), decide) ← (choice.chooseWeight commitment).interp simulator.handle
      let claim : WeightedClaim choice.shape.n := ⟨weight, binding, dot weight.toList table⟩
      let proof ← fun state ↦ simulator.prove state choice.shape commitment claim
      (decide proof).interp simulator.handle
    else
      pure false
  run.run' simulator.start

/-! ## Zero knowledge -/

/-- **Zero knowledge of the weighted opening in the random-permutation model**, for the simulator
`simulator`: for a distinguisher of at most `Q` calls of `π` and `π⁻¹` on every path, the
probabilities that it outputs `true` in the real world, against the lazily sampled permutation, and
in the ideal world differ by at most `zeroKnowledgeBound Q`. -/
def WeightedZeroKnowledge (simulator : WeightedSimulator) : Prop :=
  ∀ (distinguisher : WeightedZeroKnowledgeDistinguisher) (Q : Nat),
    distinguisher.CallsAtMost Q →
    Rpm.Pr (Rpm.run (weightedRealWorld distinguisher)) (· = true) -
        Rpm.Pr (weightedIdealWorld simulator distinguisher) (· = true) ≤ zeroKnowledgeBound Q ∧
      Rpm.Pr (weightedIdealWorld simulator distinguisher) (· = true) -
        Rpm.Pr (Rpm.run (weightedRealWorld distinguisher)) (· = true) ≤ zeroKnowledgeBound Q

end LeanPcs

end
