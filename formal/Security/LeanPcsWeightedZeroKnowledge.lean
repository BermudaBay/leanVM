module

public import Security.Probability
public import Spec.Schemes.LeanPcsWeighted

/-!
# leanPCS: zero knowledge of an opening on a public weight

Upstream's `LeanPcs.ZeroKnowledge` (`LeanPcsZeroKnowledge.lean` on branch `lean-pcs-security`) for
the honest opening on a public weight (`Prover.proveWeighted`, `Spec/Schemes/LeanPcsWeighted.lean`)
in the place of the opening at a point, `LeanPcs.WeightedZeroKnowledge`.

A distinguisher chooses a shape and `2^n` words, sees the honest commitment to them, chooses a
weight `W` of `2^n` entries of `E` and 32 bytes `binding`, sees the honest weighted opening, and
outputs a bit; it queries `π` and `π⁻¹` throughout. In the ideal world the simulator is given the
shape, the commitment's two values and the weighted claim: `W`, `binding` and `⟨W, words⟩`, which
the words fix. The bound is `zeroKnowledgeBound`. The statement covers one opening of a
commitment.
The honest prover's coins, `proverFuel` and `zeroKnowledgeBound` are `lean-pcs-security`'s
(`LeanPcsCompleteness.lean`, `LeanPcsZeroKnowledge.lean`), copied unchanged since that branch is not
yet on this specification; they go back to its files when it is. The statement is proved,
`LeanPcs.Zk.weightedZeroKnowledge_holds`, on the fork branch zk-mode-proofs of
BermudaBay/leanVM (head 36371ac92) against the previous draft, the specification at
`lean-pcs-security`'s `15b58dda6`: Keccak-256 digests, a root of 32 bytes and no grind before a fold
or `γ*`. It does not match this 160-bit specification (SHAKE256-320 digests, roots of two scalars,
a grind before each challenge of a level), nor `proverFuel` and `zeroKnowledgeBound`, which are
that draft's; the proof is checked again here once `lean-pcs-security` is on this specification.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The honest prover's coins -/

/-- A uniform word of `K`, from one coin with `2^64` answers. -/
def uniformWord : Rpm.Coins K := (fun i ↦ K.ofBits i.val) <$> Rpm.coin (2 ^ 64 - 1)

/-- `count` draws, in order. -/
def draws {A : Type} (count : Nat) (draw : Rpm.Coins A) : Rpm.Coins (List A) :=
  (List.replicate count draw).mapM id

/-- A uniform element `c_0 + c_1 y + c_2 y²` of `E`, its three words drawn in order. -/
def uniformElement : Rpm.Coins E := do
  let c0 ← uniformWord
  let c1 ← uniformWord
  let c2 ← uniformWord
  return E.ofLimbs c0 c1 c2

/-- **The seeds and the mask coefficients of a level**, uniform and independent: for each seed index
from `0` to `ω_i`, one cell for each lane in increasing lane order, then `σ_0, ..., σ_(ℓ_i)`. -/
def sampleLaneRandomness {A : Type} (level : Level) (draw : Rpm.Coins A) :
    Rpm.Coins (Prover.LaneRandomness A) := do
  let cells ← draws level.seedLen (draws (2 ^ level.fold) draw)
  let sigma ← draws (level.fold + 1) (draws level.maskLen draw)
  let seeds := (List.range (2 ^ level.fold)).map fun u ↦ cells.filterMap (·[u]?)
  return ⟨seeds, sigma⟩

/-- **The coins of `commit`**, in `K`: the seeds and the mask coefficients of level `0`. With no
level the two lists are empty. -/
def sampleCommitRandomness (shape : Shape) : Rpm.Coins (Prover.LaneRandomness K) :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => sampleLaneRandomness first uniformWord
  | _ => pure ⟨[], []⟩

/-- **The coins of `prove`**, in `E`: for each code switch in order, the pad, the seeds and the mask
coefficients of the next level, and the mask lane `g` if the next level is the last. -/
def sampleProveRandomness (shape : Shape) : Rpm.Coins (List Prover.SwitchRandomness) :=
  let levels := (ladder shape.n shape.logInvRate).getD []
  (levels.zip levels.tail).zipIdx.mapM fun ((level, next), i) ↦ do
    let pad ← draws level.padLen uniformElement
    let nextRandomness ← sampleLaneRandomness next uniformElement
    let baseCaseMask ← if i + 2 = levels.length then draws next.laneLen uniformElement
      else pure []
    return ⟨pad, nextRandomness, baseCaseMask⟩

/-- **The nonce candidates of a grind**, as many as leanVM's honest prover tries. -/
def proverFuel : Nat := 2 ^ 25

/-- **The zero-knowledge bound** for `Q` calls of `π` and `π⁻¹`: `2^-128` for each call of the
distinguisher and each of the at most `2^52` calls of the honest prover, and `(Q + 2^82)² · 2^-508`
for building Keccak-256 and Keccak-f[1600] from one permutation:
`(Q + 2^52) / 2^128 + (Q + 2^82)² / 2^508`. -/
def zeroKnowledgeBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 52) / 2 ^ 128 + ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508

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

/-- **The real world**: upstream's `realWorld` with the honest weighted opening of the
distinguisher's weight and binding. False for an invalid shape. -/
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

/-- **A simulator**, as upstream's `Simulator`, whose `prove` makes the opening proof of a weighted
claim on a commitment. It never sees the words. -/
structure WeightedSimulator where
  State : Type
  start : State
  answer : State → Rpm.PermutationQuery → Rpm.Coins (KeccakState × State)
  commit : State → Shape → Rpm.Coins (Digest320 × State)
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

/-- **The ideal world**: upstream's `idealWorld` with the simulator's proof of the weighted claim of
the distinguisher's weight and binding, its value `⟨W, words⟩`. False for an invalid shape. -/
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
