module

public import Spec.Schemes.LeanPcsProver

/-!
# leanPCS: openings on a public weight

An opening of `⟨W, words⟩ = Σ_t W[t] word_t` for a public weight `W` of `2^n` entries of `E`, in
the place of the value of `f` at a point (`Spec/Schemes/LeanPcsVerifier.lean`,
`Spec/Schemes/LeanPcsProver.lean`). It is the point opening with two changes:

* **The weight.** The claim's weight on the words is `W`, not `eq(point, ·)`: the prover batches
  `W` with the two out-of-domain weights (`Prover.initialWeightsWith`), and the verifier reads the
  claim's weight at the terminal point as the multilinear extension of `W` (`verifyWhirWith`).
* **The IV.** The transcript starts from the hash of `weightedBytes`, which hold 32 bytes `binding`
  that the caller makes fix `W`, in the place of the claim's bytes.

The point opening is the case `W = eq(point, ·)` with the IV of the claim's bytes: `verifyWhir` and
`Prover.proveWhir` are `verifyWhirWith` and `Prover.proveWhirWith` at the weights `eq(point, ·)`.

## The Rust

* `weighted_seed(commitment, n, binding, value)` is the SHAKE256-320 hash of `weightedBytes`, laid
  out as `claim_seed` lays out the claim's; the transcript starts from it (`weightedSeedWith`).
* `verify_weighted_at_rate(commitment, n, rate, weight, value, binding, proof)` is
  `verifyWeightedWith`, `weight` the multilinear extension of `W` in the bits of the word index,
  bit 0 first (`multilinearEval W`). The spec takes `W`, so it states the claim only for an
  extension that is multilinear; the Rust takes any function and trusts the caller for that.
* `open_weighted_at_rate(committed, weight, binding, rng)` is `Prover.proveWeighted`, its value
  `Committed.weightedClaim`'s and its coins `rng`'s.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The claim -/

/-- **A weighted claim** on `2^n` committed words: `⟨weight, words⟩ = value`, with 32 bytes
`binding` that fix the weight. The commitment is given separately. -/
structure WeightedClaim (n : Nat) where
  weight : Vector E (2 ^ n)
  binding : Vector UInt8 32
  value : E

/-- **A weighted claim holds of the words** if `Σ_t weight[t] word_t` is the value. -/
def WeightedClaim.Holds {n : Nat} (claim : WeightedClaim n) (words : Vector K (2 ^ n)) : Prop :=
  dot claim.weight.toList (words.toList.map ofK) = claim.value

/-- **The bytes of a weighted claim**: `leanPCS-weighted`, the header `[version, n]`, the
commitment, the binding and the value. Their first byte is not `version`, so they are never the
bytes of a point claim (`claimBytes`). -/
def weightedBytes (shape : Shape) (commitment : Commitment) (claim : WeightedClaim shape.n) :
    Bytes :=
  "leanPCS-weighted".toUTF8.toList ++ [version.toUInt8, shape.n.toUInt8] ++ commitment.bytes ++
    claim.binding.toList ++ elementBytes claim.value

section Hash

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **The sponge's seed of a weighted opening**, over `π`, as `claimSeedWith` from the
SHAKE256-320 hash of `weightedBytes`. -/
def weightedSeedWith (shape : Shape) (commitment : Commitment) (claim : WeightedClaim shape.n) :
    M KeccakState := do
  let digest ← shake256_320With π (weightedBytes shape commitment claim)
  π (seedInput #v[digest[0], digest[1], digest[2], digest[3]] #v[digest[4], 0, 0, 0])

end Hash

/-! ## The verifier -/

/-- **The state of level `0` at its `ε`** for claims `(weightAt, value)`, each glued with its
weight's multilinear extension `weightAt`: `initialState`, whose claims are glued with
`eq(point, ·)`. -/
def initialStateWith (epsilon : E) (claims : List ((List E → E) × E)) : WhirState :=
  let scalars := powers epsilon claims.length
  { claim := dot scalars (claims.map (·.2))
    alphas := []
    glued := List.zipWith (fun scalar (weightAt, _) ↦ ⟨scalar, 0, weightAt⟩) scalars claims
    auxWeightAt := fun _ _ ↦ [] }

/-- **The verifier's program of the WHIR opening** of the claims `(weightAt, value)`: `verifyWhir`
from `initialStateWith`. -/
def verifyWhirWith (levels : List Level) (claims : List ((List E → E) × E)) :
    PcsProgram (List (List E)) := do
  -- Steps 1 and 2 of level `0`. Its `ε` batches the initial claims before step 3.
  let maskSum ← VerifierProgram.readScalar
  let epsilon ← VerifierProgram.sampleChallenge
  whirLevels 0 levels maskSum epsilon (initialStateWith epsilon claims)

/-- **The three claims of a weighted opening**: the claim, its weight read as its multilinear
extension, then the commitment's two values at its out-of-domain points (`oodPointsWith`). -/
def weightedClaims {n : Nat} (commitment : Commitment) (claim : WeightedClaim n)
    (oodPoints : List E × List E) : List ((List E → E) × E) :=
  [(multilinearEval claim.weight.toList, claim.value), (eqEval oodPoints.1, commitment.oodValues.1),
    (eqEval oodPoints.2, commitment.oodValues.2)]

section Verify

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **The verifier of a weighted opening** over `π`, as `verifyWith`: `verifyWhirWith` on the
three claims (`weightedClaims`) from `weightedSeedWith`. Every byte of the proof must be read. -/
def verifyWeightedWith (shape : Shape) (commitment : Commitment) (claim : WeightedClaim shape.n)
    (proof : Proof) : M Bool :=
  match ladder shape.n shape.logInvRate with
  | some levels@(first :: _) => do
    let oodPoints ← oodPointsWith π shape commitment.root
    let seed ← weightedSeedWith π shape commitment claim
    let program := verifyWhirWith levels (weightedClaims commitment claim oodPoints)
    let roots := [(commitment.root, first.logDomain, shape.lanes)]
    match ← run π program ⟨⟨seed, [], none⟩, proof, roots⟩ with
    | some (_, s) => pure s.proof.isEmpty
    | none => pure false
  | _ => pure false

end Verify

/-! ## The honest prover -/

namespace Prover

open LeanVM.Prover

/-- **The claim weights of level `0` at its `ε`**: the weights on the words batched with the powers
`1, ε, ε², ...` of `ε`, cut into the lanes, as `initialWeights`, whose weights are
`eq(point, ·)`. -/
def initialWeightsWith (level : Level) (epsilon : E) (weights : List (List E)) : List (List E) :=
  laneWeights level (linearCombination (powers epsilon weights.length) weights
    (2 ^ (level.fold + level.mainVars)))

/-- **The prover's program of the WHIR opening** of claims with the weights `weights` on the
words, as `proveWhir`. -/
def proveWhirWith (levels : List Level) (lanes : List (List K)) (weights : List (List E))
    (coins : List SwitchRandomness) : Script Unit := do
  let first :: _ := levels | pure ()
  let lanes := lanes.map (·.map ofK)
  -- Steps 1 and 2 of level `0`. Its `ε` batches the initial claims before step 3.
  Script.sendE (maskSum first lanes)
  let epsilon ← Script.sampleE
  whirLevels levels epsilon
    { lanes, weights := initialWeightsWith first epsilon weights, baseCaseMask := [] } coins

/-- The weights of the three claims of a weighted opening (`weightedClaims`) on the words. -/
def weightedWeights {n : Nat} (claim : WeightedClaim n) (oodPoints : List E × List E) :
    List (List E) :=
  [claim.weight.toList, eqKernel oodPoints.1, eqKernel oodPoints.2]

/-- **The weighted claim of `weight`** on the committed words, with `binding`. -/
def Committed.weightedClaim {shape : Shape} (committed : Committed shape)
    (weight : Vector E (2 ^ shape.n)) (binding : Vector UInt8 32) : WeightedClaim shape.n :=
  ⟨weight, binding, dot weight.toList (committed.words.toList.map ofK)⟩

section Prove

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **The honest weighted opening** over `π` of `weight` with `binding`
(`Committed.weightedClaim`), as `prove`: the prover's program (`proveWhirWith`) beside the
verifier's (`verifyWhirWith`) on the three claims, from `weightedSeedWith`. It is none if the
shape has no levels, if a grind finds no nonce below `fuel`, if a run of `verifyWhirWith` on the
proof rejects, or if every pad weight `β` that this run samples at one code switch is zero. -/
def proveWeighted {shape : Shape} (committed : Committed shape) (weight : Vector E (2 ^ shape.n))
    (binding : Vector UInt8 32) (coins : List SwitchRandomness) (fuel : Nat) : M (Option Proof) :=
  match ladder shape.n shape.logInvRate with
  | some levels@(first :: _) => do
    let claim := committed.weightedClaim weight binding
    let oodPoints ← oodPointsWith π shape committed.commitment.root
    let seed ← weightedSeedWith π shape committed.commitment claim
    let verifier := verifyWhirWith levels (weightedClaims committed.commitment claim oodPoints)
    let lanes := levelLanes first committed.words.toArray committed.randomness
    let prover := proveWhirWith levels lanes (weightedWeights claim oodPoints) coins
    let trees := [(committed.tree, shape.lanes)]
    match ← LeanPcs.Prover.runFrom π fuel verifier (some prover) ⟨seed, [], none⟩ trees with
    | none => pure none
    | some proof =>
      let roots := [(committed.commitment.root, first.logDomain, shape.lanes)]
      match ← LeanPcs.run π verifier ⟨⟨seed, [], none⟩, proof, roots⟩ with
      | some (betas, _) => pure (if betas.all (·.any (· ≠ 0)) then some proof else none)
      | none => pure none
  | _ => pure none

end Prove

end Prover

end LeanPcs

end
