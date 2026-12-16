module

public import LeanVM.ZkMode.MaskRank
public import LeanVM.ZkMode.Outer

/-!
# zk-mode proofs are zero knowledge

`doc/zk-mode-192.md` §4: the composition of Lemmas Z, E, P and S by hybrids, at fixed public
challenges (honest-verifier zero knowledge of the public-coin protocol), then over any law of the
challenges that keeps the predicates (`zkMode_zeroKnowledge`).

**The model.** What the statement, the shape and the challenges fix is a `Run`: the stack's and the
key vector's variables, OOD points, claim weights and mask places, the count of padded scalars
(hidden and auxiliary), the outer proof's rounds and challenges `τ`, `α`, `e₁`, `e₂`, the key
vector's layout, the verifier's value of the key claim, and the two leanPCS openings. The witness
fixes a `Secret`: the plain stack, the padded scalars' values and the outer rows' shares, each a
function of the stack's mask too (`μ` is). The prover (`real`):

1. commits the stack with a uniform mask `m_S` at its place, revealing the two OOD answers and the
   claim's value `T` (`Run.stackClaim`), and opens it (`Opening.prove`);
2. sends every padded scalar as `x + k`, a fresh uniform key `k` each (Lemma P);
3. sends the outer proof: Libra's messages of a uniform mask `g` and the sides of uniform dummy rows
   `d` (Lemma S);
4. commits the key vector (dummy rows, `g`, keys; layout `Run.keyWords`) with a uniform mask `m_K`,
   revealing its two OOD answers, and opens it on the key claim.

**The simulator** (`ideal`) is given only the `Run`, that is the statement, the shape (`log_memory`,
the table heights and the rate: the documented shape leak, which fixes the counts, Lemma Rec) and
the challenges. It samples the stack's three values, the padded scalars, the Libra messages, the
sides and the key's two OOD answers uniformly, computes the key claim's value as the verifier does
(`Run.keyClaimOf`), and runs each opening's simulator on its claim.

**The hybrids**, with their distances:

| step | lemma | distance |
| --- | --- | --- |
| `real` → `hybrid₁`: the key opening simulated | Z (`hZK`) | `εK` |
| `hybrid₁` → `hybrid₂`: the stack opening simulated | Z (`hZS`) | `εS` |
| `hybrid₂` → `hybrid₃`: the key's OOD answers uniform | E, rank 6 | `0` |
| `hybrid₃` → `hybrid₄`: the padded scalars uniform | P | `0` |
| `hybrid₄` → `hybrid₅`: the outer proof uniform | S | `1/2^192` |
| `hybrid₅` → `ideal`: the stack's three values uniform | E, rank 9 | `0` |

**Hypotheses.** `Run.Good`, the predicates the prover checks and the simulator keeps alike (§4.1):
every challenge keeps them (`zkMode_zeroKnowledge`, the prover's rejection), or they fail with
probability at most `δ`, which adds `δ` (`zkMode_zeroKnowledge_err`); their ranks are reached at every
size (`stack_rank_witness`, `key_rank_witness`, `Witness.lean`). And three named ones:

* `hZS`, `hZK : Opening.Zk`: each leanPCS opening is `ε`-simulatable from its claim, for every
  committed vector. This is Lemma Z in this model's form. `LeanPcs.Zk.zeroKnowledge_holds` and
  `LeanPcs.Zk.weightedZeroKnowledge_holds` prove it in the random-permutation model, one opening of
  one fresh commitment against a distinguisher of `Q` permutation calls, with
  `ε = zeroKnowledgeBound Q`; deriving `Opening.Zk` from them for the two openings of one zk proof,
  whose simulator shares the permutation with the walk's Fiat-Shamir, is not done here.
* `Secret.KeyClaimComplete`: the honest key claim's value is the verifier's function of the
  revealed outer proof and padded scalars (the outer Spartan's completeness; tested in the Rust,
  `claims_hold_and_a_wrong_row_fails_the_mask_claim`).

Lemma Rec is in the model's types: the counts, weights and places are the `Run`'s, so the
witness cannot change them (proved of the recorder in nubia's `formal/Step2/Spec/Rec.lean`, tested
in the Rust, `zk_proofs_of_two_witnesses_have_one_shape`).
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM.Parameters LeanVM.Protocol.Verifier

/-! ## The model -/

/-- **A leanPCS opening** of a committed vector, real and simulated from its claim. -/
structure Opening (Claim Proof : Type) where
  prove : (Nat → K) → Coins Proof
  simulate : Claim → Coins Proof

/-- **Lemma Z in the model's form**: for every committed vector, the real opening is within `ε` of
the simulator's on the vector's claim. -/
def Opening.Zk {Claim Proof : Type} (o : Opening Claim Proof) (claim : (Nat → K) → Claim) (ε : Rat) :
    Prop :=
  ∀ words, Close (o.prove words) (o.simulate (claim words)) ε

/-- The outer proof's revealed values: Libra's messages and the sides. -/
abbrev OuterView (rounds : Nat) : Type := (E × (Fin rounds → E × E)) × ((E × E) × E)

/-- **What the statement, the shape and the challenges fix.** -/
structure Run (PS PK : Type) where
  /-- The stack's variables, OOD points, claim weight `W` and mask place. -/
  stackVars : Nat
  stackOod : List E × List E
  stackWeight : Nat → E
  stackMaskAt : Nat
  /-- The key vector's variables, OOD points, claim weight and mask place. -/
  keyVars : Nat
  keyOod : List E × List E
  keyWeight : Nat → E
  keyMaskAt : Nat
  /-- The padded scalars, hidden and auxiliary. -/
  padded : Nat
  /-- The outer proof's rounds and challenges; `e₁`, `e₂` the dummy rows' weights `eq(r, row)`. -/
  rounds : Nat
  tau : Fin rounds → E
  alpha : E
  e₁ : E
  e₂ : E
  /-- The key vector's words from the Libra mask, the dummy rows and the keys. -/
  keyWords : (E × (Fin rounds → E × E)) → ((E × E) × (E × E)) → (Fin padded → E) → Nat → K
  /-- The verifier's value of the key claim, from the padded scalars and the outer proof. -/
  keyClaimOf : (Fin padded → E) → OuterView rounds → E
  stackOpening : Opening (Fin 3 → E) PS
  keyOpening : Opening ((Fin 2 → E) × E) PK

namespace Run

variable {PS PK : Type} (r : Run PS PK)

/-- The stack's three revealed values: its two OOD answers and `T`. -/
def stackClaim (w : Nat → K) : Fin 3 → E :=
  fun k ↦ reveal (2 ^ r.stackVars) (stackWeights r.stackVars r.stackOod.1 r.stackOod.2 r.stackWeight k) w

/-- The key commitment's two OOD answers. -/
def keyOodOf (w : Nat → K) : Fin 2 → E :=
  fun k ↦ reveal (2 ^ r.keyVars) (keyWeights r.keyVars r.keyOod.1 r.keyOod.2 k) w

/-- The key opening's claim: the OOD answers and `⟨W_K, words⟩`. -/
def keyClaim (w : Nat → K) : (Fin 2 → E) × E := (r.keyOodOf w, reveal (2 ^ r.keyVars) r.keyWeight w)

/-- **The predicates on public values** the prover checks, proving again on a failure, and the
simulator keeps alike (§4.1): the masks fit and have full rank (Lemma E), `α ≠ 0`, `e₁, e₂ ≠ 0` and
`e₁ ≠ e₂` (Lemma S). -/
structure Good : Prop where
  stackOod_length : r.stackOod.1.length = r.stackVars ∧ r.stackOod.2.length = r.stackVars
  stack_fits : r.stackMaskAt + 16 ≤ 2 ^ r.stackVars
  key_fits : r.keyMaskAt + 16 ≤ 2 ^ r.keyVars
  stack_rank :
    (maskMatrix 16 (stackWeights r.stackVars r.stackOod.1 r.stackOod.2 r.stackWeight) r.stackMaskAt).rank = 9
  key_rank : (maskMatrix 16 (keyWeights r.keyVars r.keyOod.1 r.keyOod.2) r.keyMaskAt).rank = 6
  alpha_ne : r.alpha ≠ 0
  e₁_ne : r.e₁ ≠ 0
  e₂_ne : r.e₂ ≠ 0
  e₁₂_ne : r.e₁ ≠ r.e₂

end Run

/-- **What the witness fixes**, at the stack mask `m_S`: the plain stack, the padded scalars'
values and the outer rows' shares (`L`, `S` of the rounds, `A`, `B`, `C` of the sides). -/
structure Secret {PS PK : Type} (r : Run PS PK) where
  stack : Nat → K
  values : (Fin 16 → K) → Fin r.padded → E
  L : (Fin 16 → K) → Fin r.rounds → E
  S : (Fin 16 → K) → Fin r.rounds → E
  A : (Fin 16 → K) → E
  B : (Fin 16 → K) → E
  C : (Fin 16 → K) → E

namespace Secret

variable {PS PK : Type} {r : Run PS PK} (s : Secret r)

/-- The outer proof's revealed values at the stack mask `mS`, Libra mask `g` and dummy rows `d`. -/
def outer (mS : Fin 16 → K) (g : E × (Fin r.rounds → E × E)) (d : (E × E) × (E × E)) :
    OuterView r.rounds :=
  (libraMessages r.tau r.alpha (s.L mS) (s.S mS) g, sides (s.A mS) (s.B mS) (s.C mS) r.e₁ r.e₂ d)

/-- **The outer Spartan's completeness** (a named hypothesis): the honest key claim's value is the
verifier's, from the sent padded scalars and the revealed outer proof. -/
def KeyClaimComplete : Prop :=
  ∀ (mS : Fin 16 → K) g d (keys : Fin r.padded → E) (mK : Fin 16 → K), reveal (2 ^ r.keyVars) r.keyWeight (placeMask (r.keyWords g d keys) r.keyMaskAt mK) =
    r.keyClaimOf (s.values mS + keys) (s.outer mS g d)

end Secret

/-- **The view** of a zk proof: the stack's three values and opening, the padded scalars, the outer
proof, the key's two OOD answers and opening. -/
abbrev View {PS PK : Type} (r : Run PS PK) : Type :=
  (Fin 3 → E) × PS × (Fin r.padded → E) × OuterView r.rounds × (Fin 2 → E) × PK

variable {PS PK : Type}

/-- **The honest prover's view**. -/
def real (r : Run PS PK) (s : Secret r) : Coins (View r) := do
  let mS ← uniformFn LeanPcs.uniformWord 16
  let πS ← r.stackOpening.prove (placeMask s.stack r.stackMaskAt mS)
  let keys ← uniformFn LeanPcs.uniformElement r.padded
  let g ← libraMask r.rounds
  let d ← dummies
  let mK ← uniformFn LeanPcs.uniformWord 16
  let πK ← r.keyOpening.prove (placeMask (r.keyWords g d keys) r.keyMaskAt mK)
  pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, s.values mS + keys, s.outer mS g d,
    r.keyOodOf (placeMask (r.keyWords g d keys) r.keyMaskAt mK), πK)

/-- **The simulator's view**, from the `Run` alone. -/
def ideal (r : Run PS PK) : Coins (View r) := do
  let cS ← uniformFn LeanPcs.uniformElement 3
  let πS ← r.stackOpening.simulate cS
  let sent ← uniformFn LeanPcs.uniformElement r.padded
  let m ← libraMask r.rounds
  let t ← uniformTriple
  let oK ← uniformFn LeanPcs.uniformElement 2
  let πK ← r.keyOpening.simulate (oK, r.keyClaimOf sent (m, t))
  pure (cS, πS, sent, (m, t), oK, πK)

/-! ## The hybrids -/

/-- The key opening simulated. -/
def hybrid₁ (r : Run PS PK) (s : Secret r) : Coins (View r) := do
  let mS ← uniformFn LeanPcs.uniformWord 16
  let πS ← r.stackOpening.prove (placeMask s.stack r.stackMaskAt mS)
  let keys ← uniformFn LeanPcs.uniformElement r.padded
  let g ← libraMask r.rounds
  let d ← dummies
  let mK ← uniformFn LeanPcs.uniformWord 16
  let πK ← r.keyOpening.simulate (r.keyOodOf (placeMask (r.keyWords g d keys) r.keyMaskAt mK),
    r.keyClaimOf (s.values mS + keys) (s.outer mS g d))
  pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, s.values mS + keys, s.outer mS g d,
    r.keyOodOf (placeMask (r.keyWords g d keys) r.keyMaskAt mK), πK)

/-- Both openings simulated. -/
def hybrid₂ (r : Run PS PK) (s : Secret r) : Coins (View r) := do
  let mS ← uniformFn LeanPcs.uniformWord 16
  let πS ← r.stackOpening.simulate (r.stackClaim (placeMask s.stack r.stackMaskAt mS))
  let keys ← uniformFn LeanPcs.uniformElement r.padded
  let g ← libraMask r.rounds
  let d ← dummies
  let mK ← uniformFn LeanPcs.uniformWord 16
  let πK ← r.keyOpening.simulate (r.keyOodOf (placeMask (r.keyWords g d keys) r.keyMaskAt mK),
    r.keyClaimOf (s.values mS + keys) (s.outer mS g d))
  pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, s.values mS + keys, s.outer mS g d,
    r.keyOodOf (placeMask (r.keyWords g d keys) r.keyMaskAt mK), πK)

/-- The key's OOD answers uniform. -/
def hybrid₃ (r : Run PS PK) (s : Secret r) : Coins (View r) := do
  let mS ← uniformFn LeanPcs.uniformWord 16
  let πS ← r.stackOpening.simulate (r.stackClaim (placeMask s.stack r.stackMaskAt mS))
  let keys ← uniformFn LeanPcs.uniformElement r.padded
  let g ← libraMask r.rounds
  let d ← dummies
  let oK ← uniformFn LeanPcs.uniformElement 2
  let πK ← r.keyOpening.simulate (oK, r.keyClaimOf (s.values mS + keys) (s.outer mS g d))
  pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, s.values mS + keys, s.outer mS g d, oK, πK)

/-- The padded scalars uniform. -/
def hybrid₄ (r : Run PS PK) (s : Secret r) : Coins (View r) := do
  let mS ← uniformFn LeanPcs.uniformWord 16
  let πS ← r.stackOpening.simulate (r.stackClaim (placeMask s.stack r.stackMaskAt mS))
  let sent ← uniformFn LeanPcs.uniformElement r.padded
  let g ← libraMask r.rounds
  let d ← dummies
  let oK ← uniformFn LeanPcs.uniformElement 2
  let πK ← r.keyOpening.simulate (oK, r.keyClaimOf sent (s.outer mS g d))
  pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, sent, s.outer mS g d, oK, πK)

/-- The outer proof uniform. -/
def hybrid₅ (r : Run PS PK) (s : Secret r) : Coins (View r) := do
  let mS ← uniformFn LeanPcs.uniformWord 16
  let πS ← r.stackOpening.simulate (r.stackClaim (placeMask s.stack r.stackMaskAt mS))
  let sent ← uniformFn LeanPcs.uniformElement r.padded
  let m ← libraMask r.rounds
  let t ← uniformTriple
  let oK ← uniformFn LeanPcs.uniformElement 2
  let πK ← r.keyOpening.simulate (oK, r.keyClaimOf sent (m, t))
  pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, sent, (m, t), oK, πK)

section Steps

variable (r : Run PS PK) (s : Secret r)

theorem real_close_hybrid₁ {εK : Rat} (hZK : r.keyOpening.Zk r.keyClaim εK)
    (hcomp : s.KeyClaimComplete) : Close (real r s) (hybrid₁ r s) εK := by
  refine Close.bind_right _ fun mS ↦ Close.bind_right _ fun πS ↦ Close.bind_right _ fun keys ↦
    Close.bind_right _ fun g ↦ Close.bind_right _ fun d ↦ Close.bind_right _ fun mK ↦ ?_
  have h := hZK (placeMask (r.keyWords g d keys) r.keyMaskAt mK)
  rw [Run.keyClaim, hcomp mS g d keys mK] at h
  exact h.bind_left _

theorem hybrid₁_close_hybrid₂ {εS : Rat} (hZS : r.stackOpening.Zk r.stackClaim εS) :
    Close (hybrid₁ r s) (hybrid₂ r s) εS :=
  Close.bind_right _ fun mS ↦ (hZS (placeMask s.stack r.stackMaskAt mS)).bind_left _

theorem hybrid₂_close_hybrid₃ (hr : r.Good) : Close (hybrid₂ r s) (hybrid₃ r s) 0 := by
  refine Close.bind_right _ fun mS ↦ Close.bind_right _ fun πS ↦ Close.bind_right _ fun keys ↦
    Close.bind_right _ fun g ↦ Close.bind_right _ fun d ↦ ?_
  have hE := reveals_uniform (keyWeights r.keyVars r.keyOod.1 r.keyOod.2) (r.keyWords g d keys)
    r.keyMaskAt hr.key_fits hr.key_rank
  have h := (close_of_uniformOn hE (uniformFn_uniformOn LeanPcs.uniformElement_uniformOn 2)).bind_left
    fun oK ↦ (do
      let πK ← r.keyOpening.simulate (oK, r.keyClaimOf (s.values mS + keys) (s.outer mS g d))
      pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, s.values mS + keys, s.outer mS g d,
        oK, πK) : Coins (View r))
  rw [bind_map_left] at h
  exact h

theorem hybrid₃_close_hybrid₄ : Close (hybrid₃ r s) (hybrid₄ r s) 0 := by
  refine Close.bind_right _ fun mS ↦ Close.bind_right _ fun πS ↦ ?_
  have hP : ((s.values mS + ·) <$> uniformFn LeanPcs.uniformElement r.padded).UniformOn Set.univ :=
    uniformOn_map_self (uniformFn_uniformOn LeanPcs.uniformElement_uniformOn r.padded)
      (fun _ _ ↦ trivial) fun a _ b _ h ↦ add_left_cancel h
  have h := (close_of_uniformOn hP (uniformFn_uniformOn LeanPcs.uniformElement_uniformOn r.padded)).bind_left
    fun sent ↦ (do
      let g ← libraMask r.rounds
      let d ← dummies
      let oK ← uniformFn LeanPcs.uniformElement 2
      let πK ← r.keyOpening.simulate (oK, r.keyClaimOf sent (s.outer mS g d))
      pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, sent, s.outer mS g d, oK, πK) :
        Coins (View r))
  rw [bind_map_left] at h
  exact h

theorem hybrid₄_close_hybrid₅ (hr : r.Good) : Close (hybrid₄ r s) (hybrid₅ r s) (1 / 2 ^ 192) := by
  refine Close.bind_right _ fun mS ↦ Close.bind_right _ fun πS ↦ Close.bind_right _ fun sent ↦ ?_
  have h := (outer_close r.tau hr.alpha_ne (s.L mS) (s.S mS) (s.A mS) (s.B mS) (s.C mS) hr.e₁_ne
    hr.e₂_ne hr.e₁₂_ne).bind_left fun o ↦ (do
      let oK ← uniformFn LeanPcs.uniformElement 2
      let πK ← r.keyOpening.simulate (oK, r.keyClaimOf sent o)
      pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, sent, o, oK, πK) : Coins (View r))
  simp only [bind_assoc, pure_bind] at h
  exact h

theorem hybrid₅_close_ideal (hr : r.Good) : Close (hybrid₅ r s) (ideal r) 0 := by
  have hE := reveals_uniform (stackWeights r.stackVars r.stackOod.1 r.stackOod.2 r.stackWeight) s.stack
    r.stackMaskAt hr.stack_fits hr.stack_rank
  have h := (close_of_uniformOn hE (uniformFn_uniformOn LeanPcs.uniformElement_uniformOn 3)).bind_left
    fun cS ↦ (do
      let πS ← r.stackOpening.simulate cS
      let sent ← uniformFn LeanPcs.uniformElement r.padded
      let m ← libraMask r.rounds
      let t ← uniformTriple
      let oK ← uniformFn LeanPcs.uniformElement 2
      let πK ← r.keyOpening.simulate (oK, r.keyClaimOf sent (m, t))
      pure (cS, πS, sent, (m, t), oK, πK) : Coins (View r))
  rw [bind_map_left] at h
  exact h

end Steps

/-! ## The theorem -/

/-- **zk-mode proofs are zero knowledge, at fixed challenges**: when the public predicates hold
(`Run.Good`), the honest prover's view is within `εS + εK + 1/2^192` of the simulator's, which is
given only the statement, the shape and the challenges (the `Run`). The hypotheses: Lemma Z for the
two openings (`hZS`, `hZK`) and the outer proof's completeness (`hcomp`). -/
theorem zkMode_zeroKnowledge_at (r : Run PS PK) (hr : r.Good) (s : Secret r) {εS εK : Rat}
    (hZS : r.stackOpening.Zk r.stackClaim εS) (hZK : r.keyOpening.Zk r.keyClaim εK)
    (hcomp : s.KeyClaimComplete) : Close (real r s) (ideal r) (εS + εK + 1 / 2 ^ 192) := by
  have h := ((((real_close_hybrid₁ r s hZK hcomp).trans (hybrid₁_close_hybrid₂ r s hZS)).trans
    (hybrid₂_close_hybrid₃ r s hr)).trans (hybrid₃_close_hybrid₄ r s)).trans
    (hybrid₄_close_hybrid₅ r s hr) |>.trans (hybrid₅_close_ideal r s hr)
  exact h.mono (by linarith)

/-- Every value of `c` satisfies `P`. -/
def Always {α : Type} : Coins α → (α → Prop) → Prop
  | .pure a, P => P a
  | .query _ k, P => ∀ i, Always (k i) P

/-- A common prefix whose values all satisfy `P`, continuations within `ε` where `P` holds. -/
theorem Close.bind_right_on {α β : Type} (c : Coins α) {P : α → Prop} (hc : Always c P)
    {f g : α → Coins β} {ε : Rat} (h : ∀ a, P a → Close (f a) (g a) ε) : Close (c >>= f) (c >>= g) ε := by
  induction c with
  | pure a => exact h a hc
  | query n k ih =>
    intro t ht
    have hk := fun i ↦ ih i (hc i) t ht
    show Exp (Free.query n fun i ↦ k i >>= f) t - Exp (Free.query n fun i ↦ k i >>= g) t ≤ ε ∧
      Exp (Free.query n fun i ↦ k i >>= g) t - Exp (Free.query n fun i ↦ k i >>= f) t ≤ ε
    simp only [Exp_query, List.sum_ofFn]
    have hn : (0 : Rat) < n + 1 := by positivity
    rw [← sub_div, ← sub_div, div_le_iff₀ hn, div_le_iff₀ hn, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    constructor
    · calc _ ≤ ∑ _i : Fin (n + 1), ε := Finset.sum_le_sum fun i _ ↦ (hk i).1
        _ = ε * (n + 1) := by simp; ring
    · calc _ ≤ ∑ _i : Fin (n + 1), ε := Finset.sum_le_sum fun i _ ↦ (hk i).2
        _ = ε * (n + 1) := by simp; ring

/-- **The public input**: the statement and the shape, all the simulator is given. The shape is
`log_memory`, the table heights and the rate (`doc/zk-mode-192.md` §1). -/
structure ZkPublic (Statement : Type) where
  statement : Statement
  logMemory : Nat
  tableHeights : List Nat
  logInvRate : Nat

section Game

variable {Statement Witness Ch : Type}

/-- **The prover's game**: the challenges of the public input's law, then the honest view of the
witness at them. -/
def proverView (challenges : ZkPublic Statement → Coins Ch) (run : ZkPublic Statement → Ch → Run PS PK)
    (secret : (pub : ZkPublic Statement) → Witness → (ch : Ch) → Secret (run pub ch))
    (pub : ZkPublic Statement) (w : Witness) : Coins (Σ ch, View (run pub ch)) := do
  let ch ← challenges pub
  let v ← real (run pub ch) (secret pub w ch)
  pure ⟨ch, v⟩

/-- **The simulator**: given only the public input, the challenges of its law, then `ideal`. -/
def simulatorView (challenges : ZkPublic Statement → Coins Ch) (run : ZkPublic Statement → Ch → Run PS PK)
    (pub : ZkPublic Statement) : Coins (Σ ch, View (run pub ch)) := do
  let ch ← challenges pub
  let v ← ideal (run pub ch)
  pure ⟨ch, v⟩

/-- **zk-mode proofs are zero knowledge.** For a zk-mode protocol in this model, given by the
challenges' law and the `Run` the public input and the challenges fix (`run`), and the witness's
`Secret` (`secret`): if every challenge the law gives keeps the predicates (`Run.Good`, the
prover's rejection, §4.1), Lemma Z holds for both openings within `εS` and `εK`, and the outer proof
is complete for the witness, then the view of a proof of the witness, with its challenges, is within
`εS + εK + 1/2^192` of the simulator's, which is given only the public input: the statement and the
shape. -/
theorem zkMode_zeroKnowledge (challenges : ZkPublic Statement → Coins Ch)
    (run : ZkPublic Statement → Ch → Run PS PK)
    (secret : (pub : ZkPublic Statement) → Witness → (ch : Ch) → Secret (run pub ch))
    (pub : ZkPublic Statement) (w : Witness) {εS εK : Rat}
    (hgood : Always (challenges pub) fun ch ↦ (run pub ch).Good)
    (hZS : ∀ ch, (run pub ch).stackOpening.Zk (run pub ch).stackClaim εS)
    (hZK : ∀ ch, (run pub ch).keyOpening.Zk (run pub ch).keyClaim εK)
    (hcomp : ∀ ch, (secret pub w ch).KeyClaimComplete) :
    Close (proverView challenges run secret pub w) (simulatorView challenges run pub)
      (εS + εK + 1 / 2 ^ 192) :=
  Close.bind_right_on (challenges pub) hgood fun ch hch ↦
    (zkMode_zeroKnowledge_at (run pub ch) hch (secret pub w ch) (hZS ch) (hZK ch) (hcomp ch)).bind_left _

/-- The mean of a constant plus a test. -/
theorem Exp_const_add {α : Type} (c : Coins α) (a : Rat) (h : α → Rat) :
    Exp c (fun x ↦ a + h x) = a + Exp c h := by
  induction c with
  | pure x => rfl
  | query n k ih =>
    simp only [Exp_query, ih, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    push_cast
    ring

theorem Exp_nonneg {α : Type} (c : Coins α) {h : α → Rat} (hh : ∀ x, 0 ≤ h x) : 0 ≤ Exp c h := by
  induction c with
  | pure x => exact hh x
  | query n k ih =>
    rw [Exp_query, List.sum_ofFn]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ ih i) (by positivity)

theorem Exp_mono {α : Type} (c : Coins α) {u v : α → Rat} (h : ∀ x, u x ≤ v x) : Exp c u ≤ Exp c v := by
  have := Exp_nonneg c (h := fun x ↦ v x - u x) fun x ↦ by linarith [h x]
  rw [Exp_sub] at this
  linarith

/-- **A common prefix whose bad values have probability at most `δ`**: continuations within `ε`
where `P` holds give binds within `ε + δ`. -/
theorem Close.bind_right_err {α β : Type} (c : Coins α) {P : α → Prop} {δ : Rat}
    (hc : Pr c (fun a ↦ ¬ P a) ≤ δ) {f g : α → Coins β} {ε : Rat} (hε : 0 ≤ ε)
    (h : ∀ a, P a → Close (f a) (g a) ε) : Close (c >>= f) (c >>= g) (ε + δ) := by
  classical
  intro t ht
  rw [Exp_bind, Exp_bind]
  have hbound : ∀ a, (Exp (f a) t - Exp (g a) t ≤ ε + (if ¬ P a then 1 else 0)) ∧
      (Exp (g a) t - Exp (f a) t ≤ ε + (if ¬ P a then 1 else 0)) := by
    intro a
    by_cases hP : P a
    · simpa [hP] using h a hP t ht
    · have h1 := Exp_mem (f a) ht; have h2 := Exp_mem (g a) ht
      simp only [hP, not_false_eq_true, ite_true]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hPr : Exp c (fun a ↦ ε + (if ¬ P a then 1 else 0)) = ε + Pr c (fun a ↦ ¬ P a) := by
    rw [Exp_const_add, Pr_eq_exp]
    congr 1
    exact Exp_congr _ fun a ↦ by by_cases hP : P a <;> simp [hP]
  constructor
  · rw [← Exp_sub]
    exact (Exp_mono c fun a ↦ (hbound a).1).trans (by rw [hPr]; linarith)
  · rw [← Exp_sub]
    exact (Exp_mono c fun a ↦ (hbound a).2).trans (by rw [hPr]; linarith)

/-- **zk-mode proofs are zero knowledge, without rejection**: as `zkMode_zeroKnowledge`, but a
challenge may break the predicates (`Run.Good`) with probability at most `δ`, which adds `δ`. -/
theorem zkMode_zeroKnowledge_err (challenges : ZkPublic Statement → Coins Ch)
    (run : ZkPublic Statement → Ch → Run PS PK)
    (secret : (pub : ZkPublic Statement) → Witness → (ch : Ch) → Secret (run pub ch))
    (pub : ZkPublic Statement) (w : Witness) {εS εK δ : Rat} (hεS : 0 ≤ εS) (hεK : 0 ≤ εK)
    (hbad : Pr (challenges pub) (fun ch ↦ ¬ (run pub ch).Good) ≤ δ)
    (hZS : ∀ ch, (run pub ch).stackOpening.Zk (run pub ch).stackClaim εS)
    (hZK : ∀ ch, (run pub ch).keyOpening.Zk (run pub ch).keyClaim εK)
    (hcomp : ∀ ch, (secret pub w ch).KeyClaimComplete) :
    Close (proverView challenges run secret pub w) (simulatorView challenges run pub)
      (εS + εK + 1 / 2 ^ 192 + δ) :=
  Close.bind_right_err (challenges pub) hbad (by positivity) fun ch hch ↦
    (zkMode_zeroKnowledge_at (run pub ch) hch (secret pub w ch) (hZS ch) (hZK ch) (hcomp ch)).bind_left _

end Game

end ZkMode

end
