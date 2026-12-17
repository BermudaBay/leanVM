module

public import LeanVM.ZkMode.MaskRank
public import LeanVM.ZkMode.Spartan

/-!
# The weight of a term opening (lean_pcs `terms.rs`)

A weighted opening's weight on the `2^n` words is a sum of window terms (`Term`, `terms.rs`): a
`window` is `scale · eq(point, i - offset)` on the aligned window `[offset, offset + 2^|point|)`, a
`ring` is `Φ(eq(point, i - offset))` there, `Φ` the `F₂`-linear map with `phi k` the image of bit
`k` (`applyPhi`, `terms.rs::apply`). `eq` is `eq_kernel`'s table `eqk`, LSB first (the in-tree
weighted statement's `eqEval (boolPoint ·)`, `eqk_eq_eqEval`). `termsWeight` sums them.

The stack claim's weight `claimWeight` is a term weight: the plain claims' terms scaled by `λ^t`
and the mask's window `λ^J eq(p, ·)` at `start` (`claimWeight_terms`), whose 16 words carry
`claim_mask_weights`' `λ^J eq(p, j)` (`window_weight_mask`).
-/

@[expose] public section

namespace ZkMode

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Complete Finset

/-- `eqk`, the outer proof's `eq(r, x)`, is `eq(bits x, r)`. -/
theorem eqk_eq_eqEval : ∀ (p : List E) (x : Nat), eqk p x = eqEval (boolPoint p.length x) p
  | [], _ => by simp [eqk, boolPoint, eqEval]
  | z :: ps, x => by
    rw [List.length_cons, boolPoint_succ, eqEval_cons, eqk, eqk_eq_eqEval ps (x / 2), Nat.testBit_zero]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · simp [h]
    · simp [h, show (1 : E) + 1 = 0 from CharTwo.add_self_eq_zero 1]

/-- Bit `k` of `x`: bit `k % 64` of limb `k / 64` (`F192::to_limbs`). -/
def bitE (x : E) (k : Nat) : Bool :=
  if h : k / 64 < 3 then (x.limb ⟨k / 64, h⟩).lane.toNat.testBit (k % 64) else false

/-- `Φ(x)`, `phi k` the image of bit `k` (`terms.rs::apply`). -/
def applyPhi (phi : Nat → E) (x : E) : E := ∑ k ∈ range 192, if bitE x k then phi k else 0

/-- **A ring term's sums of words** (`terms.rs::ring_sums`): over the window's cells `c` with bit `k`
of `b[c]` set, cell `first + c`'s lane `u`, as a sum in `K` (the lanes' `xor`). -/
def ringSum (word : Nat → K) (first lanes : Nat) (b : List E) (k u : Nat) : K :=
  ∑ c ∈ range b.length, if bitE (b.getD c 0) k then word ((first + c) * lanes + u) else 0

/-- One term of a weight (`terms.rs::Term`). -/
inductive Term where
  | window (offset : Nat) (point : List E) (scale : E)
  | ring (offset : Nat) (point : List E) (phi : Nat → E)

/-- A term's weight on word `i`. -/
def Term.weight : Term → Nat → E
  | .window o p s, i => if o ≤ i ∧ i < o + 2 ^ p.length then s * eqk p (i - o) else 0
  | .ring o p phi, i => if o ≤ i ∧ i < o + 2 ^ p.length then applyPhi phi (eqk p (i - o)) else 0

/-- **The weight of a term opening**: the sum of its terms' weights. -/
def termsWeight (ts : List Term) (i : Nat) : E := (ts.map fun t ↦ t.weight i).sum

/-- A term times `c`: the scale, or every image of `Φ`. -/
def Term.smul (c : E) : Term → Term
  | .window o p s => .window o p (c * s)
  | .ring o p phi => .ring o p fun k ↦ c * phi k

theorem Term.weight_smul (c : E) (t : Term) (i : Nat) : (t.smul c).weight i = c * t.weight i := by
  cases t with
  | window o p s => simp only [smul, weight]; split_ifs <;> ring
  | ring o p phi =>
    simp only [smul, weight, applyPhi]
    split_ifs
    · rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    · ring

theorem termsWeight_smul (c : E) (ts : List Term) (i : Nat) :
    termsWeight (ts.map (Term.smul c)) i = c * termsWeight ts i := by
  induction ts with
  | nil => simp [termsWeight]
  | cons t ts ih => simp only [termsWeight, List.map_cons, List.sum_cons, Term.weight_smul] at *; rw [ih]; ring

/-- **The mask's window on its 16 words** is `scale · eq(p, j)`, `claim_mask_weights`' entries. -/
theorem window_weight_mask {start : Nat} {p : List E} (hp : p.length = 4) (s : E) {j : Nat} (hj : j < 16) :
    (Term.window start p s).weight (start + j) = s * eqEval (boolPoint 4 j) p := by
  have hc : start ≤ start + j ∧ start + j < start + 2 ^ p.length := ⟨by omega, by rw [hp]; omega⟩
  rw [Term.weight, ite_eq_left_of_eq_true _ _ (eq_true hc), Nat.add_sub_cancel_left, eqk_eq_eqEval, hp]

/-- The stack claim's terms: the plain claims' terms scaled by `λ^t`, then the mask's window
`λ^J eq(p, ·)` at `start`. -/
def claimTerms {J : Nat} (lam : E) (ts : Fin J → List Term) (p : List E) (start : Nat) : List Term :=
  (List.finRange J).flatMap (fun t ↦ (ts t).map (Term.smul (lam ^ t.val))) ++ [.window start p (lam ^ J)]

/-- **`claimWeight` is a term weight**: the plain claims' terms scaled by `λ^t`, then the mask's
window `λ^J eq(p, ·)` at `start`. -/
theorem claimWeight_terms {J : Nat} (lam : E) (ts : Fin J → List Term) {p : List E} (hp : p.length = 4)
    (start i : Nat) :
    claimWeight lam (fun t ↦ termsWeight (ts t)) p start i =
      termsWeight (claimTerms lam ts p start) i := by
  have e : ∀ l : List (Fin J), termsWeight (l.flatMap fun t ↦ (ts t).map (Term.smul (lam ^ t.val))) i =
      (l.map fun t ↦ lam ^ t.val * termsWeight (ts t) i).sum := by
    intro l
    induction l with
    | nil => simp [termsWeight]
    | cons t l ih =>
      rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih, ← termsWeight_smul]
      simp [termsWeight, List.map_append, List.sum_append]
  have hw : termsWeight [Term.window start p (lam ^ J)] i =
      lam ^ J * (if start ≤ i ∧ i < start + 16 then eqEval (boolPoint 4 (i - start)) p else 0) := by
    simp only [termsWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Term.weight, hp,
      show 2 ^ 4 = 16 by rfl, eqk_eq_eqEval]
    split_ifs <;> simp
  rw [claimTerms, termsWeight, List.map_append, List.sum_append, ← termsWeight, ← termsWeight, e, hw, claimWeight,
    Fin.sum_univ_def]

end ZkMode

end
