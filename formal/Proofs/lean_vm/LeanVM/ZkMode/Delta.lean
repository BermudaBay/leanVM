module

public import LeanVM.ZkMode.Compose
public import LeanVM.ZkMode.Witness
public import LeanVM.ZkMode.Poly
public import LeanVM.Protocol.EndToEnd.Complete.Gkr

/-!
# The predicates fail with probability at most `δ`

`zkMode_zeroKnowledge_err` adds `δ ≥ Pr(¬ Run.Good)`. This file bounds it for uniform public coins:
the stack's two OOD points and mask point `p`, `λ`, the key's two OOD points, `α` and the outer
point `r`, the dummy rows' weights being `eq(r, rows)` and `eq(r, rows + 1)` (`Run.Matches`). Then
(`pr_not_good_le`)

  `Pr(¬ Run.Good) ≤ δ = 60 / 2^64 + (2 m_S + 2 m_K + 3 l + 2) / 2^192`,

for stacks of `4 + m_S` and key vectors of `4 + m_K` variables and `l` outer rounds, and
`zkMode_zeroKnowledge_delta` is the headline theorem with it.

* **Ranks.** With the OOD point `z = z_low ++ z_high` and the mask at word `16 a`, an OOD weight on
  mask word `j` is `eq(j, z_low) · eq(a, z_high)` (`oodWeight_split`), and the claim's is
  `λ^J eq(j, p)`. Scaling a weight by a nonzero `E` keeps the rank (`rank_scale`), so the rank is
  the core matrix's of the low points (`Witness.lean`) when `eq(a, z_high) ≠ 0` and `λ ≠ 0`. The core
  matrix `A` has full rank when `det(A B) ≠ 0` for the witness's right inverse `B`
  (`rank_of_det_ne`). In the `K`-limbs of the low points, `det(A B)` is a polynomial of degree
  `9 · 4 = 36` for the stack, `6 · 4 = 24` for the key, and `1` at the witness: Schwartz–Zippel over
  `K` bounds its zeros by `36 / 2^64` and `24 / 2^64`. The rank is over `K`, the limbs' field, so
  the count is over `K`.
* **Scalars**, Schwartz–Zippel over `E`: `eq(a, z_high) = 0` (degree `m`, four points), `λ = 0`,
  `α = 0`, `e₁ = 0`, `e₂ = 0`, `e₁ = e₂` (degree `l`, `1` or `1 - 0` at the cube point `rows`).
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Complete
  Finset

/-! ## Fractions of a finite type -/

open Classical in
/-- The fraction of a finite type where `P` holds. -/
noncomputable def frac {α : Type} [Fintype α] (P : α → Prop) : ℚ :=
  ((univ.filter P).card : ℚ) / Fintype.card α

theorem frac_mono {α : Type} [Fintype α] {P Q : α → Prop} (h : ∀ a, P a → Q a) : frac P ≤ frac Q := by
  classical
  unfold frac
  gcongr
  exact h _

theorem frac_or {α : Type} [Fintype α] (P Q : α → Prop) :
    frac (fun a ↦ P a ∨ Q a) ≤ frac P + frac Q := by
  classical
  unfold frac
  rw [← add_div]
  gcongr
  have : univ.filter (fun a ↦ P a ∨ Q a) ⊆ univ.filter P ∪ univ.filter Q := by
    intro a; simp only [mem_filter, mem_univ, true_and, mem_union]; exact id
  have h2 := (card_le_card this).trans (card_union_le _ _)
  convert (Nat.cast_le (α := ℚ)).mpr h2
  push_cast; rfl

theorem frac_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    frac (fun a ↦ P (e a)) = frac P := by
  classical
  unfold frac
  rw [Fintype.card_congr e]
  congr 2
  exact card_bij' (fun a _ ↦ e a) (fun b _ ↦ e.symm b) (by simp) (by simp) (by simp) (by simp)

/-- **Schwartz–Zippel as a fraction.** -/
theorem frac_zero_le {σ R : Type} [Field R] [Fintype R] [DecidableEq R] [Fintype σ] [DecidableEq σ]
    {d : Nat} {f : (σ → R) → R} (hf : IsPoly d f) {x₀ : σ → R} (h₀ : f x₀ ≠ 0) :
    frac (fun x ↦ f x = 0) ≤ d / Fintype.card R := by
  unfold frac
  convert hf.card_zero_le h₀ using 4
  ext; simp

/-- A uniform computation's probability is the fraction. -/
theorem Pr_uniform {α : Type} [Fintype α] {c : Coins α} (hc : c.UniformOn Set.univ) (P : α → Prop) :
    Pr c P = frac P := by
  classical
  rw [Pr_eq_exp, Exp_of_uniformOn hc, frac]
  simp [sum_boole, Set.ncard_univ, Nat.card_eq_fintype_card]

theorem Pr_mono {α : Type} (c : Coins α) {P Q : α → Prop} (h : ∀ a, P a → Q a) : Pr c P ≤ Pr c Q := by
  classical
  rw [Pr_eq_exp, Pr_eq_exp]
  refine Exp_mono c fun a ↦ ?_
  by_cases hP : P a
  · simp [hP, h a hP]
  · by_cases hQ : Q a <;> simp [hP, hQ]

/-! ## Polynomials in the limbs -/

/-- The limbs of a vector of `E`, a vector of `K`. -/
def limbsEquiv (σ : Type) : (σ → E) ≃ (σ × Fin 3 → K) where
  toFun x sl := (x sl.1).limb sl.2
  invFun y s := E.ofLimbs (y (s, 0)) (y (s, 1)) (y (s, 2))
  left_inv x := funext fun s ↦ ofLimbs_limb (x s)
  right_inv y := funext fun ⟨s, l⟩ ↦ by fin_cases l <;> simp

/-- **Schwartz–Zippel over `K`** for a polynomial in the limbs of uniform `E` values. -/
theorem frac_limbs_zero_le {σ : Type} [Fintype σ] [DecidableEq σ] {d : Nat}
    {g : (σ × Fin 3 → K) → K} (hg : IsPoly d g) {x₀ : σ → E} (h₀ : g (limbsEquiv σ x₀) ≠ 0) :
    frac (fun x : σ → E ↦ g (limbsEquiv σ x) = 0) ≤ d / 2 ^ 64 := by
  rw [frac_equiv (limbsEquiv σ) fun y ↦ g y = 0]
  refine (frac_zero_le hg h₀).trans_eq ?_
  simp only [K.card]
  norm_num

/-- **Schwartz–Zippel over `E`.** -/
theorem frac_E_zero_le {σ : Type} [Fintype σ] [DecidableEq σ] {d : Nat} {f : (σ → E) → E}
    (hf : IsPoly d f) {x₀ : σ → E} (h₀ : f x₀ ≠ 0) : frac (fun x ↦ f x = 0) ≤ d / 2 ^ 192 := by
  refine (frac_zero_le hf h₀).trans_eq ?_
  simp only [E.card]
  norm_num

/-- An `E`-valued function of `K` arguments whose limbs are polynomials of degree at most `d`. -/
def IsPolyE {σ : Type} (d : Nat) (F : (σ → K) → E) : Prop := ∀ l, IsPoly d fun y ↦ (F y).limb l

namespace IsPolyE

variable {σ : Type}

theorem const (e : E) : IsPolyE (σ := σ) 0 fun _ ↦ e := fun _ ↦ IsPoly.const _

theorem mono {d e : Nat} {F : (σ → K) → E} (h : IsPolyE d F) (hde : d ≤ e) : IsPolyE e F :=
  fun l ↦ (h l).mono hde

theorem congr {d : Nat} {F G : (σ → K) → E} (h : IsPolyE d F) (e : ∀ y, F y = G y) : IsPolyE d G :=
  fun l ↦ (h l).congr fun y ↦ by rw [e]

theorem ofLimbs (i₀ i₁ i₂ : σ) : IsPolyE 1 fun y ↦ E.ofLimbs (y i₀) (y i₁) (y i₂) := fun l ↦ by
  fin_cases l <;> simpa using IsPoly.var _

theorem add {d e : Nat} {F G : (σ → K) → E} (hF : IsPolyE d F) (hG : IsPolyE e G) :
    IsPolyE (max d e) fun y ↦ F y + G y :=
  fun l ↦ ((hF l).add (hG l)).congr fun _ ↦ (limb_add _ _ _).symm

theorem limb_mul (x z : E) (l : Fin 3) : (x * z).limb l =
    ![x.limb 0 * z.limb 0 + x.limb 1 * z.limb 2 + x.limb 2 * z.limb 1,
      x.limb 0 * z.limb 1 + x.limb 1 * z.limb 0 + x.limb 1 * z.limb 2 + x.limb 2 * z.limb 1 +
        x.limb 2 * z.limb 2,
      x.limb 0 * z.limb 2 + x.limb 1 * z.limb 1 + x.limb 2 * z.limb 0 + x.limb 2 * z.limb 2] l := by
  have h := mul_limbs (x.limb 0) (x.limb 1) (x.limb 2) (z.limb 0) (z.limb 1) (z.limb 2)
  rw [ofLimbs_limb, ofLimbs_limb] at h
  rw [h, limb_ofLimbs]

theorem mul {d e : Nat} {F G : (σ → K) → E} (hF : IsPolyE d F) (hG : IsPolyE e G) :
    IsPolyE (d + e) fun y ↦ F y * G y := by
  have m : ∀ i j, IsPoly (d + e) fun y ↦ (F y).limb i * (G y).limb j := fun i j ↦ (hF i).mul (hG j)
  have a : ∀ {f g : (σ → K) → K}, IsPoly (d + e) f → IsPoly (d + e) g →
      IsPoly (d + e) fun y ↦ f y + g y := fun hf hg ↦ by simpa using hf.add hg
  intro l
  fin_cases l
  · exact (a (a (m 0 0) (m 1 2)) (m 2 1)).congr fun y ↦ by rw [limb_mul]; rfl
  · exact (a (a (a (a (m 0 1) (m 1 0)) (m 1 2)) (m 2 1)) (m 2 2)).congr fun y ↦ by rw [limb_mul]; rfl
  · exact (a (a (a (m 0 2) (m 1 1)) (m 2 0)) (m 2 2)).congr fun y ↦ by rw [limb_mul]; rfl

end IsPolyE

theorem eqEval_nil_left (b : List E) : eqEval [] b = 1 := by simp [eqEval]

/-- **`eq(b, ·)` of `K`-polynomial coordinates** of degree `1` has degree the coordinates' count. -/
theorem IsPolyE.eqEval {σ : Type} :
    ∀ (bs : List E) (L : List ((σ → K) → E)), (∀ F ∈ L, IsPolyE 1 F) →
      IsPolyE L.length fun y ↦ eqEval bs (L.map (· y))
  | [], L, _ => ((IsPolyE.const 1).mono (Nat.zero_le _)).congr fun _ ↦ (eqEval_nil_left _).symm
  | _ :: _, [], _ => (IsPolyE.const 1).congr fun y ↦ by simp
  | b :: bs, F :: L, h => by
    have := (((IsPolyE.const (1 + b)).add (h F List.mem_cons_self)).mul
      (IsPolyE.eqEval bs L fun G hG ↦ h G (List.mem_cons_of_mem _ hG)))
    simp only [Nat.zero_max] at this
    exact (this.mono (by simp [Nat.add_comm])).congr fun y ↦ by simp [eqEval_cons]

/-- **`eq(b, ·)` of `E`-polynomial coordinates** of degree `1`. -/
theorem IsPoly.eqEval {σ : Type} :
    ∀ (bs : List E) (L : List ((σ → E) → E)), (∀ F ∈ L, IsPoly 1 F) →
      IsPoly L.length fun x ↦ eqEval bs (L.map (· x))
  | [], L, _ => ((IsPoly.const 1).mono (Nat.zero_le _)).congr fun _ ↦ (eqEval_nil_left _).symm
  | _ :: _, [], _ => (IsPoly.const 1).congr fun y ↦ by simp
  | b :: bs, F :: L, h => by
    have := (((IsPoly.const (1 + b)).add (h F List.mem_cons_self)).mul
      (IsPoly.eqEval bs L fun G hG ↦ h G (List.mem_cons_of_mem _ hG)))
    simp only [Nat.zero_max] at this
    exact (this.mono (by simp [Nat.add_comm])).congr fun y ↦ by simp [eqEval_cons]

/-! ## Ranks -/

/-- **Onto shares give full rank.** -/
theorem rank_of_surjective {r m : Nat} (c : Fin r → Nat → E) (start : Nat)
    (h : Function.Surjective (shareHom m c start)) : (maskMatrix m c start).rank = 3 * r := by
  refine le_antisymm ((Matrix.rank_le_card_height _).trans_eq (by simp [mul_comm])) ?_
  have htop : LinearMap.range (maskMatrix m c start).mulVecLin = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun v ↦ ?_
    obtain ⟨mask, hmask⟩ := h fun k ↦ E.ofLimbs (v (k, 0)) (v (k, 1)) (v (k, 2))
    refine ⟨mask, funext fun ⟨k, l⟩ ↦ ?_⟩
    rw [Matrix.mulVecLin_apply, ← limb_shareHom, hmask]
    fin_cases l <;> simp
  rw [Matrix.rank, htop, finrank_top, Module.finrank_fintype_fun_eq_card]
  simp [mul_comm]

/-- **Scaling the weights by nonzero `E` values keeps full rank.** -/
theorem rank_scale {r m : Nat} (s : Fin r → E) (hs : ∀ k, s k ≠ 0) (u : Fin r → Nat → E) (start : Nat)
    (hu : (maskMatrix m u start).rank = 3 * r) :
    (maskMatrix m (fun k i ↦ s k * u k i) start).rank = 3 * r := by
  refine rank_of_surjective _ _ fun t ↦ ?_
  obtain ⟨mask, h⟩ := shareHom_surjective u start hu fun k ↦ (s k)⁻¹ * t k
  refine ⟨mask, funext fun k ↦ ?_⟩
  have := congrFun h k
  simp only [shareHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, maskShare] at this ⊢
  simp_rw [mul_assoc, ← Finset.mul_sum, this, ← mul_assoc, mul_inv_cancel₀ (hs k), one_mul]

/-- **A core matrix with `det(A B) ≠ 0` has full rank.** -/
theorem rank_of_det_ne {r : Nat} (A : Matrix (Fin r × Fin 3) (Fin 16) K)
    (B : Matrix (Fin 16) (Fin r × Fin 3) K) (h : (A * B).det ≠ 0) : A.rank = 3 * r := by
  refine le_antisymm ((A.rank_le_card_height).trans_eq (by simp [mul_comm])) ?_
  have := Matrix.rank_mul_le_left A B
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))] at this
  simpa [mul_comm] using this

/-- **An OOD weight on the mask words**: `eq(j, z_low) · eq(a, z_high)` at word `16 a + j`. -/
theorem oodWeight_split {m : Nat} (a : Nat) (zl zh : List E) (hzl : zl.length = 4) (j : Fin 16) :
    oodWeight (4 + m) (zl ++ zh) (16 * a + j) = eqEval (boolPoint 4 j) zl * eqEval (boolPoint m a) zh := by
  rw [oodWeight, show 16 * a + j.val = j.val + 2 ^ 4 * a by omega,
    Front.boolPoint_add_two_pow_mul 4 m j a j.isLt,
    eqEval_append _ _ _ _ (by rw [length_boolPoint, hzl])]

/-- `eqk`, the outer proof's `eq(r, x)`, is `eq(bits x, r)`. -/
theorem eqk_eq_eqEval : ∀ (p : List E) (x : Nat), eqk p x = eqEval (boolPoint p.length x) p
  | [], _ => by simp [eqk, boolPoint, eqEval]
  | z :: ps, x => by
    rw [List.length_cons, boolPoint_succ, eqEval_cons, eqk, eqk_eq_eqEval ps (x / 2), Nat.testBit_zero]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · simp [h]
    · simp [h, show (1 : E) + 1 = 0 from CharTwo.add_self_eq_zero 1]

theorem ofFn_getD {n : Nat} (L : List E) (h : L.length = n) : List.ofFn (fun i : Fin n ↦ L.getD i 0) = L := by
  subst h
  apply List.ext_getElem <;> simp

/-! ## The challenges `Run.Good` reads -/

/-- **The coordinates of the challenges `Run.Good` reads**: the low four of the stack's two OOD
points and of the mask point `p`; the high `m_S` of the two OOD points; `λ`; the low four and the
high `m_K` of the key's two OOD points; `α`; the outer point `r`. -/
abbrev Coord (mS mK l : Nat) : Type :=
  (Fin 3 × Fin 4) ⊕ (Fin 2 × Fin mS) ⊕ Unit ⊕ (Fin 2 × Fin 4) ⊕ (Fin 2 × Fin mK) ⊕ Unit ⊕ Fin l

namespace Coord

variable {mS mK l : Nat}

/-- The stack's low points: the two OOD points' and `p`. -/
def sLow (x : Coord mS mK l → E) (k : Fin 3) : List E := List.ofFn fun i ↦ x (.inl (k, i))
def sHigh (x : Coord mS mK l → E) (k : Fin 2) : List E := List.ofFn fun i ↦ x (.inr (.inl (k, i)))
def lam (x : Coord mS mK l → E) : E := x (.inr (.inr (.inl ())))
def kLow (x : Coord mS mK l → E) (k : Fin 2) : List E :=
  List.ofFn fun i ↦ x (.inr (.inr (.inr (.inl (k, i)))))
def kHigh (x : Coord mS mK l → E) (k : Fin 2) : List E :=
  List.ofFn fun i ↦ x (.inr (.inr (.inr (.inr (.inl (k, i))))))
def alpha (x : Coord mS mK l → E) : E := x (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
def pt (x : Coord mS mK l → E) : List E := List.ofFn fun i ↦ x (.inr (.inr (.inr (.inr (.inr (.inr i))))))

end Coord

open Coord

/-- **The public shape** `Run.Good` depends on: a stack of `4 + m_S` variables with its mask at word
`16 a_S`, a key vector of `4 + m_K` with its mask at `16 a_K`, and `l` outer rounds with the dummy
rows at the cube points `rows`, `rows + 1`. -/
structure Shape where
  mS : Nat
  aS : Nat
  mK : Nat
  aK : Nat
  l : Nat
  rows : Nat
  aS_lt : aS < 2 ^ mS
  rows_fit : rows + 2 ≤ 2 ^ l

/-- **`δ`**: `60 / 2^64` for the two ranks' cores, `1 / 2^192` per degree of the scalar conditions. -/
def Shape.delta (sh : Shape) : ℚ := 60 / 2 ^ 64 + (2 * sh.mS + 2 * sh.mK + 3 * sh.l + 2) / 2 ^ 192

/-- **A `Run` built from the challenges** `x`: the OOD points, `p`, `λ`, `α` and the outer point `r`
are `x`'s; the plain claims vanish past the placements, before the stack's mask. -/
structure Run.Matches {PS PK : Type} (r : Run PS PK) (sh : Shape) (x : Coord sh.mS sh.mK sh.l → E) :
    Prop where
  stackVars : r.stackVars = 4 + sh.mS
  stackOod : r.stackOod = (sLow x 0 ++ sHigh x 0, sLow x 1 ++ sHigh x 1)
  stackMaskAt : r.stackMaskAt = 16 * sh.aS
  stackWeight : ∃ (J : Nat) (w : Fin J → Nat → E) (placementsEnd : Nat),
    (∀ t i, placementsEnd ≤ i → w t i = 0) ∧ placementsEnd ≤ 16 * sh.aS ∧
      r.stackWeight = claimWeight (lam x) w (sLow x 2) (16 * sh.aS)
  keyVars : r.keyVars = 4 + sh.mK
  keyOod : r.keyOod = (kLow x 0 ++ kHigh x 0, kLow x 1 ++ kHigh x 1)
  keyMaskAt : r.keyMaskAt = 16 * sh.aK
  alpha : r.alpha = Coord.alpha x
  rows : r.rows = sh.rows
  point : List.ofFn r.point = pt x

/-- The stack core's `det(A B)`. -/
noncomputable def stackDet {mS mK l : Nat} (x : Coord mS mK l → E) : K :=
  (maskMatrix 16 (coreWeights (sLow x)) 0 * invOf (r := 3) stackB).det

/-- The key core's `det(A B)`. -/
noncomputable def keyDet {mS mK l : Nat} (x : Coord mS mK l → E) : K :=
  (maskMatrix 16 (coreWeights (kLow x)) 0 * invOf (r := 2) keyB).det

/-- **The bad challenges**: one of the eleven polynomials vanishes. -/
def Bad (sh : Shape) (x : Coord sh.mS sh.mK sh.l → E) : Prop :=
  stackDet x = 0 ∨ keyDet x = 0 ∨
  eqEval (boolPoint sh.mS sh.aS) (sHigh x 0) = 0 ∨ eqEval (boolPoint sh.mS sh.aS) (sHigh x 1) = 0 ∨
  eqEval (boolPoint sh.mK sh.aK) (kHigh x 0) = 0 ∨ eqEval (boolPoint sh.mK sh.aK) (kHigh x 1) = 0 ∨
  lam x = 0 ∨ Coord.alpha x = 0 ∨
  eqEval (boolPoint sh.l sh.rows) (pt x) = 0 ∨ eqEval (boolPoint sh.l (sh.rows + 1)) (pt x) = 0 ∨
  eqEval (boolPoint sh.l sh.rows) (pt x) - eqEval (boolPoint sh.l (sh.rows + 1)) (pt x) = 0

theorem length_sLow {mS mK l : Nat} (x : Coord mS mK l → E) (k : Fin 3) : (sLow x k).length = 4 := by
  simp [sLow]

theorem length_kLow {mS mK l : Nat} (x : Coord mS mK l → E) (k : Fin 2) : (kLow x k).length = 4 := by
  simp [kLow]

/-- **Good challenges keep the predicates.** -/
theorem Run.Matches.good {PS PK : Type} {r : Run PS PK} {sh : Shape} {x : Coord sh.mS sh.mK sh.l → E}
    (hm : r.Matches sh x) (hb : ¬ Bad sh x) : r.Good := by
  simp only [Bad, not_or] at hb
  obtain ⟨hS, hK, hS0, hS1, hK0, hK1, hlam, halpha, he₁, he₂, he₁₂⟩ := hb
  obtain ⟨J, w, pe, hw, hpe, hW⟩ := hm.stackWeight
  have fits : ∀ m a : Nat, a < 2 ^ m → 16 * a + 16 ≤ 2 ^ (4 + m) := fun m a h ↦ by
    rw [pow_add]; omega
  have hlen : (List.ofFn r.point).length = sh.l := by rw [hm.point]; simp [pt]
  have he : ∀ b, r.eqr b = eqEval (boolPoint sh.l b) (pt x) := fun b ↦ by
    rw [Run.eqr, eqk_eq_eqEval, hlen, hm.point]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm.stackOod, hm.stackVars]; simp [sLow, sHigh]; omega
  · rw [hm.stackMaskAt, hm.stackVars]; exact fits _ _ sh.aS_lt
  · have e : maskMatrix 16 (stackWeights r.stackVars r.stackOod.1 r.stackOod.2 r.stackWeight) r.stackMaskAt =
        maskMatrix 16 (fun k i ↦ ![eqEval (boolPoint sh.mS sh.aS) (sHigh x 0),
          eqEval (boolPoint sh.mS sh.aS) (sHigh x 1), lam x ^ J] k * coreWeights (sLow x) k i) 0 := by
      ext ⟨k, l⟩ j
      rw [hm.stackVars, hm.stackOod, hm.stackMaskAt, hW]
      fin_cases k <;>
        simp [maskMatrix, stackWeights, coreWeights, oodWeight_split _ _ _ (length_sLow x _),
          claimWeight_on_mask _ w _ hw hpe] <;> rw [mul_comm]
    rw [e]
    refine rank_scale _ (fun k ↦ ?_) _ _ (rank_of_det_ne _ _ hS)
    fin_cases k
    · exact hS0
    · exact hS1
    · exact pow_ne_zero _ hlam
  · have e : maskMatrix 16 (keyWeights r.keyVars r.keyOod.1 r.keyOod.2) r.keyMaskAt =
        maskMatrix 16 (fun k i ↦ ![eqEval (boolPoint sh.mK sh.aK) (kHigh x 0),
          eqEval (boolPoint sh.mK sh.aK) (kHigh x 1)] k * coreWeights (kLow x) k i) 0 := by
      ext ⟨k, l⟩ j
      rw [hm.keyVars, hm.keyOod, hm.keyMaskAt]
      fin_cases k <;>
        simp [maskMatrix, keyWeights, coreWeights, oodWeight_split _ _ _ (length_kLow x _)] <;> rw [mul_comm]
    rw [e]
    refine rank_scale _ (fun k ↦ ?_) _ _ (rank_of_det_ne _ _ hK)
    fin_cases k
    · exact hK0
    · exact hK1
  · rw [hm.alpha]; exact halpha
  · rw [Run.e₁, he, hm.rows]; exact he₁
  · rw [Run.e₂, he, hm.rows]; exact he₂
  · rw [Run.e₁, Run.e₂, he, he, hm.rows]; exact fun h ↦ he₁₂ (sub_eq_zero.mpr h)

/-! ## Each bad event's probability -/

/-- **A core's `det(A B)` is a polynomial of degree `3 r · 4` in the limbs** of the points. -/
theorem coreDet_poly {σ : Type} {r : Nat} (pts : Fin r → Fin 4 → σ) (B : Matrix (Fin 16) (Fin r × Fin 3) K) :
    IsPoly (Fintype.card (Fin r × Fin 3) * 4) fun y : σ × Fin 3 → K ↦
      (maskMatrix 16 (coreWeights fun k ↦ List.ofFn fun i ↦
        E.ofLimbs (y (pts k i, 0)) (y (pts k i, 1)) (y (pts k i, 2))) 0 * B).det := by
  have hE : ∀ (k : Fin r) (j : Nat), IsPolyE 4 fun y : σ × Fin 3 → K ↦ eqEval (boolPoint 4 j)
      (List.ofFn fun i ↦ E.ofLimbs (y (pts k i, 0)) (y (pts k i, 1)) (y (pts k i, 2))) := fun k j ↦ by
    have := IsPolyE.eqEval (boolPoint 4 j)
      (List.ofFn fun i (y : σ × Fin 3 → K) ↦ E.ofLimbs (y (pts k i, 0)) (y (pts k i, 1)) (y (pts k i, 2)))
      (by simp only [List.mem_ofFn]; rintro _ ⟨i, rfl⟩; exact IsPolyE.ofLimbs _ _ _)
    rw [List.length_ofFn] at this
    exact this.congr fun y ↦ by simp
  refine (IsPoly.det (d := 4) fun a b ↦ IsPoly.sum (univ : Finset (Fin 16)) fun j _ ↦
    ((hE a.1 (0 + (j : Nat)) a.2).mul (IsPoly.const (B j b)))).congr fun y ↦ ?_
  congr 1

/-- The stack's witness points at the low coordinates. -/
def stackX₀ {mS mK l : Nat} : Coord mS mK l → E
  | .inl (k, i) => (![stackPoint0, stackPoint1, stackPoint2] k).getD i 0
  | _ => 0

/-- The key's witness points at the low coordinates. -/
def keyX₀ {mS mK l : Nat} : Coord mS mK l → E
  | .inr (.inr (.inr (.inl (k, i)))) => (![keyPoint0, keyPoint1] k).getD i 0
  | _ => 0

theorem frac_stackDet_le (mS mK l : Nat) :
    frac (fun x : Coord mS mK l → E ↦ stackDet x = 0) ≤ (36 : ℕ) / 2 ^ 64 := by
  have hg := coreDet_poly (σ := Coord mS mK l) (fun k i ↦ .inl (k, i)) (invOf (r := 3) stackB)
  have h₀ : sLow (stackX₀ (mS := mS) (mK := mK) (l := l)) = ![stackPoint0, stackPoint1, stackPoint2] :=
    funext fun k ↦ ofFn_getD _ (by fin_cases k <;> rfl)
  have := frac_limbs_zero_le hg (x₀ := stackX₀) (by
    change stackDet ((limbsEquiv _).symm (limbsEquiv _ stackX₀)) ≠ 0
    rw [Equiv.symm_apply_apply, stackDet, h₀, stack_core_inv, Matrix.det_one]
    exact one_ne_zero)
  refine (frac_mono fun x hx ↦ ?_).trans (this.trans_eq (by simp))
  change stackDet ((limbsEquiv _).symm (limbsEquiv _ x)) = 0
  rwa [Equiv.symm_apply_apply]

theorem frac_keyDet_le (mS mK l : Nat) :
    frac (fun x : Coord mS mK l → E ↦ keyDet x = 0) ≤ (24 : ℕ) / 2 ^ 64 := by
  have hg := coreDet_poly (σ := Coord mS mK l) (fun k i ↦ .inr (.inr (.inr (.inl (k, i)))))
    (invOf (r := 2) keyB)
  have h₀ : kLow (keyX₀ (mS := mS) (mK := mK) (l := l)) = ![keyPoint0, keyPoint1] :=
    funext fun k ↦ ofFn_getD _ (by fin_cases k <;> rfl)
  have := frac_limbs_zero_le hg (x₀ := keyX₀) (by
    change keyDet ((limbsEquiv _).symm (limbsEquiv _ keyX₀)) ≠ 0
    rw [Equiv.symm_apply_apply, keyDet, h₀, key_core_inv, Matrix.det_one]
    exact one_ne_zero)
  refine (frac_mono fun x hx ↦ ?_).trans (this.trans_eq (by simp))
  change keyDet ((limbsEquiv _).symm (limbsEquiv _ x)) = 0
  rwa [Equiv.symm_apply_apply]

/-- `eq(b, ·)` of `n` distinct coordinates is a polynomial of degree `n`. -/
theorem eqEval_coords_poly {σ : Type} {n : Nat} (b : Nat) (idx : Fin n → σ) :
    IsPoly n fun x : σ → E ↦ eqEval (boolPoint n b) (List.ofFn fun i ↦ x (idx i)) := by
  have := IsPoly.eqEval (boolPoint n b) (List.ofFn fun i (x : σ → E) ↦ x (idx i))
    (by simp only [List.mem_ofFn]; rintro _ ⟨i, rfl⟩; exact IsPoly.var _)
  rw [List.length_ofFn] at this
  exact this.congr fun x ↦ by simp [List.map_ofFn, Function.comp_def]

/-- A vector with the cube point `b` at the coordinates `idx`. -/
noncomputable def cubeAt {σ : Type} {n : Nat} (idx : Fin n → σ) (b : Nat) : σ → E :=
  Function.extend idx (fun i ↦ (boolPoint n b).getD i 0) 0

theorem ofFn_cubeAt {σ : Type} {n : Nat} {idx : Fin n → σ} (hidx : Function.Injective idx) (b : Nat) :
    (List.ofFn fun i ↦ cubeAt idx b (idx i)) = boolPoint n b := by
  simp only [cubeAt, hidx.extend_apply]
  exact ofFn_getD _ (length_boolPoint _ _)

/-- **`eq(b, ·) = 0`** at `n` uniform coordinates: at most `n / 2^192`. -/
theorem frac_eqEval_le {σ : Type} [Fintype σ] [DecidableEq σ] {n : Nat} (b : Nat) {idx : Fin n → σ}
    (hidx : Function.Injective idx) :
    frac (fun x : σ → E ↦ eqEval (boolPoint n b) (List.ofFn fun i ↦ x (idx i)) = 0) ≤ (n : ℕ) / 2 ^ 192 :=
  frac_E_zero_le (eqEval_coords_poly b idx) (x₀ := cubeAt idx b) (by
    rw [ofFn_cubeAt hidx, eqEval_boolPoint_self]; exact one_ne_zero)

/-- **`eq(b, ·) = eq(b', ·)`** for distinct cube points: at most `n / 2^192`. -/
theorem frac_eqEval_sub_le {σ : Type} [Fintype σ] [DecidableEq σ] {n b b' : Nat} (hb : b < 2 ^ n)
    (hb' : b' < 2 ^ n) (hne : b ≠ b') {idx : Fin n → σ} (hidx : Function.Injective idx) :
    frac (fun x : σ → E ↦ eqEval (boolPoint n b) (List.ofFn fun i ↦ x (idx i)) -
      eqEval (boolPoint n b') (List.ofFn fun i ↦ x (idx i)) = 0) ≤ (n : ℕ) / 2 ^ 192 := by
  have hf := (eqEval_coords_poly b idx).add ((IsPoly.const (-1)).mul (eqEval_coords_poly b' idx))
  rw [Nat.zero_add, max_self] at hf
  refine frac_E_zero_le (hf.congr fun x ↦ by ring) (x₀ := cubeAt idx b) ?_
  rw [ofFn_cubeAt hidx, eqEval_boolPoint_self,
    Complete.eqEval_boolPoint_boolPoint n b' b hb' hb]
  simp [Ne.symm hne]

/-- **A coordinate is `0`**: probability `1 / 2^192`. -/
theorem frac_var_le {σ : Type} [Fintype σ] [DecidableEq σ] (c : σ) :
    frac (fun x : σ → E ↦ x c = 0) ≤ (1 : ℕ) / 2 ^ 192 :=
  frac_E_zero_le (IsPoly.var c) (x₀ := fun _ ↦ 1) one_ne_zero

/-- **The bad challenges have probability at most `δ`.** -/
theorem frac_bad_le (sh : Shape) : frac (Bad sh) ≤ sh.delta := by
  have inj2 : ∀ {β γ : Type} (f : β → γ), Function.Injective f → ∀ (k : Fin 2) {n : Nat}
      (g : Fin 2 × Fin n → β), Function.Injective g → Function.Injective fun i : Fin n ↦ f (g (k, i)) :=
    fun f hf k _ g hg i j h ↦ by simpa using hg (hf h)
  have hS : ∀ k : Fin 2, frac (fun x : Coord sh.mS sh.mK sh.l → E ↦
      eqEval (boolPoint sh.mS sh.aS) (sHigh x k) = 0) ≤ (sh.mS : ℕ) / 2 ^ 192 := fun k ↦
    frac_eqEval_le _ (inj2 _ Sum.inr_injective k _ Sum.inl_injective)
  have hK : ∀ k : Fin 2, frac (fun x : Coord sh.mS sh.mK sh.l → E ↦
      eqEval (boolPoint sh.mK sh.aK) (kHigh x k) = 0) ≤ (sh.mK : ℕ) / 2 ^ 192 := fun k ↦
    frac_eqEval_le _ (inj2 (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)
      (Sum.inr_injective.comp (Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inr_injective)))
      k _ Sum.inl_injective)
  have hr : Function.Injective fun i : Fin sh.l ↦
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) : Coord sh.mS sh.mK sh.l) :=
    fun i j h ↦ by simpa using h
  have he₁ := frac_eqEval_le (σ := Coord sh.mS sh.mK sh.l) sh.rows hr
  have he₂ := frac_eqEval_le (σ := Coord sh.mS sh.mK sh.l) (sh.rows + 1) hr
  have he₁₂ := frac_eqEval_sub_le (σ := Coord sh.mS sh.mK sh.l) (b := sh.rows) (b' := sh.rows + 1)
    (by have := sh.rows_fit; omega) (by have := sh.rows_fit; omega) (by omega) hr
  have hsum : frac (Bad sh) ≤ (36 : ℕ) / 2 ^ 64 + ((24 : ℕ) / 2 ^ 64 + ((sh.mS : ℕ) / 2 ^ 192 +
      ((sh.mS : ℕ) / 2 ^ 192 + ((sh.mK : ℕ) / 2 ^ 192 + ((sh.mK : ℕ) / 2 ^ 192 + ((1 : ℕ) / 2 ^ 192 +
      ((1 : ℕ) / 2 ^ 192 + ((sh.l : ℕ) / 2 ^ 192 + ((sh.l : ℕ) / 2 ^ 192 + (sh.l : ℕ) / 2 ^ 192))))))))) := by
    unfold Bad
    refine (frac_or _ _).trans (add_le_add (frac_stackDet_le _ _ _) ?_)
    refine (frac_or _ _).trans (add_le_add (frac_keyDet_le _ _ _) ?_)
    refine (frac_or _ _).trans (add_le_add (hS 0) ?_)
    refine (frac_or _ _).trans (add_le_add (hS 1) ?_)
    refine (frac_or _ _).trans (add_le_add (hK 0) ?_)
    refine (frac_or _ _).trans (add_le_add (hK 1) ?_)
    refine (frac_or _ _).trans (add_le_add (frac_var_le _) ?_)
    refine (frac_or _ _).trans (add_le_add (frac_var_le _) ?_)
    refine (frac_or _ _).trans (add_le_add he₁ ?_)
    exact (frac_or _ _).trans (add_le_add he₂ he₁₂)
  refine hsum.trans_eq ?_
  unfold Shape.delta
  push_cast
  ring

/-! ## The bound on `δ`, and zero knowledge with it -/

/-- **`Pr(¬ Run.Good) ≤ δ`** for uniform public coins: if the coordinates the predicates read are
uniform and the `Run` is built from them (`Run.Matches`), the predicates fail with probability at
most `sh.delta = 60 / 2^64 + (2 m_S + 2 m_K + 3 l + 2) / 2^192`. -/
theorem pr_not_good_le {PS PK Ch : Type} (challenges : Coins Ch) (run : Ch → Run PS PK) (sh : Shape)
    (coords : Ch → Coord sh.mS sh.mK sh.l → E) (hu : (coords <$> challenges).UniformOn Set.univ)
    (hm : ∀ ch, (run ch).Matches sh (coords ch)) :
    Pr challenges (fun ch ↦ ¬ (run ch).Good) ≤ sh.delta :=
  calc Pr challenges (fun ch ↦ ¬ (run ch).Good)
      ≤ Pr challenges (fun ch ↦ Bad sh (coords ch)) :=
        Pr_mono _ fun ch h ↦ by_contra fun hb ↦ h ((hm ch).good hb)
    _ = frac (Bad sh) := by rw [← Pr_map, Pr_uniform hu]
    _ ≤ sh.delta := frac_bad_le sh

/-- **zk-mode proofs are zero knowledge, with `δ` bounded**: `zkMode_zeroKnowledge_err` at
`δ = sh.delta` for public coins uniform on the coordinates `Run.Good` reads (`pr_not_good_le`). -/
theorem zkMode_zeroKnowledge_delta {PS PK Statement Witness Ch : Type} (challenges : ZkPublic Statement → Coins Ch)
    (run : ZkPublic Statement → Ch → Run PS PK)
    (secret : (pub : ZkPublic Statement) → Witness → (ch : Ch) → Secret (run pub ch))
    (pub : ZkPublic Statement) (w : Witness) (sh : Shape) (coords : Ch → Coord sh.mS sh.mK sh.l → E)
    (hu : (coords <$> challenges pub).UniformOn Set.univ) (hm : ∀ ch, (run pub ch).Matches sh (coords ch))
    {εS εK : Rat} (hεS : 0 ≤ εS) (hεK : 0 ≤ εK)
    (hZS : ∀ ch, (run pub ch).stackOpening.Zk (run pub ch).stackClaim εS)
    (hZK : ∀ ch, (run pub ch).keyOpening.Zk (run pub ch).keyClaim εK)
    (hrows : ∀ ch, (secret pub w ch).RowsHold) :
    Close (proverView challenges run secret pub w) (simulatorView challenges run pub)
      (εS + εK + 1 / 2 ^ 192 + sh.delta) :=
  zkMode_zeroKnowledge_err challenges run secret pub w hεS hεK
    (pr_not_good_le (challenges pub) (run pub) sh coords hu hm) hZS hZK hrows

end ZkMode

end
