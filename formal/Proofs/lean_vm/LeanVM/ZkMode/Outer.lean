module

public import LeanVM.ZkMode.Law
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ReduceModChar

/-!
# Lemma S: the outer proof's revealed values

`doc/zk-mode-192.md` §2.6 and §4, Lemma S. The outer proof is a Spartan over the record's rows and
two dummy rows `(u₁, v₁, u₁v₁)`, `(u₂, v₂, u₂v₂)` of the key vector, made zero knowledge as Libra is:
the mask `g = g_c + Σ_j (g_j0 + g_j1 X_j) X_j`, `2l + 1` uniform coefficients. For fixed challenges
(`τ`, `α`, the rounds' `r`) it reveals:

* `s_g = g_c + Σ_j τ_j (g_j0 + g_j1)` and each round's linear and square coefficients,
  `α g_i0 + L_i` and `α g_i1 + S_i`, `L_i`, `S_i` the rows' share (`libraMessages`): `2l + 1` values
  of `2l + 1` uniform coefficients, a bijection when `α ≠ 0`, so uniform whatever the rows
  (`libra_uniform`);
* the sides `a = A + e₁u₁ + e₂u₂`, `b = B + e₁v₁ + e₂v₂`, `c = C + e₁u₁v₁ + e₂u₂v₂` (`sides`), with
  `A, B, C` the record rows' share and `e_k = eq(r, row_k)` the dummy rows' weights. With
  `e₂ ≠ 0`, `(a, b)` takes the place of `(u₂, v₂)`, and `c` is `C + a'b'/e₂ + κ u₁v₁ +
  (e₁/e₂)(b'u₁ + a'v₁)` with `a' = a + A`, `b' = b + B` and the `uv` coefficient `κ = e₁(e₁ + e₂)/e₂`
  (`sides_c`), nonzero when `e₁ ≠ 0` and `e₁ ≠ e₂` (`kappa_ne_zero`). So `c` is `κUV + δ` for `U, V`
  uniform: within `1/|E|` of uniform, though not uniform (`κUV` is `0` too often). The sides are
  within `1/2^192` of a uniform triple whatever `A, B, C` (`sides_close`).

`outer_close`: the outer proof's revealed values, the Libra messages and the sides, are within
`1/2^192` of uniform ones when `α ≠ 0`, `e₁, e₂ ≠ 0` and `e₁ ≠ e₂` (the Rust checks `α ≠ 0` as `α`
is drawn, the rest in `challenges_hide`: `Extracted/Spartan.lean`). Its last two values, the claims on the key vector, are the verifier's
functions of these.
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM.Parameters Finset

/-! ## Libra's mask -/

/-- **The Libra messages** of the mask `g = (g_c, (g_i0, g_i1)_i)` at fixed challenges `τ`, `α`, the
rows' shares `L_i`, `S_i` of the rounds' linear and square coefficients given: `s_g`, then each
round's two coefficients. -/
def libraMessages {l : Nat} (tau : Fin l → E) (alpha : E) (L S : Fin l → E)
    (g : E × (Fin l → E × E)) : E × (Fin l → E × E) :=
  (g.1 + ∑ j, tau j * ((g.2 j).1 + (g.2 j).2), fun i ↦ (alpha * (g.2 i).1 + L i, alpha * (g.2 i).2 + S i))

/-- A uniform pair of `E`. -/
def uniformPair : Coins (E × E) := do
  let a ← LeanPcs.uniformElement; let b ← LeanPcs.uniformElement; pure (a, b)

theorem uniformPair_uniformOn : uniformPair.UniformOn Set.univ := by
  have := uniformOn_prod LeanPcs.uniformElement_uniformOn LeanPcs.uniformElement_uniformOn
  rwa [Set.univ_prod_univ] at this

/-- **The mask's `2l + 1` coefficients**, uniform. -/
def libraMask (l : Nat) : Coins (E × (Fin l → E × E)) := do
  let c ← LeanPcs.uniformElement; let g ← uniformFn uniformPair l; pure (c, g)

theorem libraMask_uniformOn (l : Nat) : (libraMask l).UniformOn Set.univ := by
  have := uniformOn_prod LeanPcs.uniformElement_uniformOn (uniformFn_uniformOn uniformPair_uniformOn l)
  rwa [Set.univ_prod_univ] at this

/-- **Libra's messages are uniform** when `α ≠ 0`, whatever the rows' shares: the map from the
mask is one to one. -/
theorem libra_uniform {l : Nat} (tau : Fin l → E) {alpha : E} (halpha : alpha ≠ 0) (L S : Fin l → E) :
    (libraMessages tau alpha L S <$> libraMask l).UniformOn Set.univ := by
  refine uniformOn_map_self (libraMask_uniformOn l) (fun _ _ ↦ trivial) fun g _ g' _ h ↦ ?_
  simp only [libraMessages, Prod.mk.injEq] at h
  have hg : g.2 = g'.2 := funext fun i ↦ by
    have := congrFun h.2 i
    simp only [Prod.mk.injEq, add_left_inj] at this
    exact Prod.ext (mul_left_cancel₀ halpha this.1) (mul_left_cancel₀ halpha this.2)
  refine Prod.ext ?_ hg
  rw [hg] at h
  exact add_right_cancel h.1

/-! ## The dummy rows -/

/-- **The final sides** `(a, b), c` with the dummy rows `((u₁, v₁), (u₂, v₂))`, the record rows'
shares `A, B, C` and the dummy rows' weights `e₁, e₂`. -/
def sides (A B C e₁ e₂ : E) (d : (E × E) × (E × E)) : (E × E) × E :=
  ((A + e₁ * d.1.1 + e₂ * d.2.1, B + e₁ * d.1.2 + e₂ * d.2.2),
    C + e₁ * (d.1.1 * d.1.2) + e₂ * (d.2.1 * d.2.2))

/-- The `uv` coefficient of `c` once `(a, b)` replaces `(u₂, v₂)`. -/
def kappa (e₁ e₂ : E) : E := e₁ * (e₁ + e₂) / e₂

theorem kappa_ne_zero {e₁ e₂ : E} (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0) (h₁₂ : e₁ ≠ e₂) : kappa e₁ e₂ ≠ 0 := by
  unfold kappa
  refine div_ne_zero (mul_ne_zero h₁ fun h ↦ h₁₂ ?_) h₂
  exact (CharTwo.add_eq_zero (R := E)).mp h

/-- **The `uv` coefficient**: with `a' = a + A` and `b' = b + B`, `c` is
`C + a'b'/e₂ + κ u₁v₁ + (e₁/e₂)(b'u₁ + a'v₁)`. -/
theorem sides_c (A B C e₁ e₂ : E) (h₂ : e₂ ≠ 0) (d : (E × E) × (E × E)) :
    let s := sides A B C e₁ e₂ d
    s.2 = C + (s.1.1 + A) * (s.1.2 + B) / e₂ + kappa e₁ e₂ * (d.1.1 * d.1.2) +
      e₁ / e₂ * ((s.1.2 + B) * d.1.1 + (s.1.1 + A) * d.1.2) := by
  have := instCharPE
  simp only [sides, kappa]
  field_simp
  ring_nf
  reduce_mod_char!

/-! ## `κUV + δ` against a uniform value -/

section Count

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **`Σ_(U,V) g(κUV + δ) = q g(δ) + (q − 1) Σ_y g(y)`** for `κ ≠ 0`: `U = 0` gives `δ` for every `V`,
and each `U ≠ 0` makes `V ↦ κUV + δ` a bijection. -/
theorem sum_mul_shift (g : F → Rat) {κ : F} (hκ : κ ≠ 0) (δ : F) :
    ∑ U : F, ∑ V : F, g (κ * U * V + δ) =
      Fintype.card F * g δ + (Fintype.card F - 1) * ∑ y : F, g y := by
  rw [Fintype.sum_eq_add_sum_compl 0 fun U ↦ ∑ V : F, g (κ * U * V + δ)]
  simp only [mul_zero, zero_mul, zero_add, sum_const, card_univ, nsmul_eq_mul]
  congr 1
  rw [sum_congr rfl fun U hU ↦ (Fintype.sum_bijective (fun V ↦ κ * U * V + δ)
    ⟨fun V V' h ↦ mul_left_cancel₀ (mul_ne_zero hκ (by simpa using hU)) (add_right_cancel h),
      fun y ↦ ⟨(κ * U)⁻¹ * (y - δ), by field_simp [show U ≠ 0 by simpa using hU]; ring⟩⟩
    _ g fun _ ↦ rfl), sum_const, card_compl, card_singleton, nsmul_eq_mul, Nat.cast_sub
    Fintype.card_pos, Nat.cast_one]

/-- **The deviation of `κUV + δ` from uniform** under a test with values in `[0, 1]`: at most
`q − 1` either way. -/
theorem sum_mul_shift_dev (g : F → Rat) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) {κ : F} (hκ : κ ≠ 0) (δ : F) :
    |∑ U : F, ∑ V : F, g (κ * U * V + δ) - Fintype.card F * ∑ y : F, g y| ≤ Fintype.card F - 1 := by
  rw [sum_mul_shift g hκ δ, Fintype.sum_eq_add_sum_compl δ g]
  have hc : ((({δ}ᶜ : Finset F)).card : Rat) = Fintype.card F - 1 := by
    rw [card_compl, card_singleton, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hs := sum_le_sum (s := ({δ}ᶜ : Finset F)) fun y _ ↦ (hg y).2
  have hs0 := sum_nonneg (s := ({δ}ᶜ : Finset F)) fun y _ ↦ (hg y).1
  rw [sum_const, nsmul_eq_mul, hc, mul_one] at hs
  rw [abs_le]
  constructor <;> nlinarith [(hg δ).1, (hg δ).2]

end Count

/-! ## The sides against a uniform triple -/

/-- The dummy rows' four entries, uniform. -/
def dummies : Coins ((E × E) × (E × E)) := do
  let d₁ ← uniformPair; let d₂ ← uniformPair; pure (d₁, d₂)

theorem dummies_uniformOn : dummies.UniformOn Set.univ := by
  have := uniformOn_prod uniformPair_uniformOn uniformPair_uniformOn
  rwa [Set.univ_prod_univ] at this

/-- A uniform triple `(a, b), c`. -/
def uniformTriple : Coins ((E × E) × E) := do
  let ab ← uniformPair; let c ← LeanPcs.uniformElement; pure (ab, c)

theorem uniformTriple_uniformOn : uniformTriple.UniformOn Set.univ := by
  have := uniformOn_prod uniformPair_uniformOn LeanPcs.uniformElement_uniformOn
  rwa [Set.univ_prod_univ] at this

/-- The mean over a computation uniform on a whole finite type. -/
theorem Exp_univ {α : Type} [Fintype α] {c : Coins α} (hc : c.UniformOn Set.univ) (h : α → Rat) :
    Exp c h = (∑ a, h a) / Fintype.card α := by
  rw [Exp_of_uniformOn hc]
  simp [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- **The sides are within `1/2^192` of a uniform triple** whatever the rows' shares, when
`e₁, e₂ ≠ 0` and `e₁ ≠ e₂`. -/
theorem sides_close (A B C : E) {e₁ e₂ : E} (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0) (h₁₂ : e₁ ≠ e₂) :
    Close (sides A B C e₁ e₂ <$> dummies) uniformTriple (1 / 2 ^ 192) := by
  intro h hh
  set κ := kappa e₁ e₂
  have hκ := kappa_ne_zero h₁ h₂ h₁₂
  set q : Rat := (Fintype.card E : Rat)
  have hq : q = 2 ^ 192 := by simp [q, E.card]; norm_num
  -- `(u₁, v₁, u₂, v₂) ↦ (a, b, U, V)`, `U = u₁ + β`, `V = v₁ + γ`, then `c = κUV + δ`.
  let β : E × E → E := fun ab ↦ e₁ * (ab.1 + A) / (e₂ * κ)
  let γ : E × E → E := fun ab ↦ e₁ * (ab.2 + B) / (e₂ * κ)
  let δ : E × E → E := fun ab ↦ C + (ab.1 + A) * (ab.2 + B) / e₂ + κ * β ab * γ ab
  have hc : ∀ d : (E × E) × (E × E), (sides A B C e₁ e₂ d).2 =
      κ * (d.1.1 + β (sides A B C e₁ e₂ d).1) * (d.1.2 + γ (sides A B C e₁ e₂ d).1) +
        δ (sides A B C e₁ e₂ d).1 := by
    intro d
    have := instCharPE
    rw [sides_c A B C e₁ e₂ h₂ d]
    simp only [β, γ, δ, κ]
    field_simp [hκ]
    ring_nf
    reduce_mod_char!
  -- The reindexing, a bijection of `(E × E) × (E × E)`.
  let Ψ : (E × E) × (E × E) ≃ (E × E) × (E × E) :=
    { toFun := fun d ↦ ((sides A B C e₁ e₂ d).1, (d.1.1 + β (sides A B C e₁ e₂ d).1,
        d.1.2 + γ (sides A B C e₁ e₂ d).1))
      invFun := fun t ↦ ((t.2.1 + β t.1, t.2.2 + γ t.1),
        ((t.1.1 + A + e₁ * (t.2.1 + β t.1)) / e₂, (t.1.2 + B + e₁ * (t.2.2 + γ t.1)) / e₂))
      left_inv := fun d ↦ by
        have e1 : A + e₁ * d.1.1 + e₂ * d.2.1 + A + e₁ * d.1.1 = e₂ * d.2.1 := by
          linear_combination (A + e₁ * d.1.1) * CharTwo.two_eq_zero (R := E)
        have e2 : B + e₁ * d.1.2 + e₂ * d.2.2 + B + e₁ * d.1.2 = e₂ * d.2.2 := by
          linear_combination (B + e₁ * d.1.2) * CharTwo.two_eq_zero (R := E)
        simp only [sides, CharTwo.add_cancel_right, e1, e2]
        ext <;> simp [h₂]
      right_inv := fun t ↦ by
        have ha : A + e₁ * (t.2.1 + β t.1) + e₂ * ((t.1.1 + A + e₁ * (t.2.1 + β t.1)) / e₂) = t.1.1 := by
          rw [mul_div_assoc', mul_div_cancel_left₀ _ h₂]
          linear_combination (A + e₁ * (t.2.1 + β t.1)) * CharTwo.two_eq_zero (R := E)
        have hb : B + e₁ * (t.2.2 + γ t.1) + e₂ * ((t.1.2 + B + e₁ * (t.2.2 + γ t.1)) / e₂) = t.1.2 := by
          rw [mul_div_assoc', mul_div_cancel_left₀ _ h₂]
          linear_combination (B + e₁ * (t.2.2 + γ t.1)) * CharTwo.two_eq_zero (R := E)
        have hs : (sides A B C e₁ e₂ ((t.2.1 + β t.1, t.2.2 + γ t.1),
            ((t.1.1 + A + e₁ * (t.2.1 + β t.1)) / e₂, (t.1.2 + B + e₁ * (t.2.2 + γ t.1)) / e₂))).1 = t.1 := by
          simp only [sides]; exact Prod.ext ha hb
        simp only [hs, CharTwo.add_cancel_right] }
  have hreal : ∑ d, h (sides A B C e₁ e₂ d) =
      ∑ ab : E × E, ∑ U : E, ∑ V : E, h (ab, κ * U * V + δ ab) := by
    calc ∑ d, h (sides A B C e₁ e₂ d) = ∑ d, (fun t ↦ h (t.1, κ * t.2.1 * t.2.2 + δ t.1)) (Ψ d) :=
          Fintype.sum_congr _ _ fun d ↦ by
            simp only [Ψ, Equiv.coe_fn_mk]
            rw [← hc d]
      _ = ∑ t : (E × E) × (E × E), h (t.1, κ * t.2.1 * t.2.2 + δ t.1) :=
          Ψ.sum_comp (fun t : (E × E) × (E × E) ↦ h (t.1, κ * t.2.1 * t.2.2 + δ t.1))
      _ = _ := by
        rw [Fintype.sum_prod_type]
        exact Fintype.sum_congr _ _ fun ab ↦ Fintype.sum_prod_type _
  -- Each `(a, b)` deviates by at most `q − 1`.
  have hdev : ∀ ab : E × E, |∑ U : E, ∑ V : E, h (ab, κ * U * V + δ ab) - q * ∑ y : E, h (ab, y)| ≤ q - 1 :=
    fun ab ↦ sum_mul_shift_dev (fun y ↦ h (ab, y)) (fun y ↦ hh _) hκ (δ ab)
  have htot : |∑ ab : E × E, ∑ U : E, ∑ V : E, h (ab, κ * U * V + δ ab) -
      q * ∑ ab : E × E, ∑ y : E, h (ab, y)| ≤ q * q * (q - 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun ab _ ↦ hdev ab).trans ?_
    rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
    push_cast
    exact le_refl _
  rw [Exp_map, Exp_univ dummies_uniformOn, Exp_univ uniformTriple_uniformOn]
  simp only [Function.comp_def, Fintype.card_prod]
  rw [hreal, show (∑ x : (E × E) × E, h x) = ∑ ab : E × E, ∑ y : E, h (ab, y) from Fintype.sum_prod_type _]
  push_cast
  rw [abs_le] at htot
  have hq0 : (0 : Rat) < q := by rw [hq]; positivity
  set X := ∑ ab : E × E, ∑ U : E, ∑ V : E, h (ab, κ * U * V + δ ab)
  set Y := ∑ ab : E × E, ∑ y : E, h (ab, y)
  have e₁' : X / (q * q * (q * q)) - Y / (q * q * q) = (X - q * Y) / (q * q * (q * q)) := by
    field_simp
  have e₂' : Y / (q * q * q) - X / (q * q * (q * q)) = -(X - q * Y) / (q * q * (q * q)) := by
    field_simp; ring
  have hb : q * q * (q - 1) / (q * q * (q * q)) ≤ 1 / 2 ^ 192 := by
    rw [← hq, div_le_div_iff₀ (by positivity) hq0]; nlinarith
  have hd : (0 : Rat) < q * q * (q * q) := by positivity
  rw [e₁', e₂']
  exact ⟨(div_le_div_of_nonneg_right htot.2 hd.le).trans hb,
    (div_le_div_of_nonneg_right (by linarith [htot.1]) hd.le).trans hb⟩

/-! ## The outer proof -/

/-- **Lemma S.** The outer proof's revealed values, the Libra messages and the sides, are within
`1/2^192` of a uniform pair of them whatever the rows, when `α ≠ 0`, `e₁, e₂ ≠ 0` and `e₁ ≠ e₂`. The
rows' shares `L`, `S` of the rounds may depend on the dummy rows (the rounds fold them in). -/
theorem outer_close {l : Nat} (tau : Fin l → E) {alpha : E} (halpha : alpha ≠ 0)
    (L S : (E × E) × (E × E) → Fin l → E) (A B C : E) {e₁ e₂ : E} (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0)
    (h₁₂ : e₁ ≠ e₂) :
    Close (do let d ← dummies; let g ← libraMask l; pure (libraMessages tau alpha (L d) (S d) g, sides A B C e₁ e₂ d))
      (do let t ← uniformTriple; let m ← libraMask l; pure (m, t)) (1 / 2 ^ 192) := by
  have h₁' : Close (do let d ← dummies; let g ← libraMask l; pure (libraMessages tau alpha (L d) (S d) g, sides A B C e₁ e₂ d))
      (do let d ← dummies; let m ← libraMask l; pure (m, sides A B C e₁ e₂ d)) 0 := by
    refine Close.bind_right _ fun d ↦ ?_
    have := (close_of_uniformOn (libra_uniform tau halpha (L d) (S d)) (libraMask_uniformOn l)).bind_left
      fun m ↦ (pure (m, sides A B C e₁ e₂ d) : Coins _)
    rwa [bind_map_left] at this
  have h₂' : Close (do let d ← dummies; let m ← libraMask l; pure (m, sides A B C e₁ e₂ d))
      (do let t ← uniformTriple; let m ← libraMask l; pure (m, t)) (1 / 2 ^ 192) := by
    have := (sides_close A B C h₁ h₂ h₁₂).bind_left fun t ↦ (do let m ← libraMask l; pure (m, t) : Coins _)
    rwa [bind_map_left] at this
  simpa only [zero_add] using h₁'.trans h₂'

end ZkMode

end
