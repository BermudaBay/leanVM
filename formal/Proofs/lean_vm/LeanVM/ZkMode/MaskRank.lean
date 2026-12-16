module

public import LeanVM.ZkMode.Law
public import LeanVM.Protocol.Whir.Complete.Tables
public import LeanVM.Pcs.Zk.Mask
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Lemma E: the mask hides the values a commitment reveals

`doc/zk-mode-192.md` §2.2, §2.3 and §4, Lemma E, over upstream's fields (`K`, `E`,
`Common.FieldLaws`). A zk-mode commitment holds its words with `MASK_WORDS = 16` uniform `K` words
at `start`, the first 16-aligned word past every placement (`maskPlace`, `keyPlace`, as the Rust's
`mask_place` and `key_stack`). It reveals values `Σ_i c(i) · words(i)` (`reveal`): the two OOD
answers, `multilinearEval` at points the root fixes, and for the stack the claim's value `⟨W, words⟩`
(`dot`).

* `reveal_place`: a revealed value is the data's plus `Σ_j c(start + j) · mask(j)`.
* `reveals_uniform`: if the `3r × 16` `K`-matrix of the `r` weights' limbs on the mask words
  (`maskMatrix`) has rank `3r`, the `r` values are uniform on `E^r` whatever the data: the mask's map
  is onto, and all its fibres have one size.
* `claimWeight_on_mask`: the stack claim's weight `W = Σ_(t<J) λ^t w_t + λ^J eq_mask(p, ·)` is
  `λ^J eq(p, j)` on mask word `j` when every plain weight vanishes past the placements, and
  `maskPlace_*`/`keyPlace_*`: the mask lies past every placement, 16-aligned, inside the vector.
* `stack_reveals_uniform` (rank 9: the two OOD answers and `T`) and `key_reveals_uniform` (rank 6:
  the key commitment's two OOD answers), on leanPCS's `multilinearEval` and `dot`.

The rank is the prover's predicate (`masks_full_rank`), on public values; the prover proves again
from fresh randomness when it fails, and the simulator rejects alike (§4.1).
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd Finset

/-! ## Limbs are `K`-linear -/

/-- Limb `l` of a word, additive. -/
def limbHom (l : Fin 3) : E →+ K where
  toFun x := x.limb l
  map_zero' := by fin_cases l <;> simp [E.limb]
  map_add' x y := by fin_cases l <;> simp [E.limb]

theorem limb_mul_ofK (x : E) (a : K) (l : Fin 3) : (x * ofK a).limb l = x.limb l * a := by
  fin_cases l <;> simp [E.limb, E.mul_def]

theorem limb_sum {ι : Type} (s : Finset ι) (f : ι → E) (l : Fin 3) :
    (∑ i ∈ s, f i).limb l = ∑ i ∈ s, (f i).limb l :=
  map_sum (limbHom l) f s

/-! ## The words with the mask, and what they reveal -/

/-- **The words with the mask placed**: `mask j` at word `start + j`, `data` elsewhere. -/
def placeMask {m : Nat} (data : Nat → K) (start : Nat) (mask : Fin m → K) (i : Nat) : K :=
  if h : start ≤ i ∧ i < start + m then mask ⟨i - start, by omega⟩ else data i

/-- **A value revealed** of the first `N` words: `Σ_(i<N) c(i) · words(i)`. -/
def reveal (N : Nat) (c : Nat → E) (words : Nat → K) : E :=
  ∑ i ∈ range N, c i * ofK (words i)

/-- **The mask's share**: what the mask adds to a value revealed with weight `c`. -/
def maskShare {m : Nat} (c : Nat → E) (start : Nat) (mask : Fin m → K) : E :=
  ∑ j : Fin m, c (start + j) * ofK (mask j)

theorem placeMask_add {m : Nat} (data : Nat → K) (start : Nat) (mask : Fin m → K) (i : Nat) :
    placeMask data start mask i =
      placeMask data start (0 : Fin m → K) i + placeMask (fun _ ↦ 0) start mask i := by
  unfold placeMask; split_ifs <;> simp

theorem ofK_add (a b : K) : ofK (a + b) = ofK a + ofK b := by
  simp only [ofK_def, E.add_def, add_zero]

theorem ofK_zero : ofK 0 = 0 := by rw [ofK_def, E.zero_def]

/-- A revealed value reads no zero word: past `M` the words are zero, so `N ≥ M` words reveal
what `M` do. -/
theorem reveal_trunc {M N : Nat} (hMN : M ≤ N) (c : Nat → E) {words : Nat → K}
    (h : ∀ i, M ≤ i → words i = 0) : reveal N c words = reveal M c words := by
  refine (Finset.sum_subset (Finset.range_subset_range.mpr hMN) fun i _ hi ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hi
  rw [h i hi, ofK_zero, mul_zero]

/-- The mask alone reveals its share. -/
theorem reveal_mask {m N : Nat} (c : Nat → E) (start : Nat) (hN : start + m ≤ N) (mask : Fin m → K) :
    reveal N c (placeMask (fun _ ↦ 0) start mask) = maskShare c start mask := by
  unfold reveal maskShare
  rw [← sum_subset (s₁ := Ico start (start + m)) (fun i hi ↦ by simp at hi ⊢; omega) fun i _ hi ↦ by
    simp only [mem_Ico] at hi
    simp [placeMask, hi], sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ c (start + k) * ofK (placeMask (fun _ ↦ 0) start mask (start + k)))]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [placeMask]

/-- **A revealed value is the data's plus the mask's share**, the mask inside the first `N` words. -/
theorem reveal_place {m N : Nat} (c : Nat → E) (data : Nat → K) (start : Nat) (hN : start + m ≤ N)
    (mask : Fin m → K) :
    reveal N c (placeMask data start mask) =
      reveal N c (placeMask data start (0 : Fin m → K)) + maskShare c start mask := by
  rw [← reveal_mask c start hN mask]
  simp only [reveal, placeMask_add data start mask, ofK_add, mul_add, sum_add_distrib]

/-! ## The rank condition -/

/-- **The `3r × m` `K`-matrix of the weights on the mask words**: row `(k, l)` is limb `l` of
weight `k` on mask word `j`. -/
def maskMatrix {r : Nat} (m : Nat) (c : Fin r → Nat → E) (start : Nat) :
    Matrix (Fin r × Fin 3) (Fin m) K :=
  fun kl j ↦ (c kl.1 (start + j)).limb kl.2

/-- The mask's shares of the `r` values, additive in the mask. -/
def shareHom {r : Nat} (m : Nat) (c : Fin r → Nat → E) (start : Nat) : (Fin m → K) →+ (Fin r → E) where
  toFun mask k := maskShare (c k) start mask
  map_zero' := by funext k; simp [maskShare]
  map_add' a b := by
    funext k
    simp [maskShare, ofK_add, mul_add, sum_add_distrib]

theorem limb_shareHom {r m : Nat} (c : Fin r → Nat → E) (start : Nat) (mask : Fin m → K) (k : Fin r)
    (l : Fin 3) : (shareHom m c start mask k).limb l = (maskMatrix m c start).mulVec mask (k, l) := by
  simp only [shareHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, maskShare, limb_sum, limb_mul_ofK,
    Matrix.mulVec, dotProduct, maskMatrix]

/-- **Full rank makes the shares onto `E^r`.** -/
theorem shareHom_surjective {r m : Nat} (c : Fin r → Nat → E) (start : Nat)
    (hrank : (maskMatrix m c start).rank = 3 * r) : Function.Surjective (shareHom m c start) := by
  have htop : LinearMap.range (maskMatrix m c start).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, mul_comm]
  intro y
  obtain ⟨mask, hmask⟩ := LinearMap.range_eq_top.mp htop fun kl ↦ (y kl.1).limb kl.2
  refine ⟨mask, funext fun k ↦ E.ext fun l ↦ ?_⟩
  rw [limb_shareHom]
  exact congrFun hmask (k, l)

/-- Fibres of an additive map at points of its range have one size. -/
theorem card_fiber_eq {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [DecidableEq H]
    (φ : G →+ H) (base : H) {x₀ : G} {y : H} (hx₀ : base + φ x₀ = y) :
    (univ.filter fun x ↦ base + φ x = y).card = (univ.filter fun x ↦ φ x = 0).card := by
  refine card_nbij' (fun x ↦ x - x₀) (fun x ↦ x + x₀) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [← hx₀] at hx
    rw [map_sub, add_left_cancel hx, sub_self]
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [map_add, hx, zero_add, hx₀]
  · intro x _; simp
  · intro x _; simp

/-- **Lemma E.** With the `r` weights of full rank `3r` on the mask words, the `r` revealed values of
the words with a uniform mask are uniform on `E^r`, whatever the data. -/
theorem reveals_uniform {r m N : Nat} (c : Fin r → Nat → E) (data : Nat → K) (start : Nat)
    (hN : start + m ≤ N) (hrank : (maskMatrix m c start).rank = 3 * r) :
    ((fun mask k ↦ reveal N (c k) (placeMask data start mask)) <$> uniformFn LeanPcs.uniformWord m).UniformOn
      Set.univ := by
  classical
  have hf : (fun mask : Fin m → K ↦ fun k ↦ reveal N (c k) (placeMask data start mask)) =
      fun mask ↦ (fun k ↦ reveal N (c k) (placeMask data start (0 : Fin m → K))) + shareHom m c start mask := by
    funext mask k
    rw [reveal_place _ _ _ hN]; rfl
  rw [hf]
  refine uniformOn_univ_map (uniformFn_uniformOn LeanPcs.uniformWord_uniformOn m) _
    (univ.filter fun x ↦ shareHom m c start x = 0).card fun y ↦ ?_
  obtain ⟨x₀, hx₀⟩ := shareHom_surjective c start hrank (y - fun k ↦ reveal N (c k) (placeMask data start (0 : Fin m → K)))
  exact card_fiber_eq _ _ (by rw [hx₀]; abel)

/-! ## Where the mask lies -/

/-- **The stack's mask place**, as the Rust's `mask_place`: the first multiple of `16` at or past
the placements' end, if 16 words fit; otherwise the stack grows by one variable and the mask goes at
`2^stackLog`. Returns the variables and the mask's first word. -/
def maskPlace (placementsEnd stackLog : Nat) : Nat × Nat :=
  let start := (placementsEnd + 15) / 16 * 16
  if start + 16 ≤ 2 ^ stackLog then (stackLog, start) else (stackLog + 1, 2 ^ stackLog)

/-- **The key vector's mask place**, as the Rust's `key_stack`: past the `4 · entries` words of the
entries, 16-aligned, in at least `2^16` words. -/
def keyPlace (entries : Nat) : Nat × Nat :=
  let start := (4 * entries + 15) / 16 * 16
  (max 16 (Nat.clog 2 (start + 16)), start)

/-- The mask lies past every placement, when they fit the stack. -/
theorem maskPlace_past (placementsEnd stackLog : Nat) (h : placementsEnd ≤ 2 ^ stackLog) :
    placementsEnd ≤ (maskPlace placementsEnd stackLog).2 := by
  simp only [maskPlace]; split_ifs <;> simp only <;> omega

/-- The mask is 16-aligned, for a stack of at least 16 words. -/
theorem maskPlace_aligned (placementsEnd stackLog : Nat) (h : 4 ≤ stackLog) :
    16 ∣ (maskPlace placementsEnd stackLog).2 := by
  simp only [maskPlace]; split_ifs
  · exact Dvd.intro_left _ rfl
  · exact (Nat.pow_dvd_pow 2 h).trans (dvd_refl _) |> fun h' ↦ by simpa using h'

/-- The mask's 16 words fit the (possibly grown) stack. -/
theorem maskPlace_fits (placementsEnd stackLog : Nat) (h : 4 ≤ stackLog) :
    (maskPlace placementsEnd stackLog).2 + 16 ≤ 2 ^ (maskPlace placementsEnd stackLog).1 := by
  simp only [maskPlace]; split_ifs with h'
  · exact h'
  · simp only [pow_succ]
    have : 16 ≤ 2 ^ stackLog := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos h)
    omega

theorem keyPlace_past (entries : Nat) : 4 * entries ≤ (keyPlace entries).2 := by
  unfold keyPlace; simp only; omega

theorem keyPlace_fits (entries : Nat) : (keyPlace entries).2 + 16 ≤ 2 ^ (keyPlace entries).1 := by
  unfold keyPlace
  exact (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))

/-! ## The stack claim's weight on the mask -/

/-- **The stack claim's weight** at word `i` (§2.5): `Σ_(t<J) λ^t w_t(i)`, the plain claims', plus
`λ^J eq(p, i - start)` on the 16 mask words. -/
def claimWeight {J : Nat} (lam : E) (w : Fin J → Nat → E) (p : List E) (start i : Nat) : E :=
  ∑ t : Fin J, lam ^ t.val * w t i +
    lam ^ J * (if start ≤ i ∧ i < start + 16 then eqEval (boolPoint 4 (i - start)) p else 0)

/-- **`W` on the mask is `λ^J eq(p, ·)`**: the plain weights vanish past the placements' end, and the
mask lies past it. -/
theorem claimWeight_on_mask {J : Nat} (lam : E) (w : Fin J → Nat → E) (p : List E) {start placementsEnd : Nat}
    (hw : ∀ t i, placementsEnd ≤ i → w t i = 0) (hstart : placementsEnd ≤ start) (j : Fin 16) :
    claimWeight lam w p start (start + j) = lam ^ J * eqEval (boolPoint 4 j) p := by
  unfold claimWeight
  rw [sum_eq_zero fun t _ ↦ by rw [hw t _ (by omega), mul_zero], zero_add]
  simp [show start ≤ start + j ∧ start + j < start + 16 by omega]

/-! ## The commitments' revealed values -/

/-- The weight of an OOD answer at `z` on word `i`, for a vector of `2^n` words. -/
def oodWeight (n : Nat) (z : List E) (i : Nat) : E := eqEval (boolPoint n i) z

/-- **An OOD answer is a revealed value.** -/
theorem multilinearEval_eq_reveal (n : Nat) (words : Nat → K) (z : List E) (hz : z.length = n) :
    multilinearEval ((List.range (2 ^ n)).map fun i ↦ ofK (words i)) z =
      reveal (2 ^ n) (oodWeight n z) words := by
  rw [LeanVM.Protocol.Whir.Complete.multilinearEval_eq_sum n _ z (by simp) hz, reveal]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  simp [List.getD_eq_getElem?_getD, hi, oodWeight, mul_comm]

/-- **A claim's value `⟨W, words⟩` is a revealed value.** -/
theorem dot_eq_reveal (N : Nat) (W : Nat → E) (words : Nat → K) :
    dot ((List.range N).map W) ((List.range N).map fun i ↦ ofK (words i)) = reveal N W words := by
  rw [LeanPcs.Mask.dot_eq_sum _ _ N (by simp) (by simp), reveal]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  simp [List.getD_eq_getElem?_getD, hi]

/-- The stack's three weights: the OOD answers at `z₀`, `z₁` and the claim. -/
def stackWeights (n : Nat) (z₀ z₁ : List E) (W : Nat → E) : Fin 3 → Nat → E :=
  ![oodWeight n z₀, oodWeight n z₁, W]

/-- The key commitment's two weights, its OOD answers. -/
def keyWeights (n : Nat) (z₀ z₁ : List E) : Fin 2 → Nat → E := ![oodWeight n z₀, oodWeight n z₁]

/-- The words of a vector of `2^n` words with the mask, as leanPCS's table. -/
def maskedTable {m : Nat} (n : Nat) (data : Nat → K) (start : Nat) (mask : Fin m → K) : List E :=
  (List.range (2 ^ n)).map fun i ↦ ofK (placeMask data start mask i)

/-- **Lemma E for the stack** (rank 9): the stack's two OOD answers and the claim's value `T` are
uniform on `E³` whatever the data, when the `9 × 16` matrix of the three weights on the mask has
rank 9. -/
theorem stack_reveals_uniform (n : Nat) (z₀ z₁ : List E) (hz₀ : z₀.length = n) (hz₁ : z₁.length = n)
    (W : Nat → E) (data : Nat → K) (start : Nat) (hfit : start + 16 ≤ 2 ^ n)
    (hrank : (maskMatrix 16 (stackWeights n z₀ z₁ W) start).rank = 9) :
    ((fun mask : Fin 16 → K ↦ ![multilinearEval (maskedTable n data start mask) z₀,
        multilinearEval (maskedTable n data start mask) z₁,
        dot ((List.range (2 ^ n)).map W) (maskedTable n data start mask)]) <$>
      uniformFn LeanPcs.uniformWord 16).UniformOn Set.univ := by
  convert reveals_uniform (stackWeights n z₀ z₁ W) data start hfit hrank using 3 with mask
  funext k
  fin_cases k <;>
    simp [maskedTable, stackWeights, multilinearEval_eq_reveal _ _ _ hz₀,
      multilinearEval_eq_reveal _ _ _ hz₁, dot_eq_reveal]

/-- **Lemma E for the key commitment** (rank 6): its two OOD answers are uniform on `E²` whatever
the entries, when the `6 × 16` matrix of their weights on the mask has rank 6. Its claim's value is
public. -/
theorem key_reveals_uniform (n : Nat) (z₀ z₁ : List E) (hz₀ : z₀.length = n) (hz₁ : z₁.length = n)
    (data : Nat → K) (start : Nat) (hfit : start + 16 ≤ 2 ^ n)
    (hrank : (maskMatrix 16 (keyWeights n z₀ z₁) start).rank = 6) :
    ((fun mask : Fin 16 → K ↦ ![multilinearEval (maskedTable n data start mask) z₀,
        multilinearEval (maskedTable n data start mask) z₁]) <$>
      uniformFn LeanPcs.uniformWord 16).UniformOn Set.univ := by
  convert reveals_uniform (keyWeights n z₀ z₁) data start hfit hrank using 3 with mask
  funext k
  fin_cases k <;>
    simp [maskedTable, keyWeights, multilinearEval_eq_reveal _ _ _ hz₀,
      multilinearEval_eq_reveal _ _ _ hz₁]

end ZkMode

end
