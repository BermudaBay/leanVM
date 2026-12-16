module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Polynomial functions and the Schwartz–Zippel count

`IsPoly d f`: `f` is a polynomial of total degree at most `d` in its arguments. It is closed under
constants, variables, sums, products and determinants (`IsPoly.det`), and on a finite field a
polynomial function nonzero somewhere vanishes on at most a `d / |R|` fraction of the points
(`IsPoly.card_zero_le`, Mathlib's `MvPolynomial.schwartz_zippel_totalDegree`).
-/

@[expose] public section

namespace ZkMode

open MvPolynomial Finset

/-- **`f` is a polynomial of total degree at most `d`** in its arguments. -/
def IsPoly {σ R : Type} [CommRing R] (d : Nat) (f : (σ → R) → R) : Prop :=
  ∃ p : MvPolynomial σ R, p.totalDegree ≤ d ∧ ∀ x, eval x p = f x

namespace IsPoly

variable {σ R : Type} [CommRing R]

theorem const (c : R) : IsPoly (σ := σ) 0 fun _ ↦ c := ⟨C c, by simp, fun _ ↦ by simp⟩

theorem var (i : σ) : IsPoly 1 fun x : σ → R ↦ x i := by
  refine ⟨X i, ?_, fun _ ↦ by simp⟩
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim (X i : MvPolynomial σ R) 0]
  · rw [totalDegree_X]

theorem mono {d e : Nat} {f : (σ → R) → R} (h : IsPoly d f) (hde : d ≤ e) : IsPoly e f :=
  let ⟨p, hp, hf⟩ := h; ⟨p, hp.trans hde, hf⟩

theorem congr {d : Nat} {f g : (σ → R) → R} (h : IsPoly d f) (e : ∀ x, f x = g x) : IsPoly d g :=
  let ⟨p, hp, hf⟩ := h; ⟨p, hp, fun x ↦ (hf x).trans (e x)⟩

theorem add {d e : Nat} {f g : (σ → R) → R} (hf : IsPoly d f) (hg : IsPoly e g) :
    IsPoly (max d e) fun x ↦ f x + g x :=
  let ⟨p, hp, hfp⟩ := hf; let ⟨q, hq, hgq⟩ := hg
  ⟨p + q, (totalDegree_add p q).trans (max_le_max hp hq), fun x ↦ by simp [hfp, hgq]⟩

theorem mul {d e : Nat} {f g : (σ → R) → R} (hf : IsPoly d f) (hg : IsPoly e g) :
    IsPoly (d + e) fun x ↦ f x * g x :=
  let ⟨p, hp, hfp⟩ := hf; let ⟨q, hq, hgq⟩ := hg
  ⟨p * q, (totalDegree_mul p q).trans (Nat.add_le_add hp hq), fun x ↦ by simp [hfp, hgq]⟩

theorem sum {ι : Type} (s : Finset ι) {d : Nat} {f : ι → (σ → R) → R} (h : ∀ i ∈ s, IsPoly d (f i)) :
    IsPoly d fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).mono (Nat.zero_le _) |>.congr fun _ ↦ by simp
  | insert a s ha ih =>
    have := (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))
    rw [max_self] at this
    exact this.congr fun x ↦ by rw [sum_insert ha]

theorem prod {ι : Type} (s : Finset ι) {d : ι → Nat} {f : ι → (σ → R) → R}
    (h : ∀ i ∈ s, IsPoly (d i) (f i)) : IsPoly (∑ i ∈ s, d i) fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 1).congr fun _ ↦ by simp
  | insert a s ha ih =>
    have := (h a (mem_insert_self a s)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))
    rw [sum_insert ha]
    exact this.congr fun x ↦ by rw [prod_insert ha]

/-- **A determinant of polynomial entries** of degree at most `d` has degree at most `n d`. -/
theorem det {n : Type} [Fintype n] [DecidableEq n] {d : Nat} {M : n → n → (σ → R) → R}
    (h : ∀ i j, IsPoly d (M i j)) :
    IsPoly (Fintype.card n * d) fun x ↦ (Matrix.of fun i j ↦ M i j x).det := by
  have hterm : ∀ τ : Equiv.Perm n,
      IsPoly (Fintype.card n * d) fun x ↦ ((Equiv.Perm.sign τ : ℤ) : R) * ∏ i, M (τ i) i x := by
    intro τ
    have := (const (σ := σ) ((Equiv.Perm.sign τ : ℤ) : R)).mul (prod univ fun i _ ↦ h (τ i) i)
    simpa [sum_const, card_univ, mul_comm] using this
  exact (sum univ fun τ _ ↦ hterm τ).congr fun x ↦ by
    rw [Matrix.det_apply]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl

end IsPoly

/-- **Schwartz–Zippel**: a polynomial function of degree at most `d`, nonzero somewhere, vanishes on
at most a `d / |R|` fraction of the points. -/
theorem IsPoly.card_zero_le {σ R : Type} [Field R] [Fintype R] [DecidableEq R] [Fintype σ] [DecidableEq σ] {d : Nat}
    {f : (σ → R) → R} (hf : IsPoly d f) {x₀ : σ → R} (h₀ : f x₀ ≠ 0) :
    ((univ.filter fun x : σ → R ↦ f x = 0).card : ℚ) / Fintype.card (σ → R) ≤
      d / Fintype.card R := by
  obtain ⟨p, hp, hfp⟩ := hf
  set e := Fintype.equivFin σ
  set q : MvPolynomial (Fin (Fintype.card σ)) R := rename e p
  have hq0 : q ≠ 0 := fun h ↦ h₀ (by
    rw [← hfp, show p = 0 from rename_injective _ e.injective (h.trans (map_zero _).symm), map_zero])
  have hsz := schwartz_zippel_totalDegree hq0 (univ : Finset R)
  have hcount : #{y ∈ Fintype.piFinset fun _ : Fin (Fintype.card σ) ↦ (univ : Finset R) | eval y q = 0} =
      (univ.filter fun x : σ → R ↦ f x = 0).card := by
    rw [Fintype.piFinset_univ]
    refine card_bij' (fun y _ ↦ y ∘ e) (fun x _ ↦ x ∘ e.symm) (fun y hy ↦ ?_) (fun x hx ↦ ?_)
      (fun y _ ↦ by ext; simp) (fun x _ ↦ by ext; simp)
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢
      rw [← hfp, ← hy, eval_rename]
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [eval_rename, show (x ∘ e.symm) ∘ e = x by ext; simp, hfp, hx]
  rw [hcount] at hsz
  have hcard : Fintype.card (σ → R) = Fintype.card R ^ Fintype.card σ := by simp
  rw [hcard, Nat.cast_pow]
  have hdeg : (q.totalDegree : ℚ) ≤ d := by exact_mod_cast (totalDegree_rename_le _ _).trans hp
  have := (NNRat.cast_le (K := ℚ)).mpr hsz
  push_cast at this
  rw [card_univ] at this
  exact this.trans (div_le_div_of_nonneg_right hdeg (by positivity))

end ZkMode

end
