module

public import LeanVM.Pcs.Zk.Coins

/-!
# Laws and distances of coin computations

The probability tools of the zk mode's argument (`doc/zk-mode-192.md` §4), on upstream's coin
computations (`Rpm.Coins`, `Rpm.Pr`):

* `Exp c h`, the mean of a test `h : α → Rat` over `c`; `Pr c p` is the mean of `p`'s indicator
  (`Pr_eq_exp`);
* `Close c d ε`: every test with values in `[0, 1]` has means within `ε` under `c` and `d`, so
  every event has (`Close.pr`). It is closed under binds on either side and adds along chains of
  hybrids (`Close.trans`);
* uniform computations: two uniform on the same finite set are `Close` at `0`
  (`close_of_uniformOn`), and a map whose fibres have one size keeps uniformity (`uniformOn_univ_map`);
* `uniformFn`: `n` independent samples as a function on `Fin n`, uniform when each is.
-/

@[expose] public section

namespace ZkMode

open Rpm

variable {α β γ : Type}

/-! ## The mean of a test -/

/-- **The mean of `h` over `c`**, every answer of each coin equally likely. -/
noncomputable def Exp (c : Coins α) (h : α → Rat) : Rat :=
  match c with
  | .pure a => h a
  | .query n k => (List.ofFn fun i ↦ Exp (k i) h).sum / (n + 1)

theorem Exp_pure (a : α) (h : α → Rat) : Exp (Free.pure a) h = h a := rfl

theorem Exp_query (n : Nat) (k : Fin (n + 1) → Coins α) (h : α → Rat) :
    Exp (Free.query n k) h = (List.ofFn fun i ↦ Exp (k i) h).sum / (n + 1) := rfl

/-- The mean over a bind is the mean of the continuation's means. -/
theorem Exp_bind (c : Coins α) (f : α → Coins β) (h : β → Rat) :
    Exp (c >>= f) h = Exp c fun a ↦ Exp (f a) h := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    show Exp (Free.query n fun i ↦ k i >>= f) h = _
    simp only [Exp_query, ih]

theorem Exp_map (f : α → β) (c : Coins α) (h : β → Rat) :
    Exp (f <$> c) h = Exp c (h ∘ f) := by
  rw [← bind_pure_comp, Exp_bind]; rfl

/-- The mean of a finite sum of tests is the sum of their means. -/
theorem Exp_sum {ι : Type} (S : Finset ι) (c : Coins α) (u : ι → α → Rat) :
    Exp c (fun a ↦ ∑ i ∈ S, u i a) = ∑ i ∈ S, Exp c (u i) := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    simp only [Exp_query, ih, List.sum_ofFn, Finset.sum_div]
    rw [Finset.sum_comm]

theorem Exp_div_const (c : Coins α) (u : α → Rat) (q : Rat) :
    Exp c (fun a ↦ u a / q) = Exp c u / q := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    simp only [Exp_query, ih, List.sum_ofFn, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ div_right_comm (_ : Rat) _ _

/-- **Fubini for coins**: two independent draws averaged in either order. -/
theorem Exp_comm (c₁ : Coins α) (c₂ : Coins β) (g : α → β → Rat) :
    Exp c₁ (fun a ↦ Exp c₂ (g a)) = Exp c₂ (fun b ↦ Exp c₁ (fun a ↦ g a b)) := by
  induction c₁ with
  | pure a => rfl
  | query n k ih =>
    simp only [Exp_query, ih, List.sum_ofFn]
    rw [Exp_div_const, ← Exp_sum]

/-- The mean of a test bounded by `[lo, hi]` lies in `[lo, hi]`. -/
theorem Exp_mem (c : Coins α) {h : α → Rat} {lo hi : Rat} (hh : ∀ a, lo ≤ h a ∧ h a ≤ hi) :
    lo ≤ Exp c h ∧ Exp c h ≤ hi := by
  induction c with
  | pure a => exact hh a
  | query n k ih =>
    rw [Exp_query, List.sum_ofFn]
    have hn : (0 : Rat) < n + 1 := by positivity
    constructor
    · rw [le_div_iff₀ hn]
      calc lo * (n + 1) = ∑ _i : Fin (n + 1), lo := by simp; ring
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (ih i).1
    · rw [div_le_iff₀ hn]
      calc _ ≤ ∑ _i : Fin (n + 1), hi := Finset.sum_le_sum fun i _ ↦ (ih i).2
        _ = hi * (n + 1) := by simp; ring

/-- The mean of a difference is the difference of the means. -/
theorem Exp_sub (c : Coins α) (u v : α → Rat) :
    Exp c (fun a ↦ u a - v a) = Exp c u - Exp c v := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    simp only [Exp_query, ih, List.sum_ofFn, Finset.sum_sub_distrib, sub_div]

theorem Exp_congr (c : Coins α) {h h' : α → Rat} (e : ∀ a, h a = h' a) : Exp c h = Exp c h' := by
  rw [show h = h' from funext e]

open Classical in
/-- `Pr` is the mean of the event's indicator. -/
theorem Pr_eq_exp (c : Coins α) (p : α → Prop) : Pr c p = Exp c fun a ↦ if p a then 1 else 0 := by
  induction c with
  | pure a => rfl
  | query n k ih => simp only [Pr_query, Exp_query, ih]

/-- **A mean as a sum over the values**, when the values outside `T` have probability `0`. -/
theorem Exp_eq_sum (c : Coins α) (T : Finset α) (hT : ∀ a ∉ T, Pr c (· = a) = 0) (h : α → Rat) :
    Exp c h = ∑ a ∈ T, Pr c (· = a) * h a := by
  classical
  induction c with
  | pure a₀ =>
    have ha₀ : a₀ ∈ T := by
      by_contra hn
      have := hT a₀ hn
      simp [Pr_pure] at this
    rw [Exp_pure, Finset.sum_eq_single a₀ (fun b _ hb ↦ by simp [Pr_pure, Ne.symm hb])
      (fun hn ↦ absurd ha₀ hn)]
    simp [Pr_pure]
  | query n k ih =>
    have hk : ∀ i, ∀ a ∉ T, Pr (k i) (· = a) = 0 := by
      intro i a ha
      have h0 := hT a ha
      rw [Pr_query, List.sum_ofFn, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Pr_nonneg _ _).mp h0 i (Finset.mem_univ i)
      · exact absurd h0 (by positivity)
    simp only [Exp_query, Pr_query, List.sum_ofFn, ih _ (hk _)]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]

/-! ## Close computations -/

/-- **`c` and `d` are within `ε`**: every test with values in `[0, 1]` has means within `ε` under
the two, so every event has probabilities within `ε` (`Close.pr`). -/
def Close (c d : Coins α) (ε : Rat) : Prop :=
  ∀ h : α → Rat, (∀ a, 0 ≤ h a ∧ h a ≤ 1) → Exp c h - Exp d h ≤ ε ∧ Exp d h - Exp c h ≤ ε

namespace Close

theorem refl (c : Coins α) : Close c c 0 := fun _ _ ↦ by simp

theorem symm {c d : Coins α} {ε : Rat} (h : Close c d ε) : Close d c ε :=
  fun t ht ↦ (h t ht).symm

/-- **Hybrids add up.** -/
theorem trans {c d e : Coins α} {ε δ : Rat} (h₁ : Close c d ε) (h₂ : Close d e δ) :
    Close c e (ε + δ) := fun t ht ↦ by
  have := h₁ t ht; have := h₂ t ht
  constructor <;> linarith

theorem mono {c d : Coins α} {ε δ : Rat} (h : Close c d ε) (hεδ : ε ≤ δ) : Close c d δ :=
  fun t ht ↦ by have := h t ht; constructor <;> linarith

/-- Two computations with the same means are `Close` at `0`. -/
theorem of_exp_eq {c d : Coins α} (h : ∀ t : α → Rat, Exp c t = Exp d t) : Close c d 0 :=
  fun t _ ↦ by simp [h t]

/-- **Every event** has probabilities within `ε`. -/
theorem pr {c d : Coins α} {ε : Rat} (h : Close c d ε) (p : α → Prop) :
    Pr c p - Pr d p ≤ ε ∧ Pr d p - Pr c p ≤ ε := by
  classical
  rw [Pr_eq_exp, Pr_eq_exp]
  exact h _ fun a ↦ by split_ifs <;> norm_num

/-- **A common prefix**: continuations within `ε` at every value give binds within `ε`. -/
theorem bind_right (c : Coins α) {f g : α → Coins β} {ε : Rat} (h : ∀ a, Close (f a) (g a) ε) :
    Close (c >>= f) (c >>= g) ε := by
  intro t ht
  rw [Exp_bind, Exp_bind]
  have hd : ∀ a, -ε ≤ Exp (f a) t - Exp (g a) t ∧ Exp (f a) t - Exp (g a) t ≤ ε := fun a ↦ by
    have := h a t ht; constructor <;> linarith
  have := Exp_mem c hd
  rw [Exp_sub] at this
  constructor <;> linarith [this.1, this.2]

/-- **Independent draws commute.** -/
theorem bind_comm (c₁ : Coins α) (c₂ : Coins β) (f : α → β → Coins γ) :
    Close (do let a ← c₁; let b ← c₂; f a b) (do let b ← c₂; let a ← c₁; f a b) 0 := by
  intro t _
  simp only [Exp_bind]
  rw [Exp_comm c₁ c₂ fun a b ↦ Exp (f a b) t]
  simp

/-- **A common suffix**: post-processing keeps the distance. -/
theorem bind_left {c d : Coins α} {ε : Rat} (h : Close c d ε) (f : α → Coins β) :
    Close (c >>= f) (d >>= f) ε := by
  intro t ht
  rw [Exp_bind, Exp_bind]
  exact h _ fun a ↦ Exp_mem (f a) ht

theorem map {c d : Coins α} {ε : Rat} (h : Close c d ε) (f : α → β) :
    Close (f <$> c) (f <$> d) ε := by
  simp only [← bind_pure_comp]
  exact h.bind_left _

end Close

/-! ## Uniform computations -/

open Classical in
/-- The mean over a computation uniform on `S` is the average of the test over `S`. -/
theorem Exp_of_uniformOn {c : Coins α} {S : Set α} (hc : c.UniformOn S) (h : α → Rat) :
    Exp c h = (∑ a ∈ hc.1.toFinset, h a) / S.ncard := by
  rw [Exp_eq_sum c hc.1.toFinset (fun a ha ↦ by
    have : a ∉ S := by simpa using ha
    simp [hc.2.2 a, this]), Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have : a ∈ S := by simpa using ha
  simp [hc.2.2 a, this, div_eq_mul_inv, mul_comm]

/-- **Two computations uniform on one set are `Close` at `0`.** -/
theorem close_of_uniformOn {c d : Coins α} {S : Set α} (hc : c.UniformOn S) (hd : d.UniformOn S) :
    Close c d 0 :=
  Close.of_exp_eq fun t ↦ by rw [Exp_of_uniformOn hc, Exp_of_uniformOn hd]

/-- **A map whose fibres have one size** keeps a uniform computation on a finite type uniform. -/
theorem uniformOn_univ_map [Fintype α] [Fintype β] [DecidableEq β] [Nonempty β] {c : Coins α}
    (hc : c.UniformOn Set.univ) (f : α → β) (N : Nat)
    (hN : ∀ b, (Finset.univ.filter fun a ↦ f a = b).card = N) :
    (f <$> c).UniformOn Set.univ := by
  classical
  refine Coins.UniformOn.of_constOn (q := N / Fintype.card α) Set.finite_univ Set.univ_nonempty
    fun b ↦ ?_
  rw [Pr_map, Pr_eq_exp, Exp_of_uniformOn hc]
  simp only [Set.mem_univ, ite_true, Set.ncard_univ, Nat.card_eq_fintype_card, Set.toFinite_toFinset,
    Set.toFinset_univ]
  rw [← hN b, Finset.card_filter]
  push_cast
  congr 2; ext x; congr

/-! ## Independent samples as a function -/

/-- **`n` independent samples of `c`**, as a function on `Fin n`. -/
def uniformFn (c : Coins α) : (n : Nat) → Coins (Fin n → α)
  | 0 => pure Fin.elim0
  | n + 1 => do let a ← c; let f ← uniformFn c n; pure (Fin.cons a f)

theorem uniformFn_uniformOn {c : Coins α} (hc : c.UniformOn Set.univ) :
    ∀ n, (uniformFn c n).UniformOn Set.univ
  | 0 => by
    show Coins.UniformOn (Free.pure Fin.elim0 : Coins (Fin 0 → α)) _
    convert uniformOn_pure (Fin.elim0 : Fin 0 → α) using 1
    exact Set.eq_singleton_iff_unique_mem.mpr ⟨Set.mem_univ _, fun f _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | n + 1 => by
    have h := uniformOn_map2 hc (uniformFn_uniformOn hc n) (F := fun a f ↦ (Fin.cons a f : Fin (n + 1) → α))
      fun a _ a' _ f _ f' _ e ↦ Fin.cons_injective2 e
    convert h using 1 <;> first
      | rfl
      | ext g
        simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, true_iff]
        exact ⟨g 0, Fin.tail g, (Fin.cons_self_tail g).symm⟩

end ZkMode

end
