module

public import LeanVM.ZkMode.Delta

/-!
# Rejection: zero knowledge with no `δ`

The prover proves again on challenges that break `Run.Good`, and the verifier rejects them (§4.1;
`MAX_ZK_ATTEMPTS`, `prove_zk`). The predicates are public functions of the challenges, so both the
prover and the simulator draw the challenges from `retry`: the law drawn again while `Run.Good`
fails, at most `n` times, `none` when every attempt failed (the prover's error, public).

* `retry_good`: every challenge `retry` gives keeps the predicates, by construction.
* `Pr_retry_some`: its law on a challenge is the law's on `Good` scaled by `Σ_(k<n) q^k`,
  `q = Pr(¬Good)`: the law conditioned on `Good`, with the rest on `none`.
* `zeroKnowledge_holds`, the headline, rejection being the protocol: the prover's and the
  simulator's views over `retry` are within `εS + εK + 1/2^192`, no `δ`.
* `Pr_retry_none`, `Exp_attempts`: the prover gives up with probability `q^n`, and draws
  `Σ_(k<n) q^k ≤ 1/(1 - q)` challenges on average; with `q ≤ δ` (`pr_not_good_le`), `δ^n` and
  `1/(1 - δ)` (`retry_terminates`).
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM.Parameters Classical

variable {α β : Type}

/-! ## Drawing again -/

/-- **Draw again while `P` fails**, at most `n` times; `none` when every draw failed. -/
noncomputable def retry (c : Coins α) (P : α → Prop) : Nat → Coins (Option α)
  | 0 => pure none
  | n + 1 => do let a ← c; if P a then pure (some a) else retry c P n

/-- The draws `retry` makes. -/
noncomputable def attempts (c : Coins α) (P : α → Prop) : Nat → Coins Nat
  | 0 => pure 0
  | n + 1 => do let a ← c; if P a then pure 1 else (· + 1) <$> attempts c P n

theorem Always.bind {c : Coins α} {f : α → Coins β} {Q : α → Prop} {R : β → Prop} (hc : Always c Q)
    (hf : ∀ a, Q a → Always (f a) R) : Always (c >>= f) R := by
  induction c with
  | pure a => exact hf a hc
  | query n k ih => exact fun i ↦ ih i (hc i)

theorem Always.true (c : Coins α) : Always c fun _ ↦ True := by
  induction c with
  | pure a => trivial
  | query n k ih => exact ih

/-- **Every challenge `retry` gives keeps `P`.** -/
theorem retry_good (c : Coins α) (P : α → Prop) :
    ∀ n, Always (retry c P n) fun o ↦ ∀ a, o = some a → P a
  | 0 => fun _ h ↦ by cases h
  | n + 1 => (Always.true c).bind fun a _ ↦ by
    by_cases h : P a
    · simp only [h, ite_true]; exact fun b hb ↦ by cases hb; exact h
    · simp only [h, ite_false]; exact retry_good c P n

theorem Exp_add (c : Coins α) (u v : α → Rat) : Exp c (fun a ↦ u a + v a) = Exp c u + Exp c v := by
  induction c with
  | pure a => rfl
  | query n k ih => simp only [Exp_query, ih, List.sum_ofFn, Finset.sum_add_distrib, add_div]

theorem Exp_const (c : Coins α) (k : Rat) : Exp c (fun _ ↦ k) = k := by
  induction c with
  | pure a => rfl
  | query n m ih =>
    simp only [Exp_query, ih, List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    push_cast; ring

theorem Exp_zero (c : Coins α) : Exp c (fun _ ↦ 0) = 0 := Exp_const c 0

theorem Exp_one (c : Coins α) : Exp c (fun _ ↦ 1) = 1 := Exp_const c 1

theorem Exp_mul_const (c : Coins α) (h : α → Rat) (k : Rat) : Exp c (fun a ↦ h a * k) = Exp c h * k := by
  induction c with
  | pure a => rfl
  | query n m ih => simp only [Exp_query, ih, List.sum_ofFn, ← Finset.sum_mul, div_mul_eq_mul_div]

/-- The mean of `if P then u else v`: `u`'s mean on `P` plus `v` times `Pr(¬P)`, `v` constant. -/
theorem Exp_ite (c : Coins α) (P : α → Prop) (u : α → Rat) (v : Rat) :
    Exp c (fun a ↦ if P a then u a else v) =
      Exp c (fun a ↦ if P a then u a else 0) + v * Pr c (fun a ↦ ¬ P a) := by
  rw [Pr_eq_exp, mul_comm, ← Exp_mul_const, ← Exp_add]
  exact Exp_congr _ fun a ↦ by by_cases h : P a <;> simp [h]

/-- **The prover gives up** with probability `Pr(¬P)^n`. -/
theorem Pr_retry_none (c : Coins α) (P : α → Prop) :
    ∀ n, Pr (retry c P n) (· = none) = Pr c (fun a ↦ ¬ P a) ^ n
  | 0 => by simp [retry, Pr_eq_exp, Exp_pure]
  | n + 1 => by
    have := Exp_ite c P (fun _ ↦ 0) (Pr (retry c P n) (· = none))
    simp only [ite_self, Exp_zero, zero_add] at this
    calc Pr (retry c P (n + 1)) (· = none)
        = Exp c (fun a ↦ if P a then 0 else Pr (retry c P n) (· = none)) := by
          rw [Pr_eq_exp, retry, Exp_bind]
          exact Exp_congr _ fun a ↦ by by_cases h : P a <;> simp [h, Exp_pure, Pr_eq_exp]
      _ = _ := by rw [this, Pr_retry_none c P n, pow_succ, mul_comm]

/-- **The law conditioned on `P`**: `retry` gives `a` with `P a` with its probability under `c`
scaled by `Σ_(k<n) q^k`, `q = Pr(¬P)`. -/
theorem Pr_retry_some (c : Coins α) (P : α → Prop) (a : α) :
    ∀ n, Pr (retry c P n) (· = some a) =
      (if P a then Pr c (· = a) else 0) * ∑ k ∈ Finset.range n, Pr c (fun b ↦ ¬ P b) ^ k
  | 0 => by simp [retry, Pr_eq_exp, Exp_pure]
  | n + 1 => by
    have e : Exp c (fun b ↦ if P b then (if b = a then 1 else 0) else 0) = if P a then Pr c (· = a) else 0 := by
      by_cases ha : P a
      · simp only [ha, ite_true, Pr_eq_exp]
        exact Exp_congr _ fun b ↦ by by_cases hb : b = a <;> simp [hb, ha]
      · simp only [ha, ite_false]
        refine (Exp_congr _ fun b ↦ ?_).trans (Exp_zero c)
        by_cases hb : b = a <;> simp [hb, ha]
    have := Exp_ite c P (fun b ↦ if b = a then 1 else 0) (Pr (retry c P n) (· = some a))
    calc Pr (retry c P (n + 1)) (· = some a)
        = Exp c (fun b ↦ if P b then (if b = a then 1 else 0) else Pr (retry c P n) (· = some a)) := by
          rw [Pr_eq_exp, retry, Exp_bind]
          exact Exp_congr _ fun b ↦ by by_cases h : P b <;> simp [h, Exp_pure, Pr_eq_exp]
      _ = _ := by
        rw [this, e, Pr_retry_some c P a n, Finset.sum_range_succ', pow_zero]
        simp only [pow_succ, ← Finset.sum_mul]
        ring

/-- **The draws on average**: `Σ_(k<n) q^k`. -/
theorem Exp_attempts (c : Coins α) (P : α → Prop) :
    ∀ n, Exp (attempts c P n) (fun k ↦ (k : Rat)) = ∑ k ∈ Finset.range n, Pr c (fun b ↦ ¬ P b) ^ k
  | 0 => by simp [attempts, Exp_pure]
  | n + 1 => by
    have e : Exp c (fun b ↦ if P b then (1 : Rat) else 0) = 1 - Pr c (fun b ↦ ¬ P b) := by
      rw [Pr_eq_exp, eq_sub_iff_add_eq, ← Exp_add]
      refine (Exp_congr _ fun b ↦ ?_).trans (Exp_one c)
      by_cases h : P b <;> simp [h]
    have := Exp_ite c P (fun _ ↦ 1) (1 + Exp (attempts c P n) (fun k ↦ (k : Rat)))
    calc Exp (attempts c P (n + 1)) (fun k ↦ (k : Rat))
        = Exp c (fun b ↦ if P b then 1 else 1 + Exp (attempts c P n) (fun k ↦ (k : Rat))) := by
          rw [attempts, Exp_bind]
          refine Exp_congr _ fun b ↦ ?_
          by_cases h : P b
          · simp [h, Exp_pure]
          · simp only [h, ite_false, Exp_map, Function.comp_def, Nat.cast_add, Nat.cast_one]
            rw [← Exp_const_add]; exact Exp_congr _ fun _ ↦ by ring
      _ = _ := by
        rw [this, e, Exp_attempts c P n, Finset.sum_range_succ', pow_zero]
        simp only [pow_succ, ← Finset.sum_mul]
        ring

/-- `Σ_(k<n) q^k ≤ 1/(1 - δ)` for `0 ≤ q ≤ δ < 1`. -/
theorem geom_le {q δ : Rat} (hq : 0 ≤ q) (hqδ : q ≤ δ) (hδ : δ < 1) (n : Nat) :
    ∑ k ∈ Finset.range n, q ^ k ≤ 1 / (1 - δ) := by
  have h := geom_sum_mul q n
  have hS : 0 ≤ ∑ k ∈ Finset.range n, q ^ k := Finset.sum_nonneg fun k _ ↦ pow_nonneg hq k
  have hn : 0 ≤ q ^ n := pow_nonneg hq n
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-! ## Zero knowledge with rejection -/

section Game

variable {PS PK Statement Witness Ch : Type}

/-- **The prover's game with rejection**: the challenges drawn again while `Run.Good` fails, then
the honest view; `none` when it gives up. -/
noncomputable def proverViewReject (challenges : ZkPublic Statement → Coins Ch)
    (run : ZkPublic Statement → Ch → Run PS PK)
    (secret : (pub : ZkPublic Statement) → Witness → (ch : Ch) → Secret (run pub ch))
    (pub : ZkPublic Statement) (w : Witness) (n : Nat) : Coins (Option (Σ ch, View (run pub ch))) := do
  match ← retry (challenges pub) (fun ch ↦ (run pub ch).Good) n with
  | none => pure none
  | some ch => (fun v ↦ some ⟨ch, v⟩) <$> real (run pub ch) (secret pub w ch)

/-- **The simulator with rejection**: the same draws, then `ideal`. -/
noncomputable def simulatorViewReject (challenges : ZkPublic Statement → Coins Ch)
    (run : ZkPublic Statement → Ch → Run PS PK) (pub : ZkPublic Statement) (n : Nat) :
    Coins (Option (Σ ch, View (run pub ch))) := do
  match ← retry (challenges pub) (fun ch ↦ (run pub ch).Good) n with
  | none => pure none
  | some ch => (fun v ↦ some ⟨ch, v⟩) <$> ideal (run pub ch)

/-- **zk-mode proofs are zero knowledge, with rejection**: when the prover draws again and the
verifier rejects on challenges that break `Run.Good`, the prover's view is within
`εS + εK + 1/2^192` of the simulator's, with no `δ`: every challenge either draws keeps the
predicates (`retry_good`), and `zeroKnowledge_at` holds at each. The headline: rejection is the
protocol (`prove_zk`'s retries, the verifier's checks). -/
theorem zeroKnowledge_holds (challenges : ZkPublic Statement → Coins Ch)
    (run : ZkPublic Statement → Ch → Run PS PK)
    (secret : (pub : ZkPublic Statement) → Witness → (ch : Ch) → Secret (run pub ch))
    (pub : ZkPublic Statement) (w : Witness) (n : Nat) {εS εK : Rat} (hεS : 0 ≤ εS) (hεK : 0 ≤ εK)
    (hZS : ∀ ch, (run pub ch).stackOpening.Zk (run pub ch).stackClaim εS)
    (hZK : ∀ ch, (run pub ch).keyOpening.Zk (run pub ch).keyClaim εK)
    (hrows : ∀ ch, (secret pub w ch).RowsHold) :
    Close (proverViewReject challenges run secret pub w n) (simulatorViewReject challenges run pub n)
      (εS + εK + 1 / 2 ^ 192) :=
  Close.bind_right_on _ (retry_good _ _ n) fun o ho ↦ by
    cases o with
    | none => exact (Close.refl _).mono (by positivity)
    | some ch =>
      exact (zeroKnowledge_at (run pub ch) (ho ch rfl) (secret pub w ch) (hZS ch) (hZK ch)
        (hrows ch)).map _

/-- **Termination and retries**: for public coins uniform on the coordinates `Run.Good` reads
(`pr_not_good_le`), the prover gives up after `n` attempts with probability at most `δ^n` and draws
at most `1/(1 - δ)` challenges on average, `δ = sh.delta < 1`. -/
theorem retry_terminates (challenges : Coins Ch) (run : Ch → Run PS PK) (sh : Shape)
    (coords : Ch → Coord sh.mS sh.mK sh.l → E) (hu : (coords <$> challenges).UniformOn Set.univ)
    (hm : ∀ ch, (run ch).Matches sh (coords ch)) (hδ : sh.delta < 1) (n : Nat) :
    Pr (retry challenges (fun ch ↦ (run ch).Good) n) (· = none) ≤ sh.delta ^ n ∧
      Exp (attempts challenges (fun ch ↦ (run ch).Good) n) (fun k ↦ (k : Rat)) ≤ 1 / (1 - sh.delta) := by
  have hq := pr_not_good_le challenges run sh coords hu hm
  have h0 := Pr_nonneg challenges fun ch ↦ ¬ (run ch).Good
  rw [Pr_retry_none, Exp_attempts]
  exact ⟨pow_le_pow_left₀ h0 hq n, geom_le h0 hq hδ n⟩

end Game

end ZkMode

end
