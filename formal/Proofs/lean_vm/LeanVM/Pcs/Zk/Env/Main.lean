module

public import LeanVM.Pcs.Zk.Env.Ideal
public import LeanVM.Pcs.Zk.Env.Coins
public import LeanVM.Pcs.Zk.Env.Merkle
public import LeanVM.Pcs.Zk.Env.Flag
public import LeanVM.Pcs.Zk.Main

/-!
# Lemma Z inside an environment, assembled

`envZeroKnowledge_of_merkle`: for an environment of at most `Q` calls of `π` and `π⁻¹` and at
most `k` commitments, the real and ideal worlds output `true` with probabilities within
`(Q + k 2^34)² / 2^508 + εM + k (Q + k 2^35) / 2^189`, both ways, where `εM` bounds the bad event
of the Merkle-lazy step (`EnvBad`):

| step | from | to | error |
| --- | --- | --- | --- |
| `realEnv_close_rom` | the real world | `romEnv` | `(Q + k 2^34)² / 2^508` |
| `env_merkle_untilBad` | `romEnv` | `lazyEnvWorld false` | `Pr[EnvBad] ≤ εM` |
| `env_coins_commute` | `lazyEnvWorld false` | `lazyEnvWorld true (pickUpTo 0)` | `0` |
| `env_words_untilBad`, `jBad_le` | `pickUpTo j` | `pickUpTo (j + 1)`, `j < k` | `(Q + k 2^35) / 2^189` each |
| `idealEnv_eq` | `pickUpTo k` | the ideal world | `0` |
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## A chain of steps -/

/-- **Steps within `ε` each**, `k` of them, are within `k ε`, both ways. -/
theorem chain_close {a : Nat → ℝ≥0∞} {ε : ℝ≥0∞} (h : ∀ j, a j ≤ a (j + 1) + ε ∧ a (j + 1) ≤ a j + ε) :
    ∀ k : Nat, a 0 ≤ a k + k * ε ∧ a k ≤ a 0 + k * ε
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h1, h2⟩ := chain_close h k
    obtain ⟨h3, h4⟩ := h k
    push_cast
    refine ⟨h1.trans ?_, h4.trans ?_⟩
    · calc a k + k * ε ≤ a (k + 1) + ε + k * ε := by gcongr
        _ = a (k + 1) + (k + 1) * ε := by ring
    · calc a k + ε ≤ a 0 + k * ε + ε := by gcongr
        _ = a 0 + (k + 1) * ε := by ring

/-! ## The words of every handle -/

theorem pickUpTo_zero : pickUpTo 0 = fun _ ↦ realPick := by
  funext i
  simp [pickUpTo]

/-- **A step adds a handle at a commitment**, and only then. -/
theorem step_length (pick : Nat → Picker) (q : EnvQuery) (S : List LazySlot) :
    ∀ r ∈ support ((lazyAnswer lazyOps true pick q).run S),
      r.2.length = S.length + q.commitCost := by
  intro r hr
  rcases q with q | ⟨shape, words⟩ | ⟨handle, n, ask⟩
  · simp only [lazyAnswer, StateT.run_lift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hr
    obtain ⟨_, -, rfl⟩ := hr
    simp [EnvQuery.commitCost]
  · simp only [lazyAnswer, StateT.run] at hr
    split at hr
    · simp only [↓reduceIte, pure_bind, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hr
      obtain ⟨_, -, _, -, rfl⟩ := hr
      simp [EnvQuery.commitCost]
    · simp only [support_pure, Set.mem_singleton_iff] at hr
      rw [hr]
      simp [EnvQuery.commitCost]
  · rcases step_slots pick _ S r hr with h | ⟨x, h, -⟩ | ⟨h', e, v, -, h⟩
    · rw [h]
      simp [EnvQuery.commitCost]
    · simp only [lazyAnswer, StateT.run] at hr
      split at hr
      · split at hr
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          obtain ⟨_, -, hr⟩ := hr
          have := congrArg (fun r ↦ r.2.length) hr
          simp [h] at this
        · simp only [support_pure, Set.mem_singleton_iff] at hr
          have := congrArg (fun r ↦ r.2.length) hr
          simp [h] at this
      · simp only [support_pure, Set.mem_singleton_iff] at hr
        have := congrArg (fun r ↦ r.2.length) hr
        simp [h] at this
    · rw [h]
      simp [EnvQuery.commitCost]

/-- Past the handles there are, the pickers agree. -/
theorem interp_pickUpTo {α : Type} (k : Nat) (c : EnvComp α) :
    ∀ (cm : Nat) (S : List LazySlot), c.CommitsAtMost cm → S.length + cm ≤ k →
      (c.interp (lazyAnswer lazyOps true (pickUpTo k))).run S =
        (c.interp (lazyAnswer lazyOps true fun _ ↦ fakePick)).run S := by
  induction c with
  | pure a => intros; simp only [Rpm.Free.interp_pure]
  | query q k' ih =>
    intro cm S hc hlen
    obtain ⟨hcq, hkc⟩ := hc
    simp only [Rpm.Free.interp_query, StateT.run_bind]
    have hstep : (lazyAnswer lazyOps true (pickUpTo k) q).run S =
        (lazyAnswer lazyOps true (fun _ ↦ fakePick) q).run S := by
      rcases q with q | ⟨shape, words⟩ | ⟨handle, n, ask⟩
      · rfl
      · rfl
      · simp only [lazyAnswer, StateT.run]
        rcases hS : S[handle]? with _ | x
        · rfl
        · have hh : handle < k := by
            have := (List.getElem?_eq_some_iff.mp hS).1
            omega
          simp only [pickUpTo, hh, ite_true]
    rw [hstep]
    refine bind_congr_of_forall_mem_support _ fun r hr ↦ ih r.1 (cm - q.commitCost) r.2
      (hkc r.1) ?_
    have := step_length _ q S r hr
    omega

/-- **The words of the handles before `k`, for at most `k` commitments**, are every handle's. -/
theorem lazyEnvWorld_pickUpTo {env : EnvComp Bool} {k : Nat} (hk : env.CommitsAtMost k) :
    lazyEnvWorld true (pickUpTo k) env = lazyEnvWorld true (fun _ ↦ fakePick) env := by
  simp only [lazyEnvWorld, lazyEnvGame, interp_pickUpTo k env k [] hk (by simp)]

/-! ## The errors -/

/-- The transfer's error of `ℝ≥0∞` as one of `Rat`. -/
theorem sqError_eq (N : Nat) :
    ((N : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 = ENNReal.ofReal ((((N : Rat)) ^ 2 / 2 ^ 508 : Rat) : ℝ) := by
  rw [Rpm.ofReal_ratCast_div_two_pow, Rpm.ofReal_ratCast_pow _ (by positivity),
    Rpm.ofReal_ratCast_natCast, div_eq_mul_inv, ENNReal.inv_pow]

/-- A count of errors of `Rat` in `ℝ≥0∞`. -/
theorem natCast_mul_ofReal (k : Nat) (x : Rat) :
    (k : ℝ≥0∞) * ENNReal.ofReal (x : ℝ) = ENNReal.ofReal (((k * x : Rat)) : ℝ) := by
  rw [Rat.cast_mul, Rat.cast_natCast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-- The error of a words' step, of `ℝ` as of `Rat`. -/
theorem wordsError_eq (N : Nat) :
    ENNReal.ofReal ((N : ℝ) / 2 ^ 189) = ENNReal.ofReal ((((N : Rat) / 2 ^ 189 : Rat)) : ℝ) := by
  push_cast
  rfl

/-! ## Lemma Z inside an environment -/

/-- **Lemma Z inside an environment, from the Merkle-lazy step's bad event**: for an environment
of at most `Q` calls of `π` and `π⁻¹` and `k` commitments whose Merkle-lazy world is bad
(`EnvBad`) with probability at most `εM`, the real and ideal worlds output `true` with
probabilities within `(Q + k 2^34)² / 2^508 + (εM + k (Q + k 2^35) / 2^189)`, both ways. -/
theorem envClose_of_merkle (env : EnvComp Bool) (Q k : Nat) (hQ : env.CallsAtMost Q)
    (hk : env.CommitsAtMost k) {εM : Rat} (hεM : 0 ≤ εM)
    (hM : Pr{let r ← lazyEnvLogged false env}[EnvBad r] ≤ ENNReal.ofReal (εM : ℝ)) :
    Rpm.Pr (Rpm.run (realEnv env)) (· = true) - Rpm.Pr (idealEnv env) (· = true) ≤
        ((Q + k * 2 ^ 34 : ℕ) : Rat) ^ 2 / 2 ^ 508 +
          (εM + k * (((Q + k * 2 ^ 35 : ℕ) : Rat) / 2 ^ 189)) ∧
      Rpm.Pr (idealEnv env) (· = true) - Rpm.Pr (Rpm.run (realEnv env)) (· = true) ≤
        ((Q + k * 2 ^ 34 : ℕ) : Rat) ^ 2 / 2 ^ 508 +
          (εM + k * (((Q + k * 2 ^ 35 : ℕ) : Rat) / 2 ^ 189)) := by
  -- the transfer
  have h1 := realEnv_close_rom env Q k hQ hk
  rw [sqError_eq] at h1
  -- the Merkle-lazy step and the coins drawn late
  obtain ⟨hm1, hm2⟩ := env_merkle_untilBad env
  rw [env_coins_commute, ← pickUpTo_zero] at hm1 hm2
  -- the words, a handle at a time
  set N := Q + k * 2 ^ 35
  have hstep : ∀ j, Pr{let r ← lazyEnvWorld true (pickUpTo j) env}[r.1 = true] ≤
        Pr{let r ← lazyEnvWorld true (pickUpTo (j + 1)) env}[r.1 = true] +
          ENNReal.ofReal ((N : ℝ) / 2 ^ 189) ∧
      Pr{let r ← lazyEnvWorld true (pickUpTo (j + 1)) env}[r.1 = true] ≤
        Pr{let r ← lazyEnvWorld true (pickUpTo j) env}[r.1 = true] +
          ENNReal.ofReal ((N : ℝ) / 2 ^ 189) := fun j ↦ by
    obtain ⟨a, b⟩ := env_words_untilBad j env
    have hb := jBad_le (pickUpTo j) j env Q k hQ hk
    exact ⟨a.trans (add_le_add le_rfl hb), b.trans (add_le_add le_rfl hb)⟩
  obtain ⟨hw1, hw2⟩ := chain_close hstep k
  rw [lazyEnvWorld_pickUpTo hk, ← idealEnv_eq, wordsError_eq,
    natCast_mul_ofReal k] at hw1 hw2
  exact assemble (Rpm.Pr_nonneg _ _) (Rpm.Pr_nonneg _ _) (by positivity) hεM (by positivity)
    h1 ⟨hm1.trans (add_le_add le_rfl hM), hm2.trans (add_le_add le_rfl hM)⟩ ⟨hw1, hw2⟩ le_rfl

end LeanPcs.Zk

end
