module

public import LeanVM.Pcs.Zk.Env.Ideal
public import LeanVM.Pcs.Zk.Env.Coins
public import LeanVM.Pcs.Zk.Env.Merkle
public import LeanVM.Pcs.Zk.Env.Opens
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

`envBad_bound` gives `εM = k (4 Q + k 2^37 + 2^32) / 2^801` (`Env/Opens.lean`), and
`envZeroKnowledge` proves `EnvZeroKnowledge`.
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

/-! ## The Merkle-lazy step's bad event -/

/-- **The Merkle-lazy step's bad event is rare**: at most `k (4 Q + k 2^37 + 2^32) / 2^801` for at
most `Q` calls of `π` and `π⁻¹` and `k` commitments: `M1` or `M2` of the late log
(`late_bad_le`), or fresh leaves hitting its at most `Q + k 2^34 + k 2^31` guesses
(`envBad_le`, `late_guesses_le`). -/
theorem envBad_bound (env : EnvComp Bool) (Q k : Nat) (hQ : env.CallsAtMost Q)
    (hk : env.CommitsAtMost k) :
    Pr{let r ← lazyEnvLogged false env}[EnvBad r] ≤
      ENNReal.ofReal (((k * (4 * Q + k * 2 ^ 37 + 2 ^ 32) / 2 ^ 801 : Rat)) : ℝ) := by
  set N := Q + k * 2 ^ 34 + k * 2 ^ 31
  refine (envBad_le env k N hk (late_guesses_le env Q k hQ hk)).trans ?_
  refine (add_le_add_left (late_bad_le env Q k hQ hk) _).trans ?_
  rw [hitBound, freshB, natCast_mul_leafBound, ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [N]
  push_cast
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  rw [show (2 : ℝ) ^ 832 = 2 ^ 31 * 2 ^ 801 by rw [← pow_add]]
  field_simp
  nlinarith [mul_nonneg hk0 hk0, mul_nonneg hk0 hQ0]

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

/-- The Merkle-lazy step's error is within the words' step's. -/
theorem merkleError_le (Q k : Nat) :
    (k * (4 * Q + k * 2 ^ 37 + 2 ^ 32) / 2 ^ 801 : Rat) ≤
      k * (((Q + k * 2 ^ 35 : ℕ) : Rat) / 2 ^ 189) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp
  have hk1' : (1 : Rat) ≤ k := by exact_mod_cast hk1
  have hQ0 : (0 : Rat) ≤ Q := Nat.cast_nonneg Q
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show (2 : Rat) ^ 801 = 2 ^ 612 * 2 ^ 189 by rw [← pow_add]]
  have h38 : (2 : Rat) ^ 38 ≤ 2 ^ 612 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  generalize (2 : Rat) ^ 612 = c at h38 ⊢
  have hd : (0 : Rat) ≤ 2 ^ 189 := by positivity
  generalize (2 : Rat) ^ 189 = d at hd ⊢
  push_cast
  have hpos : (0 : Rat) ≤ Q + k * 2 ^ 35 := by positivity
  have key : 4 * (Q : Rat) + k * 2 ^ 37 + 2 ^ 32 ≤ (Q + k * 2 ^ 35) * c := by
    nlinarith [mul_le_mul_of_nonneg_left h38 hpos]
  calc (4 * (Q : Rat) + k * 2 ^ 37 + 2 ^ 32) * d ≤ ((Q + k * 2 ^ 35) * c) * d :=
        mul_le_mul_of_nonneg_right key hd
    _ = (Q + k * 2 ^ 35) * (c * d) := by ring

/-- **Lemma Z inside an environment**: for every environment of at most `Q` calls of `π` and `π⁻¹`
and at most `k` commitments, the real and ideal worlds output `true` with probabilities within
`(Q + k 2^34)² / 2^508 + k (Q + k 2^35) / 2^188`, both ways. -/
theorem envZeroKnowledge : EnvZeroKnowledge := by
  intro env Q k hQ hk
  have h := envClose_of_merkle env Q k hQ hk (by positivity) (envBad_bound env Q k hQ hk)
  have hb : ((Q + k * 2 ^ 34 : ℕ) : Rat) ^ 2 / 2 ^ 508 +
      ((k * (4 * Q + k * 2 ^ 37 + 2 ^ 32) / 2 ^ 801 : Rat) +
        k * (((Q + k * 2 ^ 35 : ℕ) : Rat) / 2 ^ 189)) ≤ envZeroKnowledgeBound Q k := by
    have := merkleError_le Q k
    have e : (k : Rat) * (((Q + k * 2 ^ 35 : ℕ) : Rat) / 2 ^ 188) =
        2 * (k * (((Q + k * 2 ^ 35 : ℕ) : Rat) / 2 ^ 189)) := by ring
    unfold envZeroKnowledgeBound
    rw [e]
    generalize (k * (4 * Q + k * 2 ^ 37 + 2 ^ 32) / 2 ^ 801 : Rat) = A at this ⊢
    generalize ((Q + k * 2 ^ 34 : ℕ) : Rat) ^ 2 / 2 ^ 508 = B
    linarith
  exact ⟨h.1.trans hb, h.2.trans hb⟩

end LeanPcs.Zk

end
