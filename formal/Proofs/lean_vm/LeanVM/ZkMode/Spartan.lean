module

public import LeanVM.ZkMode.Outer
import Mathlib.Tactic.LinearCombination

/-!
# The outer Spartan's sumcheck is complete

`doc/zk-mode-192.md` §2.6. The outer proof proves `Σ_x eq(τ, x) (A_x B_x + C_x) = 0` over the cube
`{0,1}^l`, row `x = Σ_i x_i 2^i`, variable 0 bound first (`crates/verifier/src/zk/spartan.rs`). Its
rounds run on `F + α g`, `g` Libra's mask; each sends the linear and square coefficients of its
quadratic with `eq(τ_i, X)` factored out, the constant implied.

* `eqk`: `eq(p, x)`, `eq_kernel`'s entry (`multilinear.rs:8`); `fold`: `fold_low` (`spartan.rs:116`).
* `honestRounds`: the honest rounds' coefficients of `A B + C`, as the Rust prover's
  (`spartan.rs:141-150`), on the tables folded by the earlier rounds' challenges.
* `sumcheckFinal`: the verifier's chain (`spartan.rs:63-70`): the claim starts at `α s_g`, and each
  round's constant is `claim + τ_i (c₁ + c₂)` (`transcript.rs:350-352`), its value at `r_i` the next
  claim.
* `sumcheck_complete`: from `zeroSum + α (K + Σ τ_j (g_j0 + g_j1))`, the chain on the honest
  rounds plus `α g` ends at `F(r) + α (K + Σ (g_j0 + g_j1 r_j) r_j)`, `F(r)` from the folded tables
  (`foldN_zero`: `Σ_x eq(r, x) t_x`).
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM.Parameters Finset

/-- **`eq(p, x)`** on the cube, `p_i` binding bit `i` of `x`: `eq_kernel(p)[x]` (`multilinear.rs:8`). -/
def eqk : List E → Nat → E
  | [], _ => 1
  | p :: ps, x => (if x % 2 = 0 then 1 + p else p) * eqk ps (x / 2)

theorem eqk_even (p : E) (ps : List E) (k : Nat) : eqk (p :: ps) (2 * k) = (1 + p) * eqk ps k := by
  simp [eqk]

theorem eqk_odd (p : E) (ps : List E) (k : Nat) : eqk (p :: ps) (2 * k + 1) = p * eqk ps k := by
  simp [eqk, Nat.add_mod, show (2 * k + 1) / 2 = k by omega]

theorem sum_range_two_mul {M : Type} [AddCommMonoid M] (f : Nat → M) (m : Nat) :
    ∑ k ∈ range (2 * m), f k = ∑ k ∈ range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      add_assoc]

/-- **`fold_low`** (`spartan.rs:116`): bind the low variable to `ρ`. -/
def fold (t : Nat → E) (ρ : E) (k : Nat) : E := t (2 * k) + ρ * (t (2 * k) + t (2 * k + 1))

/-- The table folded by each challenge in turn. -/
def foldN : (n : Nat) → (Nat → E) → (Fin n → E) → Nat → E
  | 0, t, _ => t
  | n + 1, t, ρ => foldN n (fold t (ρ 0)) (Fin.tail ρ)

theorem ofFn_succ_tail {n : Nat} (f : Fin (n + 1) → E) : List.ofFn f = f 0 :: List.ofFn (Fin.tail f) :=
  List.ofFn_succ

/-- **A table folded to a point is its multilinear extension there.** -/
theorem foldN_zero : ∀ (n : Nat) (t : Nat → E) (ρ : Fin n → E),
    foldN n t ρ 0 = ∑ x ∈ range (2 ^ n), eqk (List.ofFn ρ) x * t x
  | 0, t, ρ => by simp [foldN, eqk]
  | n + 1, t, ρ => by
    rw [foldN, foldN_zero n, pow_succ, mul_comm _ 2, sum_range_two_mul, ofFn_succ_tail ρ]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [eqk_even, eqk_odd, fold]
    ring

/-- `Σ_x eq(τ, x) (A_x B_x + C_x)`. -/
def zeroSum (A B C : Nat → E) (τ : List E) : E :=
  ∑ k ∈ range (2 ^ τ.length), eqk τ k * (A k * B k + C k)

/-- **A round's coefficients** of `A B + C` in the low variable, `eq(τ_(>i), ·)` the rest's weights:
linear `Σ e (a₀ δb + δa b₀ + c₀ + c₁)` and square `Σ e δa δb` (`spartan.rs:141-150`). -/
def roundMsg (A B C : Nat → E) (rest : List E) : E × E :=
  (∑ k ∈ range (2 ^ rest.length), eqk rest k *
      (A (2 * k) * (B (2 * k) + B (2 * k + 1)) + (A (2 * k) + A (2 * k + 1)) * B (2 * k) +
        C (2 * k) + C (2 * k + 1)),
    ∑ k ∈ range (2 ^ rest.length), eqk rest k *
      ((A (2 * k) + A (2 * k + 1)) * (B (2 * k) + B (2 * k + 1))))

/-- **The honest rounds** of `A B + C`, before the mask: round `i` on the tables folded by `r_(<i)`. -/
def honestRounds : (n : Nat) → (A B C : Nat → E) → (τ ρ : Fin n → E) → Fin n → E × E
  | 0, _, _, _, _, _ => Fin.elim0
  | n + 1, A, B, C, τ, ρ => Fin.cons (roundMsg A B C (List.ofFn (Fin.tail τ)))
      (honestRounds n (fold A (ρ 0)) (fold B (ρ 0)) (fold C (ρ 0)) (Fin.tail τ) (Fin.tail ρ))

/-- **The verifier's chain** over `(τ_i, (c₁, c₂), r_i)` (`spartan.rs:63-70`): the constant is
`claim + τ_i (c₁ + c₂)` (`transcript.rs:350-352`), the next claim the round's value at `r_i`. -/
def sumcheckFinal (claim : E) : List (E × (E × E) × E) → E
  | [] => claim
  | (t, (c₁, c₂), ρ) :: rest => sumcheckFinal (claim + t * (c₁ + c₂) + c₁ * ρ + c₂ * ρ ^ 2) rest

/-- The round's split of the claim: constant plus `τ (c₁ + c₂)`. -/
theorem zeroSum_cons (A B C : Nat → E) (t : E) (rest : List E) :
    zeroSum A B C (t :: rest) = ∑ k ∈ range (2 ^ rest.length), eqk rest k * (A (2 * k) * B (2 * k) + C (2 * k)) +
      t * ((roundMsg A B C rest).1 + (roundMsg A B C rest).2) := by
  rw [zeroSum, List.length_cons, pow_succ, mul_comm _ 2, sum_range_two_mul, roundMsg, mul_add, mul_sum,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eqk_even, eqk_odd]
  linear_combination (-(t * eqk rest k) * (A (2 * k) * B (2 * k) + A (2 * k) * B (2 * k + 1) +
    A (2 * k + 1) * B (2 * k))) * CharTwo.two_eq_zero (R := E)

/-- The folded tables' sum is the round's quadratic at `ρ`. -/
theorem zeroSum_fold (A B C : Nat → E) (ρ : E) (rest : List E) :
    zeroSum (fold A ρ) (fold B ρ) (fold C ρ) rest =
      ∑ k ∈ range (2 ^ rest.length), eqk rest k * (A (2 * k) * B (2 * k) + C (2 * k)) +
        (roundMsg A B C rest).1 * ρ + (roundMsg A B C rest).2 * ρ ^ 2 := by
  rw [zeroSum, roundMsg, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [fold]
  ring

/-- **The outer sumcheck is complete.** From the claim `zeroSum + α (K + Σ_j τ_j (g_j0 + g_j1))`, the
verifier's chain over the honest rounds plus `α g` ends at the folded tables' `A B + C` plus
`α (K + Σ_j (g_j0 + g_j1 r_j) r_j)`. -/
theorem sumcheck_complete : ∀ (n : Nat) (A B C : Nat → E) (τ ρ : Fin n → E) (α K : E) (g : Fin n → E × E),
    sumcheckFinal (zeroSum A B C (List.ofFn τ) + α * (K + ∑ i, τ i * ((g i).1 + (g i).2)))
      (List.ofFn fun i ↦ (τ i, (α * (g i).1 + (honestRounds n A B C τ ρ i).1,
        α * (g i).2 + (honestRounds n A B C τ ρ i).2), ρ i)) =
    foldN n A ρ 0 * foldN n B ρ 0 + foldN n C ρ 0 + α * (K + ∑ i, ((g i).1 + (g i).2 * ρ i) * ρ i)
  | 0, A, B, C, τ, ρ, α, K, g => by simp [sumcheckFinal, zeroSum, eqk, foldN]
  | n + 1, A, B, C, τ, ρ, α, K, g => by
    have ih := sumcheck_complete n (fold A (ρ 0)) (fold B (ρ 0)) (fold C (ρ 0)) (Fin.tail τ) (Fin.tail ρ) α
      (K + ((g 0).1 + (g 0).2 * ρ 0) * ρ 0) (Fin.tail g)
    simp only [List.ofFn_succ, sumcheckFinal, honestRounds, Fin.cons_zero, Fin.cons_succ]
    rw [show (τ 0 :: List.ofFn fun i ↦ τ i.succ) = τ 0 :: List.ofFn (Fin.tail τ) from rfl, zeroSum_cons,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hfold := zeroSum_fold A B C (ρ 0) (List.ofFn (Fin.tail τ))
    set q := ∑ k ∈ range (2 ^ (List.ofFn (Fin.tail τ)).length), eqk (List.ofFn (Fin.tail τ)) k *
      (A (2 * k) * B (2 * k) + C (2 * k))
    set m := roundMsg A B C (List.ofFn (Fin.tail τ))
    have hclaim : q + τ 0 * (m.1 + m.2) + α * (K + (τ 0 * ((g 0).1 + (g 0).2) +
        ∑ i : Fin n, τ i.succ * ((g i.succ).1 + (g i.succ).2))) +
        τ 0 * (α * (g 0).1 + m.1 + (α * (g 0).2 + m.2)) + (α * (g 0).1 + m.1) * ρ 0 +
        (α * (g 0).2 + m.2) * ρ 0 ^ 2 =
        zeroSum (fold A (ρ 0)) (fold B (ρ 0)) (fold C (ρ 0)) (List.ofFn (Fin.tail τ)) +
          α * ((K + ((g 0).1 + (g 0).2 * ρ 0) * ρ 0) + ∑ i : Fin n, Fin.tail τ i * ((Fin.tail g i).1 + (Fin.tail g i).2)) := by
      rw [hfold]
      simp only [Fin.tail]
      linear_combination (τ 0 * (m.1 + m.2) + α * τ 0 * ((g 0).1 + (g 0).2)) * CharTwo.two_eq_zero (R := E)
    rw [hclaim]
    refine ih.trans ?_
    simp only [foldN, Fin.tail]
    ring

end ZkMode

end
