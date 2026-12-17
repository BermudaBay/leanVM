module

public import LeanVM.ZkMode.Extracted.Masks
public import LeanVM.ZkMode.Fs

/-!
# The extracted `masks_hide` is Lemma E's check on both commitments

`lean_vm_zk::masks_hide` is `masks_full_rank` on the stack's three weights `[ood0, ood1, claim]`
and on the key's two. On weights that are the model's on the 16 mask words (`OnMask`:
`ood_mask_weights`'s `eq(z, at + j)`, `claim_mask_weights`'s `scale · eq(p, j)`, not extracted),
it accepts exactly when the stack's matrix has rank 9 and the key's rank 6 (`masks_hide_good`):
`StackGood`'s and `KeyGood`'s rank parts (`masks_hide_iff_good`), and then both commitments'
revealed values are uniform (`masks_hide_uniform`, Lemma E). The prover's early check on the
stack's OOD weights alone is `OodGood`'s rank (`masks_full_rank_ood`).
-/

@[expose] public section

namespace ZkMode.Extracted

open Aeneas Aeneas.Std Result LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd

/-- `w` is `c`'s weight on the 16 mask words from `start`. -/
def OnMask (c : Nat → E) (start : Nat) (w : alloc.vec.Vec E) : Prop :=
  w.val.length = 16 ∧ ∀ j < 16, w.val.getD j 0 = c (start + j)

/-- Weights that are `c`'s on the mask words have `c`'s matrix's rank. -/
theorem rank_onMask {r : Nat} (ws : Fin r → alloc.vec.Vec E) (c : Fin r → Nat → E) (start : Nat)
    (weights : Slice (alloc.vec.Vec E)) (hv : weights.val = List.ofFn ws)
    (hw : ∀ k, OnMask (c k) start (ws k)) :
    (maskMatrix 16 (weightsFn weights) 0).rank = (maskMatrix 16 c start).rank := by
  have hl : weights.length = r := by simp [Slice.length, hv]
  have e : maskMatrix 16 (weightsFn weights) 0 =
      (maskMatrix 16 c start).submatrix (Equiv.prodCongr (finCongr hl) (Equiv.refl _)) (Equiv.refl _) := by
    funext kl j
    obtain ⟨k, l⟩ := kl
    have hk : weights.val[k] = ws (Fin.cast hl k) := by
      rw [Fin.getElem_fin, List.getElem_of_eq hv, List.getElem_ofFn]; rfl
    simp only [maskMatrix, weightsFn, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map,
      finCongr_apply, Equiv.refl_apply, zero_add]
    rw [hk, (hw _).2 j j.2]
  rw [e, Matrix.rank_submatrix]

/-- **`masks_hide` is `masks_full_rank` on both**: on weights of length 16, it accepts exactly when
both matrices have full rank. -/
theorem masks_hide_refines {stack key : Slice (alloc.vec.Vec E)} {b : Bool}
    (hs : ∀ w ∈ stack.val, w.val.length = 16) (hk : ∀ w ∈ key.val, w.val.length = 16)
    (h : lean_vm_zk.masks_hide stack key = .ok b) :
    b = true ↔ (maskMatrix 16 (weightsFn stack) 0).rank = 3 * stack.length ∧
      (maskMatrix 16 (weightsFn key) 0).rank = 3 * key.length := by
  unfold lean_vm_zk.masks_hide at h
  obtain ⟨b1, h1, h2⟩ := bind_eq_ok'.mp h
  rw [← masks_full_rank_refines hs h1]
  cases b1
  · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h2
    subst h2; simp
  · simp only [ite_true] at h2
    rw [← masks_full_rank_refines hk h2]; simp

/-- Two weights on the mask: `masks_full_rank` is `keyWeights`'s rank 6. -/
theorem masks_full_rank_two {n start : Nat} {z₀ z₁ : List E} {w₀ w₁ : alloc.vec.Vec E}
    {key : Slice (alloc.vec.Vec E)} {b : Bool} (hk : key.val = [w₀, w₁])
    (h₀ : OnMask (oodWeight n z₀) start w₀) (h₁ : OnMask (oodWeight n z₁) start w₁)
    (h : lean_vm_zk.masks_full_rank key = .ok b) :
    b = true ↔ (maskMatrix 16 (keyWeights n z₀ z₁) start).rank = 6 := by
  rw [masks_full_rank_refines (by rw [hk]; rintro w (_ | ⟨_, _ | ⟨_, h⟩⟩); exacts [h₀.1, h₁.1, nomatch h]) h,
    rank_onMask ![w₀, w₁] (keyWeights n z₀ z₁) start key (by rw [hk]; rfl)
      (fun k ↦ by fin_cases k <;> simpa [keyWeights])]
  simp [Slice.length, hk]

/-- **The prover's early check is `OodGood`'s rank**: `masks_full_rank` on the stack's two OOD
weights. -/
theorem masks_full_rank_ood {n start : Nat} {z₀ z₁ : List E} {w₀ w₁ : alloc.vec.Vec E}
    {ood : Slice (alloc.vec.Vec E)} {b : Bool} (hv : ood.val = [w₀, w₁])
    (h₀ : OnMask (oodWeight n z₀) start w₀) (h₁ : OnMask (oodWeight n z₁) start w₁)
    (h : lean_vm_zk.masks_full_rank ood = .ok b) :
    OodGood n start (z₀, z₁) ↔ z₀.length = n ∧ z₁.length = n ∧ start + 16 ≤ 2 ^ n ∧ b = true := by
  rw [masks_full_rank_two hv h₀ h₁ h]; rfl

/-- The stack's weights `[ood0, ood1, claim]` and the key's `[ood0, ood1]` of a `Run`, on their
masks. -/
structure HideWeights (r : Run) (stack key : Slice (alloc.vec.Vec E)) : Prop where
  stack : ∃ s₀ s₁ s₂, stack.val = [s₀, s₁, s₂] ∧ OnMask (oodWeight r.stackVars r.stackOod.1) r.stackMaskAt s₀ ∧
    OnMask (oodWeight r.stackVars r.stackOod.2) r.stackMaskAt s₁ ∧ OnMask r.stackWeight r.stackMaskAt s₂
  key : ∃ k₀ k₁, key.val = [k₀, k₁] ∧ OnMask (oodWeight r.keyVars r.keyOod.1) r.keyMaskAt k₀ ∧
    OnMask (oodWeight r.keyVars r.keyOod.2) r.keyMaskAt k₁

/-- **`masks_hide` is the rank conditions of `Run.Good`**: the stack's `9 × 16` matrix
(`stack_rank`) and the key's `6 × 16` one (`key_rank`, `KeyGood`). -/
theorem masks_hide_good {r : Run} {stack key : Slice (alloc.vec.Vec E)} {b : Bool}
    (hw : HideWeights r stack key) (h : lean_vm_zk.masks_hide stack key = .ok b) :
    b = true ↔ (maskMatrix 16 (stackWeights r.stackVars r.stackOod.1 r.stackOod.2 r.stackWeight)
      r.stackMaskAt).rank = 9 ∧ KeyGood r := by
  obtain ⟨⟨s₀, s₁, s₂, hs, h₀, h₁, h₂⟩, ⟨k₀, k₁, hk, g₀, g₁⟩⟩ := hw
  have hs16 : ∀ w ∈ stack.val, w.val.length = 16 := by
    rw [hs]; rintro w (_ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩); exacts [h₀.1, h₁.1, h₂.1, nomatch h]
  have hk16 : ∀ w ∈ key.val, w.val.length = 16 := by
    rw [hk]; rintro w (_ | ⟨_, _ | ⟨_, h⟩⟩); exacts [g₀.1, g₁.1, nomatch h]
  have e₁ := rank_onMask ![s₀, s₁, s₂] (stackWeights r.stackVars r.stackOod.1 r.stackOod.2 r.stackWeight)
    r.stackMaskAt stack (by rw [hs]; simp [List.ofFn_succ]) (fun k ↦ by fin_cases k; exacts [h₀, h₁, h₂])
  have e₂ := rank_onMask ![k₀, k₁] (keyWeights r.keyVars r.keyOod.1 r.keyOod.2) r.keyMaskAt key
    (by rw [hk]; simp [List.ofFn_succ]) (fun k ↦ by fin_cases k; exacts [g₀, g₁])
  have l₁ : stack.length = 3 := by simp [Slice.length, hs]
  have l₂ : key.length = 2 := by simp [Slice.length, hk]
  simp only [masks_hide_refines hs16 hk16 h, e₁, e₂, l₁, l₂, KeyGood, Nat.reduceMul]

/-- **`StackGood ∧ KeyGood` is `masks_hide` with the public rest**: the OOD points' lengths, the
mask's fit, and Lemma S's `α, e₁, e₂`. -/
theorem masks_hide_iff_good {r : Run} {stack key : Slice (alloc.vec.Vec E)} {b : Bool}
    (hw : HideWeights r stack key) (h : lean_vm_zk.masks_hide stack key = .ok b) :
    StackGood r ∧ KeyGood r ↔ b = true ∧ r.stackOod.1.length = r.stackVars ∧
      r.stackOod.2.length = r.stackVars ∧ r.stackMaskAt + 16 ≤ 2 ^ r.stackVars ∧
      r.alpha ≠ 0 ∧ r.e₁ ≠ 0 ∧ r.e₂ ≠ 0 ∧ r.e₁ ≠ r.e₂ := by
  rw [masks_hide_good hw h, StackGood]; tauto

/-- **Lemma E from `masks_hide`**: when it accepts and the masks fit, the stack's two OOD answers and
`T` are uniform on `E³`, and the key's two OOD answers on `E²`, whatever the data. -/
theorem masks_hide_uniform {r : Run} {stack key : Slice (alloc.vec.Vec E)}
    (hw : HideWeights r stack key) (h : lean_vm_zk.masks_hide stack key = .ok true)
    (hS : r.stackOod.1.length = r.stackVars ∧ r.stackOod.2.length = r.stackVars)
    (hSfit : r.stackMaskAt + 16 ≤ 2 ^ r.stackVars)
    (hK : r.keyOod.1.length = r.keyVars ∧ r.keyOod.2.length = r.keyVars)
    (hKfit : r.keyMaskAt + 16 ≤ 2 ^ r.keyVars) (dS dK : Nat → K) :
    ((fun mask : Fin 16 → K ↦ ![multilinearEval (maskedTable r.stackVars dS r.stackMaskAt mask) r.stackOod.1,
        multilinearEval (maskedTable r.stackVars dS r.stackMaskAt mask) r.stackOod.2,
        dot ((List.range (2 ^ r.stackVars)).map r.stackWeight)
          (maskedTable r.stackVars dS r.stackMaskAt mask)]) <$>
      uniformFn LeanPcs.uniformWord 16).UniformOn Set.univ ∧
    ((fun mask : Fin 16 → K ↦ ![multilinearEval (maskedTable r.keyVars dK r.keyMaskAt mask) r.keyOod.1,
        multilinearEval (maskedTable r.keyVars dK r.keyMaskAt mask) r.keyOod.2]) <$>
      uniformFn LeanPcs.uniformWord 16).UniformOn Set.univ := by
  obtain ⟨h9, h6⟩ := (masks_hide_good hw h).mp rfl
  exact ⟨stack_reveals_uniform _ _ _ hS.1 hS.2 _ _ _ hSfit h9,
    key_reveals_uniform _ _ _ hK.1 hK.2 _ _ hKfit h6⟩

end ZkMode.Extracted

end
