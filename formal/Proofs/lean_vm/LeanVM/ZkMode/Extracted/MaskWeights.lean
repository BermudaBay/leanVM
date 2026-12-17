module

public import LeanVM.ZkMode.Extracted.Hide
public import LeanVM.ZkMode.Delta

/-!
# The extracted mask weights are the model's

`lean_vm_zk::ood_mask_weights` (on `ood_points`' pair, opaque: any points) gives each OOD answer's
weight on the 16 mask words at an aligned `at`, `oodWeight n z` (`ood_mask_weights_refines`);
`claim_mask_weights` gives `scale · eq(p, j)`, the stack claim's weight `claimWeight` on the mask
when `scale = λ^J` (`claim_mask_weights_refines`, `claim_mask_weights_onMask`). Both go through
the extracted `eq_kernel` (`eq_kernel_ok`).
-/

@[expose] public section

namespace ZkMode.Extracted

open Aeneas Aeneas.Std Result LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd verifier

theorem scaled_loop_ok (scale : E) :
    ∀ (m : Nat) (j : Usize) (w res : alloc.vec.Vec E), w.val.length - j.val = m →
      lean_vm_zk.scaled_loop scale w j = .ok res →
      res.val.length = w.val.length ∧
        ∀ x, res.val.getD x 0 = if x < j.val then w.val.getD x 0 else scale * w.val.getD x 0 := by
  intro m
  induction m with
  | zero =>
    intro j w res hm h
    unfold lean_vm_zk.scaled_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.scaled_loop.body at hcf
    have : ¬ j < alloc.vec.Vec.len w := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨rfl, fun x ↦ ?_⟩
    by_cases hx : x < j.val
    · rw [ite_pos' hx]
    · rw [ite_neg' hx, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
  | succ m ih =>
    intro j w res hm h
    unfold lean_vm_zk.scaled_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.scaled_loop.body at hcf
    have hj : j < alloc.vec.Vec.len w := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [hj, ite_true] at hcf
    obtain ⟨e, he, hcf⟩ := bind_eq_ok'.mp hcf
    have he' : w.val.getD j.val 0 = e := index_eq_ok he 0
    simp only [field.E.Insts.CoreOpsArithMulEE.mul, bind_ok] at hcf
    obtain ⟨⟨x0, back⟩, hb, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨hx0, rfl⟩ := vec_index_mut_eq_ok hb
    obtain ⟨j1, hj1, hcf⟩ := bind_eq_ok'.mp hcf
    have hj1' : j1.val = j.val + 1 := by simpa using add_eq_ok hj1
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hjl : j.val < w.val.length := (List.getElem?_eq_some_iff.mp hx0).1
    obtain ⟨hl, hv⟩ := ih j1 _ res (by simp; omega) h
    refine ⟨by simpa using hl, fun x ↦ ?_⟩
    rw [hv, hj1', alloc.vec.Vec.set_val_eq, getD_set' _ _ _ hjl]
    by_cases x1 : j.val = x
    · subst x1
      rw [ite_pos' (Nat.lt_succ_self _), ite_pos' rfl, ite_neg' (lt_irrefl _), he']
    · rw [ite_neg' x1]
      by_cases x2 : x < j.val
      · rw [ite_pos' x2, ite_pos' (show x < j.val + 1 by omega)]
      · rw [ite_neg' x2, ite_neg' (show ¬ x < j.val + 1 by omega)]

theorem scaled_ok {scale : E} {w res : alloc.vec.Vec E} (h : lean_vm_zk.scaled scale w = .ok res) :
    res.val.length = w.val.length ∧ ∀ x, res.val.getD x 0 = scale * w.val.getD x 0 := by
  obtain ⟨hl, hv⟩ := scaled_loop_ok scale _ 0#usize w res rfl h
  exact ⟨hl, fun x ↦ by rw [hv]; simp⟩

/-- `eq(p, ·)` splits at `|l|` bits. -/
theorem eqk_append : ∀ (l r : List E) (x : Nat), eqk (l ++ r) x = eqk l (x % 2 ^ l.length) * eqk r (x / 2 ^ l.length)
  | [], r, x => by simp [eqk]
  | a :: l, r, x => by
    simp only [List.cons_append, eqk, List.length_cons, eqk_append l r (x / 2), pow_succ]
    have e1 : x / 2 / 2 ^ l.length = x / (2 ^ l.length * 2) := by rw [Nat.div_div_eq_div_mul, mul_comm]
    have e2 : x % (2 ^ l.length * 2) % 2 = x % 2 := Nat.mod_mul_left_mod _ _ _
    have e3 : x % (2 ^ l.length * 2) / 2 = x / 2 % 2 ^ l.length := by
      rw [mul_comm, Nat.mod_mul_right_div_self]
    simp only [e1, e2, e3]; ring

theorem eq_on_mask_loop_ok (z : Slice E) (at' : U64) :
    ∀ (m : Nat) (k : Usize) (acc res : E), z.val.length - k.val = m →
      lean_vm_zk.eq_on_mask_loop 1 z at' acc k = .ok res →
      res = acc * eqk (z.val.drop k.val) (at'.val / 2 ^ k.val) := by
  intro m
  induction m with
  | zero =>
    intro k acc res hm h
    unfold lean_vm_zk.eq_on_mask_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.eq_on_mask_loop.body at hcf
    have : ¬ k < Slice.len z := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]; simp [eqk]
  | succ m ih =>
    intro k acc res hm h
    unfold lean_vm_zk.eq_on_mask_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.eq_on_mask_loop.body at hcf
    have hk : k < Slice.len z := by scalar_tac
    simp only [hk, ite_true] at hcf
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok'.mp hcf
    have hk64 : k.val < UScalarTy.U64.numBits := by
      by_contra hk64
      simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight, hk64,
        ite_false] at hi1
      exact fail_not_ok hi1
    have hs := UScalar.ShiftRight_spec at' k hk64
    rw [hi1, WP.spec_ok] at hs
    obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok'.mp hcf
    obtain rfl : i1 &&& 1#u64 = i2 := by simp only [Std.lift, Result.ok.injEq] at hi2; exact hi2
    have hkz : k.val < z.val.length := by scalar_tac
    have hbit : ((i1 &&& 1#u64) = 1#u64) ↔ at'.val / 2 ^ k.val % 2 = 1 := by
      constructor
      · intro e
        have := congrArg UScalar.val e
        rw [UScalar.val_and, hs.1, show (1#u64 : U64).val = 1 by simp, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] at this
        simpa using this
      · intro e
        apply UScalar.eq_of_val_eq
        rw [UScalar.val_and, hs.1, show (1#u64 : U64).val = 1 by simp, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, e]
    have hzk : ∀ e, Slice.index_usize z k = .ok e → e = z.val[k.val] := fun e he ↦ by
      have := slice_get_ok he; rw [List.getElem?_eq_getElem hkz] at this; exact (Option.some.inj this).symm
    obtain ⟨f, hf, hcf⟩ := bind_eq_ok'.mp hcf
    have hf' : f = if at'.val / 2 ^ k.val % 2 = 1 then z.val[k.val] else 1 + z.val[k.val] := by
      split at hf <;> rename_i hc
      · rw [ite_pos' (hbit.mp hc)]; exact hzk f hf
      · rw [ite_neg' (fun c ↦ hc (hbit.mpr c))]
        obtain ⟨e1, he1, hf⟩ := bind_eq_ok'.mp hf
        simp only [field.E.Insts.CoreOpsArithAddEE.add, Result.ok.injEq] at hf
        rw [← hf, hzk e1 he1]
    simp only [field.E.Insts.CoreOpsArithMulEE.mul, bind_ok] at hcf
    obtain ⟨k1, hk1, hcf⟩ := bind_eq_ok'.mp hcf
    have hk1' : k1.val = k.val + 1 := by simpa using add_eq_ok hk1
    simp only [Result.ok.injEq] at hcf
    subst hcf
    rw [ih k1 _ res (by omega) h, hk1', hf', List.drop_eq_getElem_cons hkz, eqk,
      Nat.div_div_eq_div_mul, ← pow_succ]
    split_ifs with c1 c2 c2 <;> first | omega | ring

theorem slice_take_ok {z s : Slice E} {n : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice E) z { «end» := n } = .ok s) :
    s.val = z.val.take n.val ∧ n.val ≤ z.val.length := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h <;> rename_i hn
  · simp only [Result.ok.injEq] at h; subst h
    refine ⟨by simp [List.slice], by scalar_tac⟩
  · exact absurd h fail_not_ok

/-- **`eq_on_mask` is `eq(z, at + j)`** on the 16 words from an aligned `at`. -/
theorem eq_on_mask_ok {z : Slice E} {at' : U64} {w : alloc.vec.Vec E} (h : lean_vm_zk.eq_on_mask z at' = .ok w)
    (hat : at'.val % 16 = 0) : OnMask (oodWeight z.val.length z.val) at'.val w := by
  unfold lean_vm_zk.eq_on_mask at h
  simp only [field.E.ONE, bind_ok] at h
  obtain ⟨high, hh, h⟩ := bind_eq_ok'.mp h
  have hh' := eq_on_mask_loop_ok z at' _ lean_vm_zk.MASK_VARS 1 high rfl hh
  obtain ⟨s, hs, h⟩ := bind_eq_ok'.mp h
  obtain ⟨hs', h4⟩ := slice_take_ok hs
  obtain ⟨v, hv, h⟩ := bind_eq_ok'.mp h
  obtain ⟨hvl, hvv⟩ := eq_kernel_ok hv
  obtain ⟨hl, hw⟩ := scaled_ok h
  have hM : lean_vm_zk.MASK_VARS.val = 4 := by simp [lean_vm_zk.MASK_VARS]
  rw [hM] at hh' hs' h4
  have hsl : s.val.length = 4 := by rw [hs']; simp; omega
  refine ⟨by rw [hl, hvl, hsl]; rfl, fun j hj ↦ ?_⟩
  rw [hw, hvv j (by rw [hsl]; exact hj), hh', one_mul, hs', oodWeight, ← eqk_eq_eqEval,
    ← List.take_append_drop 4 z.val, eqk_append, List.take_append_drop]
  have hl4 : (z.val.take 4).length = 4 := by simp; omega
  rw [hl4, show at'.val + j = 16 * (at'.val / 16) + j by omega, show (2 : Nat) ^ 4 = 16 by rfl,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hj, add_zero,
    mul_comm]

/-- **`ood_mask_weights` is the two OOD answers' `oodWeight`** on the mask words at an aligned
`at`, for the points `ood_points` gives, of length `n`. -/
theorem ood_mask_weights_refines {n : Usize} {root : hash.Digest} {at' : U64}
    {ws : Aeneas.Std.Array (alloc.vec.Vec E) 2#usize} (h : lean_vm_zk.ood_mask_weights n root at' = .ok ws)
    {z : Aeneas.Std.Array (alloc.vec.Vec E) 2#usize} {z₀ z₁ : alloc.vec.Vec E}
    (hz : lean_pcs_verifier.ood_points (UScalar.cast .U8 n) root = .ok z) (hz' : z.val = [z₀, z₁])
    (hn : z₀.val.length = n.val ∧ z₁.val.length = n.val) (hat : at'.val % 16 = 0) :
    ∃ w₀ w₁, ws.val = [w₀, w₁] ∧ OnMask (oodWeight n.val z₀.val) at'.val w₀ ∧
      OnMask (oodWeight n.val z₁.val) at'.val w₁ := by
  unfold lean_vm_zk.ood_mask_weights at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok'.mp h
  obtain rfl : UScalar.cast .U8 n = c := by simp only [Std.lift, Result.ok.injEq] at hc; exact hc
  obtain ⟨z', hz2, h⟩ := bind_eq_ok'.mp h
  obtain rfl : z = z' := by have := hz.symm.trans hz2; simp only [Result.ok.injEq] at this; exact this
  obtain ⟨v0, hv0, h⟩ := bind_eq_ok'.mp h
  obtain ⟨w₀, hw₀, h⟩ := bind_eq_ok'.mp h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok'.mp h
  obtain ⟨w₁, hw₁, h⟩ := bind_eq_ok'.mp h
  simp only [Result.ok.injEq] at h
  subst h
  have g0 := array_get_ok hv0
  have g1 := array_get_ok hv1
  simp only [hz', show (0#usize : Usize).val = 0 by simp, show (1#usize : Usize).val = 1 by simp,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at g0 g1
  subst g0 g1
  refine ⟨w₀, w₁, rfl, ?_, ?_⟩
  · have := eq_on_mask_ok hw₀ hat; simpa [alloc.vec.Vec.deref, hn.1] using this
  · have := eq_on_mask_ok hw₁ hat; simpa [alloc.vec.Vec.deref, hn.2] using this

/-- **`claim_mask_weights` is `scale · eq(p, j)`** on the 16 mask words. -/
theorem claim_mask_weights_refines {scale : E} {p : Slice E} {w : alloc.vec.Vec E}
    (h : lean_vm_zk.claim_mask_weights scale p = .ok w) (hp : p.val.length = 4) :
    w.val.length = 16 ∧ ∀ j < 16, w.val.getD j 0 = scale * eqEval (boolPoint 4 j) p.val := by
  unfold lean_vm_zk.claim_mask_weights at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok'.mp h
  obtain ⟨hvl, hvv⟩ := eq_kernel_ok hv
  obtain ⟨hl, hw⟩ := scaled_ok h
  rw [hp] at hvl hvv
  refine ⟨by rw [hl, hvl]; rfl, fun j hj ↦ ?_⟩
  rw [hw, hvv j hj, eqk_eq_eqEval, hp]

/-- **On the stack claim's mask, `claim_mask_weights` is `claimWeight`** at `scale = λ^J`, the plain
weights vanishing before the mask. -/
theorem claim_mask_weights_onMask {J : Nat} {lam : E} {wt : Fin J → Nat → E} {p : Slice E}
    {start placementsEnd : Nat} {w : alloc.vec.Vec E}
    (h : lean_vm_zk.claim_mask_weights (lam ^ J) p = .ok w) (hp : p.val.length = 4)
    (hw : ∀ t i, placementsEnd ≤ i → wt t i = 0) (hstart : placementsEnd ≤ start) :
    OnMask (claimWeight lam wt p.val start) start w := by
  obtain ⟨hl, hv⟩ := claim_mask_weights_refines h hp
  exact ⟨hl, fun j hj ↦ by rw [hv j hj, claimWeight_on_mask lam wt p.val hw hstart ⟨j, hj⟩]⟩

/-- **`HideWeights` from the extracted weights**: the stack's two `ood_mask_weights` and its
`claim_mask_weights` at `λ^J`, the key's two `ood_mask_weights`, at the `Run`'s points and masks,
when the stack's terms are the claim's (`claimTerms`, as `Run.Matches.stackTerms`). -/
theorem hideWeights_of_extracted {r : Run} {stack key : Slice (alloc.vec.Vec E)}
    {nS nK : Usize} {rootS rootK : hash.Digest} {atS atK : U64} {wsS wsK : Aeneas.Std.Array (alloc.vec.Vec E) 2#usize}
    {zS zK : Aeneas.Std.Array (alloc.vec.Vec E) 2#usize} {z₀ z₁ y₀ y₁ : alloc.vec.Vec E}
    (hS : lean_vm_zk.ood_mask_weights nS rootS atS = .ok wsS)
    (hzS : lean_pcs_verifier.ood_points (UScalar.cast .U8 nS) rootS = .ok zS) (hzS' : zS.val = [z₀, z₁])
    (hnS : z₀.val.length = nS.val ∧ z₁.val.length = nS.val) (hatS : atS.val % 16 = 0)
    (hK : lean_vm_zk.ood_mask_weights nK rootK atK = .ok wsK)
    (hzK : lean_pcs_verifier.ood_points (UScalar.cast .U8 nK) rootK = .ok zK) (hzK' : zK.val = [y₀, y₁])
    (hnK : y₀.val.length = nK.val ∧ y₁.val.length = nK.val) (hatK : atK.val % 16 = 0)
    {J placementsEnd : Nat} {lam : E} {ts : Fin J → List Term} {p : Slice E} {wc : alloc.vec.Vec E}
    (hc : lean_vm_zk.claim_mask_weights (lam ^ J) p = .ok wc) (hp : p.val.length = 4)
    (hw : ∀ t i, placementsEnd ≤ i → termsWeight (ts t) i = 0) (hpe : placementsEnd ≤ atS.val)
    (hrS : r.stackVars = nS.val ∧ r.stackOod = (z₀.val, z₁.val) ∧ r.stackMaskAt = atS.val ∧
      r.stackTerms = claimTerms lam ts p.val atS.val)
    (hrK : r.keyVars = nK.val ∧ r.keyOod = (y₀.val, y₁.val) ∧ r.keyMaskAt = atK.val)
    (hstack : stack.val = wsS.val ++ [wc]) (hkey : key.val = wsK.val) : HideWeights r stack key := by
  obtain ⟨s₀, s₁, e, h₀, h₁⟩ := ood_mask_weights_refines hS hzS hzS' hnS hatS
  obtain ⟨k₀, k₁, e', g₀, g₁⟩ := ood_mask_weights_refines hK hzK hzK' hnK hatK
  obtain ⟨v1, v2, v3, v4⟩ := hrS
  obtain ⟨u1, u2, u3⟩ := hrK
  refine ⟨⟨s₀, s₁, wc, by rw [hstack, e]; rfl, ?_, ?_, ?_⟩, ⟨k₀, k₁, by rw [hkey, e'], ?_, ?_⟩⟩
  · rw [v1, v2, v3]; exact h₀
  · rw [v1, v2, v3]; exact h₁
  · rw [v3, Run.stackWeight_claim v4 hp]; exact claim_mask_weights_onMask hc hp hw hpe
  · rw [u1, u2, u3]; exact g₀
  · rw [u1, u2, u3]; exact g₁

end ZkMode.Extracted

end
