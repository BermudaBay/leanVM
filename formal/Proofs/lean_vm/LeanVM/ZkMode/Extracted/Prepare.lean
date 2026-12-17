module

public import LeanVM.ZkMode.Extracted.RingSums

/-!
# The extracted `prepare_on` and its value

`lean_pcs_prover::whir::terms`: `apply_seq` is `applyPhi` (`apply_seq_ok`); `value` sums each
product's lanes' weights times values (`value_ok`, `prodValue`); `prepare_on`'s value is the sum over
the terms of the value of the block each `products` call appends (`prepare_on_value`).
-/

@[expose] public section

namespace ZkMode.Extracted

open Aeneas Aeneas.Std Result LeanVM.Parameters Finset lean_pcs_prover

/-- `phi`'s entries as the images of the bits. -/
def phiOf (phi : Aeneas.Std.Array E 192#usize) (k : Nat) : E := phi.val.getD k 0

theorem apply_loop (phi : Aeneas.Std.Array E 192#usize) (x : E) :
    ∀ (m : Nat) (k : Usize) (acc res : E), 192 - k.val = m →
      whir.terms.apply_seq_loop phi (limbsOf x) acc k = .ok res →
      res = acc + ∑ j ∈ Ico k.val 192, if bitE x j then phiOf phi j else 0 := by
  intro m
  induction m with
  | zero =>
    intro k acc res hm h
    unfold whir.terms.apply_seq_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.apply_seq_loop.body at hcf
    have : ¬ k < 192#usize := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    rw [Ico_eq_empty (by omega), sum_empty, add_zero, h]
  | succ m ih =>
    intro k acc res hm h
    unfold whir.terms.apply_seq_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.apply_seq_loop.body at hcf
    have hk : k < 192#usize := by scalar_tac
    have hk' : k.val < 192 := by scalar_tac
    simp only [hk, ite_true] at hcf
    obtain ⟨i, hi, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i3, hi3, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Std.lift, bind_ok] at hcf
    have hb := bit_ok hk' hi hi1 hi2 hi3
    obtain ⟨acc1, ha1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨k1, hk1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hk1' : k1.val = k.val + 1 := by simpa using add_eq_ok hk1
    rw [ih k1 acc1 res (by omega) h, hk1', sum_eq_sum_Ico_succ_bot hk', ← add_assoc]
    congr 1
    split at ha1
    · rename_i hbit
      obtain ⟨f, hf, ha1⟩ := bind_eq_ok'.mp ha1
      simp only [primitives.field.gf2_64x3.F192.Insts.CoreOpsArithAddAssignF192.add_assign,
        Result.ok.injEq] at ha1
      have g := array_get_ok hf
      rw [← ha1, ite_pos' (hb.mp hbit), phiOf, List.getD_eq_getElem?_getD, g, Option.getD_some]
    · rename_i hbit
      simp only [Result.ok.injEq] at ha1
      rw [← ha1, ite_neg' (fun x ↦ hbit (hb.mpr x)), add_zero]

/-- **`apply_seq` is `applyPhi`.** -/
theorem apply_seq_ok {phi : Aeneas.Std.Array E 192#usize} {x y : E} (h : whir.terms.apply_seq phi x = .ok y) :
    y = applyPhi (phiOf phi) x := by
  unfold whir.terms.apply_seq at h
  simp only [primitives.field.gf2_64x3.F192.to_limbs, primitives.field.gf2_64x3.F192.ZERO, bind_ok] at h
  rw [apply_loop phi x _ 0#usize 0 y rfl h, zero_add, applyPhi, range_eq_Ico]
  rfl

/-- A product's lanes' weights times values, over the weights' lanes. -/
def rowDot (w v : List E) : E := ∑ u ∈ range w.length, w.getD u 0 * v.getD u 0

/-- **The value of the products**: each product's `rowDot`, summed. -/
def prodValue (W V : List (List E)) : E := ∑ p ∈ range W.length, rowDot (W.getD p []) (V.getD p [])

theorem value_inner (w v : alloc.vec.Vec E) :
    ∀ (m : Nat) (u : Usize) (acc res : E), w.val.length - u.val = m →
      whir.terms.value_loop0_loop0 acc w v u = .ok res →
      res = acc + ∑ j ∈ Ico u.val w.val.length, w.val.getD j 0 * v.val.getD j 0 := by
  intro m
  induction m with
  | zero =>
    intro u acc res hm h
    unfold whir.terms.value_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.value_loop0_loop0.body at hcf
    have : ¬ u < alloc.vec.Vec.len w := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    rw [Ico_eq_empty (by omega), sum_empty, add_zero, h]
  | succ m ih =>
    intro u acc res hm h
    unfold whir.terms.value_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.value_loop0_loop0.body at hcf
    have hu : u < alloc.vec.Vec.len w := by scalar_tac
    have hu' : u.val < w.val.length := by scalar_tac
    simp only [hu, ite_true] at hcf
    obtain ⟨f, hf, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨f1, hf1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [primitives.field.gf2_64x3.F192.Insts.CoreOpsArithMulF192F192.mul,
      primitives.field.gf2_64x3.F192.Insts.CoreOpsArithAddAssignF192.add_assign, bind_ok] at hcf
    obtain ⟨u1, hu1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hu1' : u1.val = u.val + 1 := by simpa using add_eq_ok hu1
    rw [ih u1 _ res (by omega) h, hu1', sum_eq_sum_Ico_succ_bot hu', index_eq_ok hf 0, index_eq_ok hf1 0,
      add_assoc]

theorem value_outer (W V : Slice (alloc.vec.Vec E)) :
    ∀ (m : Nat) (p : Usize) (acc res : E), W.val.length - p.val = m →
      whir.terms.value_loop0 W V acc p = .ok res →
      res = acc + ∑ q ∈ Ico p.val W.val.length,
        rowDot ((W.val.map (·.val)).getD q []) ((V.val.map (·.val)).getD q []) := by
  intro m
  induction m with
  | zero =>
    intro p acc res hm h
    unfold whir.terms.value_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.value_loop0.body at hcf
    have : ¬ p < Slice.len W := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    rw [Ico_eq_empty (by omega), sum_empty, add_zero, h]
  | succ m ih =>
    intro p acc res hm h
    unfold whir.terms.value_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.value_loop0.body at hcf
    have hp : p < Slice.len W := by scalar_tac
    have hp' : p.val < W.val.length := by scalar_tac
    simp only [hp, ite_true] at hcf
    obtain ⟨w, hw, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨v, hv, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨acc1, ha1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨p1, hp1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hp1' : p1.val = p.val + 1 := by simpa using add_eq_ok hp1
    rw [ih p1 acc1 res (by omega) h, hp1', sum_eq_sum_Ico_succ_bot hp', value_inner w v _ 0#usize acc acc1 rfl ha1,
      add_assoc]
    congr 2
    have gw := slice_get_ok hw
    have gv := slice_get_ok hv
    have e1 : (W.val.map (·.val)).getD p.val [] = w.val := by simp [List.getD_eq_getElem?_getD, gw]
    have e2 : (V.val.map (·.val)).getD p.val [] = v.val := by simp [List.getD_eq_getElem?_getD, gv]
    rw [e1, e2, rowDot, range_eq_Ico, show (0#usize : Usize).val = 0 by simp]

/-- **`value` is `prodValue`.** -/
theorem value_ok {W V : Slice (alloc.vec.Vec E)} {x : E} (h : whir.terms.value W V = .ok x) :
    x = prodValue (W.val.map (·.val)) (V.val.map (·.val)) := by
  unfold whir.terms.value at h
  simp only [primitives.field.gf2_64x3.F192.ZERO, bind_ok] at h
  rw [value_outer W V _ 0#usize 0 x rfl h, zero_add, prodValue, range_eq_Ico, List.length_map]
  rfl

theorem prodValue_append {W V : List (List E)} (dW dV : List (List E)) (h : W.length = V.length) :
    prodValue (W ++ dW) (V ++ dV) = prodValue W V + prodValue dW dV := by
  rw [prodValue, List.length_append, sum_range_add, prodValue, prodValue]
  congr 1
  · refine sum_congr rfl fun p hp ↦ ?_
    have hp' : p < W.length := mem_range.mp hp
    rw [List.getD_append _ _ _ _ hp', List.getD_append _ _ _ _ (by omega)]
  · refine sum_congr rfl fun p _ ↦ ?_
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), h,
      Nat.add_sub_cancel_left]

/-- **What a `products` call appends**: blocks of equal length whose value is `tv`. -/
def Appends (fold : Usize) (words : Slice U64) (t : whir.terms.Term) (tv : E) : Prop :=
  ∀ (W V : alloc.vec.Vec (alloc.vec.Vec E)) W' V', W.val.length = V.val.length →
    whir.terms.products fold words t W V = .ok (W', V') →
    ∃ dW dV, W'.val = W.val ++ dW ∧ V'.val = V.val ++ dV ∧ dW.length = dV.length ∧
      prodValue (dW.map (·.val)) (dV.map (·.val)) = tv

theorem prepare_loop (fold : Usize) (words : Slice U64) (terms : alloc.vec.Vec whir.terms.Term)
    (tv : whir.terms.Term → E) (ht : ∀ t ∈ terms.val, Appends fold words t (tv t)) :
    ∀ (m : Nat) (t : Usize) (W V : alloc.vec.Vec (alloc.vec.Vec E)) W' V', terms.val.length - t.val = m →
      W.val.length = V.val.length →
      prodValue (W.val.map (·.val)) (V.val.map (·.val)) = ((terms.val.take t.val).map tv).sum →
      whir.terms.prepare_on_loop fold words terms W V t = .ok (W', V') →
      prodValue (W'.val.map (·.val)) (V'.val.map (·.val)) = (terms.val.map tv).sum := by
  intro m
  induction m with
  | zero =>
    intro t W V W' V' hm hl hv h
    unfold whir.terms.prepare_on_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.prepare_on_loop.body at hcf
    have : ¬ t < alloc.vec.Vec.len terms := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hv, List.take_of_length_le (by omega)]
  | succ m ih =>
    intro t W V W' V' hm hl hv h
    unfold whir.terms.prepare_on_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.prepare_on_loop.body at hcf
    have htl : t < alloc.vec.Vec.len terms := by scalar_tac
    simp only [htl, ite_true] at hcf
    obtain ⟨t1, ht1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨⟨W1, V1⟩, hp, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨t2, ht2, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have ht2' : t2.val = t.val + 1 := by simpa using add_eq_ok ht2
    have g := index_usize_eq_ok (by rw [← alloc.vec.Vec.index_slice_index]; exact ht1)
    obtain ⟨dW, dV, e1, e2, el, ev⟩ := ht t1 (List.mem_of_getElem? g) W V W1 V1 hl hp
    refine ih t2 W1 V1 W' V' (by omega) (by rw [e1, e2]; simp [hl, el]) ?_ h
    rw [e1, e2, List.map_append, List.map_append, prodValue_append _ _ (by simp [hl]), hv, ev, ht2',
      List.take_add_one, g, List.map_append, List.sum_append]
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- **`prepare_on`'s value is the sum of its terms' values** when each `products` call appends its
term's value. -/
theorem prepare_on_value {fold : Usize} {words : Slice U64} {terms : alloc.vec.Vec whir.terms.Term}
    {P : whir.terms.Prepared} (tv : whir.terms.Term → E) (ht : ∀ t ∈ terms.val, Appends fold words t (tv t))
    (h : whir.terms.prepare_on fold words terms = .ok P) : P.value = (terms.val.map tv).sum := by
  unfold whir.terms.prepare_on at h
  obtain ⟨⟨W, V⟩, hl, h⟩ := bind_eq_ok'.mp h
  have h' : Aeneas.Std.bind (whir.terms.value (alloc.vec.Vec.deref W) (alloc.vec.Vec.deref V))
      (fun x ↦ ok ({ terms, lane_weights := W, lane_values := V, value := x } : whir.terms.Prepared)) = ok P := h
  obtain ⟨x, hx, h2⟩ := bind_eq_ok'.mp h'
  simp only [Result.ok.injEq] at h2
  subst h2
  rw [value_ok hx]
  have key := prepare_loop fold words terms tv ht terms.val.length 0#usize (alloc.vec.Vec.new _)
    (alloc.vec.Vec.new _) W V (by simp) rfl (by simp [prodValue, alloc.vec.Vec.new]) hl
  have d : ∀ v : alloc.vec.Vec (alloc.vec.Vec E), (alloc.vec.Vec.deref v).val = v.val := fun v ↦ Slice.from_val v.val v.property
  show prodValue ((alloc.vec.Vec.deref W).val.map (·.val)) ((alloc.vec.Vec.deref V).val.map (·.val)) = _
  rw [d W, d V]
  exact key

end ZkMode.Extracted

end
