module

public import LeanVM.ZkMode.Extracted.Prepare
public import LeanVM.ZkMode.Extracted.MaskWeights

/-!
# What `products` appends

`lean_pcs_prover::whir::terms`: the sequential twins `eq_table_seq` (`eqk`'s table) and
`evaluate_lanes_seq` (each lane's `eq`-weighted sum of its cells' words), and each arm of `products`
appending blocks whose value is the term's weighted sum of the words (`products_appends`), given the
three parallel functions equal to their twins.
-/

@[expose] public section

namespace ZkMode.Extracted

open Aeneas Aeneas.Std Result LeanVM.Parameters Finset lean_pcs_prover

/-! ## `eq_table_seq` -/

theorem table_inner (p : Slice E) (k : Usize) (hk : k.val < p.val.length) (half : Usize)
    (hh : half.val = 2 ^ k.val) (N : Nat) :
    ∀ (m : Nat) (v : Usize) (out res : alloc.vec.Vec E), half.val - v.val = m → v.val ≤ half.val →
      out.val.length = N → (∀ x, out.val.getD x 0 = kernelMid p.val k.val v.val x) →
      whir.terms.eq_table_seq_loop0_loop0 p out k half v = .ok res →
      res.val.length = N ∧ ∀ x, res.val.getD x 0 = kernelAt p.val (k.val + 1) x := by
  intro m
  induction m with
  | zero =>
    intro v out res hm hv hl hout h
    unfold whir.terms.eq_table_seq_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.eq_table_seq_loop0_loop0.body at hcf
    have : ¬ v < half := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨hl, fun x ↦ ?_⟩
    rw [hout, kernelMid, kernelAt, show v.val = 2 ^ k.val by omega]
    by_cases h1 : x < 2 ^ k.val
    · simp [h1, show x < 2 ^ (k.val + 1) by rw [pow_succ]; omega]
    · by_cases h2 : x < 2 ^ (k.val + 1)
      · simp [h1, h2, show x < 2 ^ k.val + 2 ^ k.val by rw [pow_succ] at h2; omega]
      · simp [h1, h2, show ¬ x < 2 ^ k.val + 2 ^ k.val by rw [pow_succ] at h2; omega]
  | succ m ih =>
    intro v out res hm hv hl hout h
    unfold whir.terms.eq_table_seq_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.eq_table_seq_loop0_loop0.body at hcf
    have hvh : v < half := by scalar_tac
    simp only [hvh, ite_true] at hcf
    obtain ⟨f, hf, hcf⟩ := bind_eq_ok'.mp hcf
    have hf' : f = p.val[k.val] := by
      have := slice_get_ok hf; rw [List.getElem?_eq_getElem hk] at this; exact (Option.some.inj this).symm
    obtain ⟨e, he, hcf⟩ := bind_eq_ok'.mp hcf
    have he' : out.val.getD v.val 0 = e := index_eq_ok he 0
    simp only [primitives.field.gf2_64x3.F192.Insts.CoreOpsArithMulF192F192.mul, bind_ok] at hcf
    obtain ⟨i, hi, hcf⟩ := bind_eq_ok'.mp hcf
    have hi' := add_eq_ok hi
    obtain ⟨⟨x0, back⟩, hb, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨hx0, rfl⟩ := vec_index_mut_eq_ok hb
    obtain ⟨⟨e1, back1⟩, hb1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨he1, rfl⟩ := vec_index_mut_eq_ok hb1
    simp only [primitives.field.gf2_64x3.F192.Insts.CoreOpsArithAddAssignF192.add_assign, bind_ok] at hcf
    obtain ⟨v1, hv1, hcf⟩ := bind_eq_ok'.mp hcf
    have hv1' : v1.val = v.val + 1 := by simpa using add_eq_ok hv1
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hiN : i.val < N := by rw [← hl]; exact (List.getElem?_eq_some_iff.mp hx0).1
    have hvi : v.val ≠ i.val := by omega
    have hvN : v.val < N := by omega
    have he1' : e1 = e := by
      rw [← he']
      simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set, hvi.symm, ite_false] at he1
      simp [List.getD_eq_getElem?_getD, he1]
    have he0 : e = eqk (p.val.take k.val) v.val := by
      rw [← he', hout]; simp [kernelMid, show v.val < 2 ^ k.val by omega]
    obtain ⟨t1, t2⟩ := eqk_take_succ hk (show v.val < 2 ^ k.val by omega)
    refine ih v1 _ res (by omega) (by omega) (by simp [hl]) (fun x ↦ ?_) h
    rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, getD_set' _ _ _ (by simp [hl, hvN]),
      getD_set' _ _ _ (by rw [hl]; exact hiN), hout, hv1', hf']
    by_cases x1 : v.val = x
    · subst x1
      rw [ite_pos' rfl, he1', he0, kernelMid, ite_pos' (show v.val < v.val + 1 by omega), t1]; ring
    · rw [ite_neg' x1]
      by_cases x2 : i.val = x
      · subst x2
        rw [ite_pos' rfl, he0, kernelMid, hi', hh, ite_neg' (show ¬ 2 ^ k.val + v.val < v.val + 1 by omega),
          ite_neg' (show ¬ 2 ^ k.val + v.val < 2 ^ k.val by omega),
          ite_pos' (show 2 ^ k.val + v.val < 2 ^ k.val + (v.val + 1) by omega), t2]; ring
      · rw [ite_neg' x2]
        unfold kernelMid
        by_cases y1 : x < v.val
        · rw [ite_pos' y1, ite_pos' (show x < v.val + 1 by omega)]
        · rw [ite_neg' y1, ite_neg' (show ¬ x < v.val + 1 by omega)]
          by_cases y2 : x < 2 ^ k.val
          · simp only [y2, ↓reduceIte]
          · simp only [y2, ↓reduceIte]
            by_cases y3 : x < 2 ^ k.val + v.val
            · rw [ite_pos' y3, ite_pos' (show x < 2 ^ k.val + (v.val + 1) by omega)]
            · rw [ite_neg' y3, ite_neg' (show ¬ x < 2 ^ k.val + (v.val + 1) by omega)]

theorem table_outer (p : Slice E) (N : Nat) :
    ∀ (m : Nat) (k : Usize) (out res : alloc.vec.Vec E), p.val.length - k.val = m →
      k.val ≤ p.val.length → out.val.length = N → (∀ x, out.val.getD x 0 = kernelAt p.val k.val x) →
      whir.terms.eq_table_seq_loop0 p out k = .ok res →
      res.val.length = N ∧ ∀ x, res.val.getD x 0 = kernelAt p.val p.val.length x := by
  intro m
  induction m with
  | zero =>
    intro k out res hm hk hl hout h
    unfold whir.terms.eq_table_seq_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.eq_table_seq_loop0.body at hcf
    have : ¬ k < Slice.len p := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    exact ⟨hl, fun x ↦ by rw [hout, show k.val = p.val.length by omega]⟩
  | succ m ih =>
    intro k out res hm hk hl hout h
    unfold whir.terms.eq_table_seq_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.eq_table_seq_loop0.body at hcf
    have hkp : k < Slice.len p := by scalar_tac
    simp only [hkp, ite_true] at hcf
    obtain ⟨half, hh, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨out1, ho1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨k1, hk1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hk' : k.val < p.val.length := by scalar_tac
    have hk1' : k1.val = k.val + 1 := by simpa using add_eq_ok hk1
    obtain ⟨l1, v1⟩ := table_inner p k hk' half (shl_one_ok hh) N _ 0#usize out out1 rfl (by simp) hl
      (fun x ↦ by
        rw [hout]; unfold kernelMid kernelAt
        simp only [show (0#usize : Usize).val = 0 by simp, Nat.not_lt_zero, ite_false, add_zero]
        split_ifs <;> rfl) ho1
    exact ih k1 out1 res (by omega) (by omega) l1 (by rw [hk1']; exact v1) h

/-- **`eq_table_seq` is `eq`'s table**: `2^|p|` entries, entry `x` is `eqk p x`. -/
theorem eq_table_seq_ok {p : Slice E} {eq : alloc.vec.Vec E} (h : whir.terms.eq_table_seq p = .ok eq) :
    eq.val.length = 2 ^ p.val.length ∧ ∀ x < 2 ^ p.val.length, eq.val.getD x 0 = eqk p.val x := by
  unfold whir.terms.eq_table_seq at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok'.mp h
  simp only [primitives.field.gf2_64x3.F192.ZERO, primitives.field.gf2_64x3.F192.ONE, bind_ok] at h
  obtain ⟨out, ho, h⟩ := bind_eq_ok'.mp h
  obtain ⟨⟨x0, back⟩, hb, h⟩ := bind_eq_ok'.mp h
  obtain ⟨hx0, rfl⟩ := vec_index_mut_eq_ok hb
  have hs := alloc.vec.from_elem_global_spec primitives.field.gf2_64x3.F192.Insts.CoreCloneClone 0 n rfl
  rw [ho, WP.spec_ok] at hs
  have hn' : n.val = 2 ^ p.val.length := by simpa using shl_one_ok hn
  have h0 : 0 < out.val.length := (List.getElem?_eq_some_iff.mp hx0).1
  obtain ⟨hl, hv⟩ := table_outer p (2 ^ p.val.length) _ 0#usize _ eq rfl (by simp)
    (by simp [hs.1, hn']) (fun x ↦ by
      rw [alloc.vec.Vec.set_val_eq, getD_set' _ _ _ (by simpa using h0)]
      simp only [kernelAt, show (0#usize : Usize).val = 0 by simp, pow_zero, List.take_zero]
      by_cases hx : x = 0
      · subst hx; simp [eqk]
      · rw [ite_neg' (Ne.symm hx), ite_neg' (by omega), hs.1]
        simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl) h
  refine ⟨hl, fun x hx ↦ ?_⟩
  rw [hv, kernelAt, ite_pos' hx, List.take_length]

/-! ## Slices and `evaluate_lanes_seq` -/

theorem slice_take_ok' {α : Type} {z s : Slice α} {n : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) z { «end» := n } = .ok s) :
    s.val = z.val.take n.val ∧ n.val ≤ z.val.length := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h <;> rename_i hn
  · simp only [Result.ok.injEq] at h; subst h
    refine ⟨by simp [List.slice], by scalar_tac⟩
  · exact absurd h fail_not_ok

theorem slice_drop_ok {α : Type} {z s : Slice α} {n : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) z { start := n } = .ok s) :
    s.val = z.val.drop n.val ∧ n.val ≤ z.val.length := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h <;> rename_i hn
  · simp only [Result.ok.injEq] at h; subst h
    exact ⟨by simp, by scalar_tac⟩
  · exact absurd h fail_not_ok

/-- Word `i` as a `K` word. -/
def wK (words : Slice U64) (i : Nat) : K := toK (words.val.getD i 0#u64)

/-- Lane `u`'s value: the `eq`-weighted sum of its cells' words. -/
def laneValue (words : Slice U64) (lanes : Nat) (eq : List E) (u : Nat) : E :=
  ∑ c ∈ range eq.length, eq.getD c 0 * ofK (wK words (c * lanes + u))

theorem lane_eval_loop (words : Slice U64) (lanes : Usize) (eq : alloc.vec.Vec E) (u : Usize) :
    ∀ (m : Nat) (c : Usize) (acc res : E), eq.val.length - c.val = m →
      whir.terms.evaluate_lanes_seq_loop0_loop0 words lanes eq u acc c = .ok res →
      res = acc + ∑ c' ∈ Ico c.val eq.val.length, eq.val.getD c' 0 * ofK (wK words (c' * lanes.val + u.val)) := by
  intro m
  induction m with
  | zero =>
    intro c acc res hm h
    unfold whir.terms.evaluate_lanes_seq_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.evaluate_lanes_seq_loop0_loop0.body at hcf
    have : ¬ c < alloc.vec.Vec.len eq := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    rw [Ico_eq_empty (by omega), sum_empty, add_zero]
  | succ m ih =>
    intro c acc res hm h
    unfold whir.terms.evaluate_lanes_seq_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.evaluate_lanes_seq_loop0_loop0.body at hcf
    have hc : c < alloc.vec.Vec.len eq := by scalar_tac
    simp only [hc, ite_true] at hcf
    obtain ⟨f, hf, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨w, hw, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [primitives.field.gf2_64x3.F192.Insts.CoreConvertFromF64.from,
      primitives.field.gf2_64x3.F192.Insts.CoreOpsArithMulF192F192.mul,
      primitives.field.gf2_64x3.F192.Insts.CoreOpsArithAddAssignF192.add_assign, bind_ok] at hcf
    obtain ⟨c1, hc1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hc1' : c1.val = c.val + 1 := by simpa using add_eq_ok hc1
    have hi2' : i2.val = c.val * lanes.val + u.val := by rw [add_eq_ok hi2, mul_eq_ok hi1]
    have hw' : wK words (c.val * lanes.val + u.val) = toK w := by
      rw [wK, ← hi2', List.getD_eq_getElem?_getD, slice_get_ok hw, Option.getD_some]
    rw [ih c1 _ res (by omega) h, hc1', Finset.sum_eq_sum_Ico_succ_bot (show c.val < eq.val.length by scalar_tac),
      index_eq_ok hf 0, hw', add_assoc]
    rfl

theorem lanes_eval_loop (words : Slice U64) (lanes : Usize) (eq : alloc.vec.Vec E) :
    ∀ (m : Nat) (u : Usize) (out res : alloc.vec.Vec E), lanes.val - u.val = m →
      whir.terms.evaluate_lanes_seq_loop0 words lanes eq out u = .ok res →
      res.val = out.val ++ (List.range' u.val (lanes.val - u.val)).map (laneValue words lanes.val eq.val) := by
  intro m
  induction m with
  | zero =>
    intro u out res hm h
    unfold whir.terms.evaluate_lanes_seq_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.evaluate_lanes_seq_loop0.body at hcf
    have : ¬ u < lanes := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    simp [show lanes.val - u.val = 0 by omega]
  | succ m ih =>
    intro u out res hm h
    unfold whir.terms.evaluate_lanes_seq_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.evaluate_lanes_seq_loop0.body at hcf
    have hu : u < lanes := by scalar_tac
    simp only [hu, ite_true, primitives.field.gf2_64x3.F192.ZERO, bind_ok] at hcf
    obtain ⟨a, ha, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨out1, ho1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨u1, hu1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hu1' : u1.val = u.val + 1 := by simpa using add_eq_ok hu1
    have ha' := lane_eval_loop words lanes eq u _ 0#usize 0 a rfl ha
    rw [ih u1 out1 res (by omega) h, push_eq_ok ho1, hu1', show lanes.val - u.val = (lanes.val - (u.val + 1)) + 1 by omega,
      List.range'_succ, List.map_cons, List.append_assoc, List.singleton_append, ha', zero_add,
      show (0#usize : Usize).val = 0 by simp, ← range_eq_Ico, laneValue]

/-- **`evaluate_lanes_seq` evaluates each lane** at the main coordinates `point[fold..]`: lane `u` is
`Σ_c eq(point[fold..], c) · word(c · 2^fold + u)`. -/
theorem evaluate_lanes_seq_ok {words : Slice U64} {point : Slice E} {fold : Usize} {v : alloc.vec.Vec E}
    (h : whir.terms.evaluate_lanes_seq words point fold = .ok v) :
    fold.val ≤ point.val.length ∧ v.val.length = 2 ^ fold.val ∧ ∀ u < 2 ^ fold.val,
      v.val.getD u 0 = ∑ c ∈ range (2 ^ (point.val.length - fold.val)),
        eqk (point.val.drop fold.val) c * ofK (wK words (c * 2 ^ fold.val + u)) := by
  unfold whir.terms.evaluate_lanes_seq at h
  obtain ⟨lanes, hl, h⟩ := bind_eq_ok'.mp h
  have hl' := shl_one_ok hl
  obtain ⟨s, hs, h⟩ := bind_eq_ok'.mp h
  obtain ⟨hs1, hs2⟩ := slice_drop_ok hs
  obtain ⟨eq, he, h⟩ := bind_eq_ok'.mp h
  obtain ⟨el, ev⟩ := eq_table_seq_ok he
  have hv := lanes_eval_loop words lanes eq _ 0#usize _ v rfl h
  rw [show (alloc.vec.Vec.new E).val = [] from rfl, List.nil_append,
    show (0#usize : Usize).val = 0 by simp, Nat.sub_zero] at hv
  rw [hs1, List.length_drop] at el ev
  refine ⟨hs2, by rw [hv, List.length_map, List.length_range', hl'], fun u hu ↦ ?_⟩
  rw [hv, ← List.range_eq_range', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
    Option.map_some, Option.getD_some, laneValue, el, hl']
  refine sum_congr rfl fun c hc ↦ ?_
  rw [ev c (mem_range.mp hc)]

/-! ## Bits and `Φ` -/

/-- A sum over `a · b` indices is a sum over `a` blocks of `b`. -/
theorem sum_range_mul {M : Type} [AddCommMonoid M] (f : Nat → M) (b : Nat) :
    ∀ a, ∑ j ∈ range (a * b), f j = ∑ c ∈ range a, ∑ u ∈ range b, f (c * b + u)
  | 0 => by simp
  | a + 1 => by rw [Nat.succ_mul, sum_range_add, sum_range_mul f b a, sum_range_succ]

/-- `unit_k`, the element of the single bit `k` (`terms.rs::unit`). -/
def unitE (k : Nat) : E :=
  E.ofLimbs (if k / 64 = 0 then K.ofBits (2 ^ (k % 64)) else 0) (if k / 64 = 1 then K.ofBits (2 ^ (k % 64)) else 0)
    (if k / 64 = 2 then K.ofBits (2 ^ (k % 64)) else 0)

theorem unitE_limb (k : Nat) (l : Fin 3) : (unitE k).limb l = if k / 64 = l.val then K.ofBits (2 ^ (k % 64)) else 0 := by
  rcases l with ⟨_ | _ | _ | l, hl⟩
  · rfl
  · rfl
  · rfl
  · omega

/-- A word is the sum of its bits. -/
theorem K_bits (w : K) : w = ∑ i ∈ range 64, if w.toBitVec.getLsbD i then K.ofBits (2 ^ i) else 0 := by
  have g : ∀ n j, (∑ i ∈ range n, if w.toBitVec.getLsbD i then K.ofBits (2 ^ i) else 0).toBitVec.getLsbD j =
      (decide (j < n) && decide (j < 64) && w.toBitVec.getLsbD j) := by
    intro n j
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, K.toBitVec_add, BitVec.getLsbD_xor, ih]
      split_ifs with hb
      · simp only [K.toBitVec_ofBits, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
        by_cases hj : j = n
        · subst hj; simp [hb]
        · have : (j < n + 1) = (j < n) := by apply propext; omega
          simp [this, Ne.symm hj]
      · rw [K.toBitVec_zero, BitVec.getLsbD_zero, Bool.xor_false]
        by_cases hj : j = n
        · subst hj; simp [hb]
        · have : (j < n + 1) = (j < n) := by apply propext; omega
          simp [this]
  refine K.ext (BitVec.eq_of_getLsbD_eq fun j hj ↦ ?_)
  rw [g]; simp [hj]

/-- **A word of `E` is the sum of its bits' units.** -/
theorem bit_decomp (x : E) : x = ∑ k ∈ range 192, if bitE x k then unitE k else 0 := by
  refine E.ext fun l ↦ ?_
  obtain ⟨lv, hl⟩ := l
  rw [limb_sum, show 192 = 3 * 64 from rfl, sum_range_mul]
  have e : ∀ c u, c < 3 → u < 64 → (if bitE x (c * 64 + u) then unitE (c * 64 + u) else 0).limb ⟨lv, hl⟩ =
      if c = lv then (if (x.limb ⟨lv, hl⟩).toBitVec.getLsbD u then K.ofBits (2 ^ u) else 0) else 0 := by
    intro c u hc hu
    have h1 : (c * 64 + u) / 64 = c := by omega
    have h2 : (c * 64 + u) % 64 = u := by omega
    have hb : bitE x (c * 64 + u) = (x.limb ⟨c, hc⟩).toBitVec.getLsbD u := by
      simp only [bitE, h1, h2, hc, ↓reduceDIte, K.testBit_lane_toNat]
    by_cases hcl : c = lv
    · subst hcl
      rw [hb, ite_pos' rfl]
      by_cases hg : (x.limb ⟨c, hc⟩).toBitVec.getLsbD u
      · rw [ite_pos' hg, ite_pos' hg, unitE_limb, h1, h2, ite_pos' rfl]
      · rw [ite_neg' hg, ite_neg' hg]; exact map_zero (limbHom _)
    · rw [ite_neg' hcl]
      split_ifs
      · rw [unitE_limb, h1, ite_neg' hcl]
      · exact map_zero (limbHom _)
  rw [sum_congr rfl fun c hc ↦ sum_congr rfl fun u hu ↦ e c u (mem_range.mp hc) (mem_range.mp hu)]
  have e2 : ∀ c, (∑ u ∈ range 64, if c = lv then (if (x.limb ⟨lv, hl⟩).toBitVec.getLsbD u then K.ofBits (2 ^ u)
      else 0) else 0) = if c = lv then ∑ u ∈ range 64, (if (x.limb ⟨lv, hl⟩).toBitVec.getLsbD u then
      K.ofBits (2 ^ u) else 0) else 0 := by
    intro c; split_ifs <;> simp
  rw [sum_congr rfl fun c _ ↦ e2 c, sum_ite_eq' (range 3) lv, ite_pos' (mem_range.mpr hl), ← K_bits]

theorem bitE_add (x y : E) (k : Nat) : bitE (x + y) k = (bitE x k ^^ bitE y k) := by
  unfold bitE
  split_ifs with h
  · rw [show (x + y).limb ⟨k / 64, h⟩ = x.limb ⟨k / 64, h⟩ + y.limb ⟨k / 64, h⟩ from map_add (limbHom _) x y,
      K.lane_add, UInt64.toNat_xor, Nat.testBit_xor]
  · rfl

theorem bitE_zero (k : Nat) : bitE 0 k = false := by
  unfold bitE
  split_ifs with h
  · rw [show (0 : E).limb ⟨k / 64, h⟩ = 0 from map_zero (limbHom _), K.lane_zero]; simp
  · rfl

/-- `Φ` is additive. -/
def applyHom (phi : Nat → E) : E →+ E where
  toFun := applyPhi phi
  map_zero' := by simp [applyPhi, bitE_zero]
  map_add' x y := by
    have := instCharPE
    simp only [applyPhi, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [bitE_add]
    cases bitE x k <;> cases bitE y k <;> simp [CharTwo.add_self_eq_zero]

/-- **`Φ(a b)` bit by bit of `b`**: `Σ_k bit_k(b) Φ(a unit_k)`. -/
theorem applyPhi_mul_bits (phi : Nat → E) (a b : E) :
    applyPhi phi (a * b) = ∑ k ∈ range 192, if bitE b k then applyPhi phi (a * unitE k) else 0 := by
  conv_lhs => rw [bit_decomp b, mul_sum]
  rw [show applyPhi phi = applyHom phi from rfl, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- `ofK` is additive. -/
def ofKHom : K →+ E where
  toFun := ofK
  map_zero' := ofK_zero
  map_add' := ofK_add

/-- **`unit` is `unitE`**, for a bit below 192. -/
theorem unit_ok {k : Usize} {x : E} (h : whir.terms.unit k = .ok x) : k.val < 192 ∧ x = unitE k.val := by
  unfold whir.terms.unit at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok'.mp h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok'.mp h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok'.mp h
  obtain ⟨l1, hl1, h⟩ := bind_eq_ok'.mp h
  have hr := UScalar.rem_spec k (y := 64#usize) (by simp)
  rw [hi, WP.spec_ok] at hr
  obtain ⟨z, hz, hzv⟩ := UScalar.div_spec k (y := 64#usize) (by simp)
  rw [hi1, Result.ok.injEq] at hz
  subst hz
  simp only [show (64#usize : Usize).val = 64 by simp] at hzv hr
  have hs := UScalar.ShiftLeft_spec (1#u64) i _ (by simp; omega) rfl
  rw [hi2, WP.spec_ok] at hs
  have hi2v : i2.bv = BitVec.ofNat 64 (2 ^ (k.val % 64)) := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [UScalar.bv_toNat, hs.1]
    simp [Nat.shiftLeft_eq, hr, U64.size, U64.numBits]
  unfold Aeneas.Std.Array.update at hl1
  split at hl1
  · exact absurd hl1 fail_not_ok
  rename_i _ hsome
  have hz3 : i1.val < 3 := by
    have := (List.getElem?_eq_some_iff.mp hsome).1; simpa using this
  simp only [Result.ok.injEq] at hl1
  subst hl1
  simp only [primitives.field.gf2_64x3.F192.from_limbs, Result.ok.injEq] at h
  subst h
  refine ⟨by omega, ?_⟩
  have hc : i1.val = 0 ∨ i1.val = 1 ∨ i1.val = 2 := by omega
  apply E.ext_c <;> refine K.ext ?_ <;> rcases hc with h0 | h0 | h0 <;>
    simp [unitE, ← hzv, h0, Aeneas.Std.Array.from_val, List.getD_eq_getElem?_getD, hi2v]

/-! ## The loops of `products` -/

theorem shr_ok {x k z : Usize} (e : (x >>> k : Result Usize) = .ok z) : z.val = x.val / 2 ^ k.val := by
  have hk : k.val < UScalarTy.Usize.numBits := by
    by_contra hk
    simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight, hk, ite_false] at e
    exact fail_not_ok e
  have hs := UScalar.ShiftRight_spec x k hk
  rw [e, WP.spec_ok] at hs
  rw [hs.1, Nat.shiftRight_eq_div_pow]

theorem multiple_ok {x y : Usize} {b : Bool} (h : core.num.Usize.is_multiple_of x y = .ok b) (hb : b = true) :
    x.val % y.val = 0 := by
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, Result.ok.injEq] at h
  subst hb
  simpa using h.symm

theorem scale_loop (scale : E) (a : alloc.vec.Vec E) :
    ∀ (m : Nat) (u : Usize) (wts res : alloc.vec.Vec E), a.val.length - u.val = m →
      whir.terms.products_loop0 scale a wts u = .ok res →
      res.val = wts.val ++ (List.range' u.val (a.val.length - u.val)).map (fun j ↦ scale * a.val.getD j 0) := by
  intro m
  induction m with
  | zero =>
    intro u wts res hm h
    unfold whir.terms.products_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.products_loop0.body at hcf
    have : ¬ u < alloc.vec.Vec.len a := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    simp [show a.val.length - u.val = 0 by omega]
  | succ m ih =>
    intro u wts res hm h
    unfold whir.terms.products_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.products_loop0.body at hcf
    have hu : u < alloc.vec.Vec.len a := by scalar_tac
    simp only [hu, ite_true] at hcf
    obtain ⟨f, hf, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [primitives.field.gf2_64x3.F192.Insts.CoreOpsArithMulF192F192.mul, bind_ok] at hcf
    obtain ⟨w1, hw1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨u1, hu1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hu1' : u1.val = u.val + 1 := by simpa using add_eq_ok hu1
    rw [ih u1 w1 res (by omega) h, push_eq_ok hw1, hu1', show a.val.length - u.val = (a.val.length - (u.val + 1)) + 1 by
      omega, List.range'_succ, List.map_cons, List.append_assoc, List.singleton_append, index_eq_ok hf 0]

/-- The small window's weight on lane `j`. -/
def smallW (scale : E) (first : Nat) (eq : List E) (j : Nat) : E :=
  if first ≤ j ∧ j - first < eq.length then scale * eq.getD (j - first) 0 else 0

theorem small_loop (words : Slice U64) (scale : E) (lanes cell first : Usize) (eq : alloc.vec.Vec E) :
    ∀ (m : Nat) (u : Usize) (W V W' V' : alloc.vec.Vec E), lanes.val - u.val = m →
      whir.terms.products_loop1 words scale lanes cell first eq W V u = .ok (W', V') →
      W'.val = W.val ++ (List.range' u.val (lanes.val - u.val)).map (smallW scale first.val eq.val) ∧
      V'.val = V.val ++ (List.range' u.val (lanes.val - u.val)).map
        (fun j ↦ ofK (wK words (cell.val * lanes.val + j))) := by
  intro m
  induction m with
  | zero =>
    intro u W V W' V' hm h
    unfold whir.terms.products_loop1 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.products_loop1.body at hcf
    have : ¬ u < lanes := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [show lanes.val - u.val = 0 by omega]
  | succ m ih =>
    intro u W V W' V' hm h
    unfold whir.terms.products_loop1 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.products_loop1.body at hcf
    have hu : u < lanes := by scalar_tac
    simp only [hu, ite_true] at hcf
    have step : ∀ (wt : E) (W1 V1 : alloc.vec.Vec E) (i3 : Usize) (f2 : U64) (u1 : Usize),
        wt = smallW scale first.val eq.val u.val → alloc.vec.Vec.push W wt = .ok W1 →
        i3.val = cell.val * lanes.val + u.val → Slice.index_usize words i3 = .ok f2 →
        alloc.vec.Vec.push V (ofK (toK f2)) = .ok V1 → (u + 1#usize : Result Usize) = .ok u1 →
        whir.terms.products_loop1 words scale lanes cell first eq W1 V1 u1 = .ok (W', V') →
        W'.val = W.val ++ (List.range' u.val (lanes.val - u.val)).map (smallW scale first.val eq.val) ∧
        V'.val = V.val ++ (List.range' u.val (lanes.val - u.val)).map
          (fun j ↦ ofK (wK words (cell.val * lanes.val + j))) := by
      intro wt W1 V1 i3 f2 u1 hwt hW1 hi3 hf2 hV1 hu1 h
      have hu1' : u1.val = u.val + 1 := by simpa using add_eq_ok hu1
      have hw : wK words (cell.val * lanes.val + u.val) = toK f2 := by
        rw [wK, ← hi3, List.getD_eq_getElem?_getD, slice_get_ok hf2, Option.getD_some]
      obtain ⟨e1, e2⟩ := ih u1 W1 V1 W' V' (by omega) h
      rw [e1, e2, push_eq_ok hW1, push_eq_ok hV1, hu1', show lanes.val - u.val = (lanes.val - (u.val + 1)) + 1 by
        omega, List.range'_succ, List.map_cons, List.map_cons, List.append_assoc, List.singleton_append,
        List.append_assoc, List.singleton_append, hwt, hw]
      exact ⟨rfl, rfl⟩
    split_ifs at hcf with g1
    · obtain ⟨i, hi, hcf⟩ := bind_eq_ok'.mp hcf
      have hi' : i.val = u.val - first.val := sub_eq_ok hi
      by_cases g2 : i < alloc.vec.Vec.len eq
      · simp only [g2, ite_true] at hcf
        obtain ⟨f, hf, hcf⟩ := bind_eq_ok'.mp hcf
        simp only [primitives.field.gf2_64x3.F192.Insts.CoreOpsArithMulF192F192.mul,
          primitives.field.gf2_64x3.F192.Insts.CoreConvertFromF64.from, bind_ok] at hcf
        obtain ⟨W1, hW1, hcf⟩ := bind_eq_ok'.mp hcf
        obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok'.mp hcf
        obtain ⟨i3, hi3, hcf⟩ := bind_eq_ok'.mp hcf
        obtain ⟨f2, hf2, hcf⟩ := bind_eq_ok'.mp hcf
        obtain ⟨V1, hV1, hcf⟩ := bind_eq_ok'.mp hcf
        obtain ⟨u1, hu1, hcf⟩ := bind_eq_ok'.mp hcf
        simp only [Result.ok.injEq] at hcf
        subst hcf
        refine step _ W1 V1 i3 f2 u1 ?_ hW1 (by rw [add_eq_ok hi3, mul_eq_ok hi2]) hf2 hV1 hu1 h
        have hlt : u.val - first.val < eq.val.length := by scalar_tac
        rw [smallW, ite_pos' ⟨by scalar_tac, hlt⟩, ← index_eq_ok hf 0, hi']
      · simp only [g2, ite_false, primitives.field.gf2_64x3.F192.ZERO,
          primitives.field.gf2_64x3.F192.Insts.CoreConvertFromF64.from, bind_ok] at hcf
        obtain ⟨W1, hW1, hcf⟩ := bind_eq_ok'.mp hcf
        obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok'.mp hcf
        obtain ⟨i3, hi3, hcf⟩ := bind_eq_ok'.mp hcf
        obtain ⟨f2, hf2, hcf⟩ := bind_eq_ok'.mp hcf
        obtain ⟨V1, hV1, hcf⟩ := bind_eq_ok'.mp hcf
        obtain ⟨u1, hu1, hcf⟩ := bind_eq_ok'.mp hcf
        simp only [Result.ok.injEq] at hcf
        subst hcf
        refine step _ W1 V1 i3 f2 u1 ?_ hW1 (by rw [add_eq_ok hi3, mul_eq_ok hi2]) hf2 hV1 hu1 h
        rw [smallW, ite_neg' (by intro c; apply g2; scalar_tac)]
    · simp only [primitives.field.gf2_64x3.F192.ZERO,
        primitives.field.gf2_64x3.F192.Insts.CoreConvertFromF64.from, bind_ok] at hcf
      obtain ⟨W1, hW1, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨i3, hi3, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨f2, hf2, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨V1, hV1, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨u1, hu1, hcf⟩ := bind_eq_ok'.mp hcf
      simp only [Result.ok.injEq] at hcf
      subst hcf
      refine step _ W1 V1 i3 f2 u1 ?_ hW1 (by rw [add_eq_ok hi3, mul_eq_ok hi2]) hf2 hV1 hu1 h
      rw [smallW, ite_neg' (by intro c; apply g1; scalar_tac)]

theorem ring_inner (lanes : Usize) (phi : Aeneas.Std.Array E 192#usize) (a : alloc.vec.Vec E)
    (sums : alloc.vec.Vec U64) (k : Usize) :
    ∀ (m : Nat) (u : Usize) (W V W' V' : alloc.vec.Vec E), lanes.val - u.val = m →
      whir.terms.products_loop2_loop0 lanes phi a sums k W V u = .ok (W', V') →
      W'.val = W.val ++ (List.range' u.val (lanes.val - u.val)).map
        (fun j ↦ applyPhi (phiOf phi) (a.val.getD j 0 * unitE k.val)) ∧
      V'.val = V.val ++ (List.range' u.val (lanes.val - u.val)).map
        (fun j ↦ ofK (accK sums.val (k.val * lanes.val + j))) := by
  intro m
  induction m with
  | zero =>
    intro u W V W' V' hm h
    unfold whir.terms.products_loop2_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.products_loop2_loop0.body at hcf
    have : ¬ u < lanes := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [show lanes.val - u.val = 0 by omega]
  | succ m ih =>
    intro u W V W' V' hm h
    unfold whir.terms.products_loop2_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.products_loop2_loop0.body at hcf
    have hu : u < lanes := by scalar_tac
    simp only [hu, ite_true] at hcf
    obtain ⟨f, hf, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨f1, hf1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [primitives.field.gf2_64x3.F192.Insts.CoreOpsArithMulF192F192.mul, bind_ok] at hcf
    obtain ⟨f3, hf3, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨W1, hW1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i, hi, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [primitives.field.gf2_64x3.F192.Insts.CoreConvertFromF64.from, bind_ok] at hcf
    obtain ⟨V1, hV1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨u1, hu1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hu1' : u1.val = u.val + 1 := by simpa using add_eq_ok hu1
    have hi1' : i1.val = k.val * lanes.val + u.val := by rw [add_eq_ok hi1, mul_eq_ok hi]
    obtain ⟨e1, e2⟩ := ih u1 W1 V1 W' V' (by omega) h
    rw [e1, e2, push_eq_ok hW1, push_eq_ok hV1, hu1', show lanes.val - u.val = (lanes.val - (u.val + 1)) + 1 by
      omega, List.range'_succ, List.map_cons, List.map_cons, List.append_assoc, List.singleton_append,
      List.append_assoc, List.singleton_append, apply_seq_ok hf3, (unit_ok hf1).2, index_eq_ok hf 0, accK, ← hi1',
      index_eq_ok hi2]
    exact ⟨rfl, rfl⟩

/-- The ring's product `k`: lane weights and values. -/
def ringRowW (phi : Aeneas.Std.Array E 192#usize) (a : List E) (lanes k : Nat) : List E :=
  (List.range lanes).map fun j ↦ applyPhi (phiOf phi) (a.getD j 0 * unitE k)

def ringRowV (sums : List U64) (lanes k : Nat) : List E :=
  (List.range lanes).map fun j ↦ ofK (accK sums (k * lanes + j))

theorem ring_outer (lanes : Usize) (phi : Aeneas.Std.Array E 192#usize) (a : alloc.vec.Vec E)
    (sums : alloc.vec.Vec U64) :
    ∀ (m : Nat) (k : Usize) (LW LV LW' LV' : alloc.vec.Vec (alloc.vec.Vec E)), 192 - k.val = m →
      whir.terms.products_loop2 LW LV lanes phi a sums k = .ok (LW', LV') →
      ∃ dW dV, LW'.val = LW.val ++ dW ∧ LV'.val = LV.val ++ dV ∧
        dW.map (·.val) = (List.range' k.val (192 - k.val)).map (ringRowW phi a.val lanes.val) ∧
        dV.map (·.val) = (List.range' k.val (192 - k.val)).map (ringRowV sums.val lanes.val) := by
  intro m
  induction m with
  | zero =>
    intro k LW LV LW' LV' hm h
    unfold whir.terms.products_loop2 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.products_loop2.body at hcf
    have : ¬ k < 192#usize := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], [], by simp, by simp, by simp [show 192 - k.val = 0 by omega],
      by simp [show 192 - k.val = 0 by omega]⟩
  | succ m ih =>
    intro k LW LV LW' LV' hm h
    unfold whir.terms.products_loop2 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.products_loop2.body at hcf
    have hk : k < 192#usize := by scalar_tac
    simp only [hk, ite_true] at hcf
    obtain ⟨⟨wts, vals⟩, hwv, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨LW1, hLW1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨LV1, hLV1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨k1, hk1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hk1' : k1.val = k.val + 1 := by simpa using add_eq_ok hk1
    obtain ⟨e1, e2⟩ := ring_inner lanes phi a sums k _ 0#usize _ _ wts vals rfl hwv
    obtain ⟨dW, dV, f1, f2, f3, f4⟩ := ih k1 LW1 LV1 LW' LV' (by omega) h
    refine ⟨wts :: dW, vals :: dV, by rw [f1, push_eq_ok hLW1]; simp, by rw [f2, push_eq_ok hLV1]; simp, ?_, ?_⟩
    · rw [List.map_cons, f3, hk1', show 192 - k.val = (192 - (k.val + 1)) + 1 by omega, List.range'_succ,
        List.map_cons, e1, ringRowW, List.range_eq_range']
      simp [alloc.vec.Vec.new]
    · rw [List.map_cons, f4, hk1', show 192 - k.val = (192 - (k.val + 1)) + 1 by omega, List.range'_succ,
        List.map_cons, e2, ringRowV, List.range_eq_range']
      simp [alloc.vec.Vec.new]

/-! ## Each arm's block -/

theorem massert_ok {P : Prop} [Decidable P] {x : Unit} (h : massert P = .ok x) : P := by
  unfold massert at h
  split at h
  · assumption
  · exact absurd h fail_not_ok

/-- The model term of an extracted one. -/
def termOf : whir.terms.Term → Term
  | .Window o p s => .window o.val p.val s
  | .Ring o p phi => .ring o.val p.val (phiOf phi)

/-- The window's offset and size. -/
def span : whir.terms.Term → Nat × Nat
  | .Window o p _ => (o.val, 2 ^ p.val.length)
  | .Ring o p _ => (o.val, 2 ^ p.val.length)

/-- **A term's value on the words**: its weight times the words, over its window. -/
def termValue (words : Slice U64) (t : whir.terms.Term) : E :=
  ∑ j ∈ range (span t).2, (termOf t).weight ((span t).1 + j) * ofK (wK words ((span t).1 + j))

/-- `eq_table` is its sequential twin (the test `eq_table_and_evaluate_lanes_are_the_sequential_twins`). -/
def EqTableTwin : Prop :=
  ∀ s v, primitives.multilinear.eq_table s = .ok v → whir.terms.eq_table_seq s = .ok v

/-- `evaluate_lanes`' lane evaluations are its sequential twin's (the same test). -/
def EvaluateLanesTwin : Prop :=
  ∀ w p f r, lean_pcs_prover.evaluate_lanes w p f = .ok r → whir.terms.evaluate_lanes_seq w p f = .ok r.1

/-- `ring_sums` is its sequential twin (the test `ring_sums_are_the_sequential_twin`). -/
def RingSumsTwin : Prop :=
  ∀ w f b l r, whir.terms.ring_sums w f b l = .ok r → whir.terms.ring_sums_seq w f b l = .ok r

theorem rowDot_map (f g : Nat → E) (n : Nat) :
    rowDot ((List.range n).map f) ((List.range n).map g) = ∑ u ∈ range n, f u * g u := by
  rw [rowDot, List.length_map, List.length_range]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_range.mp hu
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hu']

theorem rowDot_map' (f : Nat → E) (v : List E) (n : Nat) :
    rowDot ((List.range n).map f) v = ∑ u ∈ range n, f u * v.getD u 0 := by
  rw [rowDot, List.length_map, List.length_range]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_range.mp hu
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hu']

theorem prodValue_map (f g : Nat → List E) (n : Nat) :
    prodValue ((List.range n).map f) ((List.range n).map g) = ∑ k ∈ range n, rowDot (f k) (g k) := by
  rw [prodValue, List.length_map, List.length_range]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.mp hk
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hk']

/-- A window's sum split at the lane bits: `j = c · 2^fold + u`, `eq(p, j) = eq(p[..fold], u) eq(p[fold..], c)`. -/
theorem window_split (G : E → Nat → E) (p : List E) {fold : Nat} (hf : fold ≤ p.length) :
    ∑ j ∈ range (2 ^ p.length), G (eqk p j) j = ∑ c ∈ range (2 ^ (p.length - fold)), ∑ u ∈ range (2 ^ fold),
      G (eqk (p.take fold) u * eqk (p.drop fold) c) (c * 2 ^ fold + u) := by
  rw [show 2 ^ p.length = 2 ^ (p.length - fold) * 2 ^ fold by rw [← pow_add]; congr 1; omega, sum_range_mul]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_range.mp hu
  have hl : (p.take fold).length = fold := by simp; omega
  conv_lhs => rw [← List.take_append_drop fold p, eqk_append, hl]
  rw [show (c * 2 ^ fold + u) % 2 ^ fold = u by rw [Nat.mul_comm]; simp [Nat.mod_eq_of_lt hu'],
    show (c * 2 ^ fold + u) / 2 ^ fold = c by rw [Nat.mul_comm, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt hu', add_zero]]

theorem weight_window {o : Usize} {p : alloc.vec.Vec E} {s : E} {j : Nat} (hj : j < 2 ^ p.val.length) :
    (termOf (.Window o p s)).weight (o.val + j) = s * eqk p.val j := by
  rw [termOf, Term.weight, ite_pos' ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

theorem weight_ring {o : Usize} {p : alloc.vec.Vec E} {phi : Aeneas.Std.Array E 192#usize} {j : Nat}
    (hj : j < 2 ^ p.val.length) :
    (termOf (.Ring o p phi)).weight (o.val + j) = applyPhi (phiOf phi) (eqk p.val j) := by
  rw [termOf, Term.weight, ite_pos' ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

theorem vec_take_ok {α : Type} {v : alloc.vec.Vec α} {s : Slice α} {n : Usize}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice α) v { «end» := n } = .ok s) :
    s.val = v.val.take n.val ∧ n.val ≤ v.val.length := by
  unfold alloc.vec.Vec.index at h
  exact slice_take_ok' h

/-- **A window term's block**: a cell-wide window's one product (lane weights `scale eq(p[..fold], u)`, values the
lanes' evaluations), a narrower one's single product on its cell. -/
theorem appends_window (hE : EqTableTwin) (hV : EvaluateLanesTwin) (fold : Usize) (words : Slice U64) (o : Usize)
    (p : alloc.vec.Vec E) (sc : E) :
    Appends fold words (.Window o p sc) (termValue words (.Window o p sc)) := by
  intro W V W' V' _ h
  unfold whir.terms.products at h
  obtain ⟨lanes, hl, h⟩ := bind_eq_ok'.mp h
  have hl' := shl_one_ok hl
  simp only [termValue, span]
  rw [sum_congr rfl fun j hj ↦ by rw [weight_window (mem_range.mp hj)]]
  have hd := deref_val p
  dsimp only at h
  split_ifs at h with hf
  · obtain ⟨s, hs, h⟩ := bind_eq_ok'.mp h
    obtain ⟨hs1, hs2⟩ := vec_take_ok hs
    obtain ⟨a, ha, h⟩ := bind_eq_ok'.mp h
    obtain ⟨al, av⟩ := eq_table_seq_ok (hE _ _ ha)
    obtain ⟨wts, hw, h⟩ := bind_eq_ok'.mp h
    have hw' := scale_loop sc a _ 0#usize _ wts rfl hw
    obtain ⟨W1, hW1, h⟩ := bind_eq_ok'.mp h
    obtain ⟨s1, hs1', h⟩ := bind_eq_ok'.mp h
    obtain ⟨t1, t2⟩ := slice_drop_ok hs1'
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok'.mp h
    have hi2' := shl_one_ok hi2
    obtain ⟨s2, hs2', h⟩ := bind_eq_ok'.mp h
    obtain ⟨u1, u2⟩ := slice_take_ok' hs2'
    obtain ⟨⟨v, ev⟩, hv, h⟩ := bind_eq_ok'.mp h
    obtain ⟨-, vl, vv⟩ := evaluate_lanes_seq_ok (hV _ _ _ _ hv)
    obtain ⟨V1, hV1, h⟩ := bind_eq_ok'.mp h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hfl : fold.val ≤ p.val.length := by scalar_tac
    have htl : (p.val.take fold.val).length = fold.val := by simp; omega
    rw [hs1, htl] at al av
    dsimp only at vv vl
    rw [hd] at vv
    refine ⟨[wts], [v], push_eq_ok hW1, push_eq_ok hV1, rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, prodValue, List.length_singleton, sum_range_one, List.getD_cons_zero]
    rw [hw', show (0#usize : Usize).val = 0 by simp, Nat.sub_zero, al, ← List.range_eq_range',
      show (alloc.vec.Vec.new E).val = [] from rfl, List.nil_append, ← vl, rowDot_map',
      window_split (fun e j ↦ sc * e * ofK (wK words (o.val + j))) p.val hfl, vl, Finset.sum_comm]
    refine sum_congr rfl fun u hu ↦ ?_
    have hu' := mem_range.mp hu
    rw [vv u hu', mul_sum]
    refine sum_congr rfl fun c hc ↦ ?_
    have hc' := mem_range.mp hc
    have hj : c * 2 ^ fold.val + u < 2 ^ p.val.length := by
      have : (c + 1) * 2 ^ fold.val ≤ 2 ^ (p.val.length - fold.val) * 2 ^ fold.val :=
        Nat.mul_le_mul_right _ hc'
      rw [← pow_add, Nat.sub_add_cancel hfl] at this
      rw [Nat.succ_mul] at this; omega
    have hw2 : wK s2 (c * 2 ^ fold.val + u) = wK words (o.val + (c * 2 ^ fold.val + u)) := by
      have hpl : (alloc.vec.Vec.len p).val = p.val.length := by simp
      simp only [wK, List.getD_eq_getElem?_getD, u1, t1, List.getElem?_take, hi2', hpl, hj, ite_true,
        List.getElem?_drop]
    rw [av u (by omega), hw2]
    ring
  · obtain ⟨i2, hi2, h⟩ := bind_eq_ok'.mp h
    have hi2' := shl_one_ok hi2
    obtain ⟨b, hb, h⟩ := bind_eq_ok'.mp h
    obtain ⟨_, hm, h⟩ := bind_eq_ok'.mp h
    have hP := multiple_ok hb (massert_ok hm)
    obtain ⟨cell, hc, h⟩ := bind_eq_ok'.mp h
    have hc' := shr_ok hc
    obtain ⟨first, hfi, h⟩ := bind_eq_ok'.mp h
    have hfi' := UScalar.rem_spec o (y := lanes) (by rw [hl']; positivity)
    rw [hfi, WP.spec_ok] at hfi'
    obtain ⟨eq, he, h⟩ := bind_eq_ok'.mp h
    obtain ⟨el, ev⟩ := eq_table_seq_ok (hE _ _ he)
    rw [hd] at el ev
    obtain ⟨⟨wts, vals⟩, hwv, h⟩ := bind_eq_ok'.mp h
    obtain ⟨e1, e2⟩ := small_loop words sc lanes cell first eq _ 0#usize _ _ wts vals rfl hwv
    obtain ⟨W1, hW1, h⟩ := bind_eq_ok'.mp h
    obtain ⟨V1, hV1, h⟩ := bind_eq_ok'.mp h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨[wts], [vals], push_eq_ok hW1, push_eq_ok hV1, rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, prodValue, List.length_singleton, sum_range_one, List.getD_cons_zero]
    rw [e1, e2, show (0#usize : Usize).val = 0 by simp, Nat.sub_zero, ← List.range_eq_range',
      show (alloc.vec.Vec.new E).val = [] from rfl, List.nil_append, List.nil_append, rowDot_map]
    have hpl : (alloc.vec.Vec.len p).val = p.val.length := by simp
    rw [hpl] at hi2'
    have hlt : p.val.length < fold.val := by scalar_tac
    rw [hi2'] at hP
    rw [hl'] at hfi' ⊢
    set P := 2 ^ p.val.length
    set L := 2 ^ fold.val
    have hPL : P ∣ L := pow_dvd_pow 2 hlt.le
    have hfP : P ∣ first.val := by rw [hfi', Nat.dvd_mod_iff hPL]; exact Nat.dvd_of_mod_eq_zero hP
    have hfL : first.val < L := by rw [hfi']; exact Nat.mod_lt _ (by positivity)
    have hfit : first.val + P ≤ L := by
      obtain ⟨q, hq⟩ := hfP
      obtain ⟨r, hr⟩ := hPL
      have hP0 : 0 < P := by positivity
      rw [hq, hr] at hfL ⊢
      have : q < r := Nat.lt_of_mul_lt_mul_left hfL
      calc P * q + P = P * (q + 1) := by ring
        _ ≤ P * r := Nat.mul_le_mul_left _ this
    have hoff : cell.val * L + first.val = o.val := by
      rw [hc', hfi', Nat.mul_comm]; exact Nat.div_add_mod _ _
    obtain ⟨R, hR⟩ : ∃ R, L = first.val + P + R := ⟨L - first.val - P, by omega⟩
    have hr : range L = range (first.val + P + R) := by rw [← hR]
    rw [hr, sum_range_add, sum_range_add]
    have z1 : ∑ u ∈ range first.val, smallW sc first.val eq.val u * ofK (wK words (cell.val * L + u)) = 0 :=
      sum_eq_zero fun u hu ↦ by
        rw [smallW, ite_neg' (by have := mem_range.mp hu; omega), zero_mul]
    have z2 : ∑ x ∈ range R, smallW sc first.val eq.val (first.val + P + x) *
        ofK (wK words (cell.val * L + (first.val + P + x))) = 0 :=
      sum_eq_zero fun u _ ↦ by rw [smallW, ite_neg' (by omega), zero_mul]
    rw [z1, z2, zero_add, add_zero]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    rw [smallW, ite_pos' ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, ev j hj', ← add_assoc, hoff]

/-- **The ring's 192 products sum to `Φ(a(u) b(c))`**: `Φ(a b) = Σ_k bit_k(b) Φ(a unit_k)`, the cells' words
summed per bit. -/
theorem ring_math (phi : Nat → E) (A : Nat → E) (B : List E) (L first : Nat) (word : Nat → K) :
    ∑ k ∈ range 192, ∑ u ∈ range L, applyPhi phi (A u * unitE k) * ofK (ringSum word first L B k u) =
      ∑ c ∈ range B.length, ∑ u ∈ range L, applyPhi phi (A u * B.getD c 0) * ofK (word ((first + c) * L + u)) := by
  have e1 : ∀ k u, applyPhi phi (A u * unitE k) * ofK (ringSum word first L B k u) = ∑ c ∈ range B.length,
      if bitE (B.getD c 0) k then applyPhi phi (A u * unitE k) * ofK (word ((first + c) * L + u)) else 0 := by
    intro k u
    rw [ringSum, show ofK = ofKHom from rfl, map_sum, mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  simp only [e1]
  rw [sum_comm]
  rw [sum_congr rfl fun u _ ↦ sum_comm, sum_comm]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun u _ ↦ ?_
  rw [applyPhi_mul_bits, sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- **A ring term's block**: its 192 products (lane weights `Φ(a(u) unit_k)`, values the ring sums). -/
theorem appends_ring (hE : EqTableTwin) (hR : RingSumsTwin) (fold : Usize) (words : Slice U64) (o : Usize)
    (p : alloc.vec.Vec E) (phi : Aeneas.Std.Array E 192#usize) :
    Appends fold words (.Ring o p phi) (termValue words (.Ring o p phi)) := by
  intro W V W' V' _ h
  unfold whir.terms.products at h
  obtain ⟨lanes, hl, h⟩ := bind_eq_ok'.mp h
  have hl' := shl_one_ok hl
  simp only [termValue, span]
  rw [sum_congr rfl fun j hj ↦ by rw [weight_ring (mem_range.mp hj)]]
  have hd := deref_val p
  have hpl : (alloc.vec.Vec.len p).val = p.val.length := by simp
  dsimp only at h
  obtain ⟨_, hm, h⟩ := bind_eq_ok'.mp h
  have hfl : fold.val ≤ p.val.length := by have := massert_ok hm; scalar_tac
  obtain ⟨⟨first, b⟩, hcb, h⟩ := bind_eq_ok'.mp h
  unfold whir.terms.cell_eqs at hcb
  obtain ⟨i1, hi1, hcb⟩ := bind_eq_ok'.mp hcb
  obtain ⟨bm, hbm, hcb⟩ := bind_eq_ok'.mp hcb
  obtain ⟨_, hm2, hcb⟩ := bind_eq_ok'.mp hcb
  have hP := multiple_ok hbm (massert_ok hm2)
  obtain ⟨i2, hi2, hcb⟩ := bind_eq_ok'.mp hcb
  obtain ⟨sd, hsd, hcb⟩ := bind_eq_ok'.mp hcb
  obtain ⟨b', hb', hcb⟩ := bind_eq_ok'.mp hcb
  simp only [Result.ok.injEq, Prod.mk.injEq] at hcb
  obtain ⟨rfl, rfl⟩ := hcb
  have hi1' := shl_one_ok hi1
  have hi2' := shr_ok hi2
  obtain ⟨d1, -⟩ := slice_drop_ok hsd
  obtain ⟨bl, bv⟩ := eq_table_seq_ok (hE _ _ hb')
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok'.mp h
  obtain ⟨t1, -⟩ := vec_take_ok hs1
  obtain ⟨a, ha, h⟩ := bind_eq_ok'.mp h
  obtain ⟨al, av⟩ := eq_table_seq_ok (hE _ _ ha)
  obtain ⟨sums, hsums, h⟩ := bind_eq_ok'.mp h
  obtain ⟨-, sv⟩ := ring_sums_seq_refines (hR _ _ _ _ _ hsums)
  obtain ⟨dW, dV, f1, f2, f3, f4⟩ := ring_outer lanes phi a sums _ 0#usize W V W' V' rfl h
  rw [show (0#usize : Usize).val = 0 by simp, Nat.sub_zero, ← List.range_eq_range'] at f3 f4
  refine ⟨dW, dV, f1, f2, by
    have g3 := congrArg List.length f3; have g4 := congrArg List.length f4; simp at g3 g4; omega, ?_⟩
  rw [f3, f4, prodValue_map]
  simp only [ringRowW, ringRowV, rowDot_map]
  have htl : (p.val.take fold.val).length = fold.val := by simp; omega
  rw [t1, htl] at al av
  rw [show (Slice.len (alloc.vec.Vec.deref p)).val = p.val.length by simp] at hi1'
  rw [d1, hd, List.length_drop] at bl bv
  rw [deref_val, hl'] at sv
  rw [hl']
  rw [sum_congr rfl fun k _ ↦ sum_congr rfl fun u hu ↦ by
    rw [sv k u (mem_range.mp hu), av u (mem_range.mp hu)]]
  rw [show (fun i ↦ toK (words.val.getD i 0#u64)) = wK words from rfl, ring_math, bl,
    window_split (fun e j ↦ applyPhi (phiOf phi) e * ofK (wK words (o.val + j))) p.val hfl]
  have hoff : i2.val * 2 ^ fold.val = o.val := by
    have : 2 ^ fold.val ∣ o.val :=
      Nat.dvd_trans (pow_dvd_pow 2 hfl) (Nat.dvd_of_mod_eq_zero (by rw [← hi1']; exact hP))
    rw [hi2']; exact Nat.div_mul_cancel this
  refine sum_congr rfl fun c hc ↦ sum_congr rfl fun u _ ↦ ?_
  rw [bv c (mem_range.mp hc), Nat.add_mul, hoff, add_assoc]

/-! ## `prepare_on`'s value -/

/-- **Each `products` call appends its term's value.** -/
theorem products_appends (hE : EqTableTwin) (hV : EvaluateLanesTwin) (hR : RingSumsTwin) (fold : Usize)
    (words : Slice U64) (t : whir.terms.Term) : Appends fold words t (termValue words t) := by
  cases t with
  | Window o p s => exact appends_window hE hV fold words o p s
  | Ring o p phi => exact appends_ring hE hR fold words o p phi

/-- A term's value over the first `N` words, past its window. -/
theorem termValue_range (words : Slice U64) (t : whir.terms.Term) {N : Nat} (hN : (span t).1 + (span t).2 ≤ N) :
    termValue words t = ∑ i ∈ range N, (termOf t).weight i * ofK (wK words i) := by
  have hz : ∀ i, ¬ ((span t).1 ≤ i ∧ i < (span t).1 + (span t).2) → (termOf t).weight i = 0 := by
    intro i hi
    cases t <;> simp only [termOf, span, Term.weight] at hi ⊢ <;> rw [ite_neg' hi]
  obtain ⟨R, hR⟩ : ∃ R, N = (span t).1 + (span t).2 + R := ⟨N - ((span t).1 + (span t).2), by omega⟩
  rw [hR, sum_range_add, sum_range_add]
  have z1 : ∑ i ∈ range (span t).1, (termOf t).weight i * ofK (wK words i) = 0 :=
    sum_eq_zero fun i hi ↦ by rw [hz i (by have := mem_range.mp hi; omega), zero_mul]
  have z2 : ∑ x ∈ range R, (termOf t).weight ((span t).1 + (span t).2 + x) *
      ofK (wK words ((span t).1 + (span t).2 + x)) = 0 :=
    sum_eq_zero fun i _ ↦ by rw [hz _ (by omega), zero_mul]
  rw [z1, z2, zero_add, add_zero, termValue]

theorem termsWeight_cons (t : Term) (ts : List Term) (i : Nat) :
    termsWeight (t :: ts) i = t.weight i + termsWeight ts i := by
  simp [termsWeight]

theorem sum_termValue (words : Slice U64) (N : Nat) : ∀ ts : List whir.terms.Term,
    (∀ t ∈ ts, (span t).1 + (span t).2 ≤ N) →
      (ts.map (termValue words)).sum = ∑ i ∈ range N, termsWeight (ts.map termOf) i * ofK (wK words i)
  | [], _ => by simp [termsWeight]
  | t :: ts, hN => by
    simp only [List.map_cons, List.sum_cons, termsWeight_cons, add_mul, sum_add_distrib]
    rw [termValue_range words t (hN t (by simp)), sum_termValue words N ts fun t' ht' ↦ hN t' (by simp [ht'])]

/-- **`prepare_on`'s value is the term weight's**: `Σ_(i<N) termsWeight(i) · word(i)`, over `N` words past
every window, given the parallel `eq_table`, `evaluate_lanes` and `ring_sums` equal to their twins. -/
theorem prepare_on_weight (hE : EqTableTwin) (hV : EvaluateLanesTwin) (hR : RingSumsTwin) {fold : Usize}
    {words : Slice U64} {terms : alloc.vec.Vec whir.terms.Term} {P : whir.terms.Prepared} {N : Nat}
    (hN : ∀ t ∈ terms.val, (span t).1 + (span t).2 ≤ N) (h : whir.terms.prepare_on fold words terms = .ok P) :
    P.value = ∑ i ∈ range N, termsWeight (terms.val.map termOf) i * ofK (wK words i) := by
  rw [prepare_on_value _ (fun t _ ↦ products_appends hE hV hR fold words t) h, sum_termValue words N _ hN]

/-- **The stack claim's value is `prepare_on`'s**: when the prover's terms are the `Run`'s stack terms,
`prepare_on`'s value reveals `r.stackWeight` on the words. -/
theorem prepare_on_stackWeight (hE : EqTableTwin) (hV : EvaluateLanesTwin) (hR : RingSumsTwin) {r : Run}
    {fold : Usize} {words : Slice U64} {terms : alloc.vec.Vec whir.terms.Term} {P : whir.terms.Prepared} {N : Nat}
    (hterms : terms.val.map termOf = r.stackTerms)
    (hN : ∀ t ∈ terms.val, (span t).1 + (span t).2 ≤ N) (h : whir.terms.prepare_on fold words terms = .ok P) :
    P.value = reveal N r.stackWeight (wK words) := by
  rw [prepare_on_weight hE hV hR hN h, reveal, Run.stackWeight, hterms]

/-- **The extracted stack and key, on the `Run`**: when the `Run`'s stack terms are the prover's terms,
the claim's (`claimTerms`), and its points and masks the extracted ones, `masks_hide` on the extracted
weights is `StackGood ∧ KeyGood` with the public rest (`Run.Good`'s ranks, `hideWeights_of_extracted`),
and `prepare_on`'s value reveals `r.stackWeight`. -/
theorem stack_extracted (hE : EqTableTwin) (hV : EvaluateLanesTwin) (hR : RingSumsTwin) {r : Run}
    {stack key : Slice (alloc.vec.Vec E)}
    {nS nK : Usize} {rootS rootK : verifier.hash.Digest} {atS atK : U64} {wsS wsK : Aeneas.Std.Array (alloc.vec.Vec E) 2#usize}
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
    {fold : Usize} {words : Slice U64} {terms : alloc.vec.Vec whir.terms.Term} {P : whir.terms.Prepared} {N : Nat}
    (hterms : terms.val.map termOf = claimTerms lam ts p.val atS.val)
    (hrS : r.stackVars = nS.val ∧ r.stackOod = (z₀.val, z₁.val) ∧ r.stackMaskAt = atS.val ∧
      r.stackTerms = terms.val.map termOf)
    (hrK : r.keyVars = nK.val ∧ r.keyOod = (y₀.val, y₁.val) ∧ r.keyMaskAt = atK.val)
    (hstack : stack.val = wsS.val ++ [wc]) (hkey : key.val = wsK.val) {b : Bool}
    (hh : lean_vm_zk.masks_hide stack key = .ok b)
    (hN : ∀ t ∈ terms.val, (span t).1 + (span t).2 ≤ N) (h : whir.terms.prepare_on fold words terms = .ok P) :
    (StackGood r ∧ KeyGood r ↔ b = true ∧ r.stackOod.1.length = r.stackVars ∧
      r.stackOod.2.length = r.stackVars ∧ r.stackMaskAt + 16 ≤ 2 ^ r.stackVars ∧
      r.alpha ≠ 0 ∧ r.e₁ ≠ 0 ∧ r.e₂ ≠ 0 ∧ r.e₁ ≠ r.e₂) ∧
    P.value = reveal N r.stackWeight (wK words) := by
  obtain ⟨v1, v2, v3, v4⟩ := hrS
  refine ⟨masks_hide_iff_good (hideWeights_of_extracted hS hzS hzS' hnS hatS hK hzK hzK' hnK hatK hc hp hw hpe
    ⟨v1, v2, v3, v4.trans hterms⟩ hrK hstack hkey) hh, prepare_on_stackWeight hE hV hR v4.symm hN h⟩

end ZkMode.Extracted

end
