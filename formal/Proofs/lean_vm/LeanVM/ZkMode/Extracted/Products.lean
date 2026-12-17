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

end ZkMode.Extracted

end
