module

public import LeanVM.ZkMode.Extracted.Rec
public import LeanVM.ZkMode.Extracted.Outer
public import LeanVM.ZkMode.Terms
public import LeanVM.ZkMode.Extracted.Terms.Funs

/-!
# The extracted `ring_sums_seq` is `ringSum`

`lean_pcs_prover::whir::terms::ring_sums_seq` (three while loops: cells, bits, lanes) returns at
`k · lanes + u` the lanes' `xor` of `ringSum` (`ring_sums_seq_refines`): each loop adds its cells'
words to the entries it walks (`lanes_loop`, `bits_loop`, `cells_loop`).
-/

@[expose] public section

namespace ZkMode.Extracted

open Aeneas Aeneas.Std Result LeanVM.Parameters Finset lean_pcs_prover

/-- A `u64` as a `K` word. -/
def toK (x : U64) : K := ⟨⟨x.bv⟩⟩

theorem toK_xor (a b : U64) : toK (a ^^^ b) = toK a + toK b := rfl

theorem toK_zero : toK 0#u64 = 0 := rfl

/-- The accumulator's entries as `K` words. -/
def accK (acc : List U64) (i : Nat) : K := toK (acc.getD i 0#u64)

theorem pair_eq {lanes k u k' u' : Nat} (hu : u < lanes) (hu' : u' < lanes)
    (h : k * lanes + u = k' * lanes + u') : k = k' ∧ u = u' := by
  have h1 : (k * lanes + u) / lanes = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu, zero_add]
  have h2 : (k' * lanes + u') / lanes = k' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu', zero_add]
  have : k = k' := by rw [← h1, ← h2, h]
  subst this; omega

theorem accK_set {acc : List U64} {i : Nat} (x : U64) (j : Nat) :
    accK (acc.set i x) j = if i = j ∧ i < acc.length then toK x else accK acc j := by
  simp only [accK, List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs <;> simp_all; omega

/-- The lanes loop: cell `c`'s lanes from `u` on added to bit `k`'s entries. -/
theorem lanes_loop (words : Slice U64) (first lanes c k : Usize) (N : Nat) :
    ∀ (m : Nat) (u : Usize) (acc res : alloc.vec.Vec U64), lanes.val - u.val = m →
      acc.val.length = N → whir.terms.ring_sums_seq_loop0_loop0_loop0 words first lanes acc c k u = .ok res →
      res.val.length = N ∧ ∀ k' u', u' < lanes.val → accK res.val (k' * lanes.val + u') =
        accK acc.val (k' * lanes.val + u') +
          if k' = k.val ∧ u.val ≤ u' then toK (words.val.getD ((first.val + c.val) * lanes.val + u') 0#u64)
          else 0 := by
  intro m
  induction m with
  | zero =>
    intro u acc res hm hl h
    unfold whir.terms.ring_sums_seq_loop0_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.ring_sums_seq_loop0_loop0_loop0.body at hcf
    have : ¬ u < lanes := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    exact ⟨hl, fun k' u' hu' ↦ by rw [ite_neg' (by omega), add_zero]⟩
  | succ m ih =>
    intro u acc res hm hl h
    unfold whir.terms.ring_sums_seq_loop0_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.ring_sums_seq_loop0_loop0_loop0.body at hcf
    have hu : u < lanes := by scalar_tac
    simp only [hu, ite_true] at hcf
    obtain ⟨i, hi, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨f, hf, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i3, hi3, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i4, hi4, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨⟨x, back⟩, hb, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨hx, rfl⟩ := vec_index_mut_eq_ok hb
    simp only [Std.lift, bind_ok] at hcf
    obtain ⟨u1, hu1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have e2 : i2.val = (first.val + c.val) * lanes.val + u.val := by
      rw [add_eq_ok hi2, mul_eq_ok hi1, add_eq_ok hi]
    have e4 : i4.val = k.val * lanes.val + u.val := by rw [add_eq_ok hi4, mul_eq_ok hi3]
    have hf' : words.val.getD ((first.val + c.val) * lanes.val + u.val) 0#u64 = f := by
      rw [← e2]; simp [List.getD_eq_getElem?_getD, slice_get_ok hf]
    have hx' : accK acc.val i4.val = toK x := by simp [accK, List.getD_eq_getElem?_getD, hx]
    have hi4l : i4.val < acc.val.length := (List.getElem?_eq_some_iff.mp hx).1
    have hu1' : u1.val = u.val + 1 := by simpa using add_eq_ok hu1
    obtain ⟨hl', ih'⟩ := ih u1 _ res (by omega) (by simp [hl]) h
    refine ⟨hl', fun k' u' hu' ↦ ?_⟩
    rw [ih' k' u' hu', alloc.vec.Vec.set_val_eq, accK_set, hu1']
    by_cases hp : k' = k.val ∧ u.val = u'
    · obtain ⟨rfl, rfl⟩ := hp
      rw [ite_pos' ⟨e4, hi4l⟩, ite_neg' (by omega), ite_pos' ⟨rfl, le_refl _⟩, add_zero, toK_xor, ← hx',
        e4, hf']
    · have hne : ¬ (i4.val = k' * lanes.val + u' ∧ i4.val < acc.val.length) := by
        rintro ⟨he, -⟩
        rw [e4] at he
        exact hp (by obtain ⟨a, b⟩ := pair_eq (by omega) hu' he; exact ⟨a.symm, b⟩)
      rw [ite_neg' hne]
      simp only [show (k' = k.val ∧ u.val + 1 ≤ u') ↔ (k' = k.val ∧ u.val ≤ u') by omega]

theorem testBit_iff (x : BitVec 64) (s : Nat) : (x.ushiftRight s &&& 1#64 = 1#64) ↔ x.toNat.testBit s := by
  rw [← BitVec.toNat_inj]
  simp [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]

/-- `F192::to_limbs`' array. -/
def limbsOf (f : E) : Aeneas.Std.Array U64 3#usize :=
  Aeneas.Std.Array.make 3#usize [⟨f.c0.lane.toBitVec⟩, ⟨f.c1.lane.toBitVec⟩, ⟨f.c2.lane.toBitVec⟩]

/-- The bit test of `ring_sums_seq` is `bitE`. -/
theorem bit_ok {f : E} {k i i2 : Usize} {i1 i3 : U64} (hk : k.val < 192) (hi : k / 64#usize = ok i)
    (hi1 : Aeneas.Std.Array.index_usize (limbsOf f) i = ok i1) (hi2 : k % 64#usize = ok i2)
    (hi3 : i1 >>> i2 = ok i3) : (i3 &&& 1#u64) = 1#u64 ↔ bitE f k.val := by
  obtain ⟨z, hz, hzv⟩ := UScalar.div_spec k (y := 64#usize) (by simp)
  rw [hi, Result.ok.injEq] at hz
  subst hz
  have hr := UScalar.rem_spec k (y := 64#usize) (by simp)
  rw [hi2, WP.spec_ok] at hr
  simp only [show (64#usize : Usize).val = 64 by simp] at hzv hr
  have hs : i2.val < 64 := by omega
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight,
    show i2.val < UScalarTy.U64.numBits by simp; omega, ite_true, Result.ok.injEq] at hi3
  subst hi3
  have g := array_get_ok hi1
  rw [bitE, dite_pos' (by omega), ← hr, UScalar.eq_equiv_bv_eq]
  have hz3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hz3 with h0 | h0 | h0 <;>
  · simp [limbsOf, Aeneas.Std.Array.make, h0] at g
    subst g
    simp only [E.limb, Fin.ext_iff, ← hzv, h0]
    exact testBit_iff _ _

/-- The bits loop: from bit `k` on, cell `c`'s lanes added to each set bit's entries. -/
theorem bits_loop (words : Slice U64) (first lanes c : Usize) (f : E) (N : Nat) :
    ∀ (m : Nat) (k : Usize) (acc res : alloc.vec.Vec U64), 192 - k.val = m → acc.val.length = N →
      whir.terms.ring_sums_seq_loop0_loop0 words first lanes acc c (limbsOf f) k = .ok res →
      res.val.length = N ∧ ∀ k' u', u' < lanes.val → accK res.val (k' * lanes.val + u') =
        accK acc.val (k' * lanes.val + u') +
          if k.val ≤ k' ∧ bitE f k' then toK (words.val.getD ((first.val + c.val) * lanes.val + u') 0#u64)
          else 0 := by
  intro m
  induction m with
  | zero =>
    intro k acc res hm hl h
    unfold whir.terms.ring_sums_seq_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.ring_sums_seq_loop0_loop0.body at hcf
    have : ¬ k < 192#usize := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨hl, fun k' u' hu' ↦ ?_⟩
    rw [ite_neg', add_zero]
    rintro ⟨h1, h2⟩
    simp only [bitE, show ¬ k' / 64 < 3 by omega, _root_.dite_false, Bool.false_eq_true] at h2
  | succ m ih =>
    intro k acc res hm hl h
    unfold whir.terms.ring_sums_seq_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.ring_sums_seq_loop0_loop0.body at hcf
    have hk : k < 192#usize := by scalar_tac
    have hk' : k.val < 192 := by scalar_tac
    simp only [hk, ite_true] at hcf
    obtain ⟨i, hi, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i3, hi3, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Std.lift, bind_ok] at hcf
    have hb := bit_ok hk' hi hi1 hi2 hi3
    split at hcf
    · rename_i hbit
      obtain ⟨acc1, ha1, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨k1, hk1, hcf⟩ := bind_eq_ok'.mp hcf
      simp only [Result.ok.injEq] at hcf
      subst hcf
      have hk1' : k1.val = k.val + 1 := by simpa using add_eq_ok hk1
      obtain ⟨hl1, e1⟩ := lanes_loop words first lanes c k N _ 0#usize acc acc1 rfl hl ha1
      obtain ⟨hl2, e2⟩ := ih k1 acc1 res (by omega) hl1 h
      refine ⟨hl2, fun k' u' hu' ↦ ?_⟩
      rw [e2 k' u' hu', e1 k' u' hu', hk1', add_assoc]
      congr 1
      have hbk : bitE f k.val := hb.mp hbit
      by_cases hkk : k' = k.val
      · subst hkk
        rw [ite_pos' ⟨rfl, by simp⟩, ite_neg' (by omega), add_zero, ite_pos' ⟨le_refl _, hbk⟩]
      · rw [ite_neg' (by tauto), zero_add]
        simp only [show (k.val + 1 ≤ k') ↔ (k.val ≤ k') by omega]
    · rename_i hbit
      obtain ⟨k1, hk1, hcf⟩ := bind_eq_ok'.mp hcf
      simp only [Result.ok.injEq] at hcf
      subst hcf
      have hk1' : k1.val = k.val + 1 := by simpa using add_eq_ok hk1
      obtain ⟨hl2, e2⟩ := ih k1 acc res (by omega) hl h
      refine ⟨hl2, fun k' u' hu' ↦ ?_⟩
      rw [e2 k' u' hu', hk1']
      congr 1
      have hbk : ¬ bitE f k.val := fun x ↦ hbit (hb.mpr x)
      by_cases hkk : k' = k.val
      · subst hkk
        rw [ite_neg' (by omega), ite_neg' (by tauto)]
      · simp only [show (k.val + 1 ≤ k') ↔ (k.val ≤ k') by omega]

/-- The cells loop: from cell `c` on, each cell's lanes added to its set bits' entries. -/
theorem cells_loop (words : Slice U64) (first lanes : Usize) (b : Slice E) (N : Nat) :
    ∀ (m : Nat) (c : Usize) (acc res : alloc.vec.Vec U64), b.val.length - c.val = m → acc.val.length = N →
      whir.terms.ring_sums_seq_loop0 words first b lanes acc c = .ok res →
      res.val.length = N ∧ ∀ k' u', u' < lanes.val → accK res.val (k' * lanes.val + u') =
        accK acc.val (k' * lanes.val + u') + ∑ c' ∈ Ico c.val b.val.length,
          if bitE (b.val.getD c' 0) k' then toK (words.val.getD ((first.val + c') * lanes.val + u') 0#u64)
          else 0 := by
  intro m
  induction m with
  | zero =>
    intro c acc res hm hl h
    unfold whir.terms.ring_sums_seq_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.ring_sums_seq_loop0.body at hcf
    have : ¬ c < Slice.len b := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    exact ⟨hl, fun k' u' _ ↦ by rw [Ico_eq_empty (by omega), sum_empty, add_zero]⟩
  | succ m ih =>
    intro c acc res hm hl h
    unfold whir.terms.ring_sums_seq_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold whir.terms.ring_sums_seq_loop0.body at hcf
    have hc : c < Slice.len b := by scalar_tac
    have hc' : c.val < b.val.length := by scalar_tac
    simp only [hc, ite_true] at hcf
    obtain ⟨f, hf, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨limbs, hlimbs, hcf⟩ := bind_eq_ok'.mp hcf
    obtain rfl : limbsOf f = limbs := by
      simp only [primitives.field.gf2_64x3.F192.to_limbs, Result.ok.injEq] at hlimbs; exact hlimbs
    obtain ⟨acc1, ha1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨c1, hc1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hc1' : c1.val = c.val + 1 := by simpa using add_eq_ok hc1
    have hf' : b.val.getD c.val 0 = f := by simp [List.getD_eq_getElem?_getD, slice_get_ok hf]
    obtain ⟨hl1, e1⟩ := bits_loop words first lanes c f N _ 0#usize acc acc1 rfl hl ha1
    obtain ⟨hl2, e2⟩ := ih c1 acc1 res (by omega) hl1 h
    refine ⟨hl2, fun k' u' hu' ↦ ?_⟩
    rw [e2 k' u' hu', e1 k' u' hu', hc1', add_assoc, sum_eq_sum_Ico_succ_bot hc', hf']
    simp

/-- **`ring_sums_seq` is `ringSum`**: entry `k · lanes + u` is, as a `K` word, `ringSum` of the words
at the window's cells. -/
theorem ring_sums_seq_refines {words : Slice U64} {first lanes : Usize} {b : Slice E}
    {acc : alloc.vec.Vec U64} (h : whir.terms.ring_sums_seq words first b lanes = .ok acc) :
    acc.val.length = 192 * lanes.val ∧ ∀ k u, u < lanes.val →
      accK acc.val (k * lanes.val + u) = ringSum (fun i ↦ toK (words.val.getD i 0#u64)) first.val lanes.val b.val k u := by
  unfold whir.terms.ring_sums_seq at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok'.mp h
  have hn' : n.val = 192 * lanes.val := by simpa using mul_eq_ok hn
  obtain ⟨acc0, ha0, h⟩ := bind_eq_ok'.mp h
  have ha0' := alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 n rfl
  rw [ha0, WP.spec_ok] at ha0'
  obtain ⟨hl, e⟩ := cells_loop words first lanes b _ _ 0#usize acc0 acc rfl rfl h
  refine ⟨by rw [hl, ha0'.1, List.length_replicate, hn'], fun k u hu ↦ ?_⟩
  rw [e k u hu, ringSum, range_eq_Ico, show (0#usize : Usize).val = 0 by simp, ha0'.1]
  simp only [accK, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> simp [toK_zero]

end ZkMode.Extracted

end
