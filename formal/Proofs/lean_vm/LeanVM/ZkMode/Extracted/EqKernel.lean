module

public import LeanVM.ZkMode.Extracted.Rec
public import LeanVM.ZkMode.Spartan

/-!
# The extracted `eq_kernel` is `eq`'s table

`verifier::multilinear::eq_kernel` (two while loops, `Scaler` multiplying by `r` directly or through
`Scaled`'s table, `r` either way) returns `eqk p x` at every `x < 2^|p|` (`eq_kernel_ok`): after `k`
rounds the first `2^k` entries are `eqk (p.take k)`, the rest zero (`kernel_round`).
-/

@[expose] public section

namespace ZkMode.Extracted

open Aeneas Aeneas.Std Result LeanVM.Parameters verifier

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

theorem dite_pos' {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    dite c a b = a h := by simp [h]

theorem dite_neg' {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    dite c a b = b h := by simp [h]

theorem slice_get_ok {α : Type} {v : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize v i = .ok x) : v.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h <;> rename_i hi
  · exact absurd h fail_not_ok
  · simp only [Result.ok.injEq] at h; subst h; simpa using hi

theorem shl_one_ok {k h : Usize} (e : (1#usize <<< k : Result Usize) = .ok h) : h.val = 2 ^ k.val := by
  have hk : k.val < UScalarTy.Usize.numBits := by
    by_contra hk
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hk, ite_false] at e
    exact fail_not_ok e
  have hs := UScalar.ShiftLeft_spec (1#usize) k _ hk rfl
  rw [e, WP.spec_ok] at hs
  rw [hs.1, Nat.shiftLeft_eq, show (1#usize : Usize).val = 1 by simp, one_mul,
    Nat.mod_eq_of_lt (by rw [UScalar.size]; exact Nat.pow_lt_pow_right (by norm_num) hk)]

theorem eqk_snoc (a : E) : ∀ (l : List E) (x : Nat), x < 2 ^ l.length →
    eqk (l ++ [a]) x = eqk l x * (1 + a) ∧ eqk (l ++ [a]) (2 ^ l.length + x) = eqk l x * a
  | [], x, hx => by
    obtain rfl : x = 0 := by simpa using hx
    simp [eqk]
  | b :: l, x, hx => by
    have hx2 : x / 2 < 2 ^ l.length := by simp [pow_succ] at hx; omega
    obtain ⟨h1, h2⟩ := eqk_snoc a l (x / 2) hx2
    have e : (2 ^ (l.length + 1) + x) / 2 = 2 ^ l.length + x / 2 := by rw [pow_succ]; omega
    have e2 : (2 ^ (l.length + 1) + x) % 2 = x % 2 := by rw [pow_succ]; omega
    simp only [List.cons_append, eqk, List.length_cons, e, e2, h1, h2]
    constructor <;> ring

theorem getD_set' (l : List E) {i : Nat} (x : Nat) (a : E) (hi : i < l.length) :
    (l.set i a).getD x 0 = if i = x then a else l.getD x 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs <;> simp_all

/-- The table after `k` rounds. -/
def kernelAt (p : List E) (k x : Nat) : E := if x < 2 ^ k then eqk (p.take k) x else 0

theorem eqk_take_succ {p : List E} {k x : Nat} (hk : k < p.length) (hx : x < 2 ^ k) :
    eqk (p.take (k + 1)) x = eqk (p.take k) x * (1 + p[k]) ∧
      eqk (p.take (k + 1)) (2 ^ k + x) = eqk (p.take k) x * p[k] := by
  have hl : (p.take k).length = k := by simp; omega
  rw [List.take_succ_eq_append_getElem hk]
  have := eqk_snoc p[k] (p.take k) x (by rw [hl]; exact hx)
  rwa [hl] at this

/-- Round `k`, `v` entries done: `eqk (p.take (k + 1))` below `v` and on `[2^k, 2^k + v)`. -/
def kernelMid (p : List E) (k v x : Nat) : E :=
  if x < v then eqk (p.take (k + 1)) x
  else if x < 2 ^ k then eqk (p.take k) x
  else if x < 2 ^ k + v then eqk (p.take (k + 1)) x else 0

theorem kernel_inner (p : Slice field.E) (k : Nat) (hk : k < p.val.length) (half : Usize)
    (hh : half.val = 2 ^ k) (scale : multilinear.Scaler)
    (hs : ∀ a, multilinear.Scaler.mul scale a = .ok (a * p.val[k])) (N : Nat) :
    ∀ (m : Nat) (v : Usize) (out res : alloc.vec.Vec field.E), half.val - v.val = m → v.val ≤ half.val →
      out.val.length = N → (∀ x, out.val.getD x 0 = kernelMid p.val k v.val x) →
      multilinear.eq_kernel_loop0_loop0 out half scale v = .ok res →
      res.val.length = N ∧ ∀ x, res.val.getD x 0 = kernelAt p.val (k + 1) x := by
  intro m
  induction m with
  | zero =>
    intro v out res hm hv hl hout h
    unfold multilinear.eq_kernel_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold multilinear.eq_kernel_loop0_loop0.body at hcf
    have : ¬ v < half := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨hl, fun x ↦ ?_⟩
    rw [hout, kernelMid, kernelAt, show v.val = 2 ^ k by omega]
    by_cases h1 : x < 2 ^ k
    · simp [h1, show x < 2 ^ (k + 1) by rw [pow_succ]; omega]
    · by_cases h2 : x < 2 ^ (k + 1)
      · simp [h1, h2, show x < 2 ^ k + 2 ^ k by rw [pow_succ] at h2; omega]
      · simp [h1, h2, show ¬ x < 2 ^ k + 2 ^ k by rw [pow_succ] at h2; omega]
  | succ m ih =>
    intro v out res hm hv hl hout h
    unfold multilinear.eq_kernel_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold multilinear.eq_kernel_loop0_loop0.body at hcf
    have hvh : v < half := by scalar_tac
    simp only [hvh, ite_true] at hcf
    obtain ⟨e, he, hcf⟩ := bind_eq_ok'.mp hcf
    have he' : out.val.getD v.val 0 = e := index_eq_ok he 0
    simp only [hs, bind_ok] at hcf
    obtain ⟨i, hi, hcf⟩ := bind_eq_ok'.mp hcf
    have hi' := add_eq_ok hi
    obtain ⟨⟨x0, back⟩, hb, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨hx0, rfl⟩ := vec_index_mut_eq_ok hb
    obtain ⟨⟨e1, back1⟩, hb1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨he1, rfl⟩ := vec_index_mut_eq_ok hb1
    simp only [field.E.Insts.CoreOpsArithAddAssignE.add_assign, bind_ok] at hcf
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
    have he0 : e = eqk (p.val.take k) v.val := by
      rw [← he', hout]; simp [kernelMid, show v.val < 2 ^ k by omega]
    obtain ⟨t1, t2⟩ := eqk_take_succ hk (show v.val < 2 ^ k by omega)
    refine ih v1 _ res (by omega) (by omega) (by simp [hl]) (fun x ↦ ?_) h
    rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, getD_set' _ _ _ (by simp [hl, hvN]),
      getD_set' _ _ _ (by rw [hl]; exact hiN), hout, hv1']
    by_cases x1 : v.val = x
    · subst x1
      rw [ite_pos' rfl, he1', he0, kernelMid, ite_pos' (show v.val < v.val + 1 by omega), t1]; ring
    · rw [ite_neg' x1]
      by_cases x2 : i.val = x
      · subst x2
        rw [ite_pos' rfl, he0, kernelMid, hi', hh, ite_neg' (show ¬ 2 ^ k + v.val < v.val + 1 by omega),
          ite_neg' (show ¬ 2 ^ k + v.val < 2 ^ k by omega),
          ite_pos' (show 2 ^ k + v.val < 2 ^ k + (v.val + 1) by omega), t2]
      · rw [ite_neg' x2]
        unfold kernelMid
        by_cases y1 : x < v.val
        · rw [ite_pos' y1, ite_pos' (show x < v.val + 1 by omega)]
        · rw [ite_neg' y1, ite_neg' (show ¬ x < v.val + 1 by omega)]
          by_cases y2 : x < 2 ^ k
          · simp only [y2, ↓reduceIte]
          · simp only [y2, ↓reduceIte]
            by_cases y3 : x < 2 ^ k + v.val
            · rw [ite_pos' y3, ite_pos' (show x < 2 ^ k + (v.val + 1) by omega)]
            · rw [ite_neg' y3, ite_neg' (show ¬ x < 2 ^ k + (v.val + 1) by omega)]

theorem scaler_new_ok {r : field.E} {uses : Usize} {s : multilinear.Scaler}
    (h : multilinear.Scaler.new r uses = .ok s) : ∀ a, multilinear.Scaler.mul s a = .ok (a * r) := by
  unfold multilinear.Scaler.new at h
  split at h <;> simp only [field.Scaled.new, bind_ok, Result.ok.injEq] at h <;> subst h <;> intro a <;> rfl

theorem kernel_outer (p : Slice field.E) (N : Nat) :
    ∀ (m : Nat) (k : Usize) (out res : alloc.vec.Vec field.E), p.val.length - k.val = m →
      k.val ≤ p.val.length → out.val.length = N → (∀ x, out.val.getD x 0 = kernelAt p.val k.val x) →
      multilinear.eq_kernel_loop0 p out k = .ok res →
      res.val.length = N ∧ ∀ x, res.val.getD x 0 = kernelAt p.val p.val.length x := by
  intro m
  induction m with
  | zero =>
    intro k out res hm hk hl hout h
    unfold multilinear.eq_kernel_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold multilinear.eq_kernel_loop0.body at hcf
    have : ¬ k < Slice.len p := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    exact ⟨hl, fun x ↦ by rw [hout, show k.val = p.val.length by omega]⟩
  | succ m ih =>
    intro k out res hm hk hl hout h
    unfold multilinear.eq_kernel_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold multilinear.eq_kernel_loop0.body at hcf
    have hkp : k < Slice.len p := by scalar_tac
    simp only [hkp, ite_true] at hcf
    obtain ⟨half, hh, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨e, he, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨scale, hsc, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨out1, ho1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨k1, hk1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hk' : k.val < p.val.length := by scalar_tac
    have he' : e = p.val[k.val] := by
      have := slice_get_ok he; rw [List.getElem?_eq_getElem hk'] at this; exact (Option.some.inj this).symm
    have hk1' : k1.val = k.val + 1 := by simpa using add_eq_ok hk1
    obtain ⟨l1, v1⟩ := kernel_inner p k.val hk' half (shl_one_ok hh) scale
      (by rw [← he']; exact scaler_new_ok hsc) N _ 0#usize out out1 rfl (by simp) hl
      (fun x ↦ by
        rw [hout]; unfold kernelMid kernelAt
        simp only [show (0#usize : Usize).val = 0 by simp, Nat.not_lt_zero, ite_false, add_zero]
        split_ifs <;> rfl) ho1
    exact ih k1 out1 res (by omega) (by omega) l1 (by rw [hk1']; exact v1) h

/-- **`eq_kernel` is `eq`'s table**: `2^|p|` entries, entry `x` is `eqk p x`. -/
theorem eq_kernel_ok {p : Slice field.E} {eq : alloc.vec.Vec field.E} (h : multilinear.eq_kernel p = .ok eq) :
    eq.val.length = 2 ^ p.val.length ∧ ∀ x < 2 ^ p.val.length, eq.val.getD x 0 = eqk p.val x := by
  unfold multilinear.eq_kernel at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok'.mp h
  simp only [field.E.ZERO, field.E.ONE, bind_ok] at h
  obtain ⟨out, ho, h⟩ := bind_eq_ok'.mp h
  obtain ⟨⟨x0, back⟩, hb, h⟩ := bind_eq_ok'.mp h
  obtain ⟨hx0, rfl⟩ := vec_index_mut_eq_ok hb
  have hs := alloc.vec.from_elem_global_spec field.E.Insts.CoreCloneClone 0 n rfl
  rw [ho, WP.spec_ok] at hs
  have hn' : n.val = 2 ^ p.val.length := by simpa using shl_one_ok hn
  have h0 : 0 < out.val.length := (List.getElem?_eq_some_iff.mp hx0).1
  obtain ⟨hl, hv⟩ := kernel_outer p (2 ^ p.val.length) _ 0#usize _ eq rfl (by simp)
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

end ZkMode.Extracted

end
