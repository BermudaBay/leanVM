module

public import LeanVM.ZkMode.Extracted.Pads.Funs
public import LeanVM.ZkMode.Extracted.Rec

/-!
# The prover's pads are Lemma P's `x + k`

`ProverState::add_scalar` sends a scalar through `Pads::pad`, which Charon and Aeneas extract
(`Extracted/Pads`, the `primitives` crate opaque: `F192` is `E`). While hiding, `pad` sends
`x + keys[next]` and advances `next` (`pad_ok`). The hidden scalars `v`, sent in turn from the first
key (`padAll`, the calls `add_scalar` makes between `set_hiding(true)` and `set_hiding(false)`), go
as `v + k` on the keys `k` (`padAll_ok`); with the prover's `keys_used() == pads.len()` every key
pads one scalar, and the sent scalars are the model's `s.values w mS + keys` (`pads_refine`).
-/

@[expose] public section

namespace ZkMode.Extracted

open Aeneas Aeneas.Std Result LeanVM.Parameters fiat_shamir_prover

/-- The scalars sent in turn through the pads. -/
def padAll (p : transcript.Pads) : List E → Result (List E × transcript.Pads)
  | [] => ok ([], p)
  | x :: xs => do
    let (y, p₁) ← p.pad x
    let (ys, p₂) ← padAll p₁ xs
    ok (y :: ys, p₂)

/-- **`pad` while hiding** sends `x + keys[next]` and advances `next`. -/
theorem pad_ok {p p' : transcript.Pads} {x y : E} (hh : p.hiding = true)
    (h : p.pad x = .ok (y, p')) :
    p.next.val < p.keys.val.length ∧ y = x + p.keys.val.getD p.next.val 0 ∧
      p'.keys = p.keys ∧ p'.next.val = p.next.val + 1 ∧ p'.hiding = true := by
  unfold transcript.Pads.pad at h
  simp only [hh, ite_true] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok'.mp h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok'.mp h
  obtain ⟨f, hf, h⟩ := bind_eq_ok'.mp h
  obtain ⟨x1, hx1, h⟩ := bind_eq_ok'.mp h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have ei := add_eq_ok hi
  have ei1 := sub_eq_ok hi1
  have e1 : (1#usize : Usize).val = 1 := by simp
  rw [e1] at ei ei1
  have hfs : p.keys.val[i1.val]? = some f := by
    rw [alloc.vec.Vec.index_slice_index] at hf; exact index_usize_eq_ok hf
  obtain ⟨hlt, hfe⟩ := List.getElem?_eq_some_iff.mp hfs
  simp only [primitives.field.gf2_64x3.F192.Insts.CoreOpsArithAddF192F192.add,
    Result.ok.injEq] at hx1
  have hi1n : i1.val = p.next.val := by omega
  refine ⟨by omega, ?_, rfl, by simp [ei], rfl⟩
  rw [← hx1, ← hfe, List.getD_eq_getElem _ _ (by omega)]; simp only [hi1n]

/-- **The scalars sent while hiding are `x + k`**, on the keys from `next`, each key once. -/
theorem padAll_ok {p p' : transcript.Pads} {xs ys : List E} (hh : p.hiding = true)
    (h : padAll p xs = .ok (ys, p')) :
    xs.length ≤ p.keys.val.length - p.next.val ∧
      ys = List.zipWith (· + ·) xs (p.keys.val.drop p.next.val) ∧
      p'.keys = p.keys ∧ p'.next.val = p.next.val + xs.length ∧ p'.hiding = true := by
  induction xs generalizing p ys with
  | nil =>
    simp only [padAll, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [hh]
  | cons x xs ih =>
    simp only [padAll] at h
    obtain ⟨⟨y, p₁⟩, h1, h⟩ := bind_eq_ok'.mp h
    obtain ⟨⟨zs, p₂⟩, h2, h⟩ := bind_eq_ok'.mp h
    have h' : (ok (y :: zs, p₂) : Result (List E × transcript.Pads)) = ok (ys, p') := h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨hlt, rfl, hk, hn, hh1⟩ := pad_ok hh h1
    obtain ⟨hle, rfl, hk2, hn2, hh2⟩ := ih hh1 h2
    rw [hk, hn] at hle
    rw [hn] at hn2
    rw [hk] at hk2
    rw [hk, hn]
    refine ⟨by simp only [List.length_cons]; omega, ?_, hk2, by simp only [hn2, List.length_cons]; omega, hh2⟩
    rw [List.drop_eq_getElem_cons hlt, List.zipWith_cons_cons, List.getD_eq_getElem _ _ hlt]

/-- **The pads refine Lemma P**: from the first key, the hidden scalars `v` sent on the keys `k`
with every key used (`keys_used() == pads.len()`) are the model's `v + k`. -/
theorem pads_refine {n : Nat} (v k : Fin n → E) {p p' : transcript.Pads} {ys : List E}
    (hk : p.keys.val = List.ofFn k) (h0 : p.next.val = 0) (hh : p.hiding = true)
    (h : padAll p (List.ofFn v) = .ok (ys, p')) :
    ys = List.ofFn (v + k) ∧ p'.next.val = p.keys.val.length := by
  obtain ⟨-, rfl, -, hn, -⟩ := padAll_ok hh h
  refine ⟨?_, by simp [hn, h0, hk]⟩
  rw [hk, h0, List.drop_zero]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp
