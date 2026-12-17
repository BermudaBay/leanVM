module

public import LeanVM.ZkMode.Extracted.Zk.Funs
public import LeanVM.ZkMode.Extracted.Outer

/-!
# The extracted `masks_full_rank` is Lemma E's predicate

`lean_vm_zk::masks_full_rank` (Gaussian elimination over `K`) returns `true` exactly when
`(maskMatrix m c 0).rank = 3r` for its `r` weights of length `m` (`masks_full_rank_refines`). The
elimination keeps `rank(M) = rank + rank(rows rank..)` with the rows from `rank` on zero before the
current column (`Inv`); a pivot adds one (`finrank_cons`), a whole-row step keeps the span
(`span_cons_map`).
-/

@[expose] public section

namespace ZkMode.Extracted

open Aeneas Aeneas.Std Result LeanVM.Parameters Module

/-! ## Rows as vectors -/

/-- A row of length `m` as a vector, `0` past its end. -/
def toV (m : Nat) (l : List K) : Fin m → K := fun j ↦ l.getD j 0

/-- The span of the rows. -/
def spanL (m : Nat) (L : List (List K)) : Submodule K (Fin m → K) := Submodule.span K {v | ∃ l ∈ L, v = toV m l}

/-- `add_row`: plus `f` times `p`, on the common columns. -/
def addRow (f : K) (row p : List K) : List K := List.zipWith (fun x y ↦ x + f * y) row p

/-- The elimination's step on a row: plus `row[col] · inv` times the pivot row `p`. -/
def stepRow (col : Nat) (inv : K) (p row : List K) : List K := addRow (row.getD col 0 * inv) row p

theorem K_add_self (a : K) : a + a = 0 := by
  have : (2 : K) = 0 := by decide
  rw [← two_mul, this, zero_mul]

theorem toV_stepRow {m col : Nat} {inv : K} {p row : List K} (hp : p.length = m) (hr : row.length = m) :
    toV m (stepRow col inv p row) = toV m row + (row.getD col 0 * inv) • toV m p := by
  funext j
  simp [toV, stepRow, addRow, List.getD_eq_getElem?_getD, hp, hr, j.2, mul_assoc]

theorem spanL_perm {m : Nat} {L L' : List (List K)} (h : L.Perm L') : spanL m L = spanL m L' := by
  unfold spanL; congr 1; ext v; simp [h.mem_iff]

theorem spanL_cons (m : Nat) (p : List K) (L : List (List K)) :
    spanL m (p :: L) = K ∙ toV m p ⊔ spanL m L := by
  unfold spanL
  rw [← Submodule.span_insert]
  congr 1; ext v; simp [eq_comm]

/-- **A whole-row step keeps the span.** -/
theorem span_cons_map {m : Nat} (p : List K) (L : List (List K)) (g : List K → List K)
    (hg : ∀ l ∈ L, ∃ c : K, toV m (g l) = toV m l + c • toV m p) :
    spanL m (p :: L.map g) = spanL m (p :: L) := by
  rw [spanL_cons, spanL_cons]
  apply le_antisymm <;> refine sup_le le_sup_left (Submodule.span_le.mpr ?_) <;> rintro v ⟨l, hl, rfl⟩
  · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨c, hc⟩ := hg l' hl'
    rw [hc]
    exact add_mem (le_sup_right (a := K ∙ toV m p) (Submodule.subset_span ⟨l', hl', rfl⟩))
      (le_sup_left (b := spanL m L) (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)))
  · obtain ⟨c, hc⟩ := hg l hl
    have : toV m l = toV m (g l) + c • toV m p := by rw [hc, add_assoc, ← add_smul, K_add_self, zero_smul, add_zero]
    rw [this]
    exact add_mem (le_sup_right (a := K ∙ toV m p) (Submodule.subset_span ⟨g l, List.mem_map_of_mem hl, rfl⟩))
      (le_sup_left (b := spanL m (L.map g)) (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)))

/-- **A pivot adds one**: a row nonzero at `col` over rows zero there. -/
theorem finrank_cons {m : Nat} (col : Fin m) (p : List K) (L : List (List K)) (hp : toV m p col ≠ 0)
    (hL : ∀ l ∈ L, toV m l col = 0) : finrank K (spanL m (p :: L)) = finrank K (spanL m L) + 1 := by
  have hz : spanL m L ≤ LinearMap.ker (LinearMap.proj col : (Fin m → K) →ₗ[K] K) :=
    Submodule.span_le.mpr (by rintro v ⟨l, hl, rfl⟩; exact hL l hl)
  have hinf : K ∙ toV m p ⊓ spanL m L = ⊥ := by
    refine eq_bot_iff.mpr fun y ⟨h1, h2⟩ ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h1
    have := hz h2
    simp only [LinearMap.mem_ker, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at this
    rcases mul_eq_zero.mp this with rfl | h
    · simp
    · exact absurd h hp
  have hne : toV m p ≠ 0 := fun h ↦ hp (by rw [h]; rfl)
  have := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ toV m p) (spanL m L)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne] at this
  rw [spanL_cons, this, add_comm]

theorem spanL_zero {m : Nat} (L : List (List K)) (hL : ∀ l ∈ L, ∀ c : Fin m, toV m l c = 0) :
    finrank K (spanL m L) = 0 := by
  have : spanL m L = ⊥ := by
    refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
    rintro v ⟨l, hl, rfl⟩
    exact (Submodule.mem_bot K).mpr (funext (hL l hl))
  rw [this, finrank_bot]

/-! ## The rows: limb `l` of each weight -/

/-- A weight vector's three rows. -/
def limbRows (w : List E) : List (List K) := List.ofFn fun l : Fin 3 ↦ w.map (E.limb · l)

/-- The rows' values. -/
def vals (rows : alloc.vec.Vec (alloc.vec.Vec K)) : List (List K) := rows.val.map (·.val)

theorem limb_row_loop_ok (w : Slice E) (l : Usize) (hl : l.val < 3) :
    ∀ (n : Nat) (j : Usize) (row out : alloc.vec.Vec K), w.length - j.val = n →
      lean_vm_zk.limb_row_loop w l row j = .ok out →
      out.val = row.val ++ (w.val.drop j.val).map (E.limb · ⟨l.val, hl⟩) := by
  intro n
  induction n with
  | zero =>
    intro j row out hn h
    unfold lean_vm_zk.limb_row_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.limb_row_loop.body at hcf
    have : ¬ j < Slice.len w := by simp only [Slice.len]; scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    simp [show w.val.length ≤ j.val by scalar_tac]
  | succ n ih =>
    intro j row out hn h
    unfold lean_vm_zk.limb_row_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.limb_row_loop.body at hcf
    have hj : j < Slice.len w := by simp only [Slice.len]; scalar_tac
    simp only [hj, ite_true] at hcf
    obtain ⟨e, he, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨k, hk, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨row1, hrow1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨j1, hj1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hjj : j1.val = j.val + 1 := by have := add_eq_ok hj1; simpa using this
    unfold verifier.field.E.limb at hk
    simp only [dite_pos' hl, Result.ok.injEq] at hk
    rw [ih j1 row1 out (by scalar_tac) h, push_eq_ok hrow1, hjj, ← hk]
    have he' := slice_get_ok he
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp he'
    conv_rhs => rw [List.drop_eq_getElem_cons hlt]
    simp [hget]

theorem limbs_loop_ok (weights : Slice (alloc.vec.Vec E)) (i : Usize) (w : alloc.vec.Vec E)
    (hw : weights.val[i.val]? = some w) :
    ∀ (n : Nat) (limb : Usize) (rows out : alloc.vec.Vec (alloc.vec.Vec K)), 3 - limb.val = n → limb.val ≤ 3 →
      lean_vm_zk.masks_full_rank_loop0_loop0 weights rows i limb = .ok out →
      vals out = vals rows ++ (limbRows w.val).drop limb.val := by
  intro n
  induction n with
  | zero =>
    intro limb rows out hn hl h
    unfold lean_vm_zk.masks_full_rank_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.masks_full_rank_loop0_loop0.body at hcf
    have : ¬ limb < 3#usize := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    simp [limbRows, show limb.val = 3 by omega]
  | succ n ih =>
    intro limb rows out hn hl h
    unfold lean_vm_zk.masks_full_rank_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.masks_full_rank_loop0_loop0.body at hcf
    have hl3 : limb < 3#usize := by scalar_tac
    simp only [hl3, ite_true] at hcf
    obtain ⟨v, hv, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨v1, hv1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨rows1, hrows1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨limb1, hlimb1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hll : limb1.val = limb.val + 1 := by have := add_eq_ok hlimb1; simpa using this
    have hlt : limb.val < 3 := by scalar_tac
    rw [slice_get_ok hv, Option.some.injEq] at hw
    subst hw
    have hv1' := limb_row_loop_ok _ limb hlt _ 0#usize _ v1 rfl hv1
    rw [ih limb1 rows1 out (by omega) (by omega) h, hll]
    unfold vals
    rw [push_eq_ok hrows1]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append, hv1']
    congr 1
    simp only [show (0#usize : Usize).val = 0 by simp, List.drop_zero, deref_val]
    conv_rhs => rw [List.drop_eq_getElem_cons (show limb.val < (limbRows v.val).length by simp [limbRows]; omega)]
    simp only [limbRows, List.getElem_ofFn]
    simp [alloc.vec.Vec.new]

theorem rows_loop_ok (weights : Slice (alloc.vec.Vec E)) :
    ∀ (n : Nat) (i : Usize) (rows out : alloc.vec.Vec (alloc.vec.Vec K)), weights.length - i.val = n →
      lean_vm_zk.masks_full_rank_loop0 weights rows i = .ok out →
      vals out = vals rows ++ (weights.val.drop i.val).flatMap (limbRows ·.val) := by
  intro n
  induction n with
  | zero =>
    intro i rows out hn h
    unfold lean_vm_zk.masks_full_rank_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.masks_full_rank_loop0.body at hcf
    have : ¬ i < Slice.len weights := by simp only [Slice.len]; scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    simp [show weights.val.length ≤ i.val by scalar_tac]
  | succ n ih =>
    intro i rows out hn h
    unfold lean_vm_zk.masks_full_rank_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.masks_full_rank_loop0.body at hcf
    have hi : i < Slice.len weights := by simp only [Slice.len]; scalar_tac
    simp only [hi, ite_true] at hcf
    obtain ⟨rows1, hrows1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hii : i1.val = i.val + 1 := by have := add_eq_ok hi1; simpa using this
    have hlt : i.val < weights.val.length := by scalar_tac
    have hw : weights.val[i.val]? = some weights.val[i.val] := List.getElem?_eq_getElem hlt
    rw [ih i1 rows1 out (by omega) h, limbs_loop_ok weights i _ hw _ 0#usize rows rows1 rfl (by simp) hrows1, hii]
    conv_rhs => rw [List.drop_eq_getElem_cons hlt, List.flatMap_cons]
    simp only [List.append_assoc, show (0#usize : Usize).val = 0 by simp, List.drop_zero]

/-! ## The pivot search -/

/-- Entry `(q, c)` of the rows, `0` outside. -/
def ent (L : List (List K)) (q c : Nat) : K := (L.getD q []).getD c 0

theorem first_nonzero_ok (rows : Slice (alloc.vec.Vec K)) (col : Usize) :
    ∀ (n : Nat) (r p : Usize), rows.length - r.val = n → r.val ≤ rows.length →
      lean_vm_zk.first_nonzero_loop rows col r = .ok p →
      r.val ≤ p.val ∧ p.val ≤ rows.length ∧ (∀ q, r.val ≤ q → q < p.val → ent (rows.val.map (·.val)) q col.val = 0) ∧
        (p.val < rows.length → ent (rows.val.map (·.val)) p.val col.val ≠ 0) := by
  intro n
  induction n with
  | zero =>
    intro r p hn hr h
    unfold lean_vm_zk.first_nonzero_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.first_nonzero_loop.body at hcf
    have : ¬ r < Slice.len rows := by simp only [Slice.len]; scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    exact ⟨le_rfl, hr, fun q h1 h2 ↦ by omega, fun h ↦ by omega⟩
  | succ n ih =>
    intro r p hn hr h
    unfold lean_vm_zk.first_nonzero_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.first_nonzero_loop.body at hcf
    have hlt : r < Slice.len rows := by simp only [Slice.len]; scalar_tac
    simp only [hlt, ite_true, verifier.field.K.ZERO, verifier.field.K.Insts.CoreCmpPartialEqK.eq, bind_ok] at hcf
    obtain ⟨v, hv, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨k, hk, hcf⟩ := bind_eq_ok'.mp hcf
    have he : ent (rows.val.map (·.val)) r.val col.val = k := by
      have := index_eq_ok hk 0
      simp only [ent, List.getD_eq_getElem?_getD, List.getElem?_map, slice_get_ok hv, Option.map_some,
        Option.getD_some] at this ⊢
      exact this
    by_cases hz : k = 0
    · simp only [hz, decide_true, ite_true] at hcf
      obtain ⟨r1, hr1, hcf⟩ := bind_eq_ok'.mp hcf
      simp only [Result.ok.injEq] at hcf
      subst hcf
      have hrr : r1.val = r.val + 1 := by have := add_eq_ok hr1; simpa using this
      obtain ⟨a, b, c, d⟩ := ih r1 p (by omega) (by scalar_tac) h
      refine ⟨by omega, b, fun q h1 h2 ↦ ?_, d⟩
      by_cases hq : q = r.val
      · rw [hq, he, hz]
      · exact c q (by omega) h2
    · simp only [hz, decide_false, Bool.false_eq_true, ite_false, Result.ok.injEq] at hcf
      subst hcf
      simp only [Result.ok.injEq] at h
      subst h
      exact ⟨le_rfl, by scalar_tac, fun q h1 h2 ↦ by omega, fun _ ↦ by rw [he]; exact hz⟩

/-! ## `add_row` -/

theorem slice_index_mut_ok {α : Type} {v : Slice α} {i : Usize} {x : α} {back : α → Slice α}
    (h : Slice.index_mut_usize v i = .ok (x, back)) : v.val[i.val]? = some x ∧ back = Slice.set v i := by
  unfold Slice.index_mut_usize at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok'.mp h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨slice_get_ok hy, rfl⟩

/-- `add_row` at column `c`: the columns before `c` done. -/
def part (f : K) (c : Nat) (row p : List K) : List K := row.mapIdx fun j x ↦ if j < c then x + f * p.getD j 0 else x

theorem part_step {f : K} {c : Nat} {row p : List K} (hc : c < row.length) :
    (part f c row p).set c (row[c] + f * p.getD c 0) = part f (c + 1) row p := by
  apply List.ext_getElem (by simp [part])
  intro j h1 h2
  simp only [part, List.getElem_set, List.getElem_mapIdx]
  split_ifs <;> first | rfl | omega | (subst_vars; rfl)

theorem part_getElem? {f : K} {c : Nat} {row p : List K} (hc : c < row.length) :
    (part f c row p)[c]? = some row[c] := by
  simp [part, hc]

theorem part_end {f : K} {c : Nat} {row p : List K} (hl : row.length = p.length) (hc : row.length ≤ c) :
    part f c row p = addRow f row p := by
  apply List.ext_getElem (by simp [part, addRow, hl])
  intro j h1 h2
  simp only [part, List.length_mapIdx] at h1
  simp [part, addRow, show j < c by omega, List.getD_eq_getElem?_getD, show j < p.length by omega]

theorem part_zero (f : K) (row p : List K) : part f 0 row p = row := by
  apply List.ext_getElem (by simp [part])
  intro j h1 h2; simp [part]

theorem set_self {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : l.set i a = l := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [List.getElem_set]
  split_ifs with hj
  · subst hj; exact Option.some.inj (h.symm.trans (List.getElem?_eq_getElem h2))
  · rfl

theorem add_row_loop_ok (r p : Usize) (f : K) (row0 prow : List K) (hrp : r ≠ p) (hl : row0.length = prow.length) :
    ∀ (n : Nat) (c : Usize) (rows out : Slice (alloc.vec.Vec K)), row0.length - c.val = n → c.val ≤ row0.length →
      (rows.val.map (·.val))[r.val]? = some (part f c.val row0 prow) → (rows.val.map (·.val))[p.val]? = some prow →
      lean_vm_zk.add_row_loop rows r p f c = .ok out →
      out.val.map (·.val) = (rows.val.map (·.val)).set r.val (addRow f row0 prow) := by
  intro n
  induction n with
  | zero =>
    intro c rows out hn hc hr hp h
    unfold lean_vm_zk.add_row_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.add_row_loop.body at hcf
    obtain ⟨v, hv, hcf⟩ := bind_eq_ok'.mp hcf
    have hv' : v.val = part f c.val row0 prow := by
      rw [List.getElem?_map, slice_get_ok hv] at hr; simpa using hr
    have hlen : v.val.length = row0.length := by rw [hv']; simp [part]
    have : ¬ c < alloc.vec.Vec.len v := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    rw [part_end hl (by omega)] at hr
    exact (set_self hr).symm
  | succ n ih =>
    intro c rows out hn hc hr hp h
    unfold lean_vm_zk.add_row_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.add_row_loop.body at hcf
    obtain ⟨v, hv, hcf⟩ := bind_eq_ok'.mp hcf
    have hv' : v.val = part f c.val row0 prow := by
      rw [List.getElem?_map, slice_get_ok hv] at hr; simpa using hr
    have hlen : v.val.length = row0.length := by rw [hv']; simp [part]
    have hc1 : c < alloc.vec.Vec.len v := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [hc1, ite_true] at hcf
    obtain ⟨v1, hv1, hcf⟩ := bind_eq_ok'.mp hcf
    have hv1' : v1.val = prow := by
      rw [List.getElem?_map, slice_get_ok hv1] at hp; simpa using hp
    have hc2 : c < alloc.vec.Vec.len v1 := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [hc2, ite_true, verifier.field.K.Insts.CoreOpsArithMulKK.mul,
      verifier.field.K.Insts.CoreOpsArithAddKK.add, bind_ok] at hcf
    obtain ⟨x, hx, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨k, hk, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨⟨v2, back⟩, hb, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨⟨u, back1⟩, hb1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨c1, hc1', hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    obtain ⟨hb', rfl⟩ := slice_index_mut_ok hb
    rw [slice_get_ok hv, Option.some.injEq] at hb'
    subst hb'
    obtain ⟨-, rfl⟩ := vec_index_mut_eq_ok hb1
    have hcc : c1.val = c.val + 1 := by have := add_eq_ok hc1'; simpa using this
    have hcl : c.val < row0.length := by scalar_tac
    have hx' : x = prow.getD c.val 0 := by rw [← hv1']; exact (index_eq_ok hx 0).symm
    have hk' : k = row0[c.val] := by
      have := index_eq_ok hk 0; rw [hv', List.getD_eq_getElem?_getD, part_getElem? hcl] at this
      rw [← this]; rfl
    have hrl : r.val < rows.val.length := by
      have := (List.getElem?_eq_some_iff.mp hr).1; simpa using this
    rw [ih c1 _ out (by omega) (by omega) ?_ ?_ h]
    · rw [Slice.set_val_eq, List.map_set, List.set_set]
    · rw [Slice.set_val_eq, List.map_set, List.getElem?_set_self (by simpa using hrl)]
      simp only [alloc.vec.Vec.set_val_eq, hv', hk', hx', hcc, part_step hcl]
    · have hne : r.val ≠ p.val := fun e ↦ hrp (UScalar.eq_of_val_eq e)
      rw [Slice.set_val_eq, List.map_set, List.getElem?_set_ne hne, hp]

/-! ## The elimination below the pivot -/

theorem take_drop_step {α : Type} (L : List α) (g : α → α) {r : Nat} (hr : r < L.length) :
    (L.set r (g L[r])).take (r + 1) ++ ((L.set r (g L[r])).drop (r + 1)).map g = L.take r ++ (L.drop r).map g := by
  have e : L.set r (g L[r]) = L.take r ++ g L[r] :: L.drop (r + 1) := by
    rw [List.set_eq_take_append_cons_drop]; simp [hr]
  have hl : (L.take r).length = r := by simp; omega
  have hcons : ∀ (A B : List α) (x : α), (A ++ x :: B).take (A.length + 1) = A ++ [x] ∧
      (A ++ x :: B).drop (A.length + 1) = B := by
    intro A B x; induction A <;> simp_all
  rw [e]
  obtain ⟨h1, h2⟩ := hcons (L.take r) (L.drop (r + 1)) (g L[r])
  rw [hl] at h1 h2
  rw [h1, h2]
  conv_rhs => rw [List.drop_eq_getElem_cons hr]
  simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append]

theorem elim_loop_ok (rank col : Usize) (inv : K) (P : List K) (m : Nat) (hP : P.length = m) :
    ∀ (n : Nat) (r : Usize) (rows out : alloc.vec.Vec (alloc.vec.Vec K)), rows.length - r.val = n →
      rank.val < r.val → (vals rows)[rank.val]? = some P → (∀ l ∈ vals rows, l.length = m) →
      lean_vm_zk.masks_full_rank_loop1_loop0 rows rank col inv r = .ok out →
      vals out = (vals rows).take r.val ++ ((vals rows).drop r.val).map (stepRow col.val inv P) := by
  intro n
  induction n with
  | zero =>
    intro r rows out hn hr hP' hm h
    unfold lean_vm_zk.masks_full_rank_loop1_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.masks_full_rank_loop1_loop0.body at hcf
    have : ¬ r < alloc.vec.Vec.len rows := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    have : (vals rows).length ≤ r.val := by simp [vals]; scalar_tac
    rw [List.take_of_length_le this, List.drop_eq_nil_of_le this]; simp
  | succ n ih =>
    intro r rows out hn hr hP' hm h
    unfold lean_vm_zk.masks_full_rank_loop1_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.masks_full_rank_loop1_loop0.body at hcf
    have hlt : r < alloc.vec.Vec.len rows := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [hlt, ite_true, verifier.field.K.Insts.CoreOpsArithMulKK.mul, bind_ok] at hcf
    obtain ⟨v, hv, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨k, hk, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨⟨sl, back⟩, hsl, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Std.lift, alloc.vec.Vec.deref_mut, Result.ok.injEq, Prod.mk.injEq] at hsl
    obtain ⟨rfl, rfl⟩ := hsl
    obtain ⟨s1, hs1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨r1, hr1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hrr : r1.val = r.val + 1 := by have := add_eq_ok hr1; simpa using this
    have hrl : r.val < (vals rows).length := by simp [vals]; scalar_tac
    have hv' : (vals rows)[r.val] = v.val := by
      rw [alloc.vec.Vec.index_slice_index] at hv
      have := (List.getElem?_eq_some_iff.mp (index_usize_eq_ok hv)).2
      simp [vals, this]
    have hk' : k = v.val.getD col.val 0 := (index_eq_ok hk 0).symm
    have hrk : r ≠ rank := fun e ↦ by subst e; omega
    have hRl : v.val.length = P.length := by rw [hP, ← hv']; exact hm _ (List.getElem_mem hrl)
    have hs := add_row_loop_ok r rank (k * inv) v.val P hrk hRl _ 0#usize rows.slice s1 rfl (by simp)
      (by show (vals rows)[r.val]? = _
          rw [show (0#usize : Usize).val = 0 by simp, part_zero, ← hv']; exact List.getElem?_eq_getElem hrl)
      hP' hs1
    have hstep : addRow (k * inv) v.val P = stepRow col.val inv P (vals rows)[r.val] := by
      rw [hv', hk']; rfl
    have hvals : vals { slice := s1 } = (vals rows).set r.val (stepRow col.val inv P (vals rows)[r.val]) := by
      show s1.val.map (·.val) = _; rw [hs, ← hstep]; rfl
    have hlen : ({ slice := s1 } : alloc.vec.Vec (alloc.vec.Vec K)).length = rows.length := by
      have := congrArg List.length hvals; simpa [vals] using this
    rw [ih r1 _ out (by rw [hlen]; omega) (by omega) ?_ ?_ h, hvals, hrr,
      take_drop_step _ _ hrl]
    · rw [hvals, List.getElem?_set_ne (by omega), hP']
    · rw [hvals]
      intro l hl
      rcases List.mem_or_eq_of_mem_set hl with hl | rfl
      · exact hm l hl
      · simp [stepRow, addRow, hP, hm _ (List.getElem_mem hrl)]

/-! ## The invariant -/

theorem getD_mem_drop {L : List (List K)} {k q : Nat} (hk : k ≤ q) (hq : q < L.length) : L.getD q [] ∈ L.drop k := by
  rw [List.getD_eq_getElem _ _ hq, List.mem_iff_getElem]
  exact ⟨q - k, by simp; omega, by simp [show k + (q - k) = q by omega]⟩

theorem mem_drop_iff {L : List (List K)} {k : Nat} {l : List K} :
    l ∈ L.drop k ↔ ∃ q, k ≤ q ∧ q < L.length ∧ L.getD q [] = l := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    simp only [List.length_drop] at hi
    exact ⟨k + i, by omega, by omega, by rw [List.getD_eq_getElem _ _ (show k + i < L.length by omega), List.getElem_drop]⟩
  · rintro ⟨q, h1, h2, rfl⟩; exact getD_mem_drop h1 h2

theorem spanL_congr {m : Nat} {A B : List (List K)} (h : ∀ l, l ∈ A ↔ l ∈ B) : spanL m A = spanL m B := by
  unfold spanL; congr 1; ext v; simp [h]

/-- Rows `i` and `j` swapped. -/
def swapL (L : List (List K)) (i j : Nat) : List (List K) := (L.set i (L.getD j [])).set j (L.getD i [])

theorem swapL_length (L : List (List K)) (i j : Nat) : (swapL L i j).length = L.length := by simp [swapL]

theorem swapL_getD {L : List (List K)} {i j q : Nat} (hi : i < L.length) (hj : j < L.length) :
    (swapL L i j).getD q [] = L.getD (if q = j then i else if q = i then j else q) [] := by
  by_cases hqj : q = j
  · subst hqj; simp [swapL, List.getD_eq_getElem?_getD, hi, hj]
  · by_cases hqi : q = i
    · subst hqi; simp [swapL, List.getD_eq_getElem?_getD, hi, hj, hqj, Ne.symm hqj]
    · simp [swapL, List.getD_eq_getElem?_getD, hqj, hqi, Ne.symm hqj, Ne.symm hqi]

/-- **The elimination's invariant**: rows of length `m`, those from `rank` on zero before `col`, and
`rank(L0) = rank + rank(rows rank..)`. -/
def Inv (m : Nat) (L0 L : List (List K)) (rank col : Nat) : Prop :=
  (∀ l ∈ L, l.length = m) ∧ rank ≤ L.length ∧ (∀ q c, rank ≤ q → c < col → ent L q c = 0) ∧
    finrank K (spanL m L0) = rank + finrank K (spanL m (L.drop rank))

theorem ent_eq_toV {m : Nat} (L : List (List K)) (q : Nat) (c : Fin m) : ent L q c = toV m (L.getD q []) c := rfl

theorem inv_skip {m : Nat} {L0 L : List (List K)} {rank col : Nat} (h : Inv m L0 L rank col)
    (hz : ∀ q, rank ≤ q → q < L.length → ent L q col = 0) : Inv m L0 L rank (col + 1) := by
  refine ⟨h.1, h.2.1, fun q c hq hc ↦ ?_, h.2.2.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
  · exact h.2.2.1 q c hq hc
  · by_cases hn : q < L.length
    · exact hz q hq hn
    · simp [ent, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : L.length ≤ q)]

theorem inv_end {m : Nat} {L0 L : List (List K)} {rank col : Nat} (h : Inv m L0 L rank col) (hc : m ≤ col) :
    finrank K (spanL m L0) = rank := by
  rw [h.2.2.2, spanL_zero, add_zero]
  intro l hl c
  obtain ⟨q, h1, h2, rfl⟩ := mem_drop_iff.mp hl
  rw [← ent_eq_toV]
  exact h.2.2.1 q c h1 (by omega)

theorem inv_pivot {m : Nat} {L0 L : List (List K)} {rank col pivot : Nat} (h : Inv m L0 L rank col)
    (hcol : col < m) (hp1 : rank ≤ pivot) (hp2 : pivot < L.length) (hnz : ent L pivot col ≠ 0) :
    Inv m L0 ((swapL L rank pivot).take (rank + 1) ++ ((swapL L rank pivot).drop (rank + 1)).map
      (stepRow col (ent (swapL L rank pivot) rank col)⁻¹ ((swapL L rank pivot).getD rank []))) (rank + 1) (col + 1) := by
  obtain ⟨hm, hr, hz, hf⟩ := h
  set L1 := swapL L rank pivot with hL1
  have hn1 : L1.length = L.length := swapL_length _ _ _
  have hg1 : ∀ q, L1.getD q [] = L.getD (if q = pivot then rank else if q = rank then pivot else q) [] :=
    fun q ↦ swapL_getD (by omega) hp2
  have hP : L1.getD rank [] = L.getD pivot [] := by rw [hg1]; split_ifs <;> simp_all
  have hmem : ∀ q, q < L.length → (L.getD q []).length = m := fun q hq ↦ hm _ (by
    rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)
  have hm1 : ∀ q, q < L1.length → (L1.getD q []).length = m := fun q hq ↦ by
    rw [hg1]; apply hmem; split_ifs <;> omega
  have hz1 : ∀ q c, rank ≤ q → c < col → ent L1 q c = 0 := fun q c hq hc ↦ by
    unfold ent; rw [hg1]; exact hz _ c (by split_ifs <;> omega) hc
  set P := L1.getD rank [] with hPdef
  have hPl : P.length = m := hm1 rank (by omega)
  have hPc : ent L1 rank col = ent L pivot col := by
    show P.getD col 0 = (L.getD pivot []).getD col 0; rw [hP]
  set g := stepRow col (ent L1 rank col)⁻¹ P with hg
  -- the stepped rows
  have hgent : ∀ l, l.length = m → ∀ c, c < m → (g l).getD c 0 = l.getD c 0 + l.getD col 0 * (ent L1 rank col)⁻¹ * P.getD c 0 := by
    intro l hl c hc
    have := congrFun (toV_stepRow (col := col) (inv := (ent L1 rank col)⁻¹) hPl hl) ⟨c, hc⟩
    simp only [toV, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [hg, this, mul_assoc]
  have hglen : ∀ l, l.length = m → (g l).length = m := fun l hl ↦ by simp [hg, stepRow, addRow, hl, hPl]
  have hgz : ∀ l ∈ (L1.drop (rank + 1)).map g, ∀ c, c < col + 1 → l.getD c 0 = 0 := by
    intro l hl c hc
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨q, hq1, hq2, rfl⟩ := mem_drop_iff.mp hl'
    rw [hgent _ (hm1 q hq2) c (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
    · have a : (L1.getD q []).getD c 0 = 0 := hz1 q c (by omega) hc
      have b : P.getD c 0 = 0 := hz1 rank c le_rfl hc
      rw [a, b]; ring
    · have : P.getD c 0 = ent L1 rank c := rfl
      rw [this, mul_assoc, inv_mul_cancel₀ (by rw [hPc]; exact hnz), mul_one]
      exact K_add_self _
  have hdrop : (L1.take (rank + 1) ++ (L1.drop (rank + 1)).map g).drop (rank + 1) = (L1.drop (rank + 1)).map g := by
    rw [List.drop_append_of_le_length (by simp; omega)]; simp
  refine ⟨?_, by simp; omega, ?_, ?_⟩
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hl
      simp only [List.length_take] at hq
      have := hm1 q (by omega)
      rw [List.getElem_take, ← List.getD_eq_getElem _ []]; exact this
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      obtain ⟨q, -, hq2, rfl⟩ := mem_drop_iff.mp hl'
      exact hglen _ (hm1 q hq2)
  · intro q c hq hc
    by_cases hn : q < (L1.take (rank + 1) ++ (L1.drop (rank + 1)).map g).length
    · have := getD_mem_drop hq hn
      rw [hdrop] at this
      exact hgz _ this c hc
    · rw [ent, List.getD_eq_default (L1.take (rank + 1) ++ (L1.drop (rank + 1)).map g) [] (by omega)]; simp
  · rw [hdrop, hf]
    have e1 : spanL m (L.drop rank) = spanL m (P :: L1.drop (rank + 1)) := by
      apply spanL_congr
      intro l
      rw [mem_drop_iff, List.mem_cons, mem_drop_iff, hn1]
      constructor
      · rintro ⟨q, h1, h2, rfl⟩
        by_cases hq : q = pivot
        · left; rw [hq, ← hP]
        · right
          refine ⟨if q = rank then pivot else q, by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
          rw [hg1]; split_ifs <;> simp_all
      · rintro (rfl | ⟨q, h1, h2, rfl⟩)
        · exact ⟨pivot, hp1, hp2, hP.symm⟩
        · rw [hg1]; exact ⟨_, by split_ifs <;> omega, by split_ifs <;> omega, rfl⟩
    rw [e1, ← span_cons_map P _ g (fun l hl ↦ ?_)]
    · rw [finrank_cons ⟨col, hcol⟩ P _ ?_ ?_]
      · ring
      · show ent L1 rank col ≠ 0; rw [hPc]; exact hnz
      · intro l hl
        exact hgz l hl col (by omega)
    · obtain ⟨q, -, hq2, rfl⟩ := mem_drop_iff.mp hl
      exact ⟨_, toV_stepRow hPl (hm1 q hq2)⟩

/-! ## The main loop -/

theorem swapL_self {L : List (List K)} {i : Nat} (hi : i < L.length) : swapL L i i = L := by
  have h : L[i]? = some (L.getD i []) := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem?_eq_getElem hi
  rw [swapL, set_self h, set_self h]

/-- The swap of rows `rank` and `pivot` (`pivot != rank`), through `take` and `replace`. -/
theorem swap_ok {rows rows1 : alloc.vec.Vec (alloc.vec.Vec K)} {rank pivot : Usize}
    (hne : pivot ≠ rank)
    (h : (do
      let (v, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec K)) rows pivot
      let (top, v1) ← core.mem.take (lean_vm_zk.alloc.vec.Vec.Insts.CoreDefaultDefault K) v
      let rows2 := index_mut_back v1
      let (v2, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec K)) rows2 rank
      let (v3, v4) := core.mem.replace v2 top
      let rows3 := index_mut_back1 v4
      let (_, index_mut_back2) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec K)) rows3 pivot
      ok (index_mut_back2 v3) : Result _) = .ok rows1) :
    vals rows1 = swapL (vals rows) rank.val pivot.val := by
  obtain ⟨⟨v, back⟩, h1, h⟩ := bind_eq_ok'.mp h
  obtain ⟨hv, rfl⟩ := vec_index_mut_eq_ok h1
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at h
  obtain ⟨⟨v2, back1⟩, h2, h⟩ := bind_eq_ok'.mp h
  obtain ⟨hv2, rfl⟩ := vec_index_mut_eq_ok h2
  obtain ⟨⟨u, back2⟩, h3, h⟩ := bind_eq_ok'.mp h
  obtain ⟨-, rfl⟩ := vec_index_mut_eq_ok h3
  have h' : (ok (((rows.set pivot (alloc.vec.Vec.new K)).set rank v).set pivot v2) : Result _) = ok rows1 := h
  simp only [Result.ok.injEq] at h'
  subst h'
  have hne' : pivot.val ≠ rank.val := fun e ↦ hne (UScalar.eq_of_val_eq e)
  simp [Ne.symm hne'] at hv2
  have gp : (vals rows).getD pivot.val [] = v.val := by simp [vals, List.getD_eq_getElem?_getD, hv]
  have gr : (vals rows).getD rank.val [] = v2.val := by simp [vals, List.getD_eq_getElem?_getD, hv2]
  rw [swapL, gp, gr]
  simp only [vals, alloc.vec.Vec.set_val_eq, List.map_set]
  rw [List.set_comm _ _ hne']
  simp [alloc.vec.Vec.new]

theorem main_loop_ok (m : Nat) (nc : Usize) (hnc : nc.val = m) (L0 : List (List K)) :
    ∀ (k : Nat) (rows : alloc.vec.Vec (alloc.vec.Vec K)) (rank col : Usize) out, m - col.val = k →
      Inv m L0 (vals rows) rank.val col.val → lean_vm_zk.masks_full_rank_loop1 rows nc rank col = .ok out →
      finrank K (spanL m L0) = out.2.val ∧ (vals out.1).length = (vals rows).length := by
  intro k
  induction k with
  | zero =>
    intro rows rank col out hk hI h
    unfold lean_vm_zk.masks_full_rank_loop1 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.masks_full_rank_loop1.body at hcf
    have : ¬ col < nc := by scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    exact ⟨inv_end hI (by omega), rfl⟩
  | succ k ih =>
    intro rows rank col out hk hI h
    unfold lean_vm_zk.masks_full_rank_loop1 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold lean_vm_zk.masks_full_rank_loop1.body at hcf
    have hc : col < nc := by scalar_tac
    have hcm : col.val < m := by scalar_tac
    simp only [hc, ite_true] at hcf
    obtain ⟨pivot, hpiv, hcf⟩ := bind_eq_ok'.mp hcf
    have hrl : rank.val ≤ (vals rows).length := hI.2.1
    have hlen : (alloc.vec.Vec.deref rows).length = (vals rows).length := by simp [vals]
    obtain ⟨hp1, hp2, hpz, hpnz⟩ := first_nonzero_ok _ col _ rank pivot rfl (by rw [hlen]; exact hrl) hpiv
    simp only [deref_val] at hpz hpnz hp2
    change ∀ q, _ → _ → ent (vals rows) q col.val = 0 at hpz
    change _ → ent (vals rows) pivot.val col.val ≠ 0 at hpnz
    rw [hlen] at hp2
    by_cases hpl : pivot < alloc.vec.Vec.len rows
    · have hpl' : pivot.val < (vals rows).length := by simp [vals]; scalar_tac
      simp only [hpl, ite_true] at hcf
      obtain ⟨rows1, hrows1, hcf⟩ := bind_eq_ok'.mp hcf
      have hsw : vals rows1 = swapL (vals rows) rank.val pivot.val := by
        by_cases hpr : pivot = rank
        · simp only [hpr, bne_self_eq_false, Bool.false_eq_true, ite_false, Result.ok.injEq] at hrows1
          subst hrows1 hpr
          exact (swapL_self hpl').symm
        · simp only [bne_iff_ne, ne_eq, hpr, not_false_eq_true, ite_true] at hrows1
          exact swap_ok hpr hrows1
      obtain ⟨v, hv, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨kk, hkk, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨inv, hinv, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨r, hr, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨rows2, hrows2, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨rank1, hrank1, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨col1, hcol1, hcf⟩ := bind_eq_ok'.mp hcf
      simp only [Result.ok.injEq] at hcf
      subst hcf
      simp only [verifier.field.K.inv, Result.ok.injEq] at hinv
      subst hinv
      have hrr : r.val = rank.val + 1 := by have := add_eq_ok hr; simpa using this
      have hrk : rank1.val = rank.val + 1 := by have := add_eq_ok hrank1; simpa using this
      have hcc : col1.val = col.val + 1 := by have := add_eq_ok hcol1; simpa using this
      have hrl' : rank.val < (vals rows).length := by omega
      have hL1 : (vals rows1).getD rank.val [] = v.val := by
        rw [alloc.vec.Vec.index_slice_index] at hv
        simp [vals, List.getD_eq_getElem?_getD, index_usize_eq_ok hv]
      have hkk' : kk = ent (vals rows1) rank.val col.val := by
        rw [ent, hL1]; exact (index_eq_ok hkk 0).symm
      have hI1 := hI
      obtain ⟨hm, -, -, -⟩ := hI1
      have hm1 : ∀ l ∈ vals rows1, l.length = m := by
        intro l hl
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hl
        rw [← List.getD_eq_getElem _ []]
        simp only [hsw, swapL_length] at hq
        rw [hsw, swapL_getD hrl' hpl']
        exact hm _ (by rw [List.getD_eq_getElem _ _ (by split_ifs <;> omega)]; exact List.getElem_mem _)
      have hel := elim_loop_ok rank col kk⁻¹ v.val m (by rw [← hL1]; exact hm1 _ (by
          rw [List.getD_eq_getElem _ _ (by rw [hsw, swapL_length]; exact hrl')]; exact List.getElem_mem _))
        _ r rows1 rows2 rfl (by omega)
        (by rw [← hL1, List.getD_eq_getElem _ _ (by rw [hsw, swapL_length]; exact hrl')]
            exact List.getElem?_eq_getElem _) hm1 hrows2
      have hI2 : Inv m L0 (vals rows2) rank1.val col1.val := by
        rw [hel, hrr, hrk, hcc, hkk', ← hL1, hsw]
        exact inv_pivot hI hcm hp1 hpl' (hpnz (by omega))
      obtain ⟨hf, hl⟩ := ih rows2 rank1 col1 out (by omega) hI2 h
      refine ⟨hf, ?_⟩
      rw [hl, hel, hsw]
      simp [swapL_length]; omega
    · simp only [hpl, ite_false] at hcf
      obtain ⟨col1, hcol1, hcf⟩ := bind_eq_ok'.mp hcf
      simp only [Result.ok.injEq] at hcf
      subst hcf
      have hcc : col1.val = col.val + 1 := by have := add_eq_ok hcol1; simpa using this
      have hpn : (vals rows).length ≤ pivot.val := by simp [vals]; scalar_tac
      have hI2 : Inv m L0 (vals rows) rank.val col1.val := by
        rw [hcc]; exact inv_skip hI fun q hq1 hq2 ↦ hpz q hq1 (by omega)
      exact ih rows rank col1 out (by omega) hI2 h

/-! ## `masks_full_rank` -/

/-- The weights as Lemma E's `c`: weight `k`'s entry `j`. -/
def weightsFn (weights : Slice (alloc.vec.Vec E)) : Fin weights.length → Nat → E :=
  fun k j ↦ (weights.val[k]'(by simp)).val.getD j 0

theorem span_rows {m : Nat} (weights : Slice (alloc.vec.Vec E)) (hm : ∀ w ∈ weights.val, w.val.length = m) :
    Submodule.span K (Set.range (maskMatrix m (weightsFn weights) 0).row) =
      spanL m (weights.val.flatMap (limbRows ·.val)) := by
  have key : ∀ (w : alloc.vec.Vec E) (l : Fin 3), w.val.length = m →
      toV m (w.val.map (E.limb · l)) = fun j : Fin m ↦ (w.val.getD j.val 0).limb l := by
    intro w l hw; funext j
    simp [toV, List.getD_eq_getElem?_getD, hw, j.2]
  unfold spanL; congr 1; ext v
  rw [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k, l⟩, rfl⟩
    refine ⟨_, List.mem_flatMap.mpr ⟨_, List.getElem_mem k.2, List.mem_ofFn.mpr ⟨l, rfl⟩⟩, ?_⟩
    rw [key _ _ (hm _ (List.getElem_mem _))]; funext j; simp [Matrix.row, maskMatrix, weightsFn]
  · rintro ⟨_, hl, rfl⟩
    obtain ⟨w, hw, hl⟩ := List.mem_flatMap.mp hl
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
    refine ⟨(⟨k, by simpa [Slice.length] using hk⟩, l), ?_⟩
    rw [key _ _ (hm _ hw)]; funext j; simp [Matrix.row, maskMatrix, weightsFn]

/-- **`masks_full_rank` is Lemma E's rank condition**: on `r` weights of length `m`, it returns
`true` exactly when `(maskMatrix m c 0).rank = 3r`. -/
theorem masks_full_rank_refines {weights : Slice (alloc.vec.Vec E)} {b : Bool} {m : Nat}
    (hm : ∀ w ∈ weights.val, w.val.length = m) (h : lean_vm_zk.masks_full_rank weights = .ok b) :
    b = true ↔ (maskMatrix m (weightsFn weights) 0).rank = 3 * weights.length := by
  unfold lean_vm_zk.masks_full_rank at h
  obtain ⟨rows, hrows, h⟩ := bind_eq_ok'.mp h
  have hL0 := rows_loop_ok weights _ 0#usize _ rows rfl hrows
  simp only [show (0#usize : Usize).val = 0 by simp, List.drop_zero] at hL0
  rw [show vals (alloc.vec.Vec.new (alloc.vec.Vec K)) = [] by simp [vals, alloc.vec.Vec.new], List.nil_append] at hL0
  have hn : (vals rows).length = 3 * weights.length := by
    rw [hL0, List.length_flatMap]; simp [limbRows, Slice.length]; ring
  simp only [core.slice.Slice.is_empty, bind_ok] at h
  by_cases he : weights.val = []
  · have h0 : weights.length = 0 := by simp [Slice.length, he]
    have hr0 : (maskMatrix m (weightsFn weights) 0).rank = 0 :=
      Nat.le_zero.mp ((Matrix.rank_le_card_height _).trans (by simp [h0]))
    rw [hr0, h0]
    simp only [h0, decide_true, ite_true, bind_ok] at h
    obtain ⟨⟨rows1, rk⟩, hout, h⟩ := bind_eq_ok'.mp h
    have h' : (ok (decide (rk = alloc.vec.Vec.len rows1)) : Result Bool) = ok b := h
    simp only [Result.ok.injEq] at h'
    subst h'
    have hI : Inv 0 [] (vals rows) (0#usize : Usize).val (0#usize : Usize).val := by
      refine ⟨fun l hl ↦ ?_, by simp, fun q c _ hc ↦ by simp at hc, by simp [spanL_zero]⟩
      rw [hL0, he] at hl; simp at hl
    obtain ⟨hf, hl⟩ := main_loop_ok 0 0#usize (by simp) [] _ rows _ _ _ rfl hI hout
    rw [spanL_zero _ (by simp)] at hf
    have : rows1.val.length = 0 := by
      rw [show rows1.val.length = (vals rows1).length by simp [vals], hl, hn, h0]
    rw [decide_eq_true_iff]
    refine ⟨fun _ ↦ by simp, fun _ ↦ UScalar.eq_of_val_eq ?_⟩
    simp only [alloc.vec.Vec.len]
    rw [← hf]; simp [this]
  · have hw0 : 0 < weights.val.length := List.length_pos_iff.mpr he
    have hl0 : weights.length ≠ 0 := by simp [Slice.length]; omega
    simp only [hl0, decide_false, Bool.false_eq_true, ite_false] at h
    obtain ⟨nc, hnc, h⟩ := bind_eq_ok'.mp h
    obtain ⟨w0, hw0', hnc⟩ := bind_eq_ok'.mp hnc
    simp only [Result.ok.injEq] at hnc
    subst hnc
    have hncm : (alloc.vec.Vec.len w0).val = m := by
      simp only [alloc.vec.Vec.len]; exact hm _ (List.mem_of_getElem? (slice_get_ok hw0'))
    obtain ⟨⟨rows1, rk⟩, hout, h⟩ := bind_eq_ok'.mp h
    have h' : (ok (decide (rk = alloc.vec.Vec.len rows1)) : Result Bool) = ok b := h
    simp only [Result.ok.injEq] at h'
    subst h'
    have hI : Inv m (vals rows) (vals rows) (0#usize : Usize).val (0#usize : Usize).val := by
      refine ⟨fun l hl ↦ ?_, by simp, fun q c _ hc ↦ by simp at hc,
        by have e : (0#usize : Usize).val = 0 := by simp
           rw [e, zero_add, List.drop_zero]⟩
      rw [hL0] at hl
      obtain ⟨w, hw, hl⟩ := List.mem_flatMap.mp hl
      obtain ⟨l3, rfl⟩ := List.mem_ofFn.mp hl
      simp [hm w hw]
    obtain ⟨hf, hl⟩ := main_loop_ok m _ hncm _ _ rows _ _ _ rfl hI hout
    rw [Matrix.rank_eq_finrank_span_row, span_rows weights hm, ← hL0, hf, ← hn, ← hl, decide_eq_true_iff]
    constructor
    · intro e; rw [e]; simp [vals, alloc.vec.Vec.len]
    · intro e; apply UScalar.eq_of_val_eq; simpa [vals, alloc.vec.Vec.len] using e

end ZkMode.Extracted
