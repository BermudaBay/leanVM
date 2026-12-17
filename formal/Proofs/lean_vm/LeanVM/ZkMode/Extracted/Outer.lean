module

public import LeanVM.ZkMode.Extracted.Spartan

/-!
# The extracted `outer.rs` refines the model

`KeyShape`'s layout is `Rec.entries` and `Run.keysAt` (`keys_at_refines`, `entries_refines`), and
`row_claim`, when it returns, returns the row claim of the model: its weight on entry `e` is
`Run.rowEntry e` and its value `Run.rowValue` (`row_claim_refines`), for the `Run` whose record is
the recorder's rows as affine forms in the padded scalars (`affOf`), pulled back by `Rec.pull`.
-/

@[expose] public section

namespace ZkMode.Extracted

open Aeneas Aeneas.Std Result LeanVM.Parameters verifier Finset

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

theorem dite_pos' {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    dite c a b = a h := by simp [h]

theorem dite_neg' {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    dite c a b = b h := by simp [h]

/-! ## The pull-back is linear -/

abbrev PState := (Nat → E) × (Rec.Var → E) × E

theorem bump_apply (w : Nat → E) (x : E) (a : Nat × E) (j : Nat) :
    Rec.bump w x a j = w j + if j = a.1 then x * a.2 else 0 := by
  by_cases h : j = a.1 <;> simp [Rec.bump, h]

theorem pstep_add (nodes : List Rec.Node) (i : Nat) (a b : PState) :
    pstep nodes i (a + b) = pstep nodes i a + pstep nodes i b := by
  rcases a with ⟨w, k, c⟩; rcases b with ⟨w', k', c'⟩
  simp only [pstep]
  rcases nodes[i]? with _ | ⟨v, d⟩ | ⟨d, a, _ | b⟩ <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (try funext j) <;>
    simp [Function.update_apply, bump_apply] <;> (try split_ifs) <;> ring

theorem pstep_smul (nodes : List Rec.Node) (i : Nat) (s : E) (a : PState) :
    pstep nodes i (s • a) = s • pstep nodes i a := by
  rcases a with ⟨w, k, c⟩
  simp only [Prod.smul_mk, pstep]
  rcases nodes[i]? with _ | ⟨v, d⟩ | ⟨d, a, _ | b⟩ <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (try funext j) <;>
    simp [Function.update_apply, bump_apply] <;> (try split_ifs) <;> ring

theorem pull_add (nodes : List Rec.Node) (n : Nat) :
    ∀ a b : PState, Rec.pull nodes n (a + b) = Rec.pull nodes n a + Rec.pull nodes n b := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro a b; rw [pull_succ, pull_succ, pull_succ, pstep_add, ih]

theorem pull_smul (nodes : List Rec.Node) (n : Nat) (s : E) :
    ∀ a : PState, Rec.pull nodes n (s • a) = s • Rec.pull nodes n a := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro a; rw [pull_succ, pull_succ, pstep_smul, ih]

/-! ## The record's rows as affine forms in the padded scalars -/

/-- Padded scalar `i`'s variable: the hidden scalars', then the auxiliary values'. -/
def varOf (H i : Nat) : Rec.Var := if i < H then .hidden i else .aux (i - H)

/-- A variable among `H` hidden scalars and `A` auxiliary values. -/
def InRange (H A : Nat) : Rec.Var → Prop
  | .hidden i => i < H
  | .aux j => j < A

/-- **The key nodes carry the sent values**: each key node's constant is its variable's sent value
`s v` (`read_hidden`, `set_aux_sent`), its variable in range. -/
def SentBy (nodes : List Rec.Node) (H A : Nat) (s : Rec.Var → E) : Prop :=
  ∀ (n : Nat) v c, nodes[n]? = some (Rec.Node.var v c) → c = s v ∧ InRange H A v

/-- A node without its sent value. -/
def zeroVar : Rec.Node → Rec.Node
  | .var v _ => .var v 0
  | n => n

/-- `Σ_v s(v) k(v)` over the padded scalars' variables. -/
def phi (H A : Nat) (s k : Rec.Var → E) : E := ∑ i ∈ range (H + A), s (varOf H i) * k (varOf H i)

theorem varOf_inj {H A : Nat} {v : Rec.Var} (hv : InRange H A v) :
    ∃ i0 < H + A, varOf H i0 = v ∧ ∀ i, varOf H i = v → i = i0 := by
  unfold varOf
  rcases v with i | j <;> simp only [InRange] at hv
  · refine ⟨i, by omega, by simp [hv], fun i' h ↦ ?_⟩
    split_ifs at h; simp_all
  · refine ⟨H + j, by omega, by simp, fun i' h ↦ ?_⟩
    split_ifs at h; simp at h; omega

theorem phi_update {H A : Nat} {s k : Rec.Var → E} {v : Rec.Var} (hv : InRange H A v) (x : E) :
    phi H A s (Function.update k v (k v + x)) = phi H A s k + s v * x := by
  obtain ⟨i0, hi0, hv0, hu⟩ := varOf_inj hv
  have e : ∀ i, s (varOf H i) * Function.update k v (k v + x) (varOf H i) =
      s (varOf H i) * k (varOf H i) + if i = i0 then s v * x else 0 := by
    intro i
    by_cases h : varOf H i = v
    · rw [← h]; simp [hu i h]; ring
    · have hne : i ≠ i0 := fun h' ↦ h (h' ▸ hv0)
      simp [hne, h]
  unfold phi
  rw [sum_congr rfl (fun i _ ↦ e i), sum_add_distrib, sum_ite_eq']
  simp [hi0]

theorem pstep_split {nodes : List Rec.Node} {H A : Nat} {s : Rec.Var → E} (hs : SentBy nodes H A s)
    (n : Nat) (st st' : PState) (h1 : st.1 = st'.1) (h2 : st.2.1 = st'.2.1) :
    (pstep nodes n st).1 = (pstep (nodes.map zeroVar) n st').1 ∧
      (pstep nodes n st).2.1 = (pstep (nodes.map zeroVar) n st').2.1 ∧
      (pstep nodes n st).2.2 - phi H A s (pstep nodes n st).2.1 - (pstep (nodes.map zeroVar) n st').2.2 =
        st.2.2 - phi H A s st.2.1 - st'.2.2 := by
  rcases st with ⟨w, k, c⟩; rcases st' with ⟨w', k', c'⟩
  simp only at h1 h2; subst h1 h2
  simp only [pstep, List.getElem?_map]
  rcases h : nodes[n]? with _ | ⟨v, d⟩ | ⟨d, a, b⟩
  · simp
  · obtain ⟨rfl, hv⟩ := hs n v d h
    simp only [Option.map_some, zeroVar, phi_update hv, true_and]
    ring
  · simp only [Option.map_some, zeroVar, true_and]
    ring

theorem pull_split {nodes : List Rec.Node} {H A : Nat} {s : Rec.Var → E} (hs : SentBy nodes H A s)
    (n : Nat) : ∀ st st' : PState, st.1 = st'.1 → st.2.1 = st'.2.1 →
      (Rec.pull nodes n st).2.1 = (Rec.pull (nodes.map zeroVar) n st').2.1 ∧
      (Rec.pull nodes n st).2.2 - phi H A s (Rec.pull nodes n st).2.1 -
          (Rec.pull (nodes.map zeroVar) n st').2.2 = st.2.2 - phi H A s st.2.1 - st'.2.2 := by
  induction n with
  | zero => intro st st' _ h2; exact ⟨h2, rfl⟩
  | succ n ih =>
    intro st st' h1 h2
    obtain ⟨e1, e2, e3⟩ := pstep_split hs n st st' h1 h2
    rw [pull_succ, pull_succ, ← e3]
    exact ih _ _ e1 e2

/-- The node `j` with weight one. -/
def unit (j : Nat) : PState := (Pi.single j 1, 0, 0)

/-- A row side's pull-back: a constant's value, a node's key weights and constant. -/
def sideVal (nodes : List Rec.Node) : Rec.Sym → (Rec.Var → E) × E
  | .const v => (0, v)
  | .node j => ((Rec.pull nodes nodes.length (unit j)).2.1, (Rec.pull nodes nodes.length (unit j)).2.2)

/-- **A row side as an affine form** in `p` padded scalars: its pull-back without the sent values,
its key weights. -/
def affOf (nodes : List Rec.Node) (H p : Nat) : Rec.Sym → Affine p
  | .const v => (v, 0)
  | .node j => ((Rec.pull (nodes.map zeroVar) nodes.length (unit j)).2.2,
      fun i ↦ (Rec.pull nodes nodes.length (unit j)).2.1 (varOf H i))

theorem affOf_coef (nodes : List Rec.Node) (H p : Nat) (x : Rec.Sym) (i : Fin p) :
    (affOf nodes H p x).2 i = (sideVal nodes x).1 (varOf H i) := by
  cases x <;> rfl

/-- **At the sent values, a side's affine form is its pull-back's constant.** -/
theorem affOf_eval {nodes : List Rec.Node} {H A : Nat} {s : Rec.Var → E} (hs : SentBy nodes H A s)
    (x : Rec.Sym) : (affOf nodes H (H + A) x).eval (fun i ↦ s (varOf H i)) = (sideVal nodes x).2 := by
  cases x with
  | const v => simp [affOf, sideVal, Affine.eval]
  | node j =>
    have := (pull_split hs nodes.length (unit j) (unit j) rfl rfl).2
    simp only [unit, phi, Pi.zero_apply, mul_zero, sum_const_zero, sub_self] at this
    simp only [affOf, sideVal, Affine.eval, Fin.sum_univ_eq_sum_range
      (fun i ↦ (Rec.pull nodes nodes.length (unit j)).2.1 (varOf H i) * s (varOf H i))]
    unfold unit at *
    simp only [mul_comm (s _)] at this
    linear_combination -this

/-! ## `KeyShape` -/

theorem mul_eq_ok {x y z : Usize} (h : (x * y : Result Usize) = .ok z) : z.val = x.val * y.val := by
  have := UScalar.mul_equiv x y
  have h' : UScalar.mul x y = .ok z := h
  rw [h', Result.match.ok] at this
  exact this.2.1

theorem logRows_eq {n l : Nat} (h1 : 1 ≤ l) (h2 : n ≤ 2 ^ l) (h3 : l = 1 ∨ 2 ^ (l - 1) < n) :
    Rec.logRows n = l := by
  have hc : Nat.clog 2 n ≤ l := (Nat.clog_le_iff_le_pow (by norm_num)).mpr h2
  unfold Rec.logRows
  rcases h3 with h3 | h3
  · omega
  · have : ¬ Nat.clog 2 n ≤ l - 1 := fun h ↦ by
      have := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num)).mp h; omega
    omega

/-- **`KeyShape::keys_at` is `6 + (1 + 2 log_rows(rows + 2))`** (`Run.keysAt`). -/
theorem keys_at_refines {sh : zk.outer.KeyShape} {k : Usize} (h : sh.keys_at = .ok k) :
    k.val = 6 + (1 + 2 * Rec.logRows (sh.rows.val + 2)) := by
  unfold zk.outer.KeyShape.keys_at zk.outer.KeyShape.mask_len zk.outer.KeyShape.n_rows
    zk.spartan.mask_len zk.outer.DUMMIES at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok'.mp h
  obtain ⟨n, hn, hm⟩ := bind_eq_ok'.mp hm
  obtain ⟨l, hl, hm⟩ := bind_eq_ok'.mp hm
  obtain ⟨t, ht, hm⟩ := bind_eq_ok'.mp hm
  obtain ⟨h1, h2, h3⟩ := log_rows_refines hl
  rw [add_eq_ok h, add_eq_ok hm, mul_eq_ok ht, ← logRows_eq h1 h2 h3, add_eq_ok hn]
  rfl

/-- **`KeyShape::entries` is `Rec.entries`** of its counts. -/
theorem entries_refines {sh : zk.outer.KeyShape} {e : Usize} (h : sh.entries = .ok e) :
    e.val = Rec.entries (sh.hidden.val, sh.aux.val, sh.rows.val) := by
  unfold zk.outer.KeyShape.entries at h
  obtain ⟨k, hk, h⟩ := bind_eq_ok'.mp h
  obtain ⟨t, ht, h⟩ := bind_eq_ok'.mp h
  rw [add_eq_ok h, add_eq_ok ht, keys_at_refines hk]
  rfl

/-- **`KeyShape::of` is the record's counts.** -/
theorem of_refines {r : zk.record.Recorder} {sh : zk.outer.KeyShape} (h : zk.outer.KeyShape.of r = .ok sh) :
    sh.hidden.val = (lift r).hidden ∧ sh.aux.val = (lift r).aux.length ∧ sh.rows.val = (lift r).rows.length := by
  unfold zk.outer.KeyShape.of zk.record.Recorder.impl.hidden zk.record.Recorder.n_aux
    zk.record.Recorder.impl.rows at h
  simp only [bind_ok, Result.ok.injEq] at h
  subst h
  simp [lift]

/-! ## `row_claim` -/

/-- A row's side `k`. -/
def sideAt (t : Rec.Sym × Rec.Sym × Rec.Sym) : Nat → Rec.Sym
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

/-- What weights `W` on the nodes and a constant `C` amount to on the keys: the pull-back's key
weights, and `C` plus its constant. -/
def T (nodes : List Rec.Node) (W : Nat → E) (C : E) : (Rec.Var → E) × E :=
  ((Rec.pull nodes nodes.length (W, 0, 0)).2.1, C + (Rec.pull nodes nodes.length (W, 0, 0)).2.2)

/-- A vector as weights. -/
def vw (v : List field.E) : Nat → E := fun i ↦ v.getD i 0

theorem vw_set {v : List field.E} {j : Nat} {x : E} (hj : v[j]? = some x) (wt : E) :
    vw (v.set j (x + wt)) = vw v + Pi.single j wt := by
  obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.mp hj
  funext i
  by_cases hi : i = j
  · subst hi; simp [vw, List.getD_eq_getElem?_getD, hl, hx]
  · simp [vw, List.getD_eq_getElem?_getD, hi, Ne.symm hi]

theorem T_single (nodes : List Rec.Node) (W : Nat → E) (C : E) (j : Nat) (wt : E) :
    T nodes (W + Pi.single j wt) C = T nodes W C + wt • sideVal nodes (.node j) := by
  have e : ((W + Pi.single j wt, 0, 0) : PState) = (W, 0, 0) + wt • unit j := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; by_cases hi : i = j <;> simp [unit, hi]
    · simp [unit]
    · simp [unit]
  simp only [T, e, pull_add, pull_smul, sideVal, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine Prod.ext rfl ?_
  simp only; ring

theorem slice_index_mut_eq_ok {v : Slice field.E} {i : Usize} {x : field.E} {back : field.E → Slice field.E}
    (h : Slice.index_mut_usize v i = .ok (x, back)) : v.val[i.val]? = some x ∧ back = Slice.set v i := by
  unfold Slice.index_mut_usize at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok'.mp h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨slice_index_eq_ok hy, rfl⟩

/-- **`add_side`**: a side at weight `wt` adds `wt` its pull-back. -/
theorem add_side_ok (nodes' : List Rec.Node) {nodes s : Slice field.E} {c c' wt : field.E} {side : zk.record.Sym}
    (h : zk.outer.add_side nodes c side wt = .ok (c', s)) :
    s.val.length = nodes.val.length ∧
      T nodes' (vw s.val) c' = T nodes' (vw nodes.val) c + wt • sideVal nodes' (liftSym side) := by
  unfold zk.outer.add_side at h
  cases side with
  | Const v =>
    simp only [field.E.Insts.CoreOpsArithMulEE.mul, field.E.Insts.CoreOpsArithAddEE.add, bind_ok,
      Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, Prod.ext ?_ ?_⟩ <;> simp [T, sideVal]; ring
  | Node j =>
    simp only [Std.lift, bind_ok, field.E.Insts.CoreOpsArithAddAssignE.add_assign] at h
    obtain ⟨⟨e, back⟩, he, h⟩ := bind_eq_ok'.mp h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨he2, rfl⟩ := slice_index_mut_eq_ok he
    simp only [U32.cast_Usize_val_eq] at he2
    refine ⟨by simp [Slice.set], ?_⟩
    have : (Slice.set nodes (UScalar.cast .Usize j) (e + wt)).val = nodes.val.set j.val (e + wt) := by
      simp [Slice.set, Slice.setAtNat]
    rw [this, vw_set he2, T_single]
    rfl

theorem slice_get_ok {α : Type} {v : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize v i = .ok x) : v.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h <;> rename_i hi
  · exact absurd h fail_not_ok
  · simp only [Result.ok.injEq] at h; subst h; simpa using hi

theorem array_get_ok {α : Type} {n : Usize} {v : Array α n} {i : Usize} {x : α}
    (h : Array.index_usize v i = .ok x) : v.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h <;> rename_i hi
  · exact absurd h fail_not_ok
  · simp only [Result.ok.injEq] at h; subst h; simpa using hi

theorem sideAt_liftRow {a : Array zk.record.Sym 3#usize} {k : Nat} {s : zk.record.Sym}
    (h : a.val[k]? = some s) : sideAt (liftRow a) k = liftSym s := by
  obtain ⟨p, q, r, hp⟩ := List.length_eq_three.mp (show a.val.length = 3 by simp)
  rw [hp] at h
  rcases k with _ | _ | _ | k <;> simp at h <;> subst h <;> simp [liftRow, hp, sideAt]

/-- The record's row `x`, lifted. -/
def rowOf (r : zk.record.Recorder) (x : Nat) : Rec.Sym × Rec.Sym × Rec.Sym := (lift r).rows.getD x default

theorem rowOf_eq {r : zk.record.Recorder} {x : Nat} {a : Array zk.record.Sym 3#usize}
    (h : r.rows.val[x]? = some a) : rowOf r x = liftRow a := by
  simp [rowOf, lift, List.getD_eq_getElem?_getD, h]

/-- **A row's three sides** at weights `eq(x) scales[k]`, from side `side`. -/
theorem side_loop (r : zk.record.Recorder) (eq : alloc.vec.Vec field.E) (scales : Array field.E 3#usize)
    (x : Usize) : ∀ (m : Nat) (side : Usize) (nodes : alloc.vec.Vec field.E) (c : field.E) out,
      3 - side.val = m → zk.outer.row_claim_loop0_loop0 r eq scales nodes c x side = .ok out →
      out.1.val.length = nodes.val.length ∧
      T (lift r).nodes (vw out.1.val) out.2 = T (lift r).nodes (vw nodes.val) c +
        ∑ k ∈ Ico side.val 3, (eq.val.getD x.val 0 * scales.val.getD k 0) •
          sideVal (lift r).nodes (sideAt (rowOf r x.val) k) := by
  intro m
  induction m with
  | zero =>
    intro side nodes c out hm h
    unfold zk.outer.row_claim_loop0_loop0 at h
    rw [loop] at h
    unfold zk.outer.row_claim_loop0_loop0.body at h
    have : ¬ side < 3#usize := by scalar_tac
    simp only [this, ite_false, bind_ok, Result.ok.injEq] at h
    subst h
    simp [Finset.Ico_eq_empty_of_le (show 3 ≤ side.val by omega)]
  | succ m ih =>
    intro side nodes c out hm h
    unfold zk.outer.row_claim_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold zk.outer.row_claim_loop0_loop0.body at hcf
    have hs : side < 3#usize := by scalar_tac
    simp only [hs, ite_true, Std.lift, bind_ok, zk.record.Recorder.impl.rows,
      field.E.Insts.CoreOpsArithMulEE.mul] at hcf
    obtain ⟨a, ha, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨s2, hs2, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨e, he, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨e1, he1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨⟨c1, s3⟩, hadd, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨side1, hside1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hside : side1.val = side.val + 1 := by have := add_eq_ok hside1; simpa using this
    have ha' := slice_get_ok ha
    simp only [deref_val] at ha'
    have hrow := rowOf_eq ha'
    have hs2' := sideAt_liftRow (array_get_ok hs2)
    have he' := index_eq_ok he 0
    have he1' : scales.val.getD side.val 0 = e1 := by
      simp [List.getD_eq_getElem?_getD, array_get_ok he1]
    obtain ⟨hl, hT⟩ := add_side_ok (lift r).nodes hadd
    obtain ⟨hl', hT'⟩ := ih side1 _ c1 out (by omega) h
    refine ⟨by rw [hl']; exact hl, ?_⟩
    rw [hT', Finset.sum_eq_sum_Ico_succ_bot (show side.val < 3 by scalar_tac), hside]
    have hT2 : T (lift r).nodes (vw ({ slice := s3 } : alloc.vec.Vec field.E).val) c1 =
        T (lift r).nodes (vw nodes.val) c + (e * e1) • sideVal (lift r).nodes (liftSym s2) := hT
    rw [hT2, hrow, hs2', he', he1', ← add_assoc]

/-- **The record's rows** at weights `eq(x) scales[k]`, from row `x`. -/
theorem row_loop (r : zk.record.Recorder) (eq : alloc.vec.Vec field.E) (scales : Array field.E 3#usize)
    (hrows : r.rows.val.length ≤ eq.val.length) :
    ∀ (m : Nat) (x : Usize) (nodes : alloc.vec.Vec field.E) (c : field.E) out,
      r.rows.val.length - x.val = m → zk.outer.row_claim_loop0 r eq scales nodes c x = .ok out →
      T (lift r).nodes (vw out.1.val) out.2 = T (lift r).nodes (vw nodes.val) c +
        ∑ x' ∈ Ico x.val r.rows.val.length, ∑ k ∈ Ico 0 3, (eq.val.getD x' 0 * scales.val.getD k 0) •
          sideVal (lift r).nodes (sideAt (rowOf r x') k) := by
  intro m
  induction m with
  | zero =>
    intro x nodes c out hm h
    unfold zk.outer.row_claim_loop0 at h
    rw [loop] at h
    unfold zk.outer.row_claim_loop0.body at h
    have : ¬ x < Slice.len (alloc.vec.Vec.deref r.rows) := by
      simp only [Slice.len, deref_val]; scalar_tac
    simp only [zk.record.Recorder.impl.rows, bind_ok, this, ite_false, Result.ok.injEq] at h
    subst h
    simp [Finset.Ico_eq_empty_of_le (show r.rows.val.length ≤ x.val by omega)]
  | succ m ih =>
    intro x nodes c out hm h
    unfold zk.outer.row_claim_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold zk.outer.row_claim_loop0.body at hcf
    have h1 : x < Slice.len (alloc.vec.Vec.deref r.rows) := by
      simp only [Slice.len, deref_val]; scalar_tac
    have h2 : x < alloc.vec.Vec.len eq := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [zk.record.Recorder.impl.rows, bind_ok, h1, h2, ite_true] at hcf
    obtain ⟨⟨nodes1, c1⟩, hl, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨x1, hx1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hx : x1.val = x.val + 1 := by have := add_eq_ok hx1; simpa using this
    have := (side_loop r eq scales x _ 0#usize nodes c _ rfl hl).2
    rw [ih x1 nodes1 c1 out (by omega) h, this, Finset.sum_eq_sum_Ico_succ_bot (show x.val < _ by omega),
      hx, add_assoc]
    rfl

theorem vec_bump {w : alloc.vec.Vec field.E} {i : Usize} {e1 : field.E} {back : field.E → alloc.vec.Vec field.E}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.E) w i = .ok (e1, back)) (y : E) :
    (back (e1 + y)).val.length = w.val.length ∧ vw (back (e1 + y)).val = vw w.val + Pi.single i.val y := by
  obtain ⟨hi, rfl⟩ := vec_index_mut_eq_ok h
  simp only [alloc.vec.Vec.set_val_eq, List.length_set, true_and]
  exact vw_set hi y

/-- **A dummy row's three entries**, from side `side`. -/
theorem dummy_side_loop (scales : Array field.E 3#usize) (d : Usize) (e : field.E) :
    ∀ (m : Nat) (side : Usize) (w : alloc.vec.Vec field.E) out, 3 - side.val = m →
      zk.outer.row_claim_loop1_loop0 scales w d e side = .ok out →
      out.val.length = w.val.length ∧ ∀ i, vw out.val i = vw w.val i +
        if 3 * d.val + side.val ≤ i ∧ i < 3 * d.val + 3 then e * scales.val.getD (i - 3 * d.val) 0 else 0 := by
  intro m
  induction m with
  | zero =>
    intro side w out hm h
    unfold zk.outer.row_claim_loop1_loop0 at h
    rw [loop] at h
    unfold zk.outer.row_claim_loop1_loop0.body at h
    have : ¬ side < 3#usize := by scalar_tac
    simp only [this, ite_false, bind_ok, Result.ok.injEq] at h
    subst h
    refine ⟨rfl, fun i ↦ ?_⟩
    rw [ite_neg' (by omega), add_zero]
  | succ m ih =>
    intro side w out hm h
    unfold zk.outer.row_claim_loop1_loop0 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold zk.outer.row_claim_loop1_loop0.body at hcf
    have hs : side < 3#usize := by scalar_tac
    simp only [hs, ite_true, field.E.Insts.CoreOpsArithMulEE.mul,
      field.E.Insts.CoreOpsArithAddAssignE.add_assign, bind_ok] at hcf
    obtain ⟨i0, hi0, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨⟨e1, back⟩, he1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨e2, he2, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨side1, hside1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hside : side1.val = side.val + 1 := by have := add_eq_ok hside1; simpa using this
    have hidx : i1.val = 3 * d.val + side.val := by
      rw [add_eq_ok hi1, mul_eq_ok hi0]; simp
    have he2' : scales.val.getD side.val 0 = e2 := by simp [List.getD_eq_getElem?_getD, array_get_ok he2]
    obtain ⟨hl, hv⟩ := vec_bump he1 (e * e2)
    obtain ⟨hl', hv'⟩ := ih side1 _ out (by omega) h
    refine ⟨hl'.trans hl, fun i ↦ ?_⟩
    rw [hv', hv, hidx, hside]
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hi : i = 3 * d.val + side.val
    · subst hi; simp [← he2']; intro; scalar_tac
    · rw [ite_neg' hi]
      by_cases hr : 3 * d.val + side.val ≤ i ∧ i < 3 * d.val + 3
      · rw [ite_pos' (by omega), ite_pos' hr, add_zero]
      · rw [ite_neg' (by omega), ite_neg' hr, add_zero]

/-- **The dummy rows' entries** `3d + s`: `eq(rows + d) scales[s]`. -/
theorem dummy_loop (sh : zk.outer.KeyShape) (eq : alloc.vec.Vec field.E) (scales : Array field.E 3#usize) :
    ∀ (m : Nat) (d : Usize) (w : alloc.vec.Vec field.E) out, 2 - d.val = m →
      zk.outer.row_claim_loop1 sh eq scales w d = .ok out →
      out.1 = sh.hidden ∧ out.2.1 = sh.aux ∧ out.2.2.1 = sh.rows ∧
      out.2.2.2.val.length = w.val.length ∧ ∀ i, vw out.2.2.2.val i = vw w.val i +
        if 3 * d.val ≤ i ∧ i < 6 then eq.val.getD (sh.rows.val + i / 3) 0 * scales.val.getD (i % 3) 0 else 0 := by
  intro m
  induction m with
  | zero =>
    intro d w out hm h
    unfold zk.outer.row_claim_loop1 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold zk.outer.row_claim_loop1.body zk.outer.KeyShape.n_rows at hcf
    obtain ⟨n, hn, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok'.mp hcf
    have : ¬ d < i1 := by have := add_eq_ok hn; have := sub_eq_ok hi1; scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨rfl, rfl, rfl, rfl, fun i ↦ ?_⟩
    rw [ite_neg' (by omega), add_zero]
  | succ m ih =>
    intro d w out hm h
    unfold zk.outer.row_claim_loop1 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold zk.outer.row_claim_loop1.body zk.outer.KeyShape.n_rows at hcf
    obtain ⟨n, hn, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok'.mp hcf
    have hd : d < i1 := by have := add_eq_ok hn; have := sub_eq_ok hi1; scalar_tac
    simp only [hd, ite_true] at hcf
    obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨e, he, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨w1, hw1, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨d1, hd1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hdd : d1.val = d.val + 1 := by have := add_eq_ok hd1; simpa using this
    have he' := index_eq_ok he 0
    rw [add_eq_ok hi2] at he'
    obtain ⟨hl, hv⟩ := dummy_side_loop scales d e _ 0#usize w w1 rfl hw1
    obtain ⟨r1, r2, r3, hl', hv'⟩ := ih d1 w1 out (by omega) h
    refine ⟨r1, r2, r3, hl'.trans hl, fun i ↦ ?_⟩
    rw [hv', hv, hdd]
    have h0 : (0#usize : Usize).val = 0 := by simp
    simp only [h0, add_zero]
    by_cases h1 : 3 * d.val ≤ i ∧ i < 3 * d.val + 3
    · have hq : i / 3 = d.val := by omega
      have hr : i - 3 * d.val = i % 3 := by omega
      rw [ite_pos' h1, ite_neg' (by omega), ite_pos' (by omega), hq, hr, he', add_zero]
    · rw [ite_neg' h1, add_zero]
      by_cases h2 : 3 * (d.val + 1) ≤ i ∧ i < 6
      · rw [ite_pos' h2, ite_pos' (by omega)]
      · rw [ite_neg' h2, ite_neg' (by omega)]

/-- **The hidden scalars' weights** onto entries `at + j`, while the vector lasts. -/
theorem hidden_loop (hidden : alloc.vec.Vec field.E) (a n : Usize) :
    ∀ (m : Nat) (j : Usize) (w : alloc.vec.Vec field.E) out, hidden.val.length - j.val = m →
      zk.outer.row_claim_loop2 hidden w a n j = .ok out →
      out.val.length = w.val.length ∧ ∀ i, vw out.val i = vw w.val i +
        if a.val + j.val ≤ i ∧ i < a.val + hidden.val.length ∧ i < n.val then vw hidden.val (i - a.val) else 0 := by
  intro m
  induction m with
  | zero =>
    intro j w out hm h
    unfold zk.outer.row_claim_loop2 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold zk.outer.row_claim_loop2.body at hcf
    have : ¬ j < alloc.vec.Vec.len hidden := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    exact ⟨rfl, fun i ↦ by rw [ite_neg' (by omega), add_zero]⟩
  | succ m ih =>
    intro j w out hm h
    unfold zk.outer.row_claim_loop2 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold zk.outer.row_claim_loop2.body at hcf
    have hj : j < alloc.vec.Vec.len hidden := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [hj, ite_true] at hcf
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok'.mp hcf
    have hi1' := add_eq_ok hi1
    by_cases hn : i1 < n
    · simp only [hn, ite_true, field.E.Insts.CoreOpsArithAddAssignE.add_assign, bind_ok] at hcf
      obtain ⟨⟨e, back⟩, he, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨e1, he1, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨j1, hj1, hcf⟩ := bind_eq_ok'.mp hcf
      simp only [Result.ok.injEq] at hcf
      subst hcf
      have hjj : j1.val = j.val + 1 := by have := add_eq_ok hj1; simpa using this
      have he1' : vw hidden.val j.val = e1 := index_eq_ok he1 0
      obtain ⟨hl, hv⟩ := vec_bump he e1
      obtain ⟨hl', hv'⟩ := ih j1 _ out (by omega) h
      refine ⟨hl'.trans hl, fun i ↦ ?_⟩
      rw [hv', hv, hjj, hi1']
      simp only [Pi.add_apply, Pi.single_apply]
      have hlt : j.val < hidden.val.length := by simp only [alloc.vec.Vec.len] at hj; scalar_tac
      by_cases hi : i = a.val + j.val
      · subst hi
        rw [ite_pos' rfl, ite_neg' (by omega), ite_pos' (by scalar_tac), add_zero, ← he1']
        congr 2; omega
      · rw [ite_neg' hi, add_zero]
        by_cases hr : a.val + j.val ≤ i ∧ i < a.val + hidden.val.length ∧ i < n.val
        · rw [ite_pos' (by omega), ite_pos' hr]
        · rw [ite_neg' (by omega), ite_neg' hr]
    · simp only [hn, ite_false, Result.ok.injEq] at hcf
      subst hcf
      simp only [Result.ok.injEq] at h
      subst h
      exact ⟨rfl, fun i ↦ by rw [ite_neg' (by scalar_tac), add_zero]⟩

/-- **The auxiliary values' weights** onto entries `at + hidden + j`, while the vector lasts. -/
theorem aux_loop (hidden aux : alloc.vec.Vec field.E) (a n : Usize) :
    ∀ (m : Nat) (j : Usize) (w : alloc.vec.Vec field.E) out, aux.val.length - j.val = m →
      zk.outer.row_claim_loop3 hidden aux w a n j = .ok out →
      out.val.length = w.val.length ∧ ∀ i, vw out.val i = vw w.val i +
        if a.val + hidden.val.length + j.val ≤ i ∧ i < a.val + hidden.val.length + aux.val.length ∧
          i < n.val then vw aux.val (i - a.val - hidden.val.length) else 0 := by
  intro m
  induction m with
  | zero =>
    intro j w out hm h
    unfold zk.outer.row_claim_loop3 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold zk.outer.row_claim_loop3.body at hcf
    have : ¬ j < alloc.vec.Vec.len aux := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    exact ⟨rfl, fun i ↦ by rw [ite_neg' (by omega), add_zero]⟩
  | succ m ih =>
    intro j w out hm h
    unfold zk.outer.row_claim_loop3 at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold zk.outer.row_claim_loop3.body at hcf
    have hj : j < alloc.vec.Vec.len aux := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [hj, ite_true] at hcf
    obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i3, hi3, hcf⟩ := bind_eq_ok'.mp hcf
    have hi3' : i3.val = a.val + hidden.val.length + j.val := by
      rw [add_eq_ok hi3, add_eq_ok hi2]; simp [alloc.vec.Vec.len]
    by_cases hn : i3 < n
    · simp only [hn, ite_true, hi2, hi3, field.E.Insts.CoreOpsArithAddAssignE.add_assign, bind_ok] at hcf
      obtain ⟨⟨e, back⟩, he, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨e1, he1, hcf⟩ := bind_eq_ok'.mp hcf
      obtain ⟨j1, hj1, hcf⟩ := bind_eq_ok'.mp hcf
      simp only [Result.ok.injEq] at hcf
      subst hcf
      have hjj : j1.val = j.val + 1 := by have := add_eq_ok hj1; simpa using this
      have he1' : vw aux.val j.val = e1 := index_eq_ok he1 0
      obtain ⟨hl, hv⟩ := vec_bump he e1
      obtain ⟨hl', hv'⟩ := ih j1 _ out (by omega) h
      refine ⟨hl'.trans hl, fun i ↦ ?_⟩
      rw [hv', hv, hjj, hi3']
      simp only [Pi.add_apply, Pi.single_apply]
      have hlt : j.val < aux.val.length := by simp only [alloc.vec.Vec.len] at hj; scalar_tac
      by_cases hi : i = a.val + hidden.val.length + j.val
      · subst hi
        rw [ite_pos' rfl, ite_neg' (by omega), ite_pos' (by scalar_tac), add_zero, ← he1']
        congr 2; omega
      · rw [ite_neg' hi, add_zero]
        by_cases hr : a.val + hidden.val.length + j.val ≤ i ∧
            i < a.val + hidden.val.length + aux.val.length ∧ i < n.val
        · rw [ite_pos' (by omega), ite_pos' hr]
        · rw [ite_neg' (by omega), ite_neg' hr]
    · simp only [hn, ite_false, Result.ok.injEq] at hcf
      subst hcf
      simp only [Result.ok.injEq] at h
      subst h
      exact ⟨rfl, fun i ↦ by rw [ite_neg' (by scalar_tac), add_zero]⟩

/-! ## The pull-back's key vectors have the record's lengths -/

/-- The key vectors, by kind, of lengths `a` and `b`. -/
def KLen (keys : Array (alloc.vec.Vec field.E) 2#usize) (a b : Nat) : Prop :=
  ∃ kh ka : alloc.vec.Vec field.E, keys.val = [kh, ka] ∧ kh.val.length = a ∧ ka.val.length = b

theorem KLen.set {keys : Array (alloc.vec.Vec field.E) 2#usize} {a b : Nat} (h : KLen keys a b)
    {kind : Usize} {v1 : alloc.vec.Vec field.E} (hv : keys.val[kind.val]? = some v1) (i : Usize) (e : E) :
    KLen (Aeneas.Std.Array.set keys kind (alloc.vec.Vec.set v1 i e)) a b := by
  obtain ⟨kh, ka, hk, h1, h2⟩ := h
  rw [hk] at hv
  rcases hk' : kind.val with _ | _ | k <;> rw [hk'] at hv <;> simp at hv <;> subst hv
  · exact ⟨alloc.vec.Vec.set kh i e, ka, by simp [Aeneas.Std.Array.set, hk, hk'], by simpa using h1, h2⟩
  · exact ⟨kh, alloc.vec.Vec.set ka i e, by simp [Aeneas.Std.Array.set, hk, hk'], h1, by simpa using h2⟩

theorem body_len {nodes weights weights' : alloc.vec.Vec _} {keys keys'} {c c' : field.E}
    {idx idx' : Usize} {a b : Nat} (hk : KLen keys a b)
    (h : zk.record.Recorder.pull_back_loop.body nodes weights keys c idx =
      .ok (.cont (weights', keys', c', idx'))) :
    idx'.val + 1 = idx.val ∧ KLen keys' a b := by
  unfold zk.record.Recorder.pull_back_loop.body at h
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok'.mp h
    obtain ⟨_, -, h⟩ := bind_eq_ok'.mp h
    obtain ⟨nd, -, h⟩ := bind_eq_ok'.mp h
    have hstep : i1.val + 1 = idx.val := by have := sub_eq_ok hi1; scalar_tac
    rcases nd with ⟨v, c1⟩ | ⟨c1, ⟨ai, ae⟩, b⟩
    · simp only [field.E.Insts.CoreOpsArithMulEE.mul, field.E.Insts.CoreOpsArithAddAssignE.add_assign,
        bind_ok] at h
      rcases v with vi | vi <;>
      obtain ⟨⟨kind, i⟩, hki, h⟩ := bind_eq_ok'.mp h <;>
      simp only [Result.ok.injEq, Prod.mk.injEq] at hki <;>
      obtain ⟨rfl, rfl⟩ := hki <;>
      obtain ⟨⟨v1, back⟩, hv1, h⟩ := bind_eq_ok'.mp h <;>
      simp only [Std.lift, bind_ok] at h <;>
      obtain ⟨⟨e1, back1⟩, he1, h⟩ := bind_eq_ok'.mp h <;>
      simp at h <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;>
      obtain ⟨hv2, rfl⟩ := array_index_mut_eq_ok hv1 <;>
      obtain ⟨-, rfl⟩ := vec_index_mut_eq_ok he1 <;>
      exact ⟨hstep, hk.set hv2 _ _⟩
    · simp only [field.E.Insts.CoreOpsArithMulEE.mul, field.E.Insts.CoreOpsArithAddAssignE.add_assign,
        bind_ok, Std.lift] at h
      obtain ⟨⟨e2, back⟩, -, h⟩ := bind_eq_ok'.mp h
      rcases b with _ | ⟨bi, be⟩
      · simp at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨hstep, hk⟩
      · simp only at h
        obtain ⟨⟨e6, back1⟩, -, h⟩ := bind_eq_ok'.mp h
        simp at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨hstep, hk⟩
  · simp at h

theorem pull_loop_len (nodes : alloc.vec.Vec zk.record.Node) {a b : Nat} :
    ∀ (n : Nat) (idx : Usize) (weights : alloc.vec.Vec field.E) keys (c : field.E) out,
      idx.val = n → KLen keys a b →
      zk.record.Recorder.pull_back_loop nodes weights keys c idx = .ok out → KLen out.1 a b := by
  intro n
  induction n with
  | zero =>
    intro idx weights keys c out hn hk h
    unfold zk.record.Recorder.pull_back_loop at h
    rw [loop] at h
    unfold zk.record.Recorder.pull_back_loop.body at h
    have : ¬ idx > 0#usize := by scalar_tac
    simp only [this, ite_false, bind_ok, Result.ok.injEq] at h
    subst h
    exact hk
  | succ n ih =>
    intro idx weights keys c out hn hk h
    unfold zk.record.Recorder.pull_back_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    rcases cf with ⟨weights', keys', c', idx'⟩ | ⟨keys', c'⟩
    · obtain ⟨hs, hk'⟩ := body_len hk hcf
      exact ih idx' weights' keys' c' out (by omega) hk' h
    · exfalso
      unfold zk.record.Recorder.pull_back_loop.body at hcf
      have : idx > 0#usize := by scalar_tac
      simp [this, bind_eq_ok', field.E.Insts.CoreOpsArithMulEE.mul,
        field.E.Insts.CoreOpsArithAddAssignE.add_assign, Std.lift] at hcf
      obtain ⟨_, -, _, -, nd, -, hm⟩ := hcf
      rcases nd with ⟨v, c1⟩ | ⟨c1, ⟨i, e1⟩, b⟩
      · rcases v with _ | _ <;> simp [bind_eq_ok'] at hm
      · rcases b with _ | ⟨_, _⟩ <;> simp [bind_eq_ok'] at hm

/-- **`pull_back`'s key vectors** have the record's lengths: its hidden scalars', its auxiliary values'. -/
theorem pull_back_len {r : zk.record.Recorder} {weights : alloc.vec.Vec field.E} {out}
    (h : zk.record.Recorder.pull_back r weights = .ok out) :
    KLen out.1 r.hidden.val r.aux.val.length := by
  unfold zk.record.Recorder.pull_back at h
  obtain ⟨_, -, h⟩ := bind_eq_ok'.mp h
  simp only [field.E.ZERO, bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok'.mp h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok'.mp h
  have hs := alloc.vec.from_elem_global_spec field.E.Insts.CoreCloneClone 0 r.hidden rfl
  rw [hv, WP.spec_ok] at hs
  have hs1 := alloc.vec.from_elem_global_spec field.E.Insts.CoreCloneClone 0 (alloc.vec.Vec.len r.aux) rfl
  rw [hv1, WP.spec_ok] at hs1
  exact pull_loop_len r.nodes _ _ _ _ _ _ rfl ⟨v, v1, rfl, by simp [hs.1], by simp [hs1.1]⟩ h

/-! ## `row_claim` is the model's row claim -/

theorem eq_kernel_ok {p : Slice field.E} {eq : alloc.vec.Vec field.E} (h : multilinear.eq_kernel p = .ok eq) :
    eq.val.length = 2 ^ p.val.length ∧ ∀ x < 2 ^ p.val.length, vw eq.val x = eqk p.val x := by
  unfold multilinear.eq_kernel at h
  split at h
  · simp only [Result.ok.injEq] at h
    subst h
    refine ⟨by simp, fun x hx ↦ ?_⟩
    simp [vw, List.getD_eq_getElem?_getD, hx]
  · exact absurd h fail_not_ok

theorem affOf_eval' {nodes : List Rec.Node} {H A p : Nat} {s : Rec.Var → E} (hs : SentBy nodes H A s)
    (hp : p = H + A) (x : Rec.Sym) :
    (affOf nodes H p x).eval (fun i ↦ s (varOf H i)) = (sideVal nodes x).2 := by
  subst hp; exact affOf_eval hs x

theorem pull_zero (nodes : List Rec.Node) (n : Nat) : Rec.pull nodes n ((0 : Nat → E), 0, 0) = 0 := by
  show Rec.pull nodes n 0 = 0
  have := pull_smul nodes n 0 0
  simpa using this

/-- **`row_claim` is the row claim of the model** (`Run.rowEntry`, `Run.rowValue`): for the `Run` whose
rows are the record's (`affOf`, by `Rec.pull`), whose point and `γ` are the claim's, whose padded
scalars are the record's hidden then auxiliary ones, sent as the key nodes' constants (`SentBy`). -/
theorem row_claim_refines {r : zk.record.Recorder} {sh : zk.outer.KeyShape} {claim : zk.spartan.RowClaim}
    {out : alloc.vec.Vec field.E × field.E} (h : zk.outer.row_claim r sh claim = .ok out)
    (hsh : zk.outer.KeyShape.of r = .ok sh) (R : Run) {s : Rec.Var → E}
    (hs : SentBy (lift r).nodes sh.hidden.val sh.aux.val s) (hrows : R.rows = r.rows.val.length)
    (hpad : R.padded = sh.hidden.val + sh.aux.val) (hrounds : R.rounds = Rec.logRows (R.rows + 2))
    (hpoint : List.ofFn R.point = claim.point.val) (hgamma : R.gamma = claim.gamma)
    (hrec : ∀ x k, R.record x k = affOf (lift r).nodes sh.hidden.val R.padded (sideAt (rowOf r x) k))
    (o : OuterView R.rounds) (hval : claim.value = o.2.1.1 + R.gamma * (o.2.1.2 + R.gamma * o.2.2)) :
    (∀ e, out.1.val.getD e 0 = R.rowEntry e) ∧
      out.2 = R.rowValue (fun i ↦ s (varOf sh.hidden.val i)) o := by
  obtain ⟨hH, hA, hR⟩ := of_refines hsh
  simp only [lift, List.length_map] at hH hA hR
  unfold zk.outer.row_claim at h
  simp only [field.E.ZERO, field.E.ONE, field.E.Insts.CoreOpsArithMulEE.mul,
    field.E.Insts.CoreOpsArithAddEE.add, zk.record.Recorder.n_nodes, bind_ok] at h
  obtain ⟨eq, heq, h⟩ := bind_eq_ok'.mp h
  obtain ⟨nodes, hnodes, h⟩ := bind_eq_ok'.mp h
  obtain ⟨⟨nodes1, constant⟩, hl0, h⟩ := bind_eq_ok'.mp h
  obtain ⟨⟨keys, pulled⟩, hpb, h⟩ := bind_eq_ok'.mp h
  obtain ⟨hidden, hhid, h⟩ := bind_eq_ok'.mp h
  obtain ⟨aux, haux, h⟩ := bind_eq_ok'.mp h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok'.mp h
  obtain ⟨weights, hw, h⟩ := bind_eq_ok'.mp h
  obtain ⟨⟨i2, i3, i4, weights1⟩, hl1, h⟩ := bind_eq_ok'.mp h
  obtain ⟨at', hat, h⟩ := bind_eq_ok'.mp h
  obtain ⟨weights2, hl2, h⟩ := bind_eq_ok'.mp h
  obtain ⟨weights3, hl3, h⟩ := bind_eq_ok'.mp h
  simp only [Result.ok.injEq] at h
  subst h
  -- The point, `eq` and the scales.
  have hlen : R.rounds = claim.point.val.length := by rw [← hpoint, List.length_ofFn]
  obtain ⟨heqlen, heqv⟩ := eq_kernel_ok heq
  simp only [deref_val] at heqlen heqv
  have hfit := R.rows_fit
  have heqr : ∀ x < R.rows + 2, vw eq.val x = R.eqr x := fun x hx ↦ by
    rw [heqv x (by rw [← hlen]; omega), Run.eqr, hpoint]
  have hsc : ∀ k < 3, (Array.make 3#usize [1, claim.gamma, claim.gamma * claim.gamma]).val.getD k 0 =
      R.gamma ^ k := fun k hk ↦ by
    rcases k with _ | _ | _ | k <;> simp [Array.make, hgamma, pow_two]
    omega
  -- The rows' pull-back.
  have hz := from_elem_zero hnodes
  have hT := row_loop r eq _ (by rw [heqlen, ← hlen]; omega) _ 0#usize nodes 0 _ rfl hl0
  have hvz : vw nodes.val = 0 := funext hz
  simp only [hvz, T, pull_zero, Prod.snd_zero, Prod.fst_zero, zero_add] at hT
  obtain ⟨hpc, hka⟩ := pull_back_refines hpb
  obtain ⟨kh, ka, hk, hkh, hka'⟩ := pull_back_len hpb
  have hhid' := array_get_ok hhid
  have haux' := array_get_ok haux
  rw [hk] at hhid' haux'
  rw [show (0#usize : Usize).val = 0 by simp] at hhid'
  rw [show (1#usize : Usize).val = 1 by simp] at haux'
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hhid' haux'
  subst hhid' haux'
  have hi1' := entries_refines hi1
  have hwz := from_elem_zero hw
  have hwl : weights.val.length = i1.val := by
    have hs := alloc.vec.from_elem_global_spec field.E.Insts.CoreCloneClone 0 i1 rfl
    rw [hw, WP.spec_ok] at hs; simp [hs.1]
  obtain ⟨rfl, rfl, rfl, hl1l, hv1⟩ := dummy_loop sh eq _ _ 0#usize weights _ rfl hl1
  have hat' := keys_at_refines hat
  obtain ⟨hl2l, hv2⟩ := hidden_loop kh at' (alloc.vec.Vec.len weights1) _ 0#usize weights1 weights2 rfl hl2
  obtain ⟨-, hv3⟩ := aux_loop kh ka at' (alloc.vec.Vec.len weights1) _ 0#usize weights2 weights3 rfl hl3
  obtain ⟨kh', ka', hk', hK⟩ := hka
  rw [hk] at hk'
  simp only [List.cons.injEq, and_true] at hk'
  obtain ⟨rfl, rfl⟩ := hk'
  have hkeys : R.keysAt = at'.val := by rw [hat', Run.keysAt, hrounds, hrows, hR]
  have hn : (alloc.vec.Vec.len weights1).val = at'.val + sh.hidden.val + sh.aux.val := by
    simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq, hl1l, hwl, hi1', Rec.entries, hat']
  have h0 : (0#usize : Usize).val = 0 := by simp
  simp only [h0] at hT hv1 hv2 hv3
  rw [hn] at hv2 hv3
  rw [← hH] at hkh
  rw [← hA] at hka'
  -- The node weights' pull-back, as the model's sums.
  have hP : (fun j ↦ nodes1.val.getD j 0, fun _ ↦ (0 : E), (0 : E)) = (vw nodes1.val, (0 : Rec.Var → E), (0 : E)) :=
    rfl
  rw [hP] at hpc hK
  set P := Rec.pull (lift r).nodes (lift r).nodes.length (vw nodes1.val, 0, 0)
  have hS : ∑ x' ∈ Ico 0 r.rows.val.length, ∑ k ∈ Ico 0 3,
      (eq.val.getD x' 0 * (Array.make 3#usize [1, claim.gamma, claim.gamma * claim.gamma]).val.getD k 0) •
        sideVal (lift r).nodes (sideAt (rowOf r x') k) =
      ∑ x : Fin R.rows, R.eqr x • ∑ k : Fin 3, R.gamma ^ (k : Nat) •
        sideVal (lift r).nodes (sideAt (rowOf r x) k) := by
    rw [← hrows, ← Finset.range_eq_Ico, ← Finset.range_eq_Ico, Finset.sum_range]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_range, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show eq.val.getD x 0 = vw eq.val x from rfl, heqr x (by omega), hsc k k.isLt, mul_smul]
  rw [hS, Prod.mk_zero_zero, zero_add] at hT
  have hK1 : ∀ v, P.2.1 v = ∑ x : Fin R.rows, R.eqr x * ∑ k : Fin 3, R.gamma ^ (k : Nat) *
      (sideVal (lift r).nodes (sideAt (rowOf r x) k)).1 v := fun v ↦ by
    have := congrArg (fun p ↦ p.1 v) hT
    simpa [Prod.fst_sum, Finset.sum_apply, Finset.mul_sum] using this
  have hC1 : constant + P.2.2 = ∑ x : Fin R.rows, R.eqr x * ∑ k : Fin 3, R.gamma ^ (k : Nat) *
      (sideVal (lift r).nodes (sideAt (rowOf r x) k)).2 := by
    have := congrArg Prod.snd hT
    simpa [Prod.snd_sum, Finset.mul_sum] using this
  refine ⟨fun e ↦ ?_, ?_⟩
  · show vw weights3.val e = R.rowEntry e
    rw [hv3, hv2, hv1, show vw weights.val e = 0 from hwz e, zero_add]
    unfold Run.rowEntry
    have hent : R.entries = at'.val + sh.hidden.val + sh.aux.val := by
      rw [Run.entries, hkeys, hpad, add_assoc]
    by_cases he : e < 6
    · have h7 : 7 ≤ at'.val := by rw [hat']; omega
      rw [ite_pos' ⟨Nat.zero_le _, he⟩, ite_neg' (by omega), ite_neg' (by omega), ite_pos' he, add_zero,
        add_zero, show eq.val.getD (sh.rows.val + e / 3) 0 = vw eq.val (sh.rows.val + e / 3) from rfl,
        hR, ← hrows, heqr _ (by omega), hsc _ (by omega)]
    · rw [ite_neg' (by omega), ite_neg' he, zero_add]
      by_cases hk : R.keysAt ≤ e ∧ e < R.entries
      · rw [dite_pos' hk, Run.keyPull]
        simp only [hrec, affOf_coef]
        rw [← hK1, hkeys]
        by_cases hh : e < at'.val + sh.hidden.val
        · rw [ite_pos' ⟨by omega, by omega, by omega⟩, ite_neg' (by omega), add_zero, vw, (hK _).1,
            varOf, ite_pos' (by omega)]
        · rw [ite_neg' (by omega), ite_pos' ⟨by omega, by omega, by omega⟩, zero_add, vw, (hK _).2,
            varOf, ite_neg' (by omega)]
          rw [hkh]
      · rw [dite_neg' hk, ite_neg' (by omega), ite_neg' (by omega), add_zero]
  · simp only at hpc
    dsimp only
    rw [hpc, add_assoc, hC1, Run.rowValue, hval]
    refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_))
    rw [hrec, affOf_eval' hs hpad]

/-! ## The mask claim's placement -/

theorem maskTail_length (r : List E) : (maskTail r).length = 2 * r.length := by
  induction r with
  | nil => rfl
  | cons x rest ih => simp only [maskTail, List.flatMap_cons, List.length_append] at ih ⊢; simp [ih]; ring

theorem maskTail_getD (r : List E) : ∀ m < 2 * r.length,
    (maskTail r).getD m 0 = r.getD (m / 2) 0 ^ (m % 2 + 1) := by
  induction r with
  | nil => intro m hm; simp at hm
  | cons x rest ih =>
    intro m hm
    rcases m with _ | _ | m
    · simp [maskTail]
    · simp [maskTail, pow_two]
    · simp only [List.length_cons] at hm
      have := ih m (by omega)
      simp only [maskTail, List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ] at this ⊢
      rw [this, show (m + 2) / 2 = m / 2 + 1 by omega, show (m + 2) % 2 = m % 2 by omega]
      simp

/-- **`verify`'s mask weights**: the mask claim's weight `j` onto entry `6 + j`. -/
theorem mask_loop (h1 h2 h3 : Usize) (mask : zk.spartan.MaskClaim) :
    ∀ (m : Nat) (j : Usize) (w : alloc.vec.Vec field.E) out, mask.weight.val.length - j.val = m →
      zk.outer.verify_loop h1 h2 h3 mask w j = .ok out →
      out.1 = mask.value ∧ out.2.val.length = w.val.length ∧ ∀ i, vw out.2.val i =
        if 6 + j.val ≤ i ∧ i < 6 + mask.weight.val.length then vw mask.weight.val (i - 6) else vw w.val i := by
  intro m
  induction m with
  | zero =>
    intro j w out hm h
    unfold zk.outer.verify_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold zk.outer.verify_loop.body at hcf
    have : ¬ j < alloc.vec.Vec.len mask.weight := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [this, ite_false, Result.ok.injEq] at hcf
    subst hcf
    simp only [Result.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, fun i ↦ by rw [ite_neg' (by omega)]⟩
  | succ m ih =>
    intro j w out hm h
    unfold zk.outer.verify_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold zk.outer.verify_loop.body zk.outer.KeyShape.mask_at zk.outer.DUMMIES at hcf
    have hj : j < alloc.vec.Vec.len mask.weight := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [hj, ite_true, bind_ok] at hcf
    obtain ⟨e, he, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i5, hi5, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨⟨e0, back⟩, hb, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨j1, hj1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    have hjj : j1.val = j.val + 1 := by have := add_eq_ok hj1; simpa using this
    have hi5' : i5.val = 6 + j.val := by have := add_eq_ok hi5; simpa using this
    have he' : vw mask.weight.val j.val = e := index_eq_ok he 0
    obtain ⟨hb1, rfl⟩ := vec_index_mut_eq_ok hb
    have hl5 := (List.getElem?_eq_some_iff.mp hb1).1
    rw [hi5'] at hl5
    obtain ⟨r1, hl', hv'⟩ := ih j1 _ out (by omega) h
    refine ⟨r1, by simpa using hl', fun i ↦ ?_⟩
    rw [hv', hjj]
    by_cases hi : i = 6 + j.val
    · subst hi
      rw [ite_neg' (by omega), ite_pos' ⟨le_refl _, by scalar_tac⟩, ← he', ← hi5']
      simp [vw, List.getD_eq_getElem?_getD, hl5, hi5']
    · by_cases hr : 6 + (j.val + 1) ≤ i ∧ i < 6 + mask.weight.val.length
      · rw [ite_pos' hr, ite_pos' (by omega)]
      · rw [ite_neg' hr, ite_neg' (by omega)]
        simp [vw, List.getD_eq_getElem?_getD, hi5', Ne.symm hi]

/-- **The mask claim's weights are `Run.maskEntry`**: `verify`'s loop from zero weights, on the
weights `1 :: maskTail r` of `verify_refines`, the point `r` the `Run`'s. -/
theorem mask_weights_refines {h1 h2 h3 : Usize} {mask : zk.spartan.MaskClaim} {w : alloc.vec.Vec field.E} {out}
    (h : zk.outer.verify_loop h1 h2 h3 mask w 0#usize = .ok out) (hz : ∀ i, w.val.getD i 0 = 0)
    (R : Run) (hw : mask.weight.val = 1 :: maskTail (List.ofFn R.point)) :
    out.1 = mask.value ∧ ∀ e, out.2.val.getD e 0 = R.maskEntry e := by
  obtain ⟨r1, -, hv⟩ := mask_loop h1 h2 h3 mask _ 0#usize w out rfl h
  refine ⟨r1, fun e ↦ ?_⟩
  have h0 : (0#usize : Usize).val = 0 := by simp
  have hlen : mask.weight.val.length = 1 + 2 * R.rounds := by
    rw [hw, List.length_cons, maskTail_length, List.length_ofFn]; ring
  show vw out.2.val e = _
  rw [hv, h0, hlen]
  unfold Run.maskEntry Run.keysAt
  by_cases h6 : e = 6
  · subst h6; simp [vw, hw]
  · by_cases hm : 6 < e ∧ e < 6 + (1 + 2 * R.rounds)
    · rw [ite_pos' (by omega), ite_neg' h6, dite_pos' hm, vw, hw, show e - 6 = (e - 7) + 1 by omega,
        List.getD_cons_succ, maskTail_getD _ _ (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, show (e - 7) / 2 < R.rounds by omega]
    · rw [ite_neg' (by omega), ite_neg' h6, dite_neg' hm]
      exact hz e

end ZkMode.Extracted
