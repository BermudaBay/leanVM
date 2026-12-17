module

public import LeanVM.ZkMode.Extracted.Verifier.Funs
public import LeanVM.ZkMode.Rec

/-!
# The extracted recorder refines `Rec`

`Verifier/Funs.lean` is `record.rs` as Charon and Aeneas extract it (`scripts/aeneas/extract.sh`).
Each of its operations, when it returns, returns `Rec`'s: `lift` maps its values to the model's
(`U32`/`Usize` to `Nat`, `Vec` to `List`, the key vectors to functions).
-/

@[expose] public section

namespace ZkMode.Extracted

open Aeneas Aeneas.Std Result LeanVM.Parameters

/-! ## Result and `Vec` facts -/

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  rw [bind_tc_eq]
  cases x using Result.cases with
  | ret a => simp
  | vis e k => simp [vis_not_ok]
  | div => simp [bind_div, div_not_ok]

theorem push_eq_ok {α : Type} {v w : alloc.vec.Vec α} {x : α} :
    alloc.vec.Vec.push v x = .ok w → w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  intro h
  dsimp only at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h; simp
  · exact absurd h fail_not_ok

theorem index_eq_ok {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α} :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x →
      ∀ d, v.val.getD i.val d = x := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  split <;> rename_i h <;> intro e
  · exact absurd e fail_not_ok
  · simp only [Result.ok.injEq] at e; subst e
    intro d; simp at h; simp [List.getD_eq_getElem?_getD, h]

theorem index_usize_eq_ok {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α} :
    alloc.vec.Vec.index_usize v i = .ok x → v.val[i.val]? = some x := by
  unfold alloc.vec.Vec.index_usize
  split <;> rename_i h <;> intro e
  · exact absurd e fail_not_ok
  · simp only [Result.ok.injEq] at e; subst e; simpa using h

theorem sub_eq_ok {x y z : Usize} (h : (x - y : Result Usize) = .ok z) : z.val = x.val - y.val := by
  have := UScalar.sub_equiv x y
  rw [h, Result.match.ok] at this
  omega

theorem add_eq_ok {x y z : Usize} (h : (x + y : Result Usize) = .ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h, Result.match.ok] at this
  omega

theorem bind_eq_ok' {α β : Type} {x : Result α} {f : α → Result β} {b : β} :
    Aeneas.Std.bind x f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  rw [← bind_tc_eq]; exact bind_eq_ok

/-! ## The lift to `Rec` -/

open verifier

def liftSym : zk.record.Sym → Rec.Sym
  | .Const v => .const v
  | .Node i => .node i.val

def liftVar : zk.record.Var → Rec.Var
  | .Hidden i => .hidden i.val
  | .Aux j => .aux j.val

def liftNode : zk.record.Node → Rec.Node
  | .Var v c => .var (liftVar v) c
  | .Lin c a b => .lin c (a.1.val, a.2) (b.map fun b ↦ (b.1.val, b.2))

def liftAux : zk.record.Aux → Rec.AuxKind
  | .Product => .product
  | .Inverse => .inverse

def liftRow (row : Array zk.record.Sym 3#usize) : Rec.Sym × Rec.Sym × Rec.Sym :=
  match row.val with
  | [a, b, c] => (liftSym a, liftSym b, liftSym c)
  | _ => (.const 0, .const 0, .const 0)

/-- The key vectors as functions, `0` past their ends (where the Rust panics). -/
def liftKeys (k : zk.record.Keys) : Rec.Keys := ⟨fun i ↦ k.hidden.val.getD i 0, fun j ↦ k.aux.val.getD j 0⟩

def lift (r : zk.record.Recorder) : Rec.Recorder where
  nodes := r.nodes.val.map liftNode
  rows := r.rows.val.map liftRow
  aux := r.aux.val.map fun a ↦ (a.1.val, liftAux a.2)
  hidden := r.hidden.val
  dry := r.dry
  keys := r.keys.map liftKeys
  values := r.values.val

/-! ## The operations -/

/-- What `push` leaves alone. -/
def Frame (r r' : zk.record.Recorder) : Prop :=
  r'.rows = r.rows ∧ r'.aux = r.aux ∧ r'.hidden = r.hidden ∧ r'.dry = r.dry ∧ r'.keys = r.keys

theorem push_refines {r r' : zk.record.Recorder} {n : zk.record.Node} {s : zk.record.Sym}
    (hb : r.nodes.length < 2 ^ 32) (h : zk.record.Recorder.push r n = .ok (s, r')) :
    (liftSym s, lift r') = (lift r).push (liftNode n) ∧ Frame r r' := by
  rcases r with ⟨nodes, rows, aux, hidden, dry, keys, values⟩
  unfold zk.record.Recorder.push at h
  cases keys with
  | none =>
    simp [bind_eq_ok', Std.lift] at h
    obtain ⟨v1, hp, i1, hs, rfl, rfl⟩ := h
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
    have hv := push_eq_ok hp
    have hi := sub_eq_ok hs
    simp only [hv, Usize.ofNatCore_val_eq, List.length_append, List.length_singleton] at hi
    simp only at hb
    simp [lift, liftSym, Rec.Recorder.push, hv, hi, UScalar.cast_val_eq]
    exact hb
  | some k =>
    simp only at hb
    cases n with
    | Var v c =>
      cases v <;>
      simp [bind_eq_ok', Std.lift, zk.record.Keys.of,
        field.E.Insts.CoreOpsArithAddEE.add] at h <;>
      obtain ⟨x, hx, vs, hvs, ns, hns, i1, hi1, rfl, rfl⟩ := h <;>
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩ <;>
      have hx := index_usize_eq_ok hx <;>
      simp only [U32.cast_Usize_val_eq] at hx <;>
      have hi := sub_eq_ok hi1 <;>
      simp only [push_eq_ok hns, Usize.ofNatCore_val_eq, List.length_append,
        List.length_singleton] at hi <;>
      simp [lift, liftSym, liftNode, liftVar, liftKeys, Rec.Recorder.push, Rec.Recorder.nodeValue,
        Rec.Keys.of, push_eq_ok hns, push_eq_ok hvs, hi, hx, UScalar.cast_val_eq] <;>
      exact hb
    | Lin c a b =>
      obtain ⟨ai, ae⟩ := a
      rcases b with _ | ⟨bi, be⟩ <;>
      simp [bind_eq_ok', Std.lift, field.E.Insts.CoreOpsArithAddEE.add,
        field.E.Insts.CoreOpsArithMulEE.mul, field.E.Insts.CoreOpsArithAddAssignE.add_assign] at h
      · obtain ⟨x, hx, vs, hvs, ns, hns, i1, hi1, rfl, rfl⟩ := h
        refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
        have hx := index_usize_eq_ok hx
        simp only [U32.cast_Usize_val_eq] at hx
        have hi := sub_eq_ok hi1
        simp only [push_eq_ok hns, Usize.ofNatCore_val_eq, List.length_append,
          List.length_singleton] at hi
        simp [lift, liftSym, liftNode, Rec.Recorder.push, Rec.Recorder.nodeValue,
          push_eq_ok hns, push_eq_ok hvs, hi, hx, UScalar.cast_val_eq]
        exact hb
      · obtain ⟨x, hx, y, hy, vs, hvs, ns, hns, i1, hi1, rfl, rfl⟩ := h
        refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
        have hx := index_usize_eq_ok hx
        simp only [U32.cast_Usize_val_eq] at hx
        have hy := index_usize_eq_ok hy
        simp only [U32.cast_Usize_val_eq] at hy
        have hi := sub_eq_ok hi1
        simp only [push_eq_ok hns, Usize.ofNatCore_val_eq, List.length_append,
          List.length_singleton] at hi
        simp [lift, liftSym, liftNode, Rec.Recorder.push, Rec.Recorder.nodeValue,
          push_eq_ok hns, push_eq_ok hvs, hi, hx, hy, UScalar.cast_val_eq]
        exact hb

theorem lin_refines {r r' : zk.record.Recorder} {c : field.E} {a : U32 × field.E}
    {b : Option (U32 × field.E)} {s : zk.record.Sym} (hb : r.nodes.length < 2 ^ 32)
    (h : zk.record.Recorder.lin r c a b = .ok (s, r')) :
    (liftSym s, lift r') = (lift r).push (.lin c (a.1.val, a.2) (b.map fun b ↦ (b.1.val, b.2))) ∧
      Frame r r' :=
  push_refines hb h

theorem value_refines {r : zk.record.Recorder} {x : zk.record.Sym} {v : field.E}
    (h : zk.record.Recorder.value r x = .ok v) : v = (lift r).valueOf (liftSym x) := by
  unfold zk.record.Recorder.value at h
  cases x with
  | Const c => simpa [liftSym, Rec.Recorder.valueOf] using h.symm
  | Node i =>
    simp only [Std.lift, bind_ok, alloc.vec.Vec.index_slice_index] at h
    have := index_usize_eq_ok h
    simp only [U32.cast_Usize_val_eq] at this
    simp [liftSym, Rec.Recorder.valueOf, lift, List.getD_eq_getElem?_getD, this]

/-- The value an auxiliary value of `kind` on `x` and `y` has, for a prover. -/
def auxValue (r : Rec.Recorder) (x y : Rec.Sym) : Rec.AuxKind → E
  | .product => r.valueOf x * r.valueOf y
  | .inverse => (r.valueOf x)⁻¹

/-- `aux` after its `push`: the new node's index and kind join the auxiliary values. -/
theorem aux_finish {r b r' : zk.record.Recorder} {n : zk.record.Node} {a s : zk.record.Sym}
    {kind : zk.record.Aux} (hb : r.nodes.length < 2 ^ 32)
    (hp : zk.record.Recorder.push r n = .ok (a, b))
    (hm : (match a with
      | .Const _ => fail .panic
      | .Node index => do
        let v ← alloc.vec.Vec.push b.aux (index, kind)
        ok (a, { b with aux := v })) = .ok (s, r')) :
    (liftSym s, lift r') =
      (((lift r).push (liftNode n)).1,
        { ((lift r).push (liftNode n)).2 with
          aux := (lift r).aux ++ [((lift r).nodes.length, liftAux kind)] }) := by
  obtain ⟨hpr, hr, haux, hh, hd, hk⟩ := push_refines hb hp
  rw [← hpr]
  cases a with
  | Const _ => exact absurd hm fail_not_ok
  | Node index =>
    simp only at hm
    obtain ⟨v, hv, hm⟩ := bind_eq_ok.mp hm
    simp only [Result.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    have hv := push_eq_ok hv
    simp only [Rec.Recorder.push, Prod.mk.injEq, liftSym, Rec.Sym.node.injEq] at hpr
    simp [lift, hv, haux, hpr.1]

theorem aux_refines {r r' : zk.record.Recorder} {kind : zk.record.Aux} {x y s : zk.record.Sym}
    (hb : r.nodes.length < 2 ^ 32) (ha : r.aux.length < 2 ^ 32)
    (h : zk.record.Recorder.impl.aux r kind x y = .ok (s, r')) :
    (liftSym s, lift r') =
      (lift r).newAux (liftAux kind) (auxValue (lift r) (liftSym x) (liftSym y) (liftAux kind)) := by
  unfold zk.record.Recorder.impl.aux at h
  rcases r with ⟨nodes, rows, aux, hidden, dry, keys, values⟩
  replace ha : aux.val.length < 4294967296 := ha
  have hU : aux.val.length < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  cases keys <;> cases kind <;>
  simp [bind_eq_ok', Std.lift, field.E.ZERO, field.E.Insts.CoreOpsArithAddEE.add,
    field.E.Insts.CoreOpsArithMulEE.mul, field.E.inv] at h
  case none.Product | none.Inverse =>
    obtain ⟨a, b, hp, hm⟩ := h
    rw [aux_finish hb hp hm]
    simp [lift, liftNode, liftVar, liftAux, Rec.Recorder.newAux, UScalar.cast_val_eq,
      Nat.mod_eq_of_lt ha]
  case some.Product =>
    obtain ⟨vx, hvx, vy, hvy, kv, hkv, a, b, hp, hm⟩ := h
    rw [aux_finish hb hp hm]
    obtain rfl := value_refines hvx
    obtain rfl := value_refines hvy
    have hkv := index_usize_eq_ok hkv
    simp only [UScalar.cast_val_eq, Usize.ofNatCore_val_eq,
      UScalarTy.U32_numBits_eq, Nat.reducePow, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hU] at hkv
    simp [lift, liftNode, liftVar, liftAux, liftKeys, auxValue, Rec.Recorder.newAux,
      UScalar.cast_val_eq, Nat.mod_eq_of_lt ha, List.getD_eq_getElem?_getD, hkv]
  case some.Inverse =>
    obtain ⟨vx, hvx, kv, hkv, a, b, hp, hm⟩ := h
    rw [aux_finish hb hp hm]
    obtain rfl := value_refines hvx
    have hkv := index_usize_eq_ok hkv
    simp only [UScalar.cast_val_eq, Usize.ofNatCore_val_eq,
      UScalarTy.U32_numBits_eq, Nat.reducePow, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hU] at hkv
    simp [lift, liftNode, liftVar, liftAux, liftKeys, auxValue, Rec.Recorder.newAux,
      UScalar.cast_val_eq, Nat.mod_eq_of_lt ha, List.getD_eq_getElem?_getD, hkv]

@[simp] theorem liftSym_node (i : U32) : liftSym (.Node i) = .node i.val := rfl
@[simp] theorem liftSym_const (v : field.E) : liftSym (.Const v) = .const v := rfl

@[simp] theorem liftRow_make (a b c : zk.record.Sym) :
    liftRow (Array.make 3#usize [a, b, c]) = (liftSym a, liftSym b, liftSym c) := rfl

theorem add_refines {r r' : zk.record.Recorder} {a b s : zk.record.Sym}
    (hb : r.nodes.length < 2 ^ 32) (h : zk.record.Recorder.add r a b = .ok (s, r')) :
    (liftSym s, lift r') = (lift r).add (liftSym a) (liftSym b) := by
  unfold zk.record.Recorder.add at h
  cases a <;> cases b <;>
  simp only [field.E.ONE, field.E.ZERO, field.E.Insts.CoreOpsArithAddEE.add, bind_ok] at h
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  all_goals exact (lin_refines hb h).1

theorem scale_refines {r r' : zk.record.Recorder} {a s : zk.record.Sym} {e : field.E}
    (hb : r.nodes.length < 2 ^ 32) (h : zk.record.Recorder.scale r a e = .ok (s, r')) :
    (liftSym s, lift r') = (lift r).smul (liftSym a) e := by
  unfold zk.record.Recorder.scale at h
  cases a <;>
  simp only [field.E.ZERO, field.E.Insts.CoreOpsArithMulEE.mul, bind_ok] at h
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · exact (lin_refines hb h).1

theorem mul_refines {r r' : zk.record.Recorder} {a b s : zk.record.Sym}
    (hb : r.nodes.length < 2 ^ 32) (ha : r.aux.length < 2 ^ 32)
    (h : zk.record.Recorder.mul r a b = .ok (s, r')) :
    (liftSym s, lift r') = (lift r).mul (liftSym a) (liftSym b) := by
  unfold zk.record.Recorder.mul at h
  rcases a with a | a <;> rcases b with b | b
  · exact scale_refines hb h
  · exact scale_refines hb h
  · exact scale_refines hb h
  · obtain ⟨⟨z, r1⟩, hz, h⟩ := bind_eq_ok.mp h
    obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hz := aux_refines hb ha hz
    simp only [liftSym_node, auxValue, liftAux] at hz
    simp only [liftSym_node, Rec.Recorder.mul, ← hz]
    simp [lift, push_eq_ok hv]

theorem read_hidden_refines {r r' : zk.record.Recorder} {sent : field.E} {key : Usize}
    {s : zk.record.Sym} (hb : r.nodes.length < 2 ^ 32) (hh : r.hidden.val < 2 ^ 32)
    (h : zk.record.Recorder.read_hidden r sent key = .ok (s, r')) :
    (liftSym s, lift r') = (lift r).read sent := by
  unfold zk.record.Recorder.read_hidden at h
  replace hh : r.hidden.val < 4294967296 := hh
  split at h
  · rename_i hk
    subst hk
    obtain ⟨i, hi, h⟩ := bind_eq_ok'.mp h
    simp only [Std.lift, bind_ok] at h
    have hpr := (push_refines (r := { r with hidden := i }) hb h).1
    rw [hpr]
    have hi := add_eq_ok hi
    simp [lift, liftNode, liftVar, Rec.Recorder.read, Rec.Recorder.push, Rec.Recorder.nodeValue,
      UScalar.cast_val_eq, Nat.mod_eq_of_lt hh, hi]
  · simp [bind_eq_ok'] at h

/-- A check's outcome: the walk goes on (`Ok`) or stops (`Err`, the model's `none`). -/
def liftCheck : core.result.Result Unit VerifierError × zk.record.Recorder → Option Rec.Recorder
  | (.Ok _, r) => some (lift r)
  | (.Err _, _) => none

theorem require_eq_refines {r : zk.record.Recorder} {a b : zk.record.Sym} {e : VerifierError}
    {out : core.result.Result Unit VerifierError × zk.record.Recorder}
    (hb : r.nodes.length < 2 ^ 32) (h : zk.record.Recorder.require_eq r a b e = .ok out) :
    liftCheck out = (lift r).requireEq (liftSym a) (liftSym b) := by
  unfold zk.record.Recorder.require_eq at h
  rcases a with a | a <;> rcases b with b | b
  · simp only [] at h
    split at h
    · rename_i hd
      simp only [Result.ok.injEq] at h; subst h
      simp [liftCheck, Rec.Recorder.requireEq, Rec.Recorder.check, lift, hd]
    · rename_i hd
      simp only [field.E.Insts.CoreCmpPartialEqE.eq, bind_ok, require] at h
      split at h <;> (simp only [Result.ok.injEq, bind_ok] at h; subst h) <;> rename_i hab <;>
        simp_all [liftCheck, Rec.Recorder.requireEq, Rec.Recorder.check, lift]
  all_goals
    obtain ⟨⟨d, r1⟩, hd, h⟩ := bind_eq_ok'.mp h
    simp only [field.E.ONE, field.E.ZERO, bind_ok] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok'.mp h
    simp only [Result.ok.injEq] at h; subst h
    have hd := add_refines hb hd
    simp only [liftSym_node, liftSym_const] at hd
    simp only [liftSym_node, liftSym_const, Rec.Recorder.requireEq, ← hd, liftCheck]
    simp [lift, push_eq_ok hv]

theorem require_nonzero_refines {r : zk.record.Recorder} {a : zk.record.Sym} {e : VerifierError}
    {out : core.result.Result Unit VerifierError × zk.record.Recorder}
    (hb : r.nodes.length < 2 ^ 32) (ha : r.aux.length < 2 ^ 32)
    (h : zk.record.Recorder.require_nonzero r a e = .ok out) :
    liftCheck out = (lift r).requireNonzero (liftSym a) := by
  unfold zk.record.Recorder.require_nonzero at h
  rcases a with a | a
  · simp only [] at h
    split at h
    · rename_i hd
      simp only [Result.ok.injEq] at h; subst h
      simp [liftCheck, Rec.Recorder.requireNonzero, Rec.Recorder.check, lift, hd]
    · rename_i hd
      simp only [field.E.ZERO, bind_ok] at h
      obtain ⟨c, hc, h⟩ := bind_eq_ok'.mp h
      have hs := core.cmp.PartialEq.ne.trait_default.spec field.E.Insts.CoreCmpPartialEqE a 0
        (by simp [field.E.Insts.CoreCmpPartialEqE.eq])
      rw [hc, WP.spec_ok] at hs
      simp only [require] at h
      split at h <;> (simp only [Result.ok.injEq, bind_ok] at h; subst h) <;> rename_i hab <;>
        simp_all [liftCheck, Rec.Recorder.requireNonzero, Rec.Recorder.check, lift]
  · obtain ⟨⟨v, r1⟩, hv, h⟩ := bind_eq_ok'.mp h
    simp only [field.E.ONE, bind_ok] at h
    obtain ⟨w, hw, h⟩ := bind_eq_ok'.mp h
    simp only [Result.ok.injEq] at h; subst h
    have hv := aux_refines hb ha hv
    simp only [liftSym_node, auxValue, liftAux] at hv
    simp only [liftSym_node, Rec.Recorder.requireNonzero, ← hv, liftCheck]
    simp [lift, push_eq_ok hw]

/-! ## The pull-back -/

theorem vec_index_mut_eq_ok {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = .ok (x, back)) :
    v.val[i.val]? = some x ∧ back = alloc.vec.Vec.set v i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok'.mp h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨index_usize_eq_ok hy, rfl⟩

theorem array_index_mut_eq_ok {α : Type} {n : Usize} {v : Array α n} {i : Usize} {x : α}
    {back : α → Array α n} (h : Array.index_mut_usize v i = .ok (x, back)) :
    v.val[i.val]? = some x ∧ back = Aeneas.Std.Array.set v i := by
  unfold Array.index_mut_usize at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok'.mp h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  unfold Array.index_usize at hy
  split at hy
  · exact absurd hy fail_not_ok
  · rename_i hv; simp only [Result.ok.injEq] at hy; subst hy; exact ⟨by simpa using hv, rfl⟩

/-- The Rust's weights are the model's. -/
def WAgree (weights : alloc.vec.Vec field.E) (w : Nat → E) : Prop := ∀ j, weights.val.getD j 0 = w j

/-- The Rust's key weights, by kind, are the model's. -/
def KAgree (keys : Array (alloc.vec.Vec field.E) 2#usize) (k : Rec.Var → E) : Prop :=
  ∃ kh ka : alloc.vec.Vec field.E, keys.val = [kh, ka] ∧
    ∀ i, kh.val.getD i 0 = k (.hidden i) ∧ ka.val.getD i 0 = k (.aux i)

theorem WAgree.set {weights : alloc.vec.Vec field.E} {w : Nat → E} (h : WAgree weights w)
    {i : Usize} {x : E} (hi : i.val < weights.val.length) :
    WAgree (alloc.vec.Vec.set weights i x) (Function.update w i.val x) := by
  intro j
  by_cases hj : j = i.val
  · subst hj; simp [alloc.vec.Vec.set, List.getD_eq_getElem?_getD, hi]
  · simp [alloc.vec.Vec.set, List.getD_eq_getElem?_getD, hj, ← h j]

theorem KAgree.set_hidden {keys : Array (alloc.vec.Vec field.E) 2#usize} {k : Rec.Var → E}
    (hk : KAgree keys k) {v1 : alloc.vec.Vec field.E} (hv1 : keys.val[0]? = some v1) {i : Usize}
    {n : Nat} (hn : i.val = n) (hi : n < v1.val.length) (e : E) :
    KAgree (Aeneas.Std.Array.set keys 0#usize (alloc.vec.Vec.set v1 i e))
      (Function.update k (.hidden n) e) := by
  subst hn
  obtain ⟨kh, ka, hkv, hk⟩ := hk
  rw [hkv] at hv1; simp only [List.getElem?_cons_zero, Option.some.injEq] at hv1; subst hv1
  refine ⟨alloc.vec.Vec.set kh i e, ka, by simp [Aeneas.Std.Array.set, hkv], fun j ↦ ?_⟩
  by_cases hj : j = i.val
  · subst hj; simp [alloc.vec.Vec.set, List.getD_eq_getElem?_getD, hi, ← (hk i.val).2]
  · simp [alloc.vec.Vec.set, List.getD_eq_getElem?_getD, hj, ← (hk j).1, ← (hk j).2]

theorem KAgree.set_aux {keys : Array (alloc.vec.Vec field.E) 2#usize} {k : Rec.Var → E}
    (hk : KAgree keys k) {v1 : alloc.vec.Vec field.E} (hv1 : keys.val[1]? = some v1) {i : Usize}
    {n : Nat} (hn : i.val = n) (hi : n < v1.val.length) (e : E) :
    KAgree (Aeneas.Std.Array.set keys 1#usize (alloc.vec.Vec.set v1 i e))
      (Function.update k (.aux n) e) := by
  subst hn
  obtain ⟨kh, ka, hkv, hk⟩ := hk
  rw [hkv] at hv1; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at hv1; subst hv1
  refine ⟨kh, alloc.vec.Vec.set ka i e, by simp [Aeneas.Std.Array.set, hkv], fun j ↦ ?_⟩
  by_cases hj : j = i.val
  · subst hj; simp [alloc.vec.Vec.set, List.getD_eq_getElem?_getD, hi, ← (hk i.val).1]
  · simp [alloc.vec.Vec.set, List.getD_eq_getElem?_getD, hj, ← (hk j).1, ← (hk j).2]

theorem KAgree.get {keys : Array (alloc.vec.Vec field.E) 2#usize} {k : Rec.Var → E}
    (hk : KAgree keys k) {kind : Nat} {v1 : alloc.vec.Vec field.E} (hv1 : keys.val[kind]? = some v1)
    {i : Nat} {x : E} (hx : v1.val[i]? = some x) :
    x = k (if kind = 0 then .hidden i else .aux i) := by
  obtain ⟨kh, ka, hkv, hk⟩ := hk
  rw [hkv] at hv1
  rcases kind with _ | _ | kind <;> simp at hv1 <;> subst hv1
  · simpa [List.getD_eq_getElem?_getD, hx] using (hk i).1
  · simpa [List.getD_eq_getElem?_getD, hx] using (hk i).2

/-- One step of `Rec.pull`. -/
def pstep (nodes : List Rec.Node) (i : Nat) :
    (Nat → E) × (Rec.Var → E) × E → (Nat → E) × (Rec.Var → E) × E
  | (w, k, c) => match nodes[i]? with
    | some (.var v c') => (w, Function.update k v (k v + w i), c + w i * c')
    | some (.lin c' a b) =>
      ((b.map (Rec.bump (Rec.bump w (w i) a) (w i))).getD (Rec.bump w (w i) a), k, c + w i * c')
    | none => (w, k, c)

theorem pull_succ (nodes : List Rec.Node) (i : Nat) (st : (Nat → E) × (Rec.Var → E) × E) :
    Rec.pull nodes (i + 1) st = Rec.pull nodes i (pstep nodes i st) := by
  rcases st with ⟨w, k, c⟩; rfl

theorem body_cont {nodes weights weights' : alloc.vec.Vec _} {keys keys'} {c c' : field.E}
    {idx idx' : Usize} {w : Nat → E} {k : Rec.Var → E} (hw : WAgree weights w) (hk : KAgree keys k)
    (h : zk.record.Recorder.pull_back_loop.body nodes weights keys c idx =
      .ok (.cont (weights', keys', c', idx'))) :
    idx'.val + 1 = idx.val ∧
      WAgree weights' (pstep (nodes.val.map liftNode) idx'.val (w, k, c)).1 ∧
      KAgree keys' (pstep (nodes.val.map liftNode) idx'.val (w, k, c)).2.1 ∧
      c' = (pstep (nodes.val.map liftNode) idx'.val (w, k, c)).2.2 := by
  unfold zk.record.Recorder.pull_back_loop.body at h
  split at h
  · rename_i hpos
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok'.mp h
    obtain ⟨wt, hwt, h⟩ := bind_eq_ok'.mp h
    obtain ⟨nd, hnd, h⟩ := bind_eq_ok'.mp h
    have hi1 := sub_eq_ok hi1
    have hstep : i1.val + 1 = idx.val := by scalar_tac
    have hwt := index_usize_eq_ok (by rwa [alloc.vec.Vec.index_slice_index] at hwt)
    have hnd := index_usize_eq_ok (by rwa [alloc.vec.Vec.index_slice_index] at hnd)
    have hwi : wt = w i1.val := by rw [← hw]; simp [List.getD_eq_getElem?_getD, hwt]
    have hlen : i1.val < weights.val.length := (List.getElem?_eq_some_iff.mp hwt).1
    subst hwi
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
      obtain ⟨he2, rfl⟩ := vec_index_mut_eq_ok he1 <;>
      simp only [U32.cast_Usize_val_eq] at he2 <;>
      have hx := hk.get hv2 he2 <;>
      simp at hx <;>
      subst hx <;>
      refine ⟨hstep, ?_⟩ <;>
      simp only [pstep, List.getElem?_map, hnd, Option.map_some, liftNode, liftVar]
      · exact ⟨hw, hk.set_hidden hv2 (U32.cast_Usize_val_eq vi) (List.getElem?_eq_some_iff.mp he2).1 _,
          trivial⟩
      · exact ⟨hw, hk.set_aux hv2 (U32.cast_Usize_val_eq vi) (List.getElem?_eq_some_iff.mp he2).1 _,
          trivial⟩
    · simp only [field.E.Insts.CoreOpsArithMulEE.mul, field.E.Insts.CoreOpsArithAddAssignE.add_assign,
        bind_ok, Std.lift] at h
      obtain ⟨⟨e2, back⟩, he2, h⟩ := bind_eq_ok'.mp h
      obtain ⟨he3, rfl⟩ := vec_index_mut_eq_ok he2
      simp only [U32.cast_Usize_val_eq] at he3
      have hea : e2 = w ai.val := by rw [← hw]; simp [List.getD_eq_getElem?_getD, he3]
      subst hea
      have hwa := hw.set (i := UScalar.cast .Usize ai) (x := w ai.val + w i1.val * ae)
        (by simpa using (List.getElem?_eq_some_iff.mp he3).1)
      simp only [U32.cast_Usize_val_eq] at hwa
      rcases b with _ | ⟨bi, be⟩
      · simp at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        refine ⟨hstep, ?_⟩
        simp only [pstep, List.getElem?_map, hnd, Option.map_some, liftNode, Option.map_none,
          Option.getD_none]
        refine ⟨?_, hk, trivial⟩
        simpa [Rec.bump] using hwa
      · simp only at h
        obtain ⟨⟨e6, back1⟩, he6, h⟩ := bind_eq_ok'.mp h
        obtain ⟨he7, rfl⟩ := vec_index_mut_eq_ok he6
        simp at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp only [U32.cast_Usize_val_eq] at he7
        have heb : e6 = Function.update w ai.val (w ai.val + w i1.val * ae) bi.val := by
          rw [← hwa]; simp only [alloc.vec.Vec.set_val_eq, U32.cast_Usize_val_eq] at he7
          simp [List.getD_eq_getElem?_getD, he7]
        subst heb
        have hwb := hwa.set (i := UScalar.cast .Usize bi)
          (x := Function.update w ai.val (w ai.val + w i1.val * ae) bi.val + w i1.val * be)
          (by simpa using (List.getElem?_eq_some_iff.mp he7).1)
        simp only [U32.cast_Usize_val_eq] at hwb
        refine ⟨hstep, ?_⟩
        simp only [pstep, List.getElem?_map, hnd, Option.map_some, liftNode, Option.getD_some]
        refine ⟨?_, hk, trivial⟩
        simpa [Rec.bump] using hwb
  · simp at h

theorem pull_loop (nodes : alloc.vec.Vec zk.record.Node) :
    ∀ (n : Nat) (idx : Usize) (weights : alloc.vec.Vec field.E) keys (c : field.E) (w : Nat → E)
      (k : Rec.Var → E) out, idx.val = n → WAgree weights w → KAgree keys k →
      zk.record.Recorder.pull_back_loop nodes weights keys c idx = .ok out →
      out.2 = (Rec.pull (nodes.val.map liftNode) n (w, k, c)).2.2 ∧
        KAgree out.1 (Rec.pull (nodes.val.map liftNode) n (w, k, c)).2.1 := by
  intro n
  induction n with
  | zero =>
    intro idx weights keys c w k out hn hw hk h
    unfold zk.record.Recorder.pull_back_loop at h
    rw [loop] at h
    unfold zk.record.Recorder.pull_back_loop.body at h
    have : ¬ idx > 0#usize := by scalar_tac
    simp only [this, ite_false, bind_ok] at h
    simp only [Result.ok.injEq] at h
    subst h
    exact ⟨rfl, hk⟩
  | succ n ih =>
    intro idx weights keys c w k out hn hw hk h
    unfold zk.record.Recorder.pull_back_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    rcases cf with ⟨weights', keys', c', idx'⟩ | ⟨keys', c'⟩
    · obtain ⟨hs, hw', hk', hc'⟩ := body_cont hw hk hcf
      have hn' : idx'.val = n := by omega
      rw [hn'] at hw' hk' hc'
      rw [pull_succ]
      have e : pstep (nodes.val.map liftNode) n (w, k, c) =
          ((pstep (nodes.val.map liftNode) n (w, k, c)).1,
            (pstep (nodes.val.map liftNode) n (w, k, c)).2.1, c') := by rw [hc']
      rw [e]
      exact ih idx' weights' keys' c' _ _ out hn' hw' hk' h
    · exfalso
      unfold zk.record.Recorder.pull_back_loop.body at hcf
      have : idx > 0#usize := by scalar_tac
      simp [this, bind_eq_ok', field.E.Insts.CoreOpsArithMulEE.mul,
        field.E.Insts.CoreOpsArithAddAssignE.add_assign, Std.lift] at hcf
      obtain ⟨_, -, _, -, nd, -, hm⟩ := hcf
      rcases nd with ⟨v, c1⟩ | ⟨c1, ⟨i, e1⟩, b⟩
      · rcases v with _ | _ <;> simp [bind_eq_ok'] at hm
      · rcases b with _ | ⟨_, _⟩ <;> simp [bind_eq_ok'] at hm

theorem from_elem_zero {n : Usize} {v : alloc.vec.Vec field.E}
    (h : alloc.vec.from_elem_global field.E.Insts.CoreCloneClone 0 n = .ok v) :
    ∀ i, v.val.getD i 0 = 0 := by
  have hs := alloc.vec.from_elem_global_spec field.E.Insts.CoreCloneClone 0 n rfl
  rw [h, WP.spec_ok] at hs
  intro i
  simp [hs.1, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- **`Recorder::pull_back` is `Rec.pull`**: when it returns, its constant is the model's, and its
key weights, by kind, are the model's, for the weights `weights` on the nodes. -/
theorem pull_back_refines {r : zk.record.Recorder} {weights : alloc.vec.Vec field.E} {out}
    (h : zk.record.Recorder.pull_back r weights = .ok out) :
    out.2 = (Rec.pull (lift r).nodes (lift r).nodes.length
        (fun j ↦ weights.val.getD j 0, fun _ ↦ 0, 0)).2.2 ∧
      KAgree out.1 (Rec.pull (lift r).nodes (lift r).nodes.length
        (fun j ↦ weights.val.getD j 0, fun _ ↦ 0, 0)).2.1 := by
  unfold zk.record.Recorder.pull_back at h
  obtain ⟨_, -, h⟩ := bind_eq_ok'.mp h
  simp only [field.E.ZERO, bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok'.mp h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok'.mp h
  have hz := from_elem_zero hv
  have hz1 := from_elem_zero hv1
  have := pull_loop r.nodes r.nodes.length (alloc.vec.Vec.len r.nodes) weights _ 0
    (fun j ↦ weights.val.getD j 0) (fun _ ↦ 0) out (by simp) (fun _ ↦ rfl)
    ⟨v, v1, rfl, fun i ↦ ⟨hz i, hz1 i⟩⟩ h
  simpa [lift] using this

end ZkMode.Extracted