module

public import Aeneas
public import LeanVM.ZkMode.Extracted.Terms.Types

/-!
# lean_pcs terms' external functions

`F192` is `E`: `to_limbs` and `from_limbs` its three limbs' lanes, `c0` first (`E.limb`), a word `F64`
the limb `ofK`, the arithmetic `E`'s. `eq_table`, the parallel `ring_sums` and `evaluate_lanes` are
`opaque`: the theorems take what they return as hypotheses (`ring_sums` its sequential twin's, which
a test checks).
-/

@[expose] public section

open Aeneas Aeneas.Std Result LeanVM.Parameters

def primitives.field.gf2_64x3.F192.to_limbs (x : primitives.field.gf2_64x3.F192) : Result (Array U64 3#usize) :=
  ok (Array.make 3#usize [⟨x.c0.lane.toBitVec⟩, ⟨x.c1.lane.toBitVec⟩, ⟨x.c2.lane.toBitVec⟩])

def primitives.field.gf2_64x3.F192.from_limbs (l : Array U64 3#usize) : Result primitives.field.gf2_64x3.F192 :=
  ok ⟨⟨⟨(l.val.getD 0 0#u64).bv⟩⟩, ⟨⟨(l.val.getD 1 0#u64).bv⟩⟩, ⟨⟨(l.val.getD 2 0#u64).bv⟩⟩⟩

def primitives.field.gf2_64x3.F192.ZERO : Result primitives.field.gf2_64x3.F192 := ok 0

def primitives.field.gf2_64x3.F192.ONE : Result primitives.field.gf2_64x3.F192 := ok 1

def primitives.field.gf2_64x3.F192.Insts.CoreCloneClone.clone (x : primitives.field.gf2_64x3.F192) :
    Result primitives.field.gf2_64x3.F192 :=
  ok x

def primitives.field.gf2_64x3.F192.Insts.CoreConvertFromF64.from (x : U64) :
    Result primitives.field.gf2_64x3.F192 :=
  ok (ofK ⟨⟨x.bv⟩⟩)

def primitives.field.gf2_64x3.F192.Insts.CoreOpsArithAddAssignF192.add_assign
    (a b : primitives.field.gf2_64x3.F192) : Result primitives.field.gf2_64x3.F192 :=
  ok (a + b)

def primitives.field.gf2_64x3.F192.Insts.CoreOpsArithMulF192F192.mul
    (a b : primitives.field.gf2_64x3.F192) : Result primitives.field.gf2_64x3.F192 :=
  ok (a * b)

opaque primitives.multilinear.eq_table : Slice primitives.field.gf2_64x3.F192 →
  Result (alloc.vec.Vec primitives.field.gf2_64x3.F192)

opaque lean_pcs_prover.whir.terms.ring_sums : Slice U64 → Usize → Slice primitives.field.gf2_64x3.F192 →
  Usize → Result (alloc.vec.Vec U64)

opaque lean_pcs_prover.evaluate_lanes : Slice U64 → Slice primitives.field.gf2_64x3.F192 → Usize →
  Result (alloc.vec.Vec primitives.field.gf2_64x3.F192 × primitives.field.gf2_64x3.F192)
