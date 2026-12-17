module

public import Aeneas
public import LeanVM.ZkMode.Extracted.Terms.Types

/-!
# lean_pcs terms' external functions

`F192::to_limbs` is the three limbs' lanes, `c0` first (`E.limb`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result

def primitives.field.gf2_64x3.F192.to_limbs (x : primitives.field.gf2_64x3.F192) : Result (Array U64 3#usize) :=
  ok (Array.make 3#usize [⟨x.c0.lane.toBitVec⟩, ⟨x.c1.lane.toBitVec⟩, ⟨x.c2.lane.toBitVec⟩])
