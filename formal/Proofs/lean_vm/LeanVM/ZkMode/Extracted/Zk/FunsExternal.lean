module

public import Aeneas
public import LeanVM.ZkMode.Extracted.Zk.Types
public import LeanVM.Parameters.CleanField

/-!
# `lean_vm_zk`'s external functions

`K`'s arithmetic is the statement's (`Spec/Field.lean`), as `E`'s is (`Verifier/FunsExternal.lean`);
`inv` maps zero to zero in both. `E::limb(i)` is limb `i`, the coefficient of `y^i`, and panics past
`2`. `core::mem::take` leaves the default.
-/

@[expose] public section

open Aeneas Aeneas.Std Result LeanVM.Parameters

namespace verifier

def field.K.ZERO : Result field.K := ok 0
def field.K.inv (a : field.K) : Result field.K := ok a⁻¹
def field.K.Insts.CoreOpsArithAddKK.add (a b : field.K) : Result field.K := ok (a + b)
def field.K.Insts.CoreOpsArithMulKK.mul (a b : field.K) : Result field.K := ok (a * b)
def field.K.Insts.CoreCmpPartialEqK.eq (a b : field.K) : Result Bool := ok (decide (a = b))
def field.E.limb (e : field.E) (i : Usize) : Result field.K :=
  if h : i.val < 3 then ok (LeanVM.Parameters.E.limb e ⟨i.val, h⟩) else fail .panic

end verifier

def core.mem.take {T : Type} (d : core.default.Default T) (x : T) : Result (T × T) := do
  let y ← d.default
  ok (x, y)

def alloc.vec.Vec.Insts.CoreDefaultDefault.default (T : Type) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)
