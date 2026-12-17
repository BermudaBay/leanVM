module

public import Aeneas
public import LeanVM.ZkMode.Extracted.Verifier.Types

/-!
# The extracted verifier's external functions

`verifier::field`'s arithmetic is opaque to the extraction: each operation is the statement's
(`Spec/Field.lean`), and none fails. That the Rust field computes the statement's is not extracted
(`clmul_low`'s integer-multiplication carries); the field's vectors cross-check it.
-/

@[expose] public section

open Aeneas Aeneas.Std Result LeanVM.Parameters

namespace verifier

def field.E.Insts.CoreCloneClone.clone (a : field.E) : Result field.E := ok a
def field.E.Insts.CoreCmpPartialEqE.eq (a b : field.E) : Result Bool := ok (a == b)
def field.E.ZERO : Result field.E := ok 0
def field.E.ONE : Result field.E := ok 1
def field.E.inv (a : field.E) : Result field.E := ok a⁻¹
def field.E.Insts.CoreOpsArithAddEE.add (a b : field.E) : Result field.E := ok (a + b)
def field.E.Insts.CoreOpsArithAddAssignE.add_assign (a b : field.E) : Result field.E := ok (a + b)
def field.E.Insts.CoreOpsArithMulEE.mul (a b : field.E) : Result field.E := ok (a * b)

end verifier
