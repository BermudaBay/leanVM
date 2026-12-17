module

public import Aeneas
public import LeanVM.ZkMode.Extracted.Pads.Types

/-!
# `fiat_shamir_prover`'s external functions

`F192`'s addition is `E`'s (`Spec/Field.lean`), as the verifier's is.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

def primitives.field.gf2_64x3.F192.Insts.CoreOpsArithAddF192F192.add
    (a b : primitives.field.gf2_64x3.F192) : Result primitives.field.gf2_64x3.F192 :=
  ok (a + b)
