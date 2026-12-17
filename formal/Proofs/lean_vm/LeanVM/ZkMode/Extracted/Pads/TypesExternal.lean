module

public import Aeneas
public import Spec.Field

/-!
# `fiat_shamir_prover`'s external types

The `primitives` crate is opaque to this extraction (`scripts/aeneas/extract.sh`): the prover's
`F192` is the field `E`, as the verifier's is (`Verifier/TypesExternal.lean`).
-/

@[expose] public section

namespace primitives

/-- `primitives::field::gf2_64x3::F192`. -/
abbrev field.gf2_64x3.F192 : Type := LeanVM.Parameters.E

end primitives
