module

public import Aeneas
public import LeanVM.ZkMode.Extracted.Verifier.TypesExternal

/-!
# `lean_vm_zk`'s external types

The verifier crate is opaque to this extraction (`scripts/aeneas/extract.sh`): `E` is the verifier's
(`Verifier/TypesExternal.lean`) and `K` the statement's (`Spec/Field.lean`).
-/

@[expose] public section

namespace verifier

/-- `verifier::field::K`. -/
abbrev field.K : Type := LeanVM.Parameters.K

end verifier
