module

public import Aeneas
public import LeanVM.ZkMode.Extracted.Verifier.TypesExternal

/-!
# `lean_vm_zk`'s external types

The verifier crate is opaque to this extraction (`scripts/aeneas/extract.sh`): `E` is the verifier's
(`Verifier/TypesExternal.lean`), `K` the statement's (`Spec/Field.lean`), a digest its 32 bytes.
-/

@[expose] public section

namespace verifier

/-- `verifier::field::K`. -/
abbrev field.K : Type := LeanVM.Parameters.K

/-- `verifier::hash::Digest`, 32 bytes. -/
abbrev hash.Digest : Type := Aeneas.Std.Array Aeneas.Std.U8 32#usize

end verifier
