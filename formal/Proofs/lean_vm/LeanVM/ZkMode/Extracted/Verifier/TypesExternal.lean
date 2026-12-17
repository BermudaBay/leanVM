module

public import Aeneas
public import Spec.Field

/-!
# The extracted verifier's external types

`verifier::field::E` is opaque to the extraction (`scripts/aeneas/extract.sh`): it is the statement's
`E` (`Spec/Field.lean`), on which the model is stated.
-/

@[expose] public section

namespace verifier

/-- `verifier::field::E`. -/
abbrev field.E : Type := LeanVM.Parameters.E

end verifier
