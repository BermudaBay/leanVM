module

public import Aeneas
public import Spec.Field

/-!
# The extracted verifier's external types

`verifier::field::E` is opaque to the extraction (`scripts/aeneas/extract.sh`): it is the statement's
`E` (`Spec/Field.lean`), on which the model is stated. `verifier::transcript::Transcript` is opaque
too: the Fiat–Shamir sponge is modelled, as the scalars the proof sends and the challenges drawn.
-/

@[expose] public section

namespace verifier

/-- `verifier::field::E`. -/
abbrev field.E : Type := LeanVM.Parameters.E

/-- `verifier::field::Scaled`, multiplication by `r` through a table: `r`. -/
abbrev field.Scaled : Type := field.E

/-- `verifier::transcript::Transcript`, modelled: the scalars the proof still sends, read in order,
and the challenges still to draw, in order. -/
structure transcript.Transcript where
  sent : List field.E
  coins : Nat → field.E

end verifier
