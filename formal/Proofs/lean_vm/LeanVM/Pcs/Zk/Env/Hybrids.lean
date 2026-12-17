module

public import LeanVM.Pcs.Zk.Env.Transfer

/-!
# The hybrids of an environment

The Merkle-lazy world of an environment (`lazyEnvWorld`): every commitment plants a lazy tree of
level `0` (`plantFirst`) and every opening is the Merkle-lazy opening (`lazyProve`), on the words
that `pick` gives for the handle. The coins of `commit` are drawn there unless `late`; with `late`
they are drawn with those of `prove`. An opened handle keeps the view of its opening (`TrimView`).

* `lazyEnvWorld false (fun _ ↦ realPick)`: the Merkle-lazy step of every commitment;
* `lazyEnvWorld true (pickUpTo j)`: the handles before `j` on the simulator's words.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec

theorem toProbComp_pure {α : Type} (a : α) : (pure a : Rpm.Coins α).toProbComp = pure a := rfl

theorem toProbComp_bind {α β : Type} (c : Rpm.Coins α) (f : α → Rpm.Coins β) :
    (c >>= f).toProbComp = c.toProbComp >>= fun a ↦ (f a).toProbComp :=
  Rpm.Free.interp_bind _ c f

/-- A committed handle of the Merkle-lazy world: the shape, the words, the commitment, the levels
of its lazy tree of level `0`, and the coins of `commit` if drawn. -/
structure LazyEntry where
  shape : Shape
  words : Vector K (2 ^ shape.n)
  commitment : Commitment
  firstLevels : Array (Array Digest256)
  early : Option (LeanPcs.Prover.LaneRandomness K)

/-- **A handle of the Merkle-lazy world**: none (an invalid shape, or a refused opening), a
committed handle not yet opened, or an opened one with the view of its opening. -/
inductive LazySlot where
  | none
  | live (entry : LazyEntry)
  | opened (view : TrimView)

/-- The view of an opening of a handle: the levels, whether the words take the commitment's
values at the recomputed out-of-domain points, and the history of the prover's moves. -/
def LazyEntry.view (e : LazyEntry) (view : ProveView) : TrimView :=
  ⟨(ladder e.shape.n e.shape.logInvRate).getD [],
    (multilinearEval (e.words.toList.map ofK) view.oodPoints.1,
        multilinearEval (e.words.toList.map ofK) view.oodPoints.2) = e.commitment.oodValues,
    view.heard⟩

section Lazy

variable {M : Type → Type} [Monad M] (ops : LazyOps M)

/-- **The Merkle-lazy world's answers**: a call of the model through `ops`; a commitment at a valid
shape plants the lazy tree of level `0` and commits its root with the words' values at the
out-of-domain points, after the coins of `commit` unless `late`; the opening of a live handle is
the Merkle-lazy opening on the words `pick` gives for it, the coins of `commit` used unless
`late`. -/
def lazyAnswer (late : Bool) (pick : Nat → Picker) :
    (q : EnvQuery) → StateT (List LazySlot) M q.Answer
  | .base q => StateT.lift (ops.lift (Rpm.Free.ask q))
  | .commit shape words => fun slots ↦
    if shape.Valid then do
      let early ← if late then pure none
        else some <$> ops.lift (Rpm.liftCoins (sampleCommitRandomness shape))
      let firstLevels ← plantFirst ops shape
      let root := firstRoot shape firstLevels
      let oodPoints ← oodPointsWith ops.perm shape root
      let table := words.toList.map ofK
      let commitment : Commitment :=
        ⟨root, (multilinearEval table oodPoints.1, multilinearEval table oodPoints.2)⟩
      pure (some commitment, slots ++ [.live ⟨shape, words, commitment, firstLevels, early⟩])
    else pure (none, slots ++ [.none])
  | .prove handle n ask => fun slots ↦
    match slots[handle]? with
    | some (.live e) =>
      if h : n = e.shape.n then do
        let claim : AskClaim e.shape.n := ⟨h ▸ ask, (h ▸ ask).valueOf e.words⟩
        let r ← lazyProve ops e.shape e.commitment claim e.firstLevels
          (if late then none else e.early) (pick handle e.shape e.words e.commitment claim)
        pure (r.1, slots.set handle (.opened (e.view r.2)))
      else pure (none, slots)
    | _ => pure (none, slots)

end Lazy

/-- The words of the handles before `j` are the simulator's, the others the distinguisher's. -/
noncomputable def pickUpTo (j : Nat) : Nat → Picker := fun i ↦ if i < j then fakePick else realPick

/-- **The Merkle-lazy game of an environment**, with the oracles `LSpec`: the bit and the handles. -/
def lazyEnvGame (late : Bool) (pick : Nat → Picker) (env : EnvComp Bool) :
    OracleComp LSpec (Bool × List LazySlot) :=
  (env.interp (lazyAnswer lazyOps late pick)).run []

/-- **The Merkle-lazy world of an environment** in the two-oracle random-oracle model. -/
noncomputable def lazyEnvWorld (late : Bool) (pick : Nat → Picker) (env : EnvComp Bool) :
    ProbComp (Bool × List LazySlot) :=
  runRom (simulateQ (lazyImpl plainBase) (lazyEnvGame late pick env))

end LeanPcs.Zk

end
