module

public import LeanVM.ZkMode.Reject
public import LeanVM.Pcs.Zk.Env.Main

/-!
# zk-mode proofs over the random permutation

The zk proof as an environment of Lemma Z (`LeanPcs.Zk.EnvComp`): it commits the stack, runs the
walk, which reads each hidden padded scalar `x + k` between its Fiat–Shamir challenges (calls of `π`),
sends the auxiliary scalars, runs the outer proof per message (`τ`, the mask's sum, `α`, each round's
message then `r_i`, the sides, `γ`), commits the key vector, reads `δ`, and opens both commitments on
their weights; a distinguisher with `π` and `π⁻¹` then reads the view.

* `MComp`: a stage that reads messages on its contexts between its calls; `logged`, `toComp`.
* `Walk`: what the walk fixes (the stack's weight and binding, the record, the rounds).
* `Proto`: the statement's public side; its Fiat–Shamir stages are any computations of the model on
  the transcript so far (`walk` an `MComp`, `outer` an `OuterFs`, `final`).
* `FsSecret`: the stack, each hidden scalar's value on the walk's context as it is read, the
  auxiliary values.
* `attempt`: one proof. It recomputes each commitment's OOD points (`oodPointsWith`, as the prover's
  transcript does) and gives up, before anything reads a value the check protects, when a predicate
  of `Run.Good` fails: the OOD part's rank at the stack's points, `α ≠ 0` as `α` is drawn, the rest
  of the stack's and the outer proof's before the sides (`outerProver`), then the key's rank.
  `tries`: at most `n` attempts (§4.1, `MAX_ZK_ATTEMPTS`).
* `zkReal`: the honest prover's world; `zkReal_commitsAtMost`: two commitments an attempt;
  `attempt_calls`: an attempt's calls of `π`, `Proto.attemptCalls`.
* `FsSecret.Valid`: the record holds at every walk and reads the walk stage returns.
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanPcs.Zk Classical

/-! ## The model -/

/-- **What the walk's challenges fix**: the stack's claim weight and binding, the padded scalars, the
record and the outer proof's rounds. -/
structure Walk where
  stackTerms : List Term
  binding : Vector UInt8 32
  padded : Nat
  rows : Nat
  record : Fin rows → Fin 3 → Affine padded
  rounds : Nat
  rows_fit : rows + 2 ≤ 2 ^ rounds

/-- The stack claim's weight: its terms' (`termsWeight`). -/
def Walk.stackWeight (w : Walk) : Nat → E := termsWeight w.stackTerms

/-- The key commitment's variables at a walk: `Run.keyVars`, which reads the counts alone. -/
def Walk.keyVars (w : Walk) : Nat := (keyPlace (6 + (1 + 2 * w.rounds) + w.padded)).1

/-- Every result of `c` satisfies `P`. -/
def _root_.Rpm.Free.Returns {Q : Type} {A : Q → Type} {α : Type} (P : α → Prop) : Free Q A α → Prop
  | .pure a => P a
  | .query _ k => ∀ r, Rpm.Free.Returns P (k r)

/-- The outer proof's challenges `τ`, `α`, `r`, `γ`. -/
abbrev OuterCh (l : Nat) : Type := (Fin l → E) × E × (Fin l → E) × E

/-- **The `Run` of an attempt**: the walk, the stack's mask place and OOD points, the outer
challenges, the key's OOD points and `δ`. -/
def Walk.run (w : Walk) (vars maskAt : Nat) (ptsS : List E × List E) (oc : OuterCh w.rounds)
    (ptsK : List E × List E) (δ : E) : Run where
  stackVars := vars
  stackOod := ptsS
  stackTerms := w.stackTerms
  stackMaskAt := maskAt
  keyOod := ptsK
  padded := w.padded
  rows := w.rows
  record := w.record
  rounds := w.rounds
  rows_fit := w.rows_fit
  tau := oc.1
  alpha := oc.2.1
  point := oc.2.2.1
  gamma := oc.2.2.2
  delta := δ

/-! ## Stages that read messages -/

/-- A query of a stage that reads messages: a call of the model, or the next message on a context. -/
inductive MQuery (C : Type) where
  | base (q : Rpm.Query)
  | read (ctx : C)

@[reducible] def MQuery.Answer {C : Type} (M : Type) : MQuery C → Type
  | .base q => q.Answer
  | .read _ => M

/-- **A stage that reads messages**: calls of the model, and reads of the next message on a public
context the stage chose (its transcript so far). -/
abbrev MComp (C M α : Type) : Type := Free (MQuery C) (MQuery.Answer M) α

/-- A read is free; a call costs its calls of `π`. -/
def MQuery.cost {C : Type} : MQuery C → Nat
  | .base q => Rpm.permutationCallCost q
  | .read _ => 0

/-- Every read of the stage is on a context satisfying `P`. -/
def ReadsOn {C M α : Type} (P : C → Prop) : MComp C M α → Prop
  | .pure _ => True
  | .query (.base _) k => ∀ r, ReadsOn P (k r)
  | .query (.read ctx) k => P ctx ∧ ∀ r, ReadsOn P (k r)

/-- A computation of the model as a stage's. -/
def liftB {C M α : Type} (c : Rpm.Comp α) : MComp C M α := c.interp fun q ↦ Free.ask (MQuery.base q)

/-- **A stage, its reads logged** in order: each context and message. -/
def MComp.logged {C M α : Type} : MComp C M α → MComp C M (α × List (C × M))
  | .pure a => .pure (a, [])
  | .query (.base q) k => .query (.base q) fun r ↦ MComp.logged (k r)
  | .query (.read c) k => .query (.read c) fun m ↦ (fun x ↦ (x.1, (c, m) :: x.2)) <$> MComp.logged (k m)

/-- The handler of `toComp`. -/
def MQuery.toComp {C M : Type} (ans : C → Rpm.Comp M) : (q : MQuery C) → Rpm.Comp (q.Answer M)
  | .base q => Free.ask q
  | .read ctx => ans ctx

/-- **A stage, its reads answered by `ans`**, as a computation of the model. -/
def MComp.toComp {C M α : Type} (ans : C → Rpm.Comp M) (c : MComp C M α) : Rpm.Comp α :=
  c.interp (MQuery.toComp ans)

/-- The rounds' history: each round's message and challenge. -/
abbrev Hist : Type := List ((E × E) × E)

/-- **The outer proof's rounds as a stage**: each reads its message on the rounds so far, then `P`
draws `r_i` on them and the message. -/
def roundsM (P : Hist → E × E → Rpm.Comp E) : (n : Nat) → Hist →
    MComp Hist (E × E) ((Fin n → E × E) × (Fin n → E))
  | 0, _ => pure (Fin.elim0, Fin.elim0)
  | n + 1, h => do
    let m ← (Free.ask (MQuery.read h) : MComp Hist (E × E) (E × E))
    let ρ ← liftB (P h m)
    let rest ← roundsM P n (h ++ [(m, ρ)])
    pure (Fin.cons m rest.1, Fin.cons ρ rest.2)

/-- **The outer proof's Fiat–Shamir stages** (`spartan.rs:67-88`): `τ`, `α` on the mask's sum, each
`r_i` on the rounds so far and its message, `γ` on the rounds and the sides. -/
structure OuterFs (l : Nat) where
  tau : Rpm.Comp (Fin l → E)
  alpha : (Fin l → E) → E → Rpm.Comp E
  point : (Fin l → E) → E → E → Hist → E × E → Rpm.Comp E
  gamma : (Fin l → E) → E → E → (Fin l → E × E) → (Fin l → E) → (E × E) × E → Rpm.Comp E

/-- The stages' calls of `π`: at most `a`, `b`, `c` a round, `d`. -/
def OuterFs.CallsAtMost {l : Nat} (o : OuterFs l) (a b c d : Nat) : Prop :=
  o.tau.QueryCostAtMost Rpm.permutationCallCost a ∧
    (∀ t x, (o.alpha t x).QueryCostAtMost Rpm.permutationCallCost b) ∧
    (∀ t x y h m, (o.point t x y h m).QueryCostAtMost Rpm.permutationCallCost c) ∧
    ∀ t x y ms ρ sd, (o.gamma t x y ms ρ sd).QueryCostAtMost Rpm.permutationCallCost d

/-- **The statement's public side**: the stack's shape and mask place, the key's rate, and the
Fiat–Shamir stages, each any computation of the model on the transcript so far: the walk, which
reads the hidden padded scalars between its challenges (on its contexts `Ctx`), on the stack's
commitment; the outer proof's on the padded scalars; then `δ` and the key's binding on the outer
proof and the key's commitment. -/
structure Proto where
  stackShape : LeanPcs.Shape
  stackMaskAt : Nat
  keyRate : Nat
  Ctx : Type
  walk : LeanPcs.Commitment → MComp Ctx E Walk
  outer : LeanPcs.Commitment → (w : Walk) → (Fin w.padded → E) → OuterFs w.rounds
  final : LeanPcs.Commitment → (w : Walk) → (Fin w.padded → E) → OuterCh w.rounds → OuterView w.rounds →
    LeanPcs.Commitment → Rpm.Comp (E × Vector UInt8 32)
  /-- The stages' calls of `π`, the key commitment's largest variables and the most rounds, what
  the transcript's shape fixes. -/
  walkCalls : Nat
  tauCalls : Nat
  alphaCalls : Nat
  pointCalls : Nat
  gammaCalls : Nat
  finalCalls : Nat
  keyVarsMax : Nat
  roundsMax : Nat
  walk_calls : ∀ c, (walk c).QueryCostAtMost MQuery.cost walkCalls
  walk_bounds : ∀ c, (walk c).Returns fun w ↦ w.keyVars ≤ keyVarsMax ∧ w.rounds ≤ roundsMax
  outer_calls : ∀ c w x, (outer c w x).CallsAtMost tauCalls alphaCalls pointCalls gammaCalls
  final_calls : ∀ c w x oc o cK, (final c w x oc o cK).QueryCostAtMost Rpm.permutationCallCost finalCalls

/-- **The calls of `π` of one attempt**: the stack's `2 n` OOD coordinates, the walk's and the outer
proof's stages, the key's `2 n_K` OOD coordinates and the last stage. The commitments and openings
are the environment's, counted by Lemma Z. -/
def Proto.attemptCalls (p : Proto) : Nat :=
  2 * p.stackShape.n + p.walkCalls + (p.tauCalls + p.alphaCalls + p.roundsMax * p.pointCalls + p.gammaCalls) +
    2 * p.keyVarsMax + p.finalCalls

/-- **What the witness fixes**: the plain stack; each hidden scalar's value on the walk's context
as it is read; the auxiliary values at the finished walk, from the contexts read. -/
structure FsSecret (C : Type) where
  stack : Nat → K
  hidden : (Fin 16 → K) → C → E
  aux : (Fin 16 → K) → Walk → List C → List E

/-- **The padded scalars' values** at a walk and its reads: the hidden ones read, then the
auxiliary. -/
def FsSecret.vals {C : Type} (s : FsSecret C) (mS : Fin 16 → K) (w : Walk) (log : List (C × E)) :
    Fin w.padded → E :=
  fun i ↦ ((log.map fun x ↦ s.hidden mS x.1) ++ s.aux mS w (log.map Prod.fst)).getD i 0

/-- **The sent padded scalars**: the hidden ones as read, the auxiliary `u`. -/
def sentOf {C : Type} (w : Walk) (log : List (C × E)) (u : Fin w.padded → E) : Fin w.padded → E :=
  fun i ↦ if i.val < log.length then (log.map Prod.snd).getD i 0 else u i

/-- **The record holds at the padded scalars' values `v`**: each row's sides multiply. -/
def Walk.Holds (w : Walk) (v : Fin w.padded → E) : Prop :=
  ∀ x : Fin w.rows, (w.record x 0).eval v * (w.record x 1).eval v = (w.record x 2).eval v

/-- **A valid witness**: at every walk and reads the statement's walk stage can produce and every
stack mask, the padded scalars' values satisfy the record. `Rec.rows_hold` derives it from the
plain walk's acceptance. -/
def FsSecret.Valid (p : Proto) (s : FsSecret p.Ctx) : Prop :=
  ∀ cS, ((p.walk cS).logged).Returns fun x ↦ ∀ mS, x.1.Holds (s.vals mS x.1 x.2)

/-- The witness at a `Run` of a walk and its reads. -/
def FsSecret.at {C : Type} (s : FsSecret C) (w : Walk) (log : List (C × E)) (vars maskAt : Nat)
    (ptsS : List E × List E) (oc : OuterCh w.rounds) (ptsK : List E × List E) (δ : E) :
    Secret (w.run vars maskAt ptsS oc ptsK δ) :=
  ⟨s.stack, fun mS ↦ s.vals mS w log⟩

/-- **The view of a proof**: the stack's commitment, the walk, the stack claim's value `T` and
opening, the padded scalars, the outer proof, the key's commitment and opening. -/
structure FsView where
  stack : LeanPcs.Commitment
  walk : Walk
  claim : E
  stackProof : Option Compile.Proof
  sent : Fin walk.padded → E
  outer : OuterView walk.rounds
  key : LeanPcs.Commitment
  keyProof : Option Compile.Proof

/-! ## The predicates the prover checks -/

/-- **The OOD part at the stack's points**: their lengths, the mask's fit and the rank `6` of the
two OOD answers on the mask. -/
def OodGood (n maskAt : Nat) (pts : List E × List E) : Prop :=
  pts.1.length = n ∧ pts.2.length = n ∧ maskAt + 16 ≤ 2 ^ n ∧
    (maskMatrix 16 (keyWeights n pts.1 pts.2) maskAt).rank = 6

/-- **The stack's and the outer proof's predicates** of `Run.Good`. -/
def StackGood (r : Run) : Prop :=
  r.stackOod.1.length = r.stackVars ∧ r.stackOod.2.length = r.stackVars ∧
    r.stackMaskAt + 16 ≤ 2 ^ r.stackVars ∧
    (maskMatrix 16 (stackWeights r.stackVars r.stackOod.1 r.stackOod.2 r.stackWeight)
      r.stackMaskAt).rank = 9 ∧
    r.alpha ≠ 0 ∧ r.e₁ ≠ 0 ∧ r.e₂ ≠ 0 ∧ r.e₁ ≠ r.e₂

/-- **The key's predicate**: rank `6` of its OOD answers on its mask. -/
def KeyGood (r : Run) : Prop :=
  (maskMatrix 16 (keyWeights r.keyVars r.keyOod.1 r.keyOod.2) r.keyMaskAt).rank = 6

theorem good_of (r : Run) (h₁ : StackGood r) (h₂ : KeyGood r) : r.Good :=
  ⟨⟨h₁.1, h₁.2.1⟩, h₁.2.2.1, h₁.2.2.2.1, h₂, h₁.2.2.2.2.1, h₁.2.2.2.2.2.1, h₁.2.2.2.2.2.2.1,
    h₁.2.2.2.2.2.2.2⟩

/-! ## The prover -/

/-- A computation of the model as an environment's. -/
def liftEnv {α : Type} (c : Rpm.Comp α) : EnvComp α := c.interp fun q ↦ Free.ask (EnvQuery.base q)

/-- Coins as an environment's. -/
def envCoins {α : Type} (c : Coins α) : EnvComp α := liftEnv (liftCoins c)

/-- `2^n` words of a vector on `Nat`. -/
def toWords (n : Nat) (w : Nat → K) : Vector K (2 ^ n) := Vector.ofFn fun i ↦ w i

/-- The words of a weight on `Nat`. -/
def toWeight (n : Nat) (W : Nat → E) : Vector E (2 ^ n) := Vector.ofFn fun i ↦ W i

/-- The dummy rows. -/
abbrev Dummies : Type := (E × E) × (E × E)

/-- **The rounds**, from the mask's pairs `g` (`spartan.rs:139-158`): each sends `α g_i` plus the
rows' share (`roundMsg` of the tables folded by the challenges so far), then reads `r_i`. -/
def realRounds (P : Hist → E × E → Rpm.Comp E) (α : E) : (n : Nat) → (A B C : Nat → E) → (Fin n → E) →
    (Fin n → E × E) → Hist → Rpm.Comp ((Fin n → E × E) × (Fin n → E))
  | 0, _, _, _, _, _, _ => pure (Fin.elim0, Fin.elim0)
  | n + 1, A, B, C, τ, g, h => do
    let m := (α * (g 0).1 + (roundMsg A B C (List.ofFn (Fin.tail τ))).1,
      α * (g 0).2 + (roundMsg A B C (List.ofFn (Fin.tail τ))).2)
    let ρ ← P h m
    let rest ← realRounds P α n (fold A ρ) (fold B ρ) (fold C ρ) (Fin.tail τ) (Fin.tail g) (h ++ [(m, ρ)])
    pure (Fin.cons m rest.1, Fin.cons ρ rest.2)

/-- The outer proof's end: `γ` on the sides `sd`. -/
noncomputable def outerEnd {l : Nat} {β : Type} (o : OuterFs l) (ok : E → (Fin l → E) → Prop)
    (out : (x : OuterCh l × OuterView l) → ok x.1.2.1 x.1.2.2.1 → β) (τ : Fin l → E) (sg α : E)
    (rr : (Fin l → E × E) × (Fin l → E)) (h : ok α rr.2) (sd : (E × E) × E) : Rpm.Comp (Option β) := do
  let γ ← o.gamma τ sg α rr.1 rr.2 sd
  pure (some (out ((τ, α, rr.2, γ), ((sg, rr.1), sd)) h))

/-- `α` on the mask's sum, giving up at `0` (checked as it is drawn), then `k`. -/
noncomputable def outerAlpha {l : Nat} {β : Type} (o : OuterFs l) (τ : Fin l → E) (sg : E)
    (k : E → Rpm.Comp (Option β)) : Rpm.Comp (Option β) := do
  let α ← o.alpha τ sg
  if α = 0 then pure none else k α

/-- The rounds from the mask's pairs `g`, `ok` checked (`challenges_hide`), the sides sent with the
dummy rows `d`, then `γ`. -/
noncomputable def outerRounds {l : Nat} {β : Type} (o : OuterFs l) (rows : Nat) (tab : Dummies → Fin 3 → Nat → E)
    (shr : (Fin l → E) → Fin 3 → E) (ok : E → (Fin l → E) → Prop)
    (out : (x : OuterCh l × OuterView l) → ok x.1.2.1 x.1.2.2.1 → β) (τ : Fin l → E) (sg α : E)
    (g : Fin l → E × E) (d : Dummies) : Rpm.Comp (Option β) := do
  let rr ← realRounds (o.point τ sg α) α l (tab d 0) (tab d 1) (tab d 2) τ g []
  if h : ok α rr.2 then
    outerEnd o ok out τ sg α rr h (sides (shr rr.2 0) (shr rr.2 1) (shr rr.2 2) (eqk (List.ofFn rr.2) rows)
      (eqk (List.ofFn rr.2) (rows + 1)) d)
  else pure none

/-- The mask's sum `s_g = g_c + Σ_j τ_j (g_j0 + g_j1)`. -/
def maskSum {l : Nat} (τ : Fin l → E) (g : Fin l → E × E) : E := ∑ j, τ j * ((g j).1 + (g j).2)

/-- **The outer proof, per message** (`spartan.rs:67-88`): the Libra mask `(g_c, g)` and the dummy
rows `d` drawn; `τ`; the mask's sum sent; `α`, giving up at `0`; each round's message then `r_i`;
`ok` checked, giving up; the sides sent; `γ`. `tab d` are the rows' sides with the dummy rows `d`,
`shr ρ` the record rows' shares at `ρ`. -/
noncomputable def outerProver {l : Nat} {β : Type} (o : OuterFs l) (rows : Nat) (tab : Dummies → Fin 3 → Nat → E)
    (shr : (Fin l → E) → Fin 3 → E) (ok : E → (Fin l → E) → Prop)
    (out : E × (Fin l → E × E) → Dummies → (x : OuterCh l × OuterView l) → ok x.1.2.1 x.1.2.2.1 → β) :
    Rpm.Comp (Option β) := do
  let gc ← liftCoins LeanPcs.uniformElement
  let g ← liftCoins (uniformFn uniformPair l)
  let d ← liftCoins dummies
  let τ ← o.tau
  outerAlpha o τ (gc + maskSum τ g) fun α ↦
    outerRounds o rows tab shr ok (out (gc, g) d) τ (gc + maskSum τ g) α g d

/-- Side `k` of the outer system's row `x` (`Secret.table`). -/
def tableOf (w : Walk) (v : Fin w.padded → E) (d : Dummies) (k : Fin 3) (x : Nat) : E :=
  if h : x < w.rows then (w.record ⟨x, h⟩ k).eval v
  else if x = w.rows then dummyRow d.1 k
  else if x = w.rows + 1 then dummyRow d.2 k else 0

/-- The record rows' share of side `k` at `ρ` (`Secret.share`). -/
def shareOf (w : Walk) (v : Fin w.padded → E) (ρ : Fin w.rounds → E) (k : Fin 3) : E :=
  ∑ x : Fin w.rows, eqk (List.ofFn ρ) x * (w.record x k).eval v

/-- The stack's and the outer proof's predicates at `α`, `r`. -/
def okOf (n maskAt : Nat) (ptsS : List E × List E) (w : Walk) (α : E) (ρ : Fin w.rounds → E) : Prop :=
  StackGood (w.run n maskAt ptsS (fun _ ↦ 0, α, ρ, 0) ([], []) 0)

/-- A walk, padded scalars, outer challenges and outer proof that passed the stack's and the outer
proof's predicates. -/
abbrev Pre (n maskAt : Nat) (ptsS : List E × List E) : Type :=
  {x : (w : Walk) × (Fin w.padded → E) × OuterCh w.rounds × OuterView w.rounds //
    okOf n maskAt ptsS x.1 x.2.2.1.2.1 x.2.2.1.2.2.1}

/-- **What the prover keeps past the outer proof**: the public part, the walk's reads, the Libra
mask and the dummy rows. -/
structure Full (C : Type) (n maskAt : Nat) (ptsS : List E × List E) where
  pre : Pre n maskAt ptsS
  log : List (C × E)
  g : E × (Fin pre.1.1.rounds → E × E)
  d : Dummies

variable (p : Proto) (s : FsSecret p.Ctx)

/-- **The walk**, its hidden scalars read as `x + k`, `x` the witness's value on the context, `k`
a fresh key (`transcript.rs:232`). -/
noncomputable def walkProver (mS : Fin 16 → K) (cS : LeanPcs.Commitment) : Rpm.Comp (Walk × List (p.Ctx × E)) :=
  (p.walk cS).logged.toComp fun ctx ↦ liftCoins ((s.hidden mS ctx + ·) <$> LeanPcs.uniformElement)

/-- **The walk and the outer proof**: the walk, the auxiliary scalars sent padded, the outer proof
per message; `none` when it gives up. -/
noncomputable def preReal (mS : Fin 16 → K) (cS : LeanPcs.Commitment) (ptsS : List E × List E) :
    Rpm.Comp (Option (Full p.Ctx p.stackShape.n p.stackMaskAt ptsS)) := do
  let x ← walkProver p s mS cS
  let ka ← liftCoins (uniformFn LeanPcs.uniformElement x.1.padded)
  let sent := sentOf x.1 x.2 (s.vals mS x.1 x.2 + ka)
  outerProver (p.outer cS x.1 sent) x.1.rows (tableOf x.1 (s.vals mS x.1 x.2)) (shareOf x.1 (s.vals mS x.1 x.2))
    (okOf p.stackShape.n p.stackMaskAt ptsS x.1)
    fun g d y h ↦ ⟨⟨⟨x.1, sent, y.1, y.2⟩, h⟩, x.2, g, d⟩

/-- **The key's part of a proof**: the key vector, the padded scalars' keys with the Libra mask and
the dummy rows, committed with its mask, its points checked, `δ`, then both openings. -/
noncomputable def keyPart (h : Nat) (mS : Fin 16 → K) (cS : LeanPcs.Commitment) (ptsS : List E × List E)
    (F : Full p.Ctx p.stackShape.n p.stackMaskAt ptsS) : EnvComp (Nat ⊕ FsView) := do
  let n := p.stackShape.n
  let w := F.pre.1.1
  let sent := F.pre.1.2.1
  let oc := F.pre.1.2.2.1
  let o := F.pre.1.2.2.2
  let r₀ := w.run n p.stackMaskAt ptsS oc ([], []) 0
  let keys := sent + s.vals mS w F.log
  let mK ← envCoins (uniformFn LeanPcs.uniformWord 16)
  let keyW := placeMask (r₀.keyWords F.g F.d keys) r₀.keyMaskAt mK
  match ← Free.ask (EnvQuery.commit ⟨r₀.keyVars, p.keyRate⟩ (toWords r₀.keyVars keyW)) with
  | none => pure (.inl 2)
  | some cK => do
    let ptsK ← liftEnv (LeanPcs.oodPointsWith queryPermutation ⟨r₀.keyVars, p.keyRate⟩ cK.root)
    if KeyGood (w.run n p.stackMaskAt ptsS oc ptsK 0) then do
      let fin ← liftEnv (p.final cS w sent oc o cK)
      let r := w.run n p.stackMaskAt ptsS oc ptsK fin.1
      let pS ← Free.ask (EnvQuery.prove h n (.weighted (toWeight n w.stackWeight) w.binding))
      let pK ← Free.ask (EnvQuery.prove (h + 1) r.keyVars (.weighted (toWeight r.keyVars r.keyWeight) fin.2))
      pure (.inr ⟨cS, w, reveal (2 ^ n) w.stackWeight (placeMask s.stack p.stackMaskAt mS), pS, sent, o, cK, pK⟩)
    else pure (.inl 2)

/-- **One proof**, its handles from `h`: the stack committed with its mask, its points checked,
the walk and the outer proof, then the key's part; `.inl k` when it gives up after `k`
commitments. -/
noncomputable def attempt (h : Nat) : EnvComp (Nat ⊕ FsView) := do
  let mS ← envCoins (uniformFn LeanPcs.uniformWord 16)
  match ← Free.ask (EnvQuery.commit p.stackShape (toWords p.stackShape.n (placeMask s.stack p.stackMaskAt mS))) with
  | none => pure (.inl 1)
  | some cS => do
    let ptsS ← liftEnv (LeanPcs.oodPointsWith queryPermutation p.stackShape cS.root)
    if OodGood p.stackShape.n p.stackMaskAt ptsS then do
      match ← liftEnv (preReal p s mS cS ptsS) with
      | none => pure (.inl 1)
      | some F => keyPart p s h mS cS ptsS F
    else pure (.inl 1)

/-- **At most `n` proofs**, handles from `h`: the first that does not give up. -/
noncomputable def tries : Nat → Nat → EnvComp (Option FsView)
  | 0, _ => pure none
  | n + 1, h => do
    match ← attempt p s h with
    | .inl k => tries n (h + k)
    | .inr v => pure (some v)

/-- **The honest prover's world**: at most `n` proofs, then the distinguisher on the view. -/
noncomputable def zkReal (D : Option FsView → Rpm.Comp Bool) (n : Nat) : EnvComp Bool := do
  liftEnv (D (← tries p s n 0))

/-! ## Costs -/

section Cost

variable {Q : Type} {A : Q → Type} {α β : Type}

theorem Free.queryCostAtMost_mono {cost : Q → Nat} :
    ∀ {c : Free Q A α} {a b : Nat}, c.QueryCostAtMost cost a → a ≤ b → c.QueryCostAtMost cost b
  | .pure _, _, _, _, _ => trivial
  | .query _ _, _, _, h, hab => ⟨h.1.trans hab, fun r ↦ Free.queryCostAtMost_mono (h.2 r) (by omega)⟩

theorem Free.queryCostAtMost_bind {cost : Q → Nat} {f : α → Free Q A β} {b : Nat}
    (hf : ∀ x, (f x).QueryCostAtMost cost b) :
    ∀ {c : Free Q A α} {a : Nat}, c.QueryCostAtMost cost a → (c >>= f).QueryCostAtMost cost (a + b)
  | .pure x, _, _ => Free.queryCostAtMost_mono (hf x) (by omega)
  | .query _ k, a, h => ⟨h.1.trans (by omega), fun r ↦ Free.queryCostAtMost_mono
      (Free.queryCostAtMost_bind hf (c := k r) (h.2 r)) (by have := h.1; omega)⟩

end Cost

theorem liftEnv_commits {α : Type} : ∀ (c : Rpm.Comp α), (liftEnv c).CommitsAtMost 0
  | .pure _ => trivial
  | .query _ k => ⟨le_rfl, fun r ↦ liftEnv_commits (k r)⟩

theorem liftEnv_bind_commits {α β : Type} (c : Rpm.Comp α) {f : α → EnvComp β} {b : Nat}
    (hf : ∀ x, (f x).CommitsAtMost b) : (liftEnv c >>= f).CommitsAtMost b := by
  exact Free.queryCostAtMost_mono (Free.queryCostAtMost_bind hf (liftEnv_commits c)) (by omega)

theorem ask_commit_commits {β : Type} (sh : LeanPcs.Shape) (wd : Vector K (2 ^ sh.n))
    {f : Option LeanPcs.Commitment → EnvComp β} {b : Nat} (hf : ∀ x, (f x).CommitsAtMost b) :
    EnvComp.CommitsAtMost (Free.ask (EnvQuery.commit sh wd) >>= f) (b + 1) :=
  ⟨by simp [EnvQuery.commitCost], fun x ↦ hf x⟩

theorem ask_prove_commits {β : Type} (hd n : Nat) (ask : LeanPcs.Ask n) {f : Option Compile.Proof → EnvComp β}
    {b : Nat} (hf : ∀ x, (f x).CommitsAtMost b) :
    EnvComp.CommitsAtMost (Free.ask (EnvQuery.prove hd n ask) >>= f) b :=
  ⟨by simp [EnvQuery.commitCost], fun x ↦ hf x⟩

theorem keyPart_commits (h : Nat) (mS : Fin 16 → K) (cS : LeanPcs.Commitment) (ptsS : List E × List E)
    (F : Full p.Ctx p.stackShape.n p.stackMaskAt ptsS) : (keyPart p s h mS cS ptsS F).CommitsAtMost 1 := by
  unfold keyPart envCoins
  refine liftEnv_bind_commits _ fun mK ↦ ask_commit_commits _ _ fun cK ↦ ?_
  rcases cK with _ | cK
  · exact (trivial : True)
  dsimp only
  apply liftEnv_bind_commits; intro ptsK
  split_ifs
  · exact liftEnv_bind_commits _ fun fin ↦ ask_prove_commits _ _ _ fun pS ↦
      ask_prove_commits _ _ _ fun pK ↦ trivial
  · trivial

theorem attempt_commits (h : Nat) : (attempt p s h).CommitsAtMost 2 := by
  unfold attempt envCoins
  refine liftEnv_bind_commits _ fun mS ↦ ask_commit_commits _ _ fun cS ↦ ?_
  rcases cS with _ | cS
  · exact (trivial : True)
  dsimp only
  apply liftEnv_bind_commits; intro ptsS
  split_ifs
  · apply liftEnv_bind_commits; intro x
    rcases x with _ | F
    · trivial
    · exact keyPart_commits p s h mS cS ptsS F
  · trivial

/-- **At most `n` attempts cost `n` times an attempt.** -/
theorem tries_cost (cost : EnvQuery → Nat) {A : Nat} (hA : ∀ h, (attempt p s h).QueryCostAtMost cost A) :
    ∀ n h, (tries p s n h).QueryCostAtMost cost (n * A)
  | 0, _ => trivial
  | n + 1, h => by
    rw [show (n + 1) * A = A + n * A by ring]
    refine Free.queryCostAtMost_bind (fun x ↦ ?_) (hA h)
    rcases x with k | v
    · exact tries_cost cost hA n _
    · trivial

/-- **The prover's world costs its attempts and the distinguisher.** -/
theorem zkReal_cost (cost : EnvQuery → Nat) (D : Option FsView → Rpm.Comp Bool) (n : Nat) {A B : Nat}
    (hA : ∀ h, (attempt p s h).QueryCostAtMost cost A)
    (hD : ∀ v, (liftEnv (D v)).QueryCostAtMost cost B) :
    (zkReal p s D n).QueryCostAtMost cost (n * A + B) :=
  Free.queryCostAtMost_bind hD (tries_cost p s cost hA n 0)

/-- **Two commitments an attempt.** -/
theorem zkReal_commitsAtMost (D : Option FsView → Rpm.Comp Bool) (n : Nat) :
    (zkReal p s D n).CommitsAtMost (n * 2) := by
  unfold EnvComp.CommitsAtMost
  have := zkReal_cost p s _ D n (attempt_commits p s) fun v ↦ liftEnv_commits (D v)
  simpa using this

/-- A computation of the model costs its calls of `π` and `π⁻¹` in an environment. -/
theorem liftEnv_calls {α : Type} : ∀ (c : Rpm.Comp α) {Q : Nat},
    c.QueryCostAtMost Rpm.permutationCallCost Q → (liftEnv c).CallsAtMost Q
  | .pure _, _, _ => trivial
  | .query _ k, _, h => ⟨h.1, fun r ↦ liftEnv_calls (k r) (h.2 r)⟩

/-! ## The attempt's calls -/

section Calls

open LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanPcs

variable {α β : Type}

theorem Free.queryCostAtMost_bind_returns {Q : Type} {A : Q → Type} {cost : Q → Nat} {P : α → Prop}
    {f : α → Free Q A β} {b : Nat} (hf : ∀ x, P x → (f x).QueryCostAtMost cost b) :
    ∀ {c : Free Q A α} {a : Nat}, c.QueryCostAtMost cost a → c.Returns P → (c >>= f).QueryCostAtMost cost (a + b)
  | .pure x, _, _, hr => Free.queryCostAtMost_mono (hf x hr) (by omega)
  | .query _ k, a, h, hr => ⟨h.1.trans (by omega), fun r ↦ Free.queryCostAtMost_mono
      (Free.queryCostAtMost_bind_returns hf (c := k r) (h.2 r) (hr r)) (by have := h.1; omega)⟩

theorem liftEnv_returns {P : α → Prop} : ∀ {c : Rpm.Comp α}, c.Returns P → (liftEnv c).Returns P
  | .pure _, h => h
  | .query _ k, h => fun r ↦ liftEnv_returns (c := k r) (h r)

theorem liftCoins_calls (c : Coins α) : (liftCoins c).QueryCostAtMost Rpm.permutationCallCost 0 := by
  induction c with
  | pure a => trivial
  | query n k ih => exact ⟨le_rfl, fun r ↦ ih r⟩

theorem absorbWith_calls : ∀ (k : Nat) (st : KeccakState) (data : List UInt8),
    (absorbWith queryPermutation k st data).QueryCostAtMost Rpm.permutationCallCost (k + 1)
  | 0, _, _ => ⟨le_rfl, fun _ ↦ trivial⟩
  | k + 1, _, _ => ⟨by simp [Rpm.permutationCallCost], fun _ ↦ absorbWith_calls k _ _⟩

theorem mapM_loop_calls (f : α → Rpm.Comp β) {c : Nat}
    (hf : ∀ a, (f a).QueryCostAtMost Rpm.permutationCallCost c) :
    ∀ (l : List α) (bs : List β),
      (List.mapM.loop f l bs).QueryCostAtMost Rpm.permutationCallCost (l.length * c)
  | [], _ => trivial
  | a :: l, bs => by
    rw [show (a :: l).length * c = c + l.length * c by simp [Nat.succ_mul, Nat.add_comm]]
    exact Free.queryCostAtMost_bind (fun b ↦ mapM_loop_calls f hf l (b :: bs)) (hf a)

/-- **The OOD points cost one call for each of their `2 n` coordinates.** -/
theorem oodPointsWith_calls (sh : LeanPcs.Shape) (root : Digest256) :
    (oodPointsWith queryPermutation sh root).QueryCostAtMost Rpm.permutationCallCost (2 * sh.n) := by
  have hc : ∀ i b : Nat, (do
      let digest ← keccak256With queryPermutation ("leanPCS-ood".toUTF8.toList ++
        [version.toUInt8, sh.n.toUInt8] ++ digestBytes root ++ [i.toUInt8, b.toUInt8])
      pure (elementOfBytes ((digestBytes digest).drop (32 - 24))) : Rpm.Comp E).QueryCostAtMost
        Rpm.permutationCallCost 1 := fun i b ↦ by
    have := absorbWith_calls (("leanPCS-ood".toUTF8.toList ++ [version.toUInt8, sh.n.toUInt8] ++
      digestBytes root ++ [i.toUInt8, b.toUInt8]).length / rate) (Vector.replicate 25 0)
      ("leanPCS-ood".toUTF8.toList ++ [version.toUInt8, sh.n.toUInt8] ++ digestBytes root ++ [i.toUInt8, b.toUInt8])
    refine Free.queryCostAtMost_mono (Free.queryCostAtMost_bind (b := 0) (fun _ ↦ ?_)
      (Free.queryCostAtMost_bind (b := 0) (fun _ ↦ ?_) this)) ?_
    · exact (trivial : True)
    · exact (trivial : True)
    · simp only [List.length_append, digestBytes_length, List.length_cons, List.length_nil]
      decide +kernel
  unfold oodPointsWith List.mapM
  refine Free.queryCostAtMost_mono (Free.queryCostAtMost_bind (fun _ ↦ Free.queryCostAtMost_bind
    (b := 0) (fun _ ↦ ?_) (mapM_loop_calls _ (hc 1) _ _)) (mapM_loop_calls _ (hc 0) _ _)) ?_
  · exact (trivial : True)
  · simp only [List.length_range]
    omega

theorem liftEnv_bind_calls (c : Rpm.Comp α) {f : α → EnvComp β} {a b : Nat}
    (hc : c.QueryCostAtMost Rpm.permutationCallCost a) (hf : ∀ x, (f x).CallsAtMost b) :
    (liftEnv c >>= f).CallsAtMost (a + b) :=
  Free.queryCostAtMost_bind hf (liftEnv_calls c hc)

theorem liftEnv_bind_calls_le (c : Rpm.Comp α) {f : α → EnvComp β} {a b B : Nat}
    (hc : c.QueryCostAtMost Rpm.permutationCallCost a) (hab : a + b ≤ B) (hf : ∀ x, (f x).CallsAtMost b) :
    (liftEnv c >>= f).CallsAtMost B :=
  Free.queryCostAtMost_mono (liftEnv_bind_calls c hc hf) hab

theorem envCoins_bind_calls (c : Coins α) {f : α → EnvComp β} {b : Nat} (hf : ∀ x, (f x).CallsAtMost b) :
    (envCoins c >>= f).CallsAtMost b :=
  Free.queryCostAtMost_mono (liftEnv_bind_calls (liftCoins c) (liftCoins_calls c) hf) (by omega)

theorem ask_commit_calls {β : Type} (sh : LeanPcs.Shape) (wd : Vector K (2 ^ sh.n))
    {f : Option LeanPcs.Commitment → EnvComp β} {b : Nat} (hf : ∀ x, (f x).CallsAtMost b) :
    EnvComp.CallsAtMost (Free.ask (EnvQuery.commit sh wd) >>= f) b :=
  ⟨Nat.zero_le _, fun x ↦ hf x⟩

theorem ask_prove_calls {β : Type} (hd n : Nat) (ask : LeanPcs.Ask n) {f : Option Compile.Proof → EnvComp β}
    {b : Nat} (hf : ∀ x, (f x).CallsAtMost b) :
    EnvComp.CallsAtMost (Free.ask (EnvQuery.prove hd n ask) >>= f) b :=
  ⟨Nat.zero_le _, fun x ↦ hf x⟩

theorem Walk.run_keyVars (w : Walk) (vars maskAt : Nat) (ptsS : List E × List E) (oc : OuterCh w.rounds)
    (ptsK : List E × List E) (δ : E) : (w.run vars maskAt ptsS oc ptsK δ).keyVars = w.keyVars := by
  simp only [Run.keyVars, Run.entries, Run.keysAt, Walk.run, Walk.keyVars]

theorem keyPart_calls (h : Nat) (mS : Fin 16 → K) (cS : LeanPcs.Commitment) (ptsS : List E × List E)
    (F : Full p.Ctx p.stackShape.n p.stackMaskAt ptsS) (hw : F.pre.1.1.keyVars ≤ p.keyVarsMax) :
    (keyPart p s h mS cS ptsS F).CallsAtMost (2 * p.keyVarsMax + p.finalCalls) := by
  unfold keyPart
  refine envCoins_bind_calls _ fun mK ↦ ask_commit_calls _ _ fun cK ↦ ?_
  rcases cK with _ | cK
  · exact (trivial : True)
  dsimp only
  have hw' : 2 * (F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).keyVars +
      p.finalCalls ≤ 2 * p.keyVarsMax + p.finalCalls := by
    rw [Walk.run_keyVars]; omega
  apply liftEnv_bind_calls_le
  · exact oodPointsWith_calls _ _
  · exact hw'
  intro ptsK
  split_ifs
  · apply liftEnv_bind_calls_le (b := 0)
    · exact p.final_calls _ _ _ _ _ _
    · omega
    intro fin
    exact ask_prove_calls _ _ _ fun pS ↦ ask_prove_calls _ _ _ fun pK ↦ (trivial : True)
  · trivial

theorem Free.returns_bind {Q : Type} {A : Q → Type} {P : α → Prop} {R : β → Prop} {f : α → Free Q A β}
    (hf : ∀ x, P x → (f x).Returns R) : ∀ {c : Free Q A α}, c.Returns P → (c >>= f).Returns R
  | .pure x, h => hf x h
  | .query _ k, h => fun r ↦ Free.returns_bind hf (c := k r) (h r)

theorem _root_.Rpm.Free.Returns.imp {Q : Type} {A : Q → Type} {P R : α → Prop} (h : ∀ a, P a → R a) :
    ∀ {c : Free Q A α}, c.Returns P → c.Returns R
  | .pure a, hc => h a hc
  | .query _ k, hc => fun r ↦ Rpm.Free.Returns.imp h (c := k r) (hc r)

theorem Free.returns_true {Q : Type} {A : Q → Type} : ∀ c : Free Q A α, c.Returns fun _ ↦ True
  | .pure _ => trivial
  | .query _ k => fun r ↦ Free.returns_true (k r)

theorem logged_returns {C M : Type} {P : α → Prop} :
    ∀ {c : MComp C M α}, c.Returns P → c.logged.Returns fun x ↦ P x.1
  | .pure _, h => h
  | .query (.base _) k, h => fun r ↦ logged_returns (c := k r) (h r)
  | .query (.read _) k, h => fun r ↦ Free.returns_bind (fun _ hx ↦ hx) (logged_returns (c := k r) (h r))

theorem Free.queryCostAtMost_map {Q : Type} {A : Q → Type} {cost : Q → Nat} (g : α → β) :
    ∀ {c : Free Q A α} {a : Nat}, c.QueryCostAtMost cost a → (g <$> c).QueryCostAtMost cost a
  | .pure _, _, _ => trivial
  | .query _ k, _, h => ⟨h.1, fun r ↦ Free.queryCostAtMost_map g (c := k r) (h.2 r)⟩

theorem Free.queryCostAtMost_bind_pure {Q : Type} {A : Q → Type} {cost : Q → Nat} (g : α → β) :
    ∀ {c : Free Q A α} {a : Nat}, c.QueryCostAtMost cost a → (c >>= fun x ↦ pure (g x)).QueryCostAtMost cost a
  | .pure _, _, _ => trivial
  | .query _ k, _, h => ⟨h.1, fun r ↦ Free.queryCostAtMost_bind_pure g (c := k r) (h.2 r)⟩

theorem logged_cost {C M : Type} : ∀ {c : MComp C M α} {a : Nat}, c.QueryCostAtMost MQuery.cost a →
    c.logged.QueryCostAtMost MQuery.cost a
  | .pure _, _, _ => trivial
  | .query (.base _) k, _, h => ⟨h.1, fun r ↦ logged_cost (c := k r) (h.2 r)⟩
  | .query (.read _) k, _, h => ⟨h.1, fun r ↦ Free.queryCostAtMost_map _ (logged_cost (c := k r) (h.2 r))⟩

theorem toComp_returns {C M : Type} {ans : C → Rpm.Comp M} {P : α → Prop} :
    ∀ {c : MComp C M α}, c.Returns P → (c.toComp ans).Returns P
  | .pure _, h => h
  | .query (.base _) k, h => fun r ↦ toComp_returns (c := k r) (h r)
  | .query (.read _) k, h => Free.returns_bind (fun r _ ↦ toComp_returns (c := k r) (h r)) (Free.returns_true _)

theorem toComp_cost {C M : Type} {ans : C → Rpm.Comp M}
    (hans : ∀ ctx, (ans ctx).QueryCostAtMost Rpm.permutationCallCost 0) :
    ∀ {c : MComp C M α} {a : Nat}, c.QueryCostAtMost MQuery.cost a →
      (c.toComp ans).QueryCostAtMost Rpm.permutationCallCost a
  | .pure _, _, _ => trivial
  | .query (.base _) k, _, h => ⟨h.1, fun r ↦ toComp_cost hans (c := k r) (h.2 r)⟩
  | .query (.read ctx) k, a, h => Free.queryCostAtMost_mono
      (Free.queryCostAtMost_bind (fun r ↦ toComp_cost hans (c := k r) (h.2 r)) (hans ctx)) (by simp [MQuery.cost])

theorem realRounds_calls (P : Hist → E × E → Rpm.Comp E) (α : E) {c : Nat}
    (hP : ∀ h m, (P h m).QueryCostAtMost Rpm.permutationCallCost c) :
    ∀ n A B C τ g h, (realRounds P α n A B C τ g h).QueryCostAtMost Rpm.permutationCallCost (n * c)
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, A, B, C, τ, g, h => by
    rw [show (n + 1) * c = c + n * c by ring]
    exact Free.queryCostAtMost_bind (fun ρ ↦ Free.queryCostAtMost_bind_pure _
      (realRounds_calls P α hP n _ _ _ _ _ _)) (hP _ _)

theorem outerProver_calls {l : Nat} {β : Type} (o : OuterFs l) {a b c d : Nat} (ho : o.CallsAtMost a b c d)
    (rows : Nat) (tab : Dummies → Fin 3 → Nat → E) (shr : (Fin l → E) → Fin 3 → E) (ok : E → (Fin l → E) → Prop)
    (out : E × (Fin l → E × E) → Dummies → (x : OuterCh l × OuterView l) → ok x.1.2.1 x.1.2.2.1 → β) :
    (outerProver o rows tab shr ok out).QueryCostAtMost Rpm.permutationCallCost (a + b + l * c + d) := by
  unfold outerProver outerAlpha outerRounds outerEnd
  refine Free.queryCostAtMost_mono (Free.queryCostAtMost_bind (a := 0) (fun gc ↦
    Free.queryCostAtMost_bind (a := 0) (fun g ↦ Free.queryCostAtMost_bind (a := 0) (fun dd ↦
      Free.queryCostAtMost_bind (fun τ ↦ Free.queryCostAtMost_bind (b := l * c + d) (fun α ↦ ?_) (ho.2.1 _ _)) ho.1)
      (liftCoins_calls _)) (liftCoins_calls _)) (liftCoins_calls _)) (by omega)
  split_ifs
  · trivial
  · refine Free.queryCostAtMost_bind (fun rr ↦ ?_) (realRounds_calls _ _ (ho.2.2.1 _ _ _) _ _ _ _ _ _ _)
    split_ifs
    · exact Free.queryCostAtMost_mono (Free.queryCostAtMost_bind_pure _ (ho.2.2.2 _ _ _ _ _ _)) (by omega)
    · trivial

theorem preReal_calls (mS : Fin 16 → K) (cS : LeanPcs.Commitment) (ptsS : List E × List E) :
    (preReal p s mS cS ptsS).QueryCostAtMost Rpm.permutationCallCost
      (p.walkCalls + (p.tauCalls + p.alphaCalls + p.roundsMax * p.pointCalls + p.gammaCalls)) := by
  unfold preReal
  refine Free.queryCostAtMost_bind_returns (P := fun x ↦ x.1.rounds ≤ p.roundsMax)
    (b := p.tauCalls + p.alphaCalls + p.roundsMax * p.pointCalls + p.gammaCalls) (fun x hx ↦ ?_)
    (toComp_cost (fun _ ↦ liftCoins_calls _) (logged_cost (p.walk_calls cS)))
    (toComp_returns (logged_returns ((p.walk_bounds cS).imp fun _ h ↦ h.2)))
  exact Free.queryCostAtMost_mono (Free.queryCostAtMost_bind (a := 0)
    (b := p.tauCalls + p.alphaCalls + p.roundsMax * p.pointCalls + p.gammaCalls) (fun ka ↦
    Free.queryCostAtMost_mono (outerProver_calls _ (p.outer_calls _ _ _) _ _ _ _ _)
      (by have := Nat.mul_le_mul_right p.pointCalls hx; omega)) (liftCoins_calls _)) (by omega)

theorem realRounds_returns_true (P : Hist → E × E → Rpm.Comp E) (α : E) :
    ∀ n A B C τ g h, (realRounds P α n A B C τ g h).Returns fun _ ↦ True :=
  fun _ _ _ _ _ _ _ ↦ Free.returns_true _

theorem outerProver_returns {l : Nat} {β : Type} (o : OuterFs l) (rows : Nat) (tab : Dummies → Fin 3 → Nat → E)
    (shr : (Fin l → E) → Fin 3 → E) (ok : E → (Fin l → E) → Prop)
    (out : E × (Fin l → E × E) → Dummies → (x : OuterCh l × OuterView l) → ok x.1.2.1 x.1.2.2.1 → β)
    {R : β → Prop} (hR : ∀ g d x h, R (out g d x h)) :
    (outerProver o rows tab shr ok out).Returns fun r ↦ ∀ b, r = some b → R b := by
  unfold outerProver outerAlpha outerRounds outerEnd
  refine Free.returns_bind (P := fun _ ↦ True) (fun gc _ ↦ Free.returns_bind (P := fun _ ↦ True) (fun g _ ↦
    Free.returns_bind (P := fun _ ↦ True) (fun d _ ↦ Free.returns_bind (P := fun _ ↦ True) (fun τ _ ↦
      Free.returns_bind (P := fun _ ↦ True) (fun α _ ↦ ?_) (Free.returns_true _)) (Free.returns_true _))
      (Free.returns_true _)) (Free.returns_true _)) (Free.returns_true _)
  split_ifs
  · intro b hb; cases hb
  · refine Free.returns_bind (P := fun _ ↦ True) (fun rr _ ↦ ?_) (Free.returns_true _)
    split_ifs with h
    · exact Free.returns_bind (P := fun _ ↦ True) (fun γ _ b hb ↦ by cases hb; exact hR _ _ _ _)
        (Free.returns_true _)
    · intro b hb; cases hb

theorem preReal_keyVars (mS : Fin 16 → K) (cS : LeanPcs.Commitment) (ptsS : List E × List E) :
    (preReal p s mS cS ptsS).Returns fun r ↦ ∀ F, r = some F → F.pre.1.1.keyVars ≤ p.keyVarsMax := by
  unfold preReal
  apply Free.returns_bind (P := fun x ↦ x.1.keyVars ≤ p.keyVarsMax)
  · intro x hx
    apply Free.returns_bind (P := fun _ ↦ True)
    · intro ka _
      exact outerProver_returns _ _ _ _ _ _
        (R := fun (F : Full p.Ctx p.stackShape.n p.stackMaskAt ptsS) ↦ F.pre.1.1.keyVars ≤ p.keyVarsMax)
        fun _ _ _ _ ↦ hx
    · exact Free.returns_true _
  · exact toComp_returns (logged_returns ((p.walk_bounds cS).imp fun _ h ↦ h.1))

/-- **One attempt makes at most `p.attemptCalls` calls of `π`.** -/
theorem attempt_calls (h : Nat) : (attempt p s h).CallsAtMost p.attemptCalls := by
  unfold attempt Proto.attemptCalls
  refine envCoins_bind_calls _ fun mS ↦ ask_commit_calls _ _ fun cS ↦ ?_
  rcases cS with _ | cS
  · exact (trivial : True)
  dsimp only
  refine Free.queryCostAtMost_mono
    (liftEnv_bind_calls (b := p.walkCalls + (p.tauCalls + p.alphaCalls + p.roundsMax * p.pointCalls + p.gammaCalls) +
      (2 * p.keyVarsMax + p.finalCalls)) _ (oodPointsWith_calls _ _) fun ptsS ↦ ?_) (by omega)
  split_ifs
  · refine Free.queryCostAtMost_bind_returns (fun x hx ↦ ?_) (liftEnv_calls _ (preReal_calls p s mS cS ptsS))
      (liftEnv_returns (preReal_keyVars p s mS cS ptsS))
    rcases x with _ | F
    · exact (trivial : True)
    · exact keyPart_calls p s h mS cS ptsS F (hx F rfl)
  · exact (trivial : True)

end Calls

/-- **Lemma Z for the zk proof**: the honest prover's world and the ideal world of the same
environment, every commitment and opening answered by `zkSimulator` on one state, are within
`envZeroKnowledgeBound (n A + Q_D) (2 n)`, for attempts of at most `A` calls and a distinguisher of
at most `Q_D`. -/
theorem zkReal_close_ideal (D : Option FsView → Rpm.Comp Bool) (n : Nat) {A QD : Nat}
    (hA : ∀ h, (attempt p s h).CallsAtMost A)
    (hD : ∀ v, (D v).QueryCostAtMost Rpm.permutationCallCost QD) :
    Rpm.Pr (Rpm.run (realEnv (zkReal p s D n))) (· = true) - Rpm.Pr (idealEnv (zkReal p s D n)) (· = true) ≤
        envZeroKnowledgeBound (n * A + QD) (n * 2) ∧
      Rpm.Pr (idealEnv (zkReal p s D n)) (· = true) - Rpm.Pr (Rpm.run (realEnv (zkReal p s D n))) (· = true) ≤
        envZeroKnowledgeBound (n * A + QD) (n * 2) :=
  envZeroKnowledge _ _ _ (zkReal_cost p s _ D n hA fun v ↦ liftEnv_calls (D v) (hD v))
    (zkReal_commitsAtMost p s D n)

end ZkMode

end
