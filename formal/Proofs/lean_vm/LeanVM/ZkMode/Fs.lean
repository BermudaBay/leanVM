module

public import LeanVM.ZkMode.Reject
public import LeanVM.Pcs.Zk.Env.Main

/-!
# zk-mode proofs over the random permutation

The zk proof as an environment of Lemma Z (`LeanPcs.Zk.EnvComp`): it commits the stack, reads the
walk's Fiat–Shamir challenges by calls of `π`, sends the padded scalars, reads the outer proof's
challenges, sends the outer proof, commits the key vector, reads `δ`, and opens both commitments on
their weights; a distinguisher with `π` and `π⁻¹` then reads the view.

* `Walk`: what the walk's challenges fix (the stack's weight and binding, the record, the rounds).
* `Proto`: the statement's public side; its Fiat–Shamir stages are any computations of the model
  (`walk`, `outer`, `final`) on the transcript so far.
* `attempt`: one proof. It recomputes each commitment's OOD points (`oodPointsWith`, as the prover's
  transcript does) and gives up, before anything reads a value the check protects, when a predicate
  of `Run.Good` fails: the OOD part's rank at the stack's points, then the rest of the stack's and the
  outer proof's, then the key's rank. `tries`: at most `n` attempts (§4.1, `MAX_ZK_ATTEMPTS`).
* `zkReal`: the honest prover's world; `zkReal_commitsAtMost`: two commitments an attempt;
  `attempt_calls`: an attempt's calls of `π`, `Proto.attemptCalls`.
* `FsSecret.Valid`: the record holds at every walk the walk stage returns.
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

/-- **The statement's public side**: the stack's shape and mask place, the key's rate, and the
Fiat–Shamir stages, each any computation of the model on the transcript so far: the walk's
challenges on the stack's commitment, the outer proof's on the padded scalars, then `δ` and the
key's binding on the outer proof and the key's commitment. -/
structure Proto where
  stackShape : LeanPcs.Shape
  stackMaskAt : Nat
  keyRate : Nat
  walk : LeanPcs.Commitment → Rpm.Comp Walk
  outer : LeanPcs.Commitment → (w : Walk) → (Fin w.padded → E) → Rpm.Comp (OuterCh w.rounds)
  final : LeanPcs.Commitment → (w : Walk) → (Fin w.padded → E) → OuterCh w.rounds → OuterView w.rounds →
    LeanPcs.Commitment → Rpm.Comp (E × Vector UInt8 32)
  /-- The stages' calls of `π` and the key commitment's largest variables, what the transcript's
  shape fixes. -/
  walkCalls : Nat
  outerCalls : Nat
  finalCalls : Nat
  keyVarsMax : Nat
  walk_calls : ∀ c, (walk c).QueryCostAtMost Rpm.permutationCallCost walkCalls
  walk_keyVars : ∀ c, (walk c).Returns fun w ↦ w.keyVars ≤ keyVarsMax
  outer_calls : ∀ c w x, (outer c w x).QueryCostAtMost Rpm.permutationCallCost outerCalls
  final_calls : ∀ c w x oc o cK, (final c w x oc o cK).QueryCostAtMost Rpm.permutationCallCost finalCalls

/-- **The calls of `π` of one attempt**: the stack's `2 n` OOD coordinates, the walk's and the outer
proof's stages, the key's `2 n_K` OOD coordinates and the last stage. The commitments and openings
are the environment's, counted by Lemma Z. -/
def Proto.attemptCalls (p : Proto) : Nat :=
  2 * p.stackShape.n + p.walkCalls + p.outerCalls + 2 * p.keyVarsMax + p.finalCalls

/-- **What the witness fixes**: the plain stack, and the padded scalars' values at each walk and
stack mask. -/
structure FsSecret where
  stack : Nat → K
  values : (w : Walk) → (Fin 16 → K) → Fin w.padded → E

/-- **The record holds at the padded scalars' values `v`**: each row's sides multiply. -/
def Walk.Holds (w : Walk) (v : Fin w.padded → E) : Prop :=
  ∀ x : Fin w.rows, (w.record x 0).eval v * (w.record x 1).eval v = (w.record x 2).eval v

/-- **A valid witness**: at every walk the statement's walk stage can produce and every stack mask,
the padded scalars' values satisfy the record. `Rec.rows_hold` derives it from the plain walk's
acceptance. -/
def FsSecret.Valid (s : FsSecret) (p : Proto) : Prop :=
  ∀ cS, (p.walk cS).Returns fun w ↦ ∀ mS, w.Holds (s.values w mS)

/-- The witness at a `Run` of a walk. -/
def FsSecret.at (s : FsSecret) (w : Walk) (vars maskAt : Nat) (ptsS : List E × List E)
    (oc : OuterCh w.rounds) (ptsK : List E × List E) (δ : E) :
    Secret (w.run vars maskAt ptsS oc ptsK δ) :=
  ⟨s.stack, s.values w⟩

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

variable (p : Proto) (s : FsSecret)

/-- **The key's part of a proof**: the Libra mask and dummy rows, the outer proof, the key vector
committed with its mask, its points checked, `δ`, then both openings. -/
noncomputable def keyPart (h : Nat) (mS : Fin 16 → K) (cS : LeanPcs.Commitment) (ptsS : List E × List E)
    (w : Walk) (keys : Fin w.padded → E) (oc : OuterCh w.rounds) : EnvComp (Nat ⊕ FsView) := do
  let n := p.stackShape.n
  let r₀ := w.run n p.stackMaskAt ptsS oc ([], []) 0
  let g ← envCoins (libraMask w.rounds)
  let d ← envCoins dummies
  let o := (s.at w n p.stackMaskAt ptsS oc ([], []) 0).outer mS g d
  let mK ← envCoins (uniformFn LeanPcs.uniformWord 16)
  let keyW := placeMask (r₀.keyWords g d keys) r₀.keyMaskAt mK
  match ← Free.ask (EnvQuery.commit ⟨r₀.keyVars, p.keyRate⟩ (toWords r₀.keyVars keyW)) with
  | none => pure (.inl 2)
  | some cK => do
    let ptsK ← liftEnv (LeanPcs.oodPointsWith queryPermutation ⟨r₀.keyVars, p.keyRate⟩ cK.root)
    if KeyGood (w.run n p.stackMaskAt ptsS oc ptsK 0) then do
      let fin ← liftEnv (p.final cS w (s.values w mS + keys) oc o cK)
      let r := w.run n p.stackMaskAt ptsS oc ptsK fin.1
      let pS ← Free.ask (EnvQuery.prove h n (.weighted (toWeight n w.stackWeight) w.binding))
      let pK ← Free.ask (EnvQuery.prove (h + 1) r.keyVars (.weighted (toWeight r.keyVars r.keyWeight) fin.2))
      pure (.inr ⟨cS, w, reveal (2 ^ n) w.stackWeight (placeMask s.stack p.stackMaskAt mS), pS,
        s.values w mS + keys, o, cK, pK⟩)
    else pure (.inl 2)

/-- **The walk's part of a proof**: its challenges, the padded scalars, the outer challenges, the
stack's and the outer proof's predicates checked. -/
noncomputable def walkPart (h : Nat) (mS : Fin 16 → K) (cS : LeanPcs.Commitment) (ptsS : List E × List E) :
    EnvComp (Nat ⊕ FsView) := do
  let w ← liftEnv (p.walk cS)
  let keys ← envCoins (uniformFn LeanPcs.uniformElement w.padded)
  let oc ← liftEnv (p.outer cS w (s.values w mS + keys))
  if StackGood (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0) then keyPart p s h mS cS ptsS w keys oc
  else pure (.inl 1)

/-- **One proof**, its handles from `h`: the stack committed with its mask, its points checked,
then the walk's part; `.inl k` when it gives up after `k` commitments. -/
noncomputable def attempt (h : Nat) : EnvComp (Nat ⊕ FsView) := do
  let mS ← envCoins (uniformFn LeanPcs.uniformWord 16)
  match ← Free.ask (EnvQuery.commit p.stackShape (toWords p.stackShape.n (placeMask s.stack p.stackMaskAt mS))) with
  | none => pure (.inl 1)
  | some cS => do
    let ptsS ← liftEnv (LeanPcs.oodPointsWith queryPermutation p.stackShape cS.root)
    if OodGood p.stackShape.n p.stackMaskAt ptsS then walkPart p s h mS cS ptsS else pure (.inl 1)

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
    (w : Walk) (keys : Fin w.padded → E) (oc : OuterCh w.rounds) :
    (keyPart p s h mS cS ptsS w keys oc).CommitsAtMost 1 := by
  unfold keyPart envCoins
  refine liftEnv_bind_commits _ fun g ↦ liftEnv_bind_commits _ fun d ↦
    liftEnv_bind_commits _ fun mK ↦ ask_commit_commits _ _ fun cK ↦ ?_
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
  · unfold walkPart envCoins
    refine liftEnv_bind_commits _ fun w ↦ liftEnv_bind_commits _ fun keys ↦
      liftEnv_bind_commits _ fun oc ↦ ?_
    split_ifs
    · exact keyPart_commits p s h mS cS ptsS w keys oc
    · trivial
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
    (w : Walk) (hw : w.keyVars ≤ p.keyVarsMax) (keys : Fin w.padded → E) (oc : OuterCh w.rounds) :
    (keyPart p s h mS cS ptsS w keys oc).CallsAtMost (2 * p.keyVarsMax + p.finalCalls) := by
  unfold keyPart
  refine envCoins_bind_calls _ fun g ↦ envCoins_bind_calls _ fun d ↦
    envCoins_bind_calls _ fun mK ↦ ask_commit_calls _ _ fun cK ↦ ?_
  rcases cK with _ | cK
  · exact (trivial : True)
  dsimp only
  have hw' : 2 * (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).keyVars + p.finalCalls ≤
      2 * p.keyVarsMax + p.finalCalls := by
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

theorem walkPart_calls (h : Nat) (mS : Fin 16 → K) (cS : LeanPcs.Commitment) (ptsS : List E × List E) :
    (walkPart p s h mS cS ptsS).CallsAtMost (p.walkCalls + p.outerCalls + 2 * p.keyVarsMax + p.finalCalls) := by
  unfold walkPart
  refine Free.queryCostAtMost_mono (Free.queryCostAtMost_bind_returns (P := fun w ↦ w.keyVars ≤ p.keyVarsMax)
    (b := p.outerCalls + (2 * p.keyVarsMax + p.finalCalls))
    (fun w hw ↦ envCoins_bind_calls _ fun keys ↦ liftEnv_bind_calls (b := 2 * p.keyVarsMax + p.finalCalls) _
      (p.outer_calls _ _ _) fun oc ↦ ?_)
    (liftEnv_calls _ (p.walk_calls cS)) (liftEnv_returns (p.walk_keyVars cS))) (by omega)
  split_ifs
  · exact keyPart_calls p s h mS cS ptsS w hw keys oc
  · trivial

/-- **One attempt makes at most `p.attemptCalls` calls of `π`.** -/
theorem attempt_calls (h : Nat) : (attempt p s h).CallsAtMost p.attemptCalls := by
  unfold attempt Proto.attemptCalls
  refine envCoins_bind_calls _ fun mS ↦ ask_commit_calls _ _ fun cS ↦ ?_
  rcases cS with _ | cS
  · exact (trivial : True)
  dsimp only
  refine Free.queryCostAtMost_mono
    (liftEnv_bind_calls (b := p.walkCalls + p.outerCalls + 2 * p.keyVarsMax + p.finalCalls) _
      (oodPointsWith_calls _ _) fun ptsS ↦ ?_) (by omega)
  split_ifs
  · exact walkPart_calls p s h mS cS ptsS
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
