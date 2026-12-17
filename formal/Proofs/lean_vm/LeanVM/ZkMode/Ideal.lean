module

public import LeanVM.ZkMode.Fs

/-!
# The zk proof's ideal world

* `Keeps`, `Rerun`: a computation of `π` calls only, run again on a state that keeps its forward
  answers, returns what it returned and changes nothing; the OOD points are one
  (`rerun_oodPoints`).
* `attemptI`: an attempt of the ideal world on the simulator's state (`attempt_ideal`).
* The simulator, from the public side alone: `simAttempt` (`walkPre`, `simWalk`, `simKey`, `keyK`,
  `keyTail`), `simTries`, `zkSim`.
* `ideal_close_sim`: attempts within `ε` give worlds within `n ε`.
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Protocol.KeccakHash LeanPcs LeanPcs.Zk Classical
open OracleComp OracleSpec

/-! ## The rerun -/

/-- `W'` keeps every forward answer of `W`. -/
def Keeps (W W' : SimWorld) : Prop :=
  ∀ z a, Common.forwardLookup W.sim.edges z = some a → Common.forwardLookup W'.sim.edges z = some a

theorem Keeps.refl (W : SimWorld) : Keeps W W := fun _ _ h ↦ h

theorem Keeps.trans {a b c : SimWorld} (h : Keeps a b) (h' : Keeps b c) : Keeps a c :=
  fun z x hz ↦ h' z x (h z x hz)

theorem run_perm (W : SimWorld) (x : KeccakState) :
    W.run (lazyOps.perm x) = (fun v ↦ (KState.ofRpm v.1.1, { W with sim := v.1.2, cache := v.2 })) <$>
      simStep (.forward (KState.toRpm x)) (W.sim, W.cache) := by
  simp [SimWorld.run, lazyOps, lazyImpl, plainBase, toRSpec, relP, simStep, permQueryToRpm]
  rfl

/-- At an input it holds, the simulator's `π` returns its answer and changes nothing. -/
theorem run_perm_hit (W : SimWorld) (x y : KeccakState)
    (h : Common.forwardLookup W.sim.edges (KState.toRpm x) = some (KState.toRpm y)) :
    W.run (lazyOps.perm x) = pure (y, W) := by
  rw [run_perm]
  simp [simStep, Common.simulator2, h, ofRpm_toRpm]

/-- A step of the simulator's `π` holds its answer and keeps the forward answers it held. -/
theorem run_perm_keeps {W : SimWorld} {x : KeccakState} {v : KeccakState × SimWorld}
    (hv : v ∈ support (W.run (lazyOps.perm x))) :
    Common.forwardLookup v.2.sim.edges (KState.toRpm x) = some (KState.toRpm v.1) ∧ Keeps W v.2 := by
  rw [run_perm] at hv
  simp only [support_map, Set.mem_image] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  simp only [simStep, Common.simulator2, StateT.run_mk] at hu
  split at hu
  · next a ha =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨by simpa [toRpm_ofRpm] using ha, Keeps.refl _⟩
  · next hy =>
    have hkeep : ∀ (y : Common.KState) (edges : Common.PermutationEdges Common.KState),
        edges = (KState.toRpm x, y) :: W.sim.edges →
        Common.forwardLookup edges (KState.toRpm x) = some y ∧
          Keeps W { W with sim := { W.sim with edges := edges } } := by
      intro y edges he
      subst he
      refine ⟨by simp [Common.forwardLookup], fun z a hz ↦ ?_⟩
      have hne : KState.toRpm x ≠ z := fun e ↦ by rw [e, hz] at hy; cases hy
      simp [Common.forwardLookup, hne, hz]
    split at hu
    · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, support_bind,
        support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hu
      obtain ⟨r, -, rfl⟩ := hu
      obtain ⟨h1, h2⟩ := hkeep r.1 _ rfl
      exact ⟨by simpa [toRpm_ofRpm] using h1, h2⟩
    · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, support_bind,
        support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hu
      obtain ⟨r, -, rfl⟩ := hu
      obtain ⟨h1, h2⟩ := hkeep r.1 _ rfl
      exact ⟨by simpa [toRpm_ofRpm] using h1, h2⟩

/-- Every value of a computation of VCVio's coins read as the statement's is in its support. -/
theorem always_ofProbComp {α : Type} {P : α → Prop} :
    ∀ (p : ProbComp α), (∀ a ∈ support p, P a) → Always (Coins.ofProbComp p) P
  | .pure a, h => h a (by simp)
  | .liftBind n k, h => fun i ↦ always_ofProbComp (k i) fun a ha ↦
      h a (by
        change a ∈ support ((unifSpec.query n : ProbComp (Fin (n + 1))) >>= k)
        simp only [mem_support_bind_iff]
        exact ⟨i, by simp, ha⟩)

theorem Always.imp {α : Type} {c : Coins α} {P Q : α → Prop} (hc : Always c P) (h : ∀ a, P a → Q a) :
    Always c Q := by
  induction c with
  | pure a => exact h a hc
  | query n k ih => exact fun i ↦ ih i (hc i)

/-- **A computation reruns**: from a state that keeps the forward answers of its end, it returns
what it returned and changes nothing; and it keeps the forward answers. -/
def Rerun {α : Type} (X : StateT SimWorld Coins α) : Prop :=
  ∀ W, Always (X.run W) fun r ↦ Keeps W r.2 ∧ ∀ W', Keeps r.2 W' → X.run W' = pure (r.1, W')

theorem rerun_pure {α : Type} (a : α) : Rerun (pure a : StateT SimWorld Coins α) :=
  fun W ↦ ⟨Keeps.refl W, fun _ _ ↦ rfl⟩

theorem Rerun.bind {α β : Type} {X : StateT SimWorld Coins α} {f : α → StateT SimWorld Coins β}
    (hX : Rerun X) (hf : ∀ a, Rerun (f a)) : Rerun (X >>= f) := by
  intro W
  rw [StateT.run_bind]
  refine (hX W).bind fun r hr ↦ (hf r.1 r.2).imp fun t ht ↦ ⟨hr.1.trans ht.1, fun W' hW' ↦ ?_⟩
  rw [StateT.run_bind, hr.2 W' (ht.1.trans hW'), pure_bind]
  exact ht.2 W' hW'

theorem rerun_perm (x : KeccakState) : Rerun (zkSimulator.permutation x) := by
  intro W
  refine always_ofProbComp _ fun v hv ↦ ?_
  obtain ⟨h1, h2⟩ := run_perm_keeps hv
  refine ⟨h2, fun W' hW' ↦ ?_⟩
  change Coins.ofProbComp (W'.run (lazyOps.perm x)) = _
  rw [run_perm_hit W' x v.1 (hW' _ _ h1)]
  rfl

theorem rerun_mapM {α β : Type} (f : α → StateT SimWorld Coins β) (hf : ∀ a, Rerun (f a)) :
    ∀ l : List α, Rerun (l.mapM f)
  | [] => by
    rw [List.mapM_nil]
    exact rerun_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind fun _ ↦ (rerun_mapM f hf l).bind fun _ ↦ rerun_pure _

theorem rerun_absorbWith : ∀ (k : Nat) (state : KeccakState) (data : List UInt8),
    Rerun (absorbWith zkSimulator.permutation k state data)
  | 0, _, _ => rerun_perm _
  | k + 1, _, _ => (rerun_perm _).bind fun _ ↦ rerun_absorbWith k _ _

/-- **The OOD points rerun.** -/
theorem rerun_oodPoints (shape : LeanPcs.Shape) (root : Digest256) :
    Rerun (oodPointsWith zkSimulator.permutation shape root) := by
  unfold oodPointsWith
  have hk : ∀ data, Rerun (keccak256With zkSimulator.permutation data) :=
    fun _ ↦ (rerun_absorbWith _ _ _).bind fun _ ↦ rerun_pure _
  exact (rerun_mapM _ (fun _ ↦ (hk _).bind fun _ ↦ rerun_pure _) _).bind
    fun _ ↦ (rerun_mapM _ (fun _ ↦ (hk _).bind fun _ ↦ rerun_pure _) _).bind fun _ ↦ rerun_pure _

/-! ## The ideal world's steps on the simulator's state -/

/-- A computation of the model on the simulator's state. -/
noncomputable def sim {α : Type} (c : Rpm.Comp α) : StateT SimWorld Coins α := c.interp zkSimulator.handle

/-- A computation on the simulator's state, on the pair of it and the handles. -/
noncomputable def onSim {α L : Type} (X : StateT SimWorld Coins α) : StateT (SimWorld × L) Coins α :=
  fun st ↦ (fun r ↦ (r.1, (r.2, st.2))) <$> X st.1

theorem onSim_pure {α L : Type} (a : α) : (onSim (pure a : StateT SimWorld Coins α) : StateT (SimWorld × L) Coins α) = pure a :=
  rfl

theorem onSim_bind {α β L : Type} (X : StateT SimWorld Coins α) (f : α → StateT SimWorld Coins β) :
    (onSim (X >>= f) : StateT (SimWorld × L) Coins β) = onSim X >>= fun a ↦ onSim (f a) := by
  funext st
  simp only [onSim]
  change _ = (fun r ↦ (r.1, (r.2, st.2))) <$> X st.1 >>= fun r ↦ (fun r' ↦ (r'.1, (r'.2, r.2.2))) <$> f r.1 r.2.1
  rw [bind_map_left]
  change (fun r ↦ (r.1, (r.2, st.2))) <$> (X st.1 >>= fun r ↦ f r.1 r.2) = _
  rw [map_bind]

/-- **A computation of the model in the ideal world** runs on the simulator's state alone. -/
theorem interp_liftEnv {α : Type} (c : Rpm.Comp α) :
    (liftEnv c).interp idealAnswer = onSim (sim c) := by
  rw [liftEnv, sim, Free.map_interp _ (fun x ↦ x.interp idealAnswer) (fun _ ↦ rfl)
    (fun x f ↦ Free.interp_bind _ x f),
    Free.map_interp _ (fun x ↦ onSim x) onSim_pure onSim_bind]
  simp only [Free.interp_ask]
  rfl

/-- The OOD points over the model's `π`, on the simulator's state. -/
theorem sim_oodPoints (sh : LeanPcs.Shape) (root : Digest256) :
    sim (oodPointsWith queryPermutation sh root) = oodPointsWith zkSimulator.permutation sh root := by
  refine (oodPointsWith_natural (m := Rpm.Comp) (n := StateT SimWorld Coins)
    (fun x ↦ Free.interp zkSimulator.handle x) (fun _ ↦ rfl)
    (fun x f ↦ Free.interp_bind zkSimulator.handle x f) queryPermutation sh root).trans ?_
  congr 1
  funext x
  simp only [queryPermutation, Free.interp_ask]
  rfl

/-- Coins on the simulator's state. -/
theorem sim_liftCoins {α : Type} (c : Coins α) : sim (liftCoins c) = StateT.lift c := by
  rw [sim, liftCoins, Free.map_interp _ (fun x ↦ Free.interp _ x) (fun _ ↦ rfl)
    (fun x f ↦ Free.interp_bind _ x f)]
  simp only [Free.interp_ask]
  induction c with
  | pure a => rfl
  | query n k ih =>
    funext W
    simp only [Free.interp_query, ih]
    rfl

/-- The commitment of a root to words, their OOD answers at the points. -/
def commitOf {n : Nat} (root : Digest256) (wd : Vector K (2 ^ n)) (pts : List E × List E) : Commitment :=
  ⟨root, (multilinearEval (wd.toList.map ofK) pts.1, multilinearEval (wd.toList.map ofK) pts.2)⟩

/-- **The simulator's commitment** on its state: the root, its tree's levels (kept with the
handle), the OOD points; the state's own levels left as they were. -/
noncomputable def simCommit (sh : LeanPcs.Shape) :
    StateT SimWorld Coins (Digest256 × Array (Array Digest256) × (List E × List E)) := fun W ↦ do
  let r ← zkSimulator.commit W sh
  let o ← (oodPointsWith zkSimulator.permutation sh r.1).run r.2
  pure ((r.1, r.2.firstLevels, o.1), { o.2 with firstLevels := W.firstLevels })

/-- **The simulator's opening** from a handle's levels; the state's own levels left as they were. -/
noncomputable def simProve (levels : Array (Array Digest256)) (sh : LeanPcs.Shape) (cm : Commitment)
    (claim : AskClaim sh.n) : StateT SimWorld Coins (Option Compile.Proof) := fun W ↦ do
  let r ← SimWorld.prove { W with firstLevels := levels } sh cm claim
  pure (r.1, { r.2 with firstLevels := W.firstLevels })

theorem idealAnswer_commit {sh : LeanPcs.Shape} (hv : sh.Valid) (wd : Vector K (2 ^ sh.n)) (W : SimWorld)
    (hs : List (Option IdealEntry)) :
    (idealAnswer (.commit sh wd)).run (W, hs) =
      (fun c ↦ (some (commitOf c.1.1 wd c.1.2.2),
        (c.2, hs ++ [some ⟨sh, wd, commitOf c.1.1 wd c.1.2.2, c.1.2.1⟩]))) <$> (simCommit sh).run W := by
  simp only [idealAnswer, hv, ite_true, simCommit, StateT.run, map_bind, map_pure]
  rfl

theorem idealAnswer_commit_none {sh : LeanPcs.Shape} (hv : ¬ sh.Valid) (wd : Vector K (2 ^ sh.n)) (W : SimWorld)
    (hs : List (Option IdealEntry)) :
    (idealAnswer (.commit sh wd)).run (W, hs) = pure (none, (W, hs ++ [none])) := by
  simp only [idealAnswer, hv, ite_false]
  rfl

/-- **The rerun after a commitment**: the env's OOD points at the root are the commitment's, the
state unchanged. -/
theorem simCommit_rerun (sh : LeanPcs.Shape) (W : SimWorld) :
    Always ((simCommit sh).run W) fun c ↦ ∀ hs : List (Option IdealEntry),
      ((liftEnv (oodPointsWith queryPermutation sh c.1.1)).interp idealAnswer).run (c.2, hs) =
        pure (c.1.2.2, (c.2, hs)) := by
  refine (Always.true _).bind fun r _ ↦ (rerun_oodPoints sh r.1 r.2).bind fun o ho hs ↦ ?_
  rw [interp_liftEnv, sim_oodPoints]
  change (fun x ↦ (x.1, (x.2, hs))) <$>
    (oodPointsWith zkSimulator.permutation sh r.1).run { o.2 with firstLevels := W.firstLevels } = _
  rw [ho.2 { o.2 with firstLevels := W.firstLevels } fun _ _ h ↦ h]
  rfl

/-! ## The zk proof in the ideal world -/

theorem interp_bind' {α β : Type} (c : EnvComp α) (f : α → EnvComp β) :
    (c >>= f).interp idealAnswer = c.interp idealAnswer >>= fun a ↦ (f a).interp idealAnswer :=
  Free.interp_bind _ c f

theorem run_onSim {α : Type} (X : StateT SimWorld Coins α) (W : SimWorld) (hs : List (Option IdealEntry)) :
    (onSim X).run (W, hs) = (fun r ↦ (r.1, (r.2, hs))) <$> X.run W := rfl

theorem bind_congr_always {α β : Type} {c : Coins α} {P : α → Prop} (hc : Always c P) {f g : α → Coins β}
    (h : ∀ a, P a → f a = g a) : c >>= f = c >>= g := by
  induction c with
  | pure a => exact h a hc
  | query n k ih =>
    change Free.query n (fun i ↦ k i >>= f) = Free.query n (fun i ↦ k i >>= g)
    exact congrArg _ (funext fun i ↦ ih i (hc i))

theorem idealAnswer_prove {hd : Nat} {sh : LeanPcs.Shape} {wd : Vector K (2 ^ sh.n)} {cm : Commitment}
    {lv : Array (Array Digest256)} {hs : List (Option IdealEntry)} (he : hs[hd]? = some (some ⟨sh, wd, cm, lv⟩))
    (ask : Ask sh.n) (W : SimWorld) :
    (idealAnswer (.prove hd sh.n ask)).run (W, hs) =
      (fun r ↦ (r.1, (r.2, hs.set hd none))) <$> (simProve lv sh cm ⟨ask, ask.valueOf wd⟩).run W := by
  simp only [idealAnswer, StateT.run, he, dite_true, simProve, map_bind, map_pure]

theorem idealAnswer_prove' {hd n : Nat} {sh : LeanPcs.Shape} {wd : Vector K (2 ^ sh.n)} {cm : Commitment}
    {lv : Array (Array Digest256)} {hs : List (Option IdealEntry)} (he : hs[hd]? = some (some ⟨sh, wd, cm, lv⟩))
    (hn : n = sh.n) (ask : Ask n) (W : SimWorld) :
    (idealAnswer (.prove hd n ask)).run (W, hs) =
      (fun r ↦ (r.1, (r.2, hs.set hd none))) <$> (simProve lv sh cm ⟨hn ▸ ask, (hn ▸ ask).valueOf wd⟩).run W := by
  subst hn
  exact idealAnswer_prove he ask W

/-- The handles an attempt's end used: `k` when it gave up after `k` commitments, else two. -/
def used : Nat ⊕ FsView → Nat
  | .inl k => k
  | .inr _ => 2

theorem abort_eq (a : Nat ⊕ FsView) (W : SimWorld) {hs : List (Option IdealEntry)} {h : Nat}
    (hk : hs.length = h + used a) :
    (fun r ↦ (r.1, r.2.1, r.2.2.length)) <$> (Free.interp idealAnswer (pure a : EnvComp _)).run (W, hs) =
      (fun r ↦ (r.1, r.2, h + used r.1)) <$> (pure a : StateT SimWorld Coins _).run W := by
  change (pure (a, W, hs.length) : Coins _) = pure (a, W, h + used a)
  rw [hk]

theorem getElem?_set_append {α : Type} (hs : List (Option α)) (x : Option α) {h : Nat} (hlen : hs.length = h + 1) :
    ((hs ++ [x]).set h none)[h + 1]? = some x := by
  rw [List.getElem?_set_ne (by omega), List.getElem?_append_right (by omega)]
  simp [hlen]

theorem run_lift {α : Type} (c : Coins α) (W : SimWorld) :
    (StateT.lift c : StateT SimWorld Coins α).run W = (fun a ↦ (a, W)) <$> c := by
  simp only [StateT.lift, StateT.run, map_eq_bind_pure_comp]
  rfl

variable (p : Proto) (s : FsSecret)

/-- **The key's part in the ideal world**, on the simulator's state: `keyPart` with the stack's
handle's levels `lvS`. -/
noncomputable def keyI (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) (w : Walk) (keys : Fin w.padded → E) (oc : OuterCh w.rounds) :
    StateT SimWorld Coins (Nat ⊕ FsView) := do
  let n := p.stackShape.n
  let r₀ := w.run n p.stackMaskAt ptsS oc ([], []) 0
  let shK : LeanPcs.Shape := ⟨r₀.keyVars, p.keyRate⟩
  let g ← StateT.lift (libraMask w.rounds)
  let d ← StateT.lift dummies
  let o := (s.at w n p.stackMaskAt ptsS oc ([], []) 0).outer mS g d
  let mK ← StateT.lift (uniformFn LeanPcs.uniformWord 16)
  let wdK := toWords r₀.keyVars (placeMask (r₀.keyWords g d keys) r₀.keyMaskAt mK)
  if shK.Valid then do
    let c ← simCommit shK
    let cK := commitOf c.1 wdK c.2.2
    if KeyGood (w.run n p.stackMaskAt ptsS oc c.2.2 0) then do
      let fin ← sim (p.final cS w (s.values w mS + keys) oc o cK)
      let r := w.run n p.stackMaskAt ptsS oc c.2.2 fin.1
      let askS : Ask n := .weighted (toWeight n w.stackWeight) w.binding
      let pS ← simProve lvS p.stackShape cS
        ⟨askS, askS.valueOf (toWords n (placeMask s.stack p.stackMaskAt mS))⟩
      let askK : Ask shK.n := .weighted (toWeight r.keyVars r.keyWeight) fin.2
      let pK ← simProve c.2.1 shK cK ⟨askK, askK.valueOf wdK⟩
      pure (.inr ⟨cS, w, reveal (2 ^ n) w.stackWeight (placeMask s.stack p.stackMaskAt mS), pS,
        s.values w mS + keys, o, cK, pK⟩)
    else pure (.inl 2)
  else pure (.inl 2)

theorem keyPart_ideal (h : Nat) (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) (w : Walk) (keys : Fin w.padded → E) (oc : OuterCh w.rounds) (W : SimWorld)
    (hs : List (Option IdealEntry)) (hlen : hs.length = h + 1)
    (hS : hs[h]? = some (some ⟨p.stackShape, toWords p.stackShape.n (placeMask s.stack p.stackMaskAt mS),
      cS, lvS⟩)) :
    (fun r ↦ (r.1, r.2.1, r.2.2.length)) <$> ((keyPart p s h mS cS ptsS w keys oc).interp idealAnswer).run (W, hs) =
      (fun r ↦ (r.1, r.2, h + used r.1)) <$> (keyI p s lvS mS cS ptsS w keys oc).run W := by
  unfold keyPart keyI
  simp only [envCoins, interp_bind', interp_liftEnv, sim_liftCoins, StateT.run_bind, run_onSim, run_lift,
    bind_map_left, map_bind]
  refine bind_congr fun g ↦ bind_congr fun d ↦ bind_congr fun mK ↦ ?_
  split_ifs with hv
  · rw [Free.interp_ask, idealAnswer_commit hv, bind_map_left]
    simp only [StateT.run_bind, map_bind]
    refine bind_congr_always (simCommit_rerun _ W) fun c hc ↦ ?_
    rw [interp_bind', StateT.run_bind]
    erw [hc]
    rw [pure_bind]
    split_ifs with hK
    · simp only [interp_bind', interp_liftEnv, StateT.run_bind, run_onSim, bind_map_left, map_bind]
      refine bind_congr fun fin ↦ ?_
      rw [Free.interp_ask, idealAnswer_prove ((List.getElem?_append_left (by omega)).trans hS)]
      simp only [bind_map_left]
      refine bind_congr fun pS ↦ ?_
      rw [Free.interp_ask, idealAnswer_prove' (n := (w.run p.stackShape.n p.stackMaskAt ptsS oc c.1.2.2
        fin.1.1).keyVars) (getElem?_set_append _ _ hlen) rfl]
      simp only [bind_map_left]
      refine bind_congr fun pK ↦ ?_
      exact abort_eq _ _ (by simp [hlen, used])
    · exact abort_eq _ _ (by simp [hlen, used])
  · rw [Free.interp_ask, idealAnswer_commit_none hv]
    rw [pure_bind]
    exact abort_eq _ _ (by simp [hlen, used])

/-- **The walk's part in the ideal world**, on the simulator's state. -/
noncomputable def walkI (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) : StateT SimWorld Coins (Nat ⊕ FsView) := do
  let w ← sim (p.walk cS)
  let keys ← StateT.lift (uniformFn LeanPcs.uniformElement w.padded)
  let oc ← sim (p.outer cS w (s.values w mS + keys))
  if StackGood (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0) then keyI p s lvS mS cS ptsS w keys oc
  else pure (.inl 1)

theorem walkPart_ideal (h : Nat) (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) (W : SimWorld) (hs : List (Option IdealEntry)) (hlen : hs.length = h + 1)
    (hS : hs[h]? = some (some ⟨p.stackShape, toWords p.stackShape.n (placeMask s.stack p.stackMaskAt mS),
      cS, lvS⟩)) :
    (fun r ↦ (r.1, r.2.1, r.2.2.length)) <$> ((walkPart p s h mS cS ptsS).interp idealAnswer).run (W, hs) =
      (fun r ↦ (r.1, r.2, h + used r.1)) <$> (walkI p s lvS mS cS ptsS).run W := by
  unfold walkPart walkI
  simp only [envCoins, interp_bind', interp_liftEnv, sim_liftCoins, StateT.run_bind, run_onSim, run_lift,
    bind_map_left, map_bind]
  refine bind_congr fun w ↦ bind_congr fun keys ↦ bind_congr fun oc ↦ ?_
  split_ifs
  · exact keyPart_ideal p s h lvS mS cS ptsS w.1 keys oc.1 oc.2 hs hlen hS
  · exact abort_eq _ _ (by simp [hlen, used])

/-- **One proof in the ideal world**, on the simulator's state. -/
noncomputable def attemptI : StateT SimWorld Coins (Nat ⊕ FsView) := do
  let mS ← StateT.lift (uniformFn LeanPcs.uniformWord 16)
  if p.stackShape.Valid then do
    let c ← simCommit p.stackShape
    let cS := commitOf c.1 (toWords p.stackShape.n (placeMask s.stack p.stackMaskAt mS)) c.2.2
    if OodGood p.stackShape.n p.stackMaskAt c.2.2 then walkI p s c.2.1 mS cS c.2.2 else pure (.inl 1)
  else pure (.inl 1)

/-- **The unfolding**: the ideal world's run of an attempt from handles `h`, read on the simulator's
state, is `attemptI`; it used `used` handles. -/
theorem attempt_ideal (h : Nat) (W : SimWorld) (hs : List (Option IdealEntry)) (hlen : hs.length = h) :
    (fun r ↦ (r.1, r.2.1, r.2.2.length)) <$> ((attempt p s h).interp idealAnswer).run (W, hs) =
      (fun r ↦ (r.1, r.2, h + used r.1)) <$> (attemptI p s).run W := by
  unfold attempt attemptI
  simp only [envCoins, interp_bind', interp_liftEnv, sim_liftCoins, StateT.run_bind, run_onSim, run_lift,
    bind_map_left, map_bind]
  refine bind_congr fun mS ↦ ?_
  split_ifs with hv
  · rw [Free.interp_ask, idealAnswer_commit hv, bind_map_left]
    simp only [StateT.run_bind, map_bind]
    refine bind_congr_always (simCommit_rerun _ W) fun c hc ↦ ?_
    rw [interp_bind', StateT.run_bind]
    erw [hc]
    rw [pure_bind]
    split_ifs
    · exact walkPart_ideal p s h _ mS _ _ _ _ (by simp [hlen]) (by simp [hlen])
    · exact abort_eq _ _ (by simp [hlen, used])
  · rw [Free.interp_ask, idealAnswer_commit_none hv, pure_bind]
    exact abort_eq _ _ (by simp [hlen, used])

/-! ## The simulator -/

/-- **The key's end**, from its commitment's root and levels `k` and OOD answers `oK`: `δ`, then both
openings simulated on their claims, the stack's value `T` and the key's the verifier's. -/
noncomputable def keyTail (lvS : Array (Array Digest256)) (cS : Commitment) (ptsS : List E × List E)
    (w : Walk) (sent : Fin w.padded → E) (oc : OuterCh w.rounds) (o : OuterView w.rounds) (T : E)
    (k : Digest256 × Array (Array Digest256) × (List E × List E)) (oK : Fin 2 → E) :
    StateT SimWorld Coins (Nat ⊕ FsView) := do
  let n := p.stackShape.n
  let shK : LeanPcs.Shape := ⟨(w.run n p.stackMaskAt ptsS oc ([], []) 0).keyVars, p.keyRate⟩
  let cK : Commitment := ⟨k.1, (oK 0, oK 1)⟩
  let fin ← sim (p.final cS w sent oc o cK)
  let r := w.run n p.stackMaskAt ptsS oc k.2.2 fin.1
  let pS ← simProve lvS p.stackShape cS ⟨.weighted (toWeight n w.stackWeight) w.binding, T⟩
  let askK : Ask shK.n := .weighted (toWeight r.keyVars r.keyWeight) fin.2
  let pK ← simProve k.2.1 shK cK ⟨askK, r.keyClaimOf sent o⟩
  pure (.inr ⟨cS, w, T, pS, sent, o, cK, pK⟩)

/-- **The key's part from the outer proof `o`**: the simulator's key commitment, its points
checked, its OOD answers uniform, then `keyTail`. -/
noncomputable def keyK (lvS : Array (Array Digest256)) (cS : Commitment) (ptsS : List E × List E)
    (w : Walk) (sent : Fin w.padded → E) (oc : OuterCh w.rounds) (T : E) (o : OuterView w.rounds) :
    StateT SimWorld Coins (Nat ⊕ FsView) := do
  let n := p.stackShape.n
  let shK : LeanPcs.Shape := ⟨(w.run n p.stackMaskAt ptsS oc ([], []) 0).keyVars, p.keyRate⟩
  if shK.Valid then do
    let k ← simCommit shK
    if KeyGood (w.run n p.stackMaskAt ptsS oc k.2.2 0) then do
      let oK ← StateT.lift (uniformFn LeanPcs.uniformElement 2)
      keyTail p lvS cS ptsS w sent oc o T k oK
    else pure (.inl 2)
  else pure (.inl 2)

/-- The simulated outer proof: a uniform triple of sides and Libra messages. -/
def uniformOuter (l : Nat) : Coins (OuterView l) := do
  let t ← uniformTriple
  let m ← libraMask l
  pure (m, t)

/-- **The simulator's key part**: the outer proof uniform, then `keyK`. -/
noncomputable def simKey (lvS : Array (Array Digest256)) (cS : Commitment) (ptsS : List E × List E)
    (w : Walk) (sent : Fin w.padded → E) (oc : OuterCh w.rounds) (T : E) :
    StateT SimWorld Coins (Nat ⊕ FsView) := do
  let o ← StateT.lift (uniformOuter w.rounds)
  keyK p lvS cS ptsS w sent oc T o

/-- A walk, padded scalars and outer challenges that passed the stack's and the outer proof's
predicates. -/
def Pre (n maskAt : Nat) (ptsS : List E × List E) : Type :=
  {x : (w : Walk) × (Fin w.padded → E) × OuterCh w.rounds // StackGood (x.1.run n maskAt ptsS x.2.2 ([], []) 0)}

/-- **The walk's public part**: its challenges on the stack's commitment, the padded scalars
uniform, the outer challenges, the predicates checked. -/
noncomputable def walkPre (cS : Commitment) (ptsS : List E × List E) :
    StateT SimWorld Coins (Option (Pre p.stackShape.n p.stackMaskAt ptsS)) := do
  let w ← sim (p.walk cS)
  let sent ← StateT.lift (uniformFn LeanPcs.uniformElement w.padded)
  let oc ← sim (p.outer cS w sent)
  if h : StackGood (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0) then pure (some ⟨⟨w, sent, oc⟩, h⟩)
  else pure none

/-- **The simulator's walk part**: `walkPre`, then `T` uniform and `simKey`. -/
noncomputable def simWalk (lvS : Array (Array Digest256)) (cS : Commitment) (ptsS : List E × List E) :
    StateT SimWorld Coins (Nat ⊕ FsView) := do
  let x ← walkPre p cS ptsS
  x.elim (pure (.inl 1)) fun γ ↦ do
    let T ← StateT.lift LeanPcs.uniformElement
    simKey p lvS cS ptsS γ.1.1 γ.1.2.1 γ.1.2.2 T

/-- **The simulator's proof**, from the public side alone: the simulator's commitments, every
value the witness would fix uniform (the OOD answers, `T`, the padded scalars, the outer proof),
the key claim's value the verifier's, the openings simulated on the claims. -/
noncomputable def simAttempt : StateT SimWorld Coins (Nat ⊕ FsView) := do
  if p.stackShape.Valid then do
    let c ← simCommit p.stackShape
    if OodGood p.stackShape.n p.stackMaskAt c.2.2 then do
      let oS ← StateT.lift (uniformFn LeanPcs.uniformElement 2)
      simWalk p c.2.1 ⟨c.1, (oS 0, oS 1)⟩ c.2.2
    else pure (.inl 1)
  else pure (.inl 1)

/-- At most `n` simulated proofs: the first that does not give up. -/
noncomputable def simTries : Nat → StateT SimWorld Coins (Option FsView)
  | 0 => pure none
  | n + 1 => do
    match ← simAttempt p with
    | .inl _ => simTries n
    | .inr v => pure (some v)

/-- **The simulator's world**: at most `n` simulated proofs, then the distinguisher, its calls of
`π` and `π⁻¹` answered by `zkSimulator`. -/
noncomputable def zkSim (D : Option FsView → Rpm.Comp Bool) (n : Nat) : Coins Bool :=
  (do let v ← simTries p n; sim (D v)).run' SimWorld.start

/-! ## Over the attempts -/

theorem always_map {α β : Type} (f : α → β) {P : β → Prop} :
    ∀ c : Coins α, Always (f <$> c) P → Always c (P ∘ f)
  | .pure _, h => h
  | .query _ k, h => fun i ↦ always_map f (k i) (h i)

theorem always_map_iff {α β : Type} (f : α → β) {P : β → Prop} :
    ∀ c : Coins α, Always c (P ∘ f) → Always (f <$> c) P
  | .pure _, h => h
  | .query _ k, h => fun i ↦ always_map_iff f (k i) (h i)

theorem always_of_map_eq {α β γ : Type} {A : Coins α} {B : Coins β} {f : α → γ} {g : β → γ}
    (h : f <$> A = g <$> B) {Q : γ → Prop} (hB : ∀ b, Q (g b)) : Always A fun a ↦ Q (f a) := by
  refine always_map f (P := Q) A ?_
  rw [h]
  exact always_map_iff g B ((Always.true B).imp fun b _ ↦ hB b)

theorem Close.nonneg {α : Type} {c d : Coins α} {ε : Rat} (h : Close c d ε) : 0 ≤ ε := by
  have := (h (fun _ ↦ 0) fun _ ↦ by norm_num).1
  rwa [Exp_zero, Exp_zero, sub_zero] at this

theorem close_bind_proj {X Y L : Type} {h : Nat} {u : X → Nat} {A : Coins (X × SimWorld × List L)}
    {B B' : Coins (X × SimWorld)} {K : X × SimWorld × List L → Coins (Y × SimWorld × List L)}
    {G : X × SimWorld → Coins (Y × SimWorld)} {ε δ : Rat}
    (heq : (fun r ↦ (r.1, r.2.1, r.2.2.length)) <$> A = (fun r ↦ (r.1, r.2, h + u r.1)) <$> B)
    (hK : ∀ r, r.2.2.length = h + u r.1 → Close ((fun r ↦ (r.1, r.2.1)) <$> K r) (G (r.1, r.2.1)) ε)
    (hB : Close B B' δ) :
    Close ((fun r ↦ (r.1, r.2.1)) <$> (A >>= K)) (B' >>= G) (ε + δ) := by
  have hlen := always_of_map_eq heq (Q := fun x ↦ x.2.2 = h + u x.1) fun _ ↦ rfl
  rw [map_bind]
  refine (Close.bind_right_on A hlen hK).trans ?_
  have : A >>= (fun r ↦ G (r.1, r.2.1)) = B >>= G := by
    have := congrArg (fun c ↦ (fun r ↦ (r.1, r.2.1)) <$> c) heq
    simp only [Functor.map_map] at this
    rw [← bind_map_left (fun r ↦ (r.1, r.2.1)) A G, this, id_map']
  rw [this]
  exact hB.bind_left G

/-- After a simulated attempt: the next attempts, or its view. -/
noncomputable def simNext (n : Nat) (x : (Nat ⊕ FsView) × SimWorld) : Coins (Option FsView × SimWorld) :=
  match x.1 with
  | .inl _ => (simTries p n).run x.2
  | .inr v => pure (some v, x.2)

theorem simTries_succ (n : Nat) (W : SimWorld) :
    (simTries p (n + 1)).run W = (simAttempt p).run W >>= simNext p n := by
  rw [simTries, StateT.run_bind]
  refine bind_congr fun x ↦ ?_
  rcases x with ⟨k | v, W'⟩ <;> rfl

theorem tries_succ (n h : Nat) :
    tries p s (n + 1) h = attempt p s h >>= fun r ↦ match r with
      | .inl k => tries p s n (h + k)
      | .inr v => pure (some v) := rfl

/-- **The attempts**: within `ε` an attempt, `n` attempts of the ideal world and `n` simulated are
within `n ε`. -/
theorem tries_close {ε : Rat} (hA : ∀ W, Close ((attemptI p s).run W) ((simAttempt p).run W) ε) :
    ∀ n h W (hs : List (Option IdealEntry)), hs.length = h →
      Close ((fun r ↦ (r.1, r.2.1)) <$> ((tries p s n h).interp idealAnswer).run (W, hs))
        ((simTries p n).run W) (n * ε)
  | 0, h, W, hs, _ => by
    rw [Nat.cast_zero, zero_mul]
    exact Close.refl _
  | n + 1, h, W, hs, hlen => by
    rw [tries_succ, interp_bind', StateT.run_bind, simTries_succ]
    refine close_bind_proj (ε := n * ε) (attempt_ideal p s h W hs hlen) (fun r hr ↦ ?_) (hA W) |>.mono
      (by push_cast; linarith)
    rcases r with ⟨k | v, W', hs'⟩
    · exact tries_close hA n (h + k) W' hs' hr
    · have := (hA W).nonneg
      exact (Close.refl _).mono (by positivity)

/-- **The ideal world and the simulator's** are within `n ε`, for attempts within `ε`. -/
theorem ideal_close_sim (D : Option FsView → Rpm.Comp Bool) (n : Nat) {ε : Rat}
    (hA : ∀ W, Close ((attemptI p s).run W) ((simAttempt p).run W) ε) :
    Close (idealEnv (zkReal p s D n)) (zkSim p D n) (n * ε) := by
  have h := (tries_close p s hA n 0 SimWorld.start [] rfl).bind_left
    fun r ↦ Prod.fst <$> (sim (D r.1)).run r.2
  have e1 : idealEnv (zkReal p s D n) = (fun r ↦ (r.1, r.2.1)) <$>
      ((tries p s n 0).interp idealAnswer).run (SimWorld.start, []) >>=
        fun r ↦ Prod.fst <$> (sim (D r.1)).run r.2 := by
    simp only [idealEnv, zkReal, interp_bind', interp_liftEnv, StateT.run'_eq, StateT.run_bind, map_bind,
      bind_map_left]
    refine bind_congr fun a ↦ ?_
    rcases a with ⟨v, W, hs⟩
    rw [run_onSim, Functor.map_map]
  have e2 : zkSim p D n = (simTries p n).run SimWorld.start >>= fun r ↦ Prod.fst <$> (sim (D r.1)).run r.2 := by
    simp only [zkSim, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [e1, e2]
  exact h

end ZkMode
