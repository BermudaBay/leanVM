module

public import LeanVM.Pcs.Zk.Env.Hybrids

/-!
# The ideal world of an environment is a hybrid

`idealEnv_eq`: the ideal world of an environment outputs `true` with the probability of the
Merkle-lazy world on the simulator's words, the coins drawn late (`lazyEnvWorld true`). Each of
`zkSimulator`'s steps is the Merkle-lazy world's step on the simulator's states (`liftState_handle`
and the others of `Simulator.lean`), the handles read through `toIdeal`; and a computation whose
answers commute with a map of the states runs so (`interp_run_map`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec

/-- **Runs through a map of the states**: answers that commute with a map `f` of the states give
a run that commutes with it. -/
theorem interp_run_map {Q : Type} {A : Q → Type} {σ τ α : Type} {m : Type → Type} [Monad m]
    [LawfulMonad m] (f : σ → τ) (a : (q : Q) → StateT σ m (A q))
    (b : (q : Q) → StateT τ m (A q))
    (h : ∀ q s, (fun r ↦ (r.1, f r.2)) <$> (a q).run s = (b q).run (f s)) :
    ∀ (c : Rpm.Free Q A α) (s : σ),
      (fun r ↦ (r.1, f r.2)) <$> (c.interp a).run s = (c.interp b).run (f s)
  | .pure x, s => by simp
  | .query q k, s => by
    simp only [Rpm.Free.interp_query, StateT.run_bind, ← h q s, bind_map_left, map_bind]
    exact bind_congr fun r ↦ interp_run_map f a b h (k r.1) r.2

/-! ## The simulator's run -/

theorem SimWorld.run_bind {α β : Type} (world : SimWorld) (x : OracleComp LSpec α)
    (f : α → OracleComp LSpec β) :
    world.run (x >>= f) = world.run x >>= fun r ↦ r.2.run (f r.1) := by
  simp only [run_eq_onWorld, gameStep_bind, onWorld_bind, StateT.run_bind]

theorem SimWorld.run_pure {α : Type} (world : SimWorld) (a : α) :
    world.run (pure a : OracleComp LSpec α) = pure (a, world) := by
  simp only [run_eq_onWorld, gameStep_pure, onWorld_pure, StateT.run_pure]

theorem SimWorld.run_map {α β : Type} (world : SimWorld) (x : OracleComp LSpec α) (g : α → β) :
    world.run (g <$> x) = (fun r ↦ (g r.1, r.2)) <$> world.run x := by
  rw [map_eq_bind_pure_comp, SimWorld.run_bind, map_eq_bind_pure_comp]
  exact bind_congr fun r ↦ SimWorld.run_pure _ _

theorem SimWorld.run_firstLevels {α : Type} (world : SimWorld) (levels : Array (Array Digest256))
    (x : OracleComp LSpec α) :
    ({ world with firstLevels := levels } : SimWorld).run x =
      (fun r ↦ (r.1, { r.2 with firstLevels := levels })) <$> world.run x := by
  simp only [SimWorld.run, Functor.map_map]

/-- A computation of the game on the simulator's states with the handles as a state. -/
noncomputable def flatW {α : Type} (x : StateT (List LazySlot) (OracleComp LSpec) α) :
    StateT (List LazySlot × SimWorld) ProbComp α :=
  fun s ↦ (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> s.2.run (x.run s.1)

theorem flatW_run {α : Type} (x : StateT (List LazySlot) (OracleComp LSpec) α)
    (s : List LazySlot × SimWorld) :
    (flatW x).run s = (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> s.2.run (x.run s.1) := rfl

theorem flatW_pure {α : Type} (a : α) :
    flatW (pure a : StateT (List LazySlot) (OracleComp LSpec) α) = pure a := by
  refine StateT.ext fun s ↦ ?_
  simp only [flatW_run, StateT.run_pure, SimWorld.run_pure, map_pure]

theorem flatW_bind {α β : Type} (x : StateT (List LazySlot) (OracleComp LSpec) α)
    (f : α → StateT (List LazySlot) (OracleComp LSpec) β) :
    flatW (x >>= f) = flatW x >>= fun a ↦ flatW (f a) := by
  refine StateT.ext fun s ↦ ?_
  simp only [flatW_run, StateT.run_bind, SimWorld.run_bind, map_bind, bind_map_left]

/-! ## The steps -/

/-- An ideal handle of a handle of the Merkle-lazy world. -/
def toIdeal : LazySlot → Option IdealEntry
  | .live e => some ⟨e.shape, e.words, e.commitment, e.firstLevels⟩
  | _ => none

/-- The ideal world's state of a state of the Merkle-lazy world. -/
def idealState (s : List LazySlot × SimWorld) : SimWorld × List (Option IdealEntry) :=
  (s.2, s.1.map toIdeal)

theorem toProbComp_pure {α : Type} (a : α) : (pure a : Rpm.Coins α).toProbComp = pure a := rfl

theorem toProbComp_bind {α β : Type} (c : Rpm.Coins α) (f : α → Rpm.Coins β) :
    (c >>= f).toProbComp = c.toProbComp >>= fun a ↦ (f a).toProbComp :=
  Rpm.Free.interp_bind _ c f

theorem toProbComp_handle (q : Rpm.Query) (world : SimWorld) :
    (zkSimulator.handle q world).toProbComp = world.run (askL q) := by
  have h := congrArg (fun x ↦ StateT.run x world) (liftState_handle q)
  simp only [Rpm.liftState_run] at h
  rw [h, run_eq_onWorld]

theorem toProbComp_oodPoints (shape : Shape) (root : Digest256) (world : SimWorld) :
    ((@oodPointsWith (StateT SimWorld Rpm.Coins) (@StateT.instMonad zkSimulator.State Rpm.Coins _)
      zkSimulator.permutation shape root) world).toProbComp =
      world.run (oodPointsWith lazyOps.perm shape root) := by
  have h := oodPointsWith_natural (fun x ↦ Rpm.liftState x) Rpm.liftState_pure Rpm.liftState_bind
    zkSimulator.permutation shape root
  have h' := oodPointsWith_natural (m := OracleComp LSpec) (n := StateT SimWorld ProbComp)
    (fun x ↦ onWorld (gameStep x)) (fun a ↦ by rw [gameStep_pure, onWorld_pure])
    (fun x f ↦ by rw [gameStep_bind, onWorld_bind]) lazyOps.perm shape root
  rw [show (fun x ↦ Rpm.liftState (zkSimulator.permutation x)) =
    fun x ↦ onWorld (gameStep (lazyOps.perm x)) from funext liftState_permutation, ← h'] at h
  have h2 := congrArg (fun x ↦ StateT.run x world) h
  simp only [Rpm.liftState_run] at h2
  rw [run_eq_onWorld]
  exact h2

theorem toProbComp_commit (world : SimWorld) (shape : Shape) :
    (zkSimulator.commit world shape).toProbComp =
      (fun r ↦ (firstRoot shape r.1, { r.2 with firstLevels := r.1 })) <$>
        world.run (plantFirst lazyOps shape) :=
  Rpm.Coins.toProbComp_ofProbComp _

/-- The model's call. -/
theorem step_base (q : Rpm.Query) (s : List LazySlot × SimWorld) :
    (fun r ↦ (r.1, idealState r.2)) <$>
        (flatW (lazyAnswer lazyOps true (fun _ ↦ fakePick) (.base q))).run s =
      (Rpm.liftState (idealAnswer (.base q))).run (idealState s) := by
  simp only [flatW_run, lazyAnswer, idealAnswer, StateT.run_lift, Rpm.liftState_run, idealState,
    Rpm.Coins.toProbComp_map]
  simp only [lazyOps, Rpm.Free.interp_ask, SimWorld.run_bind, SimWorld.run_pure, map_bind,
    map_pure]
  rw [toProbComp_handle, map_eq_bind_pure_comp]
  rfl

/-- The commitment. -/
theorem step_commit (shape : Shape) (words : Vector K (2 ^ shape.n))
    (s : List LazySlot × SimWorld) :
    (fun r ↦ (r.1, idealState r.2)) <$>
        (flatW (lazyAnswer lazyOps true (fun _ ↦ fakePick) (.commit shape words))).run s =
      (Rpm.liftState (idealAnswer (.commit shape words))).run (idealState s) := by
  rw [flatW_run, Rpm.liftState_run]
  simp only [lazyAnswer, idealAnswer, idealState, StateT.run]
  split
  · simp only [↓reduceIte, pure_bind, toProbComp_bind, Rpm.Coins.toProbComp_ofProbComp,
      bind_map_left]
    simp only [toProbComp_oodPoints, SimWorld.run_bind, SimWorld.run_pure, map_bind, map_pure]
    simp only [SimWorld.run, bind_map_left, toProbComp_pure, List.map_append, List.map_cons,
      List.map_nil, toIdeal]
  · simp only [SimWorld.run_pure, map_pure, List.map_append, List.map_cons, List.map_nil]
    rfl

/-- The opening. -/
theorem step_prove (handle n : Nat) (ask : Ask n) (s : List LazySlot × SimWorld) :
    (fun r ↦ (r.1, idealState r.2)) <$>
        (flatW (lazyAnswer lazyOps true (fun _ ↦ fakePick) (.prove handle n ask))).run s =
      (Rpm.liftState (idealAnswer (.prove handle n ask))).run (idealState s) := by
  rw [flatW_run, Rpm.liftState_run]
  simp only [lazyAnswer, idealAnswer, idealState, StateT.run, List.getElem?_map]
  rcases hs : s.1[handle]? with _ | slot
  · simp only [Option.map_none, SimWorld.run_pure, map_pure]
    rfl
  · rcases slot with _ | e | view
    · simp only [Option.map_some, toIdeal, SimWorld.run_pure, map_pure]
      rfl
    · simp only [Option.map_some, toIdeal]
      split
      · simp only [↓reduceIte, toProbComp_bind, SimWorld.prove, Rpm.Coins.toProbComp_ofProbComp,
          SimWorld.run_firstLevels, SimWorld.run_bind, SimWorld.run_pure, map_eq_bind_pure_comp,
          Function.comp_apply, pure_bind, bind_assoc, List.map_set]
        simp only [SimWorld.run, bind_map_left]
        rfl
      · simp only [SimWorld.run_pure, map_pure]
        rfl
    · simp only [Option.map_some, toIdeal, SimWorld.run_pure, map_pure]
      rfl

/-! ## The ideal world -/

/-- **The ideal world of an environment is the Merkle-lazy world on the simulator's words**, the
coins drawn late. -/
theorem idealEnv_eq (env : EnvComp Bool) :
    ENNReal.ofReal (Rpm.Pr (idealEnv env) (· = true)) =
      Pr{let r ← lazyEnvWorld true (fun _ ↦ fakePick) env}[r.1 = true] := by
  have hstep : ∀ q s, (fun r ↦ (r.1, idealState r.2)) <$>
      (flatW (lazyAnswer lazyOps true (fun _ ↦ fakePick) q)).run s =
        (Rpm.liftState (idealAnswer q)).run (idealState s) := by
    rintro (q | ⟨shape, words⟩ | ⟨handle, n, ask⟩) s
    · exact step_base q s
    · exact step_commit shape words s
    · exact step_prove handle n ask s
  have hmap := interp_run_map idealState _ _ hstep env ([], SimWorld.start)
  rw [← Rpm.Free.map_interp _ (fun x ↦ flatW x) flatW_pure flatW_bind,
    ← Rpm.Free.map_interp _ (fun x ↦ Rpm.liftState x) Rpm.liftState_pure Rpm.liftState_bind]
    at hmap
  have hideal : (idealEnv env).toProbComp =
      Prod.fst <$> (Rpm.liftState (env.interp idealAnswer)).run (idealState ([], SimWorld.start)) := by
    simp only [idealEnv, StateT.run'_eq, Rpm.Coins.toProbComp_map, Rpm.liftState_run, idealState,
      List.map_nil]
    rfl
  have hlazy : Prod.fst <$> lazyEnvWorld true (fun _ ↦ fakePick) env =
      Prod.fst <$> (flatW (env.interp (lazyAnswer lazyOps true (fun _ ↦ fakePick)))).run
        ([], SimWorld.start) := by
    simp only [lazyEnvWorld, lazyEnvGame, runRom, flatW_run, SimWorld.run, StateT.run'_eq,
      StateT.run_map, Functor.map_map]
    rfl
  calc ENNReal.ofReal (Rpm.Pr (idealEnv env) (· = true))
      = Pr{let b ← (idealEnv env).toProbComp}[b = true] := (Rpm.prEvent_toProbComp _ _).symm
    _ = Pr{let b ← Prod.fst <$> (flatW (env.interp (lazyAnswer lazyOps true
          (fun _ ↦ fakePick)))).run ([], SimWorld.start)}[b = true] := by
        rw [hideal, ← hmap]
        simp only [prEvent_map]
    _ = Pr{let b ← Prod.fst <$> lazyEnvWorld true (fun _ ↦ fakePick) env}[b = true] := by
        rw [hlazy]
    _ = _ := prEvent_map _ _ _

end LeanPcs.Zk

end
