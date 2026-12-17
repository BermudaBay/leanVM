module

public import LeanVM.Pcs.Zk.Env.Late

/-!
# The openings of an environment, one at a time

The late world's log is bad (`M1` or `M2`) with probability at most `k · hitBound N` for `k`
commitments: a bad log of planted groups is bad at one opening (`logBad_attr`), whose run is the
engine's form (`engineTriple`) with the rest of the environment as its continuation, the leaves
planted before as queries of `H` before (`engineTriple_bad_le`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanPcs.Prover
open OracleComp OracleSpec
open Rpm.Free (Trace)
open scoped ENNReal

/-! ## The run on `noteBase`: its log never read, its planted trees apart -/

/-- **The logged oracles never read the log**: from events `P` before, the same run, `P` before. -/
theorem loggedOracle_shift {α : Type} (Y : OracleComp LeanVM.RpmVcv.HFSpec α) (P : List LazyEvent)
    (c : RomCache) (L : List LazyEvent) :
    (simulateQ loggedBase.oracle Y).run (c, P ++ L) =
      (fun r ↦ (r.1, (r.2.1, P ++ r.2.2))) <$> (simulateQ loggedBase.oracle Y).run (c, L) := by
  induction Y using OracleComp.inductionOn generalizing c L with
  | pure a => simp
  | query_bind t k ih =>
    have h : ∀ (c' : RomCache) (L' : List LazyEvent), (loggedBase.oracle t).run (c', L') =
        (fun r ↦ (r.1, (r.2, L' ++ hashedEvent t))) <$>
          (LeanVM.RpmVcv.HFS.romImpl t).run c' := fun _ _ ↦ rfl
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, h, bind_map_left, map_bind, List.append_assoc, ih]

/-- **A query on `noteBase` never reads the log nor the planted trees.** -/
theorem lazyImpl_noteBase_shift (t : LSpec.Domain) (P : List LazyEvent) (T : List (List Bytes))
    (σ : RomSim) (c : RomCache) (L : List LazyEvent) (U : List (List Bytes)) :
    ((lazyImpl noteBase t).run σ).run ((c, P ++ L), T ++ U) =
      (fun r ↦ (r.1, ((r.2.1.1, P ++ r.2.1.2), T ++ r.2.2))) <$>
        ((lazyImpl noteBase t).run σ).run ((c, L), U) := by
  rcases t with t | ⟨data, digest⟩ | leaves
  · have h : (lazyImpl noteBase (.inl t)).run σ = simulateQ noteBase.oracle
        ((simulateQ (Common.advImpl2 Common.keccakPadding) (toRSpec t)).run σ) := rfl
    simp only [h, simulateQ_noteBase_oracle, loggedOracle_shift, Functor.map_map]
  · simp only [lazyImpl, noteBase, loggedBase, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, StateT.run, StateT.mk, Functor.map_map, map_pure]
    change (pure _ : ProbComp _) = (fun r ↦ _) <$> (pure _ : ProbComp _)
    rw [map_pure]
    simp
  · simp only [lazyImpl, noteBase, loggedBase, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, StateT.run, StateT.mk, Functor.map_map, map_pure]
    change (pure _ : ProbComp _) = (fun r ↦ _) <$> (pure _ : ProbComp _)
    rw [map_pure]
    simp

/-- A state of the run on `noteBase`, with the events `P` before its log and the trees `T` before
its planted trees. -/
def nShift (P : List LazyEvent) (T : List (List Bytes)) (s : NState) : NState :=
  ((s.1.1, (s.1.2.1, P ++ s.1.2.2)), T ++ s.2)

/-- **The run on `noteBase` never reads the log nor the planted trees**: from events `P` and trees
`T` before, the same run, `P` and `T` before. -/
theorem nRun_shift {α : Type} (x : OracleComp LSpec α) (P : List LazyEvent)
    (T : List (List Bytes)) (s : NState) :
    (nRun x).run (nShift P T s) = (fun r ↦ (r.1, nShift P T r.2)) <$> (nRun x).run s := by
  obtain ⟨⟨σ, c, L⟩, U⟩ := s
  simp only [nRun_run, nShift, Functor.map_map]
  induction x using OracleComp.inductionOn generalizing σ c L U with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, lazyImpl_noteBase_shift, bind_map_left, map_bind]
    refine bind_congr fun p ↦ ?_
    simpa using ih p.1.1 (σ := p.1.2) (c := p.2.1.1) (L := p.2.1.2) (U := p.2.2)

/-- **The run on `noteBase`, its planted trees dropped, is the quiet run.** -/
theorem nRun_quiet {α : Type} (x : OracleComp LSpec α) (s : QState) (T : List (List Bytes)) :
    (fun r ↦ (r.1, r.2.1)) <$> (nRun x).run (s, T) = (qRun x).run s := by
  obtain ⟨σ, cl⟩ := s
  simp only [nRun_run, qRun_run, Functor.map_map]
  induction x using OracleComp.inductionOn generalizing σ cl T with
  | pure a => simp
  | query_bind t k ih =>
    have hq : ∀ (σ' : RomSim) (cl' : RomCache × List LazyEvent) (T' : List (List Bytes)),
        (fun r ↦ (r.1, r.2.1)) <$> ((lazyImpl noteBase t).run σ').run (cl', T') =
          ((lazyImpl quietBase t).run σ').run cl' := by
      intro σ' cl' T'
      rcases t with t | ⟨data, digest⟩ | leaves
      · have hn : (lazyImpl noteBase (.inl t)).run σ' = simulateQ noteBase.oracle
            ((simulateQ (Common.advImpl2 Common.keccakPadding) (toRSpec t)).run σ') := rfl
        have hq : (lazyImpl quietBase (.inl t)).run σ' = simulateQ loggedBase.oracle
            ((simulateQ (Common.advImpl2 Common.keccakPadding) (toRSpec t)).run σ') := rfl
        simp only [hn, hq, simulateQ_noteBase_oracle, Functor.map_map]
        exact id_map _
      · simp only [lazyImpl, noteBase, quietBase, loggedBase, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, StateT.mk, Functor.map_map,
          map_pure]
        rfl
      · simp only [lazyImpl, noteBase, quietBase, loggedBase, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, StateT.mk, Functor.map_map,
          map_pure]
        rfl
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, map_bind]
    rw [← hq σ cl T, bind_map_left]
    refine bind_congr fun p ↦ ?_
    exact ih p.1.1 (σ := p.1.2) (cl := p.2.1) (T := p.2.2)

/-! ## The views of opened handles are never read -/

/-- A handle with the view of its opening dropped. -/
def LazySlot.erase : LazySlot → LazySlot
  | .opened _ => .none
  | x => x

theorem LazySlot.erase_erase (x : LazySlot) : x.erase.erase = x.erase := by cases x <;> rfl

theorem LazySlot.erase_comp : LazySlot.erase ∘ LazySlot.erase = LazySlot.erase :=
  funext LazySlot.erase_erase

theorem map_erase_erase (S : List LazySlot) :
    (S.map LazySlot.erase).map LazySlot.erase = S.map LazySlot.erase := by
  rw [List.map_map, LazySlot.erase_comp]

/-- **A step reads no view**: from the handles with their views dropped, the same step, the views
dropped after. -/
theorem step_erase (pick : Nat → Picker) (q : EnvQuery) (S : List LazySlot) :
    (fun r ↦ (r.1, r.2.map LazySlot.erase)) <$> (lazyAnswer lazyOps true pick q).run S =
      (fun r ↦ (r.1, r.2.map LazySlot.erase)) <$>
        (lazyAnswer lazyOps true pick q).run (S.map LazySlot.erase) := by
  rcases q with q | ⟨shape, words⟩ | ⟨handle, n, ask⟩
  · simp only [lazyAnswer, StateT.run_lift, map_bind, map_pure, map_erase_erase]
  · simp only [lazyAnswer, StateT.run]
    split_ifs <;> simp [map_bind, List.map_append, LazySlot.erase_comp]
  · simp only [lazyAnswer, StateT.run, List.getElem?_map]
    rcases hS : S[handle]? with _ | x
    · simp [LazySlot.erase_comp]
    · cases x with
      | none => simp [show LazySlot.none.erase = .none from rfl, LazySlot.erase_comp]
      | opened v =>
        simp [show (LazySlot.opened v).erase = .none from rfl, LazySlot.erase_comp]
      | live e =>
        simp only [Option.map_some, show (LazySlot.live e).erase = .live e from rfl]
        split_ifs <;> simp [List.map_set, LazySlot.erase_comp]

/-- **A run reads no view.** -/
theorem interp_erase (pick : Nat → Picker) {α : Type} (c : EnvComp α) (S : List LazySlot) :
    (fun r ↦ (r.1, r.2.map LazySlot.erase)) <$> (c.interp (lazyAnswer lazyOps true pick)).run S =
      (fun r ↦ (r.1, r.2.map LazySlot.erase)) <$>
        (c.interp (lazyAnswer lazyOps true pick)).run (S.map LazySlot.erase) := by
  induction c generalizing S with
  | pure a => simp [LazySlot.erase_comp]
  | query q k ih =>
    simp only [Rpm.Free.interp_query, StateT.run_bind, map_bind]
    have h1 : ∀ S' : List LazySlot, ((lazyAnswer lazyOps true pick q).run S' >>= fun r ↦
        (fun r ↦ (r.1, r.2.map LazySlot.erase)) <$>
          ((k r.1).interp (lazyAnswer lazyOps true pick)).run r.2) =
        ((fun r ↦ (r.1, r.2.map LazySlot.erase)) <$> (lazyAnswer lazyOps true pick q).run S') >>=
          fun r ↦ (fun r ↦ (r.1, r.2.map LazySlot.erase)) <$>
            ((k r.1).interp (lazyAnswer lazyOps true pick)).run r.2 := fun S' ↦ by
      rw [bind_map_left]
      exact bind_congr fun r ↦ ih r.1 r.2
    rw [h1 S, h1 (S.map LazySlot.erase), step_erase]

/-- The late game of an environment from handles, its result dropped. -/
noncomputable def envUnit {α : Type} (c : EnvComp α) (S : List LazySlot) : OracleComp LSpec Unit :=
  (fun _ ↦ ()) <$> (c.interp (lazyAnswer lazyOps true (fun _ ↦ realPick))).run S

/-- Handles that agree but for views run alike. -/
theorem envUnit_erase {α : Type} (c : EnvComp α) {S S' : List LazySlot}
    (h : S.map LazySlot.erase = S'.map LazySlot.erase) : envUnit c S = envUnit c S' := by
  have e : ∀ S₀ : List LazySlot, envUnit c S₀ = (fun _ ↦ ()) <$>
      ((fun r ↦ (r.1, r.2.map LazySlot.erase)) <$>
        (c.interp (lazyAnswer lazyOps true (fun _ ↦ realPick))).run S₀) := fun S₀ ↦ by
    rw [Functor.map_map]
    rfl
  rw [e, e, interp_erase, h, ← interp_erase]

/-! ## An opening with a continuation, in the engine's form -/

/-- **An opening before what runs after its proof**: the coins, the record of the leaves of level
`0`, the script's moves and the verifier's run. -/
noncomputable def tailPre (o : Opening) (first : Level) (rest : List Level) :
    OracleComp LSpec (Option Proof) :=
  lazyOps.lift (Rpm.liftCoins (proverCoins o.shape)) >>= fun coins ↦
    lazyOps.note (leafContents first.logDomain
      (encodeFirst first (levelLanes first o.words.toArray coins.1))) >>= fun _ ↦
      openMoves o.shape first rest o.commitment o.claim o.firstLevels o.oodPoints o.seed
        (fun _ ↦ (0, [])) o.words coins >>= fun r ↦
        proveEnd o.shape (first :: rest) first o.commitment o.claim o.oodPoints o.seed r.2

/-- **An opening on `noteBase`, then any continuation in the quiet run, is the engine's form**:
the last log and the opening's planted trees have the law of `engineOut` of `engineTriple`. -/
theorem tail_engine_cont (o : Opening) (first : Level) (rest : List Level)
    (cont : Option Proof → OracleComp LSpec Bool) (s : QState) :
    ((nRun (tailPre o first rest)).run (s, []) >>= fun p ↦
        (fun z ↦ (z.2.2.2, p.2.2)) <$> (qRun (cont p.1)).run p.2.1) =ᵈ
      engineOut o first rest s <$> engineTriple o first rest cont s := by
  unfold tailPre engineTriple enginePair engineEnd
  simp only [nRun_bind, StateT.run_bind, (noNote_lift _).run,
    (noNote_proveEnd _ _ _ _ _ _ _ _).run, qRun_liftCoins, nRun_note, openMoves, nRun_interp,
    qRun_bind, Functor.map_map, bind_map_left, map_bind, pure_bind, bind_assoc, map_pure,
    iopStrategy, runTrace_toIop, Opening.start, finalState_viewTrace]
  refine EvalDistEq.bind_right _ fun coins ↦ EvalDistEq.bind_congr_of_support _ fun y hy ↦ ?_
  rw [notesAlong_eq proverFuel (o.wordsOf first rest coins) _ _ _ (fun τ ↦ ⟨[], rfl⟩)
    (fun _ ↦ rfl) y hy]
  simp only [bind_pure_comp]
  exact EvalDistEq.rfl

/-- **An opening plants at most `2^31` distinct leaves**: they are leaves of the levels. -/
theorem engine_planted_le (o : Opening) (first : Level) (rest : List Level)
    (hlevels : ladder o.shape.n o.shape.logInvRate = some (first :: rest))
    (cont : Option Proof → OracleComp LSpec Bool) (s : QState) :
    ∀ t ∈ support (engineTriple o first rest cont s),
      (engineOut o first rest s t).2.flatten.Nodup →
        (engineOut o first rest s t).2.flatten.length ≤ 2 ^ 31 := by
  intro t ht hnd
  obtain ⟨hsteps, hfol, hne, -⟩ := engine_run o first rest hlevels cont s t ht
  obtain ⟨hplanted, -⟩ := planted_facts o first rest proverFuel s t.1 t.2.1.1 hsteps hfol hne _ rfl
  set W := o.wordsOf first rest t.1 (Trace.transcript t.2.1.1)
  have hsub : (engineOut o first rest s t).2.flatten ⊆ (leafSlots (first :: rest)).map
      fun jlx ↦ ((W.getD jlx.1 fun _ ↦ []) jlx.2.2).flatMap K.toBytes := fun d hd ↦ by
    obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hd
    obtain ⟨j, level, T₁, x, T₂, -, -, hlevel, -, rfl⟩ := hplanted l hl
    obtain ⟨x₀, hx₀, rfl⟩ := mem_leafContents.mp hdl
    exact List.mem_map.mpr ⟨(j, level, x₀), mem_leafSlots.mpr ⟨hlevel, hx₀⟩, rfl⟩
  exact ((hnd.subperm hsub).length_le.trans (List.length_map _).le).trans
    (length_leafSlots_le o.valid hlevels)

/-! ## One opening -/

/-- **The bad event of a run on `noteBase`** within `N` queries of `H`: its log and its planted
trees are bad (`LogBad`). -/
def NBad (N : Nat) (r : Unit × NState) : Prop :=
  LogBad (r.2.1.2.2, r.2.2) ∧ (hashedOf r.2.1.2.2).length ≤ N

theorem hashedOf_hashesOf (l : List Bytes) : hashedOf (hashesOf l) = l.reverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [hashesOf, List.reverse_cons, List.map_append] at ih ⊢
    rw [hashedOf_append, ih]
    rfl

/-- A bad log of two groups is bad at the first, or at the second after the first's leaves. -/
theorem logBad_split (g R : List (List Bytes)) (Q : List LazyEvent) (h : LogBad (Q, g ++ R)) :
    LogBad (Q, g) ∨ LogBad (hashesOf g.flatten ++ Q, R) := by
  obtain ⟨m, hm, hbad⟩ := logBad_attr [g, R] Q (by simpa using h)
  rcases m with _ | _ | m
  · exact .inl (by simpa [hashesOf] using hbad)
  · exact .inr (by simpa using hbad)
  · simp at hm

theorem qRun_map {α β : Type} (f : α → β) (x : OracleComp LSpec α) :
    qRun (f <$> x) = f <$> qRun x := by
  rw [map_eq_bind_pure_comp, qRun_bind, map_eq_bind_pure_comp]
  exact congrArg _ (funext fun a ↦ qRun_pure _)

/-- **An opening on `noteBase` plants at most `2^31` distinct leaves.** -/
theorem tailPre_planted_le (o : Opening) (first : Level) (rest : List Level)
    (hlevels : ladder o.shape.n o.shape.logInvRate = some (first :: rest)) (s : QState) :
    ∀ p ∈ support ((nRun (tailPre o first rest)).run (s, [])),
      p.2.2.flatten.Nodup → p.2.2.flatten.length ≤ 2 ^ 31 := by
  intro p hp hnd
  have hmem : (p.2.1.2.2, p.2.2) ∈ support ((nRun (tailPre o first rest)).run (s, []) >>=
      fun p ↦ (fun z ↦ (z.2.2.2, p.2.2)) <$>
        (qRun ((fun _ ↦ true) <$> (pure () : OracleComp LSpec Unit))).run p.2.1) := by
    rw [mem_support_bind_iff]
    refine ⟨p, hp, ?_⟩
    simp [qRun_pure]
  have hmem' := (Set.ext_iff.mp (support_eq_of_evalDistEq (tail_engine_cont o first rest
    (fun _ ↦ (fun _ ↦ true) <$> (pure () : OracleComp LSpec Unit)) s)) _).mp hmem
  rw [support_map] at hmem'
  obtain ⟨t, ht, heq⟩ := hmem'
  have := engine_planted_le o first rest hlevels _ s t ht
  rw [heq] at this
  exact this hnd

/-- **One opening, then a continuation**: bad with probability at most `hitBound N` at the
opening, plus the continuation's bound after the opening's leaves as queries of `H`. -/
theorem opening_bad_le (o : Opening) (first : Level) (rest : List Level)
    (hlevels : ladder o.shape.n o.shape.logInvRate = some (first :: rest))
    (f : Option Proof → OracleComp LSpec Unit) (s : QState) (N : Nat) {ε : ℝ≥0∞}
    (hf : ∀ p s', Pr{let r ← (nRun (f p)).run (s', [])}[NBad (N + 2 ^ 31) r] ≤ ε) :
    Pr{let r ← (nRun (tailPre o first rest >>= f)).run (s, [])}[NBad N r] ≤ hitBound N + ε := by
  set X := (nRun (tailPre o first rest)).run (s, [])
  set Y : Option Proof × NState → ProbComp (Unit × NState) :=
    fun p ↦ (nRun (f p.1)).run (p.2.1, [])
  have hshift : ∀ (P : List LazyEvent) (T : List (List Bytes)) (s' : QState),
      nShift P T (s', []) = ((s'.1, (s'.2.1, P ++ s'.2.2)), T) := fun _ _ _ ↦ by simp [nShift]
  have hrun : (nRun (tailPre o first rest >>= f)).run (s, []) =
      (fun pr ↦ (pr.2.1, nShift [] pr.1.2.2 pr.2.2)) <$>
        (X >>= fun p ↦ (fun r ↦ (p, r)) <$> Y p) := by
    rw [nRun_bind, StateT.run_bind, map_bind]
    refine bind_congr fun p ↦ ?_
    rw [Functor.map_map]
    have := nRun_shift (f p.1) [] p.2.2 (p.2.1, [])
    rw [hshift, List.nil_append] at this
    exact this
  rw [hrun, prEvent_map]
  refine (prEvent_mono _ _ (fun pr ↦ (LogBad (pr.2.2.1.2.2, pr.1.2.2) ∧
      (hashedOf pr.2.2.1.2.2).length ≤ N) ∨ (pr.1.2.2.flatten.Nodup ∧
        LogBad (hashesOf pr.1.2.2.flatten ++ pr.2.2.1.2.2, pr.2.2.2) ∧
          (hashedOf pr.2.2.1.2.2).length ≤ N)) fun pr h ↦ ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ?_ ?_))
  · obtain ⟨hbad, hN⟩ := h
    simp only [nShift, List.nil_append] at hbad hN
    by_cases hnd : pr.1.2.2.flatten.Nodup
    · rcases logBad_split _ _ _ hbad with h1 | h2
      · exact .inl ⟨h1, hN⟩
      · exact .inr ⟨hnd, h2, hN⟩
    · exact .inl ⟨.inr hnd, hN⟩
  · -- at the opening: the engine's form
    have hmap : (fun pr : (Option Proof × NState) × (Unit × NState) ↦
        (pr.2.2.1.2.2, pr.1.2.2)) <$> (X >>= fun p ↦ (fun r ↦ (p, r)) <$> Y p) =
        (X >>= fun p ↦ (fun z ↦ (z.2.2.2, p.2.2)) <$>
          (qRun ((fun _ ↦ true) <$> f p.1)).run p.2.1) := by
      simp only [map_bind, Functor.map_map, Y]
      refine bind_congr fun p ↦ ?_
      rw [qRun_map, StateT.run_map, Functor.map_map, ← nRun_quiet (f p.1) p.2.1 [],
        Functor.map_map]
    have h1 := prEvent_map (X >>= fun p ↦ (fun r ↦ (p, r)) <$> Y p)
      (fun pr ↦ (pr.2.2.1.2.2, pr.1.2.2)) (fun out ↦ LogBad out ∧ (hashedOf out.1).length ≤ N)
    rw [← h1, hmap]
    refine (le_of_eq ((tail_engine_cont o first rest (fun p ↦ (fun _ ↦ true) <$> f p) s).prEvent_eq
      _)).trans ?_
    rw [prEvent_map]
    exact engineTriple_bad_le o first rest N hlevels _ s
  · -- after the opening: the continuation
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p hp ↦ ?_
    rw [prEvent_map]
    by_cases hnd : p.2.2.flatten.Nodup
    · have hle := tailPre_planted_le o first rest hlevels s p hp hnd
      refine (prEvent_mono _ _ (fun r ↦ NBad (N + 2 ^ 31)
          (r.1, nShift (hashesOf p.2.2.flatten) [] r.2)) fun r h ↦ ?_).trans ?_
      · obtain ⟨-, hbad, hN⟩ := h
        dsimp only at hbad hN
        refine ⟨by simpa [nShift] using hbad, ?_⟩
        simp only [nShift, hashedOf_append, hashedOf_hashesOf, List.length_append,
          List.length_reverse]
        omega
      · have h2 := prEvent_map (Y p) (fun r ↦ (r.1, nShift (hashesOf p.2.2.flatten) [] r.2))
          (NBad (N + 2 ^ 31))
        rw [← h2, ← nRun_shift, hshift]
        exact hf _ _
    · exact le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun r h ↦ hnd h.1)) zero_le

/-! ## The openings of an environment -/

theorem hitBound_mono {N N' : Nat} (h : N ≤ N') : hitBound N ≤ hitBound N' := by
  have h' : (N : ℝ) ≤ N' := by exact_mod_cast h
  unfold hitBound
  gcongr

/-- A computation that records no leaves, then a continuation within a bound from every state. -/
theorem noNote_bind_le {β : Type} {X : OracleComp LSpec β} (hX : NoNote X)
    (f : β → OracleComp LSpec Unit) (s : QState) (p : Unit × NState → Prop) {ε : ℝ≥0∞}
    (h : ∀ b s', Pr{let r ← (nRun (f b)).run (s', [])}[p r] ≤ ε) :
    Pr{let r ← (nRun (X >>= f)).run (s, [])}[p r] ≤ ε := by
  rw [nRun_bind, StateT.run_bind, hX.run, bind_map_left]
  exact prEvent_bind_le_of_forall_le _ _ _ fun r ↦ h _ _

theorem envUnit_query {α : Type} (q : EnvQuery) (k : q.Answer → EnvComp α) (S : List LazySlot) :
    envUnit (Rpm.Free.query q k) S = (lazyAnswer lazyOps true (fun _ ↦ realPick) q).run S >>=
      fun r ↦ envUnit (k r.1) r.2 := by
  simp only [envUnit, Rpm.Free.interp_query, StateT.run_bind, map_bind]

theorem liveCount_set_none {S : List LazySlot} {h : Nat} {e : LazyEntry}
    (hS : S[h]? = some (.live e)) : liveCount (S.set h .none) + 1 = liveCount S := by
  unfold liveCount
  induction S generalizing h with
  | nil => simp at hS
  | cons a S ih =>
    rcases h with _ | h
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hS
      subst hS
      simp [LazySlot.isLive, List.filter_cons]
    · simp only [List.getElem?_cons_succ] at hS
      have := ih hS
      cases a <;> simp_all [LazySlot.isLive, List.filter_cons]

theorem validSlots_set_none {S : List LazySlot} (hv : ValidSlots S) (h : Nat) :
    ValidSlots (S.set h .none) := fun e he ↦ by
  rcases List.mem_or_eq_of_mem_set he with he | he
  · exact hv e he
  · cases he

/-- **The openings of the late game of an environment are bad rarely**: from handles of valid
shapes, with at most `j` live handles and commitments to come, the log and the planted trees are
bad within `N` queries of `H` with probability at most `j · hitBound (N + j 2^31)`. -/
theorem envUnit_bad_le {α : Type} (c : EnvComp α) :
    ∀ (cm j : Nat) (S : List LazySlot) (s : QState) (N : Nat), c.CommitsAtMost cm →
      ValidSlots S → liveCount S + cm ≤ j →
      Pr{let r ← (nRun (envUnit c S)).run (s, [])}[NBad N r] ≤ j * hitBound (N + j * 2 ^ 31) := by
  induction c with
  | pure a =>
    intro cm j S s N _ _ _
    refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun r hr h ↦ ?_)) zero_le
    simp only [envUnit, Rpm.Free.interp_pure, StateT.run_pure, map_pure, nRun_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    rcases h.1 with ⟨_, _, _, _, _, hd⟩ | h
    · simp at hd
    · simp at h
  | query q k ih =>
    intro cm j S s N hc hv hj
    obtain ⟨hcq, hkc⟩ := hc
    rw [envUnit_query]
    rcases q with q | ⟨shape, words⟩ | ⟨handle, n, ask⟩
    · simp only [EnvQuery.commitCost, Nat.sub_zero] at hkc
      simp only [lazyAnswer, StateT.run_lift, bind_assoc, pure_bind]
      exact noNote_bind_le (noNote_lift _) _ s _ fun a s' ↦ ih a cm j S s' N (hkc a) hv hj
    · simp only [EnvQuery.commitCost] at hkc hcq
      simp only [lazyAnswer, StateT.run]
      split
      · next hvalid =>
        simp only [↓reduceIte, pure_bind, bind_assoc]
        refine noNote_bind_le (noNote_plantFirst _) _ s _ fun fl s' ↦ ?_
        refine noNote_bind_le (noNote_oodPointsWith _ _) _ s' _ fun o s'' ↦ ?_
        refine ih _ (cm - 1) j _ s'' N (hkc _)
          (validSlots_append hv fun e he ↦ by cases he; exact hvalid) ?_
        rw [liveCount_append]
        simp only [LazySlot.isLive, ite_true]
        omega
      · simp only [pure_bind]
        refine ih _ (cm - 1) j _ s N (hkc _) (validSlots_append hv fun e he ↦ by cases he) ?_
        rw [liveCount_append]
        simp only [LazySlot.isLive, Bool.false_eq_true, ite_false]
        omega
    · simp only [EnvQuery.commitCost, Nat.sub_zero] at hkc
      simp only [lazyAnswer, StateT.run]
      split
      · next e hS =>
        split
        · next hn =>
          simp only [↓reduceIte, bind_assoc, pure_bind]
          have hvalid := hv e (List.mem_of_getElem? hS)
          have hcount := liveCount_set_none hS
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          obtain ⟨levels, hl, hfacts⟩ := ladder_facts hvalid
          obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
            rcases levels with _ | ⟨f, r⟩
            · have := hfacts.three_le_length
              simp at this
            · exact ⟨f, r, rfl⟩
          have herase : (fun r : Option Proof × ProveView ↦
              envUnit (k r.1) (S.set handle (.opened (e.view r.2)))) =
              fun r ↦ envUnit (k r.1) (S.set handle .none) :=
            funext fun r ↦ envUnit_erase _ (by simp only [List.map_set]; rfl)
          rw [herase, lazyProve_bind _ _ _ _ _ hl (fun p ↦ envUnit (k p) (S.set handle .none))]
          refine noNote_bind_le (noNote_oodPointsWith _ _) _ s _ fun ood s' ↦ ?_
          refine noNote_bind_le (noNote_claimSeedWith _ _ _) _ s' _ fun seed s'' ↦ ?_
          have h1 := opening_bad_le ⟨e.shape, hvalid, e.words, e.commitment,
            ⟨hn ▸ ask, (hn ▸ ask).valueOf e.words⟩, e.firstLevels, ood,
            seed, fun _ ↦ pure true⟩ first rest hl (fun p ↦ envUnit (k p) (S.set handle .none)) s''
            N fun p s₀ ↦ ih p cm j' _ s₀ (N + 2 ^ 31) (hkc _) (validSlots_set_none hv handle)
              (by omega)
          simp only [tailPre, bind_assoc] at h1
          refine h1.trans ?_
          have hX := hitBound_mono (N := N) (N' := N + (j' + 1) * 2 ^ 31) (by omega)
          rw [show N + 2 ^ 31 + j' * 2 ^ 31 = N + (j' + 1) * 2 ^ 31 by ring]
          generalize hitBound (N + (j' + 1) * 2 ^ 31) = X at hX ⊢
          push_cast
          rw [add_mul, one_mul, add_comm]
          exact add_le_add_right hX _
        · simp only [pure_bind]
          exact ih _ cm j S s N (hkc _) hv hj
      · simp only [pure_bind]
        exact ih _ cm j S s N (hkc _) hv hj

/-! ## The queries of `H` -/

/-- **The queries of `H` of the late world of an environment**, from handles: at most
`Q + 2^33 (2 c + live)` for at most `Q` calls of `π` and `π⁻¹` and `c` commitments, `2^33` a
commitment and an opening. -/
theorem lazyEnv_hashCost (pick : Nat → Picker) {α : Type} (c : EnvComp α) :
    ∀ (Q cm : Nat) (S : List LazySlot), c.CallsAtMost Q → c.CommitsAtMost cm → ValidSlots S →
      Common.QueryCostAtMost ((c.interp (lazyAnswer lazyOps true pick)).run S) hashCost
        (Q + 2 ^ 33 * (2 * cm + liveCount S)) := by
  induction c with
  | pure a => intros; trivial
  | query q k ih =>
    intro Q cm S hQ hc hv
    obtain ⟨hq, hk⟩ := hQ
    obtain ⟨hcq, hkc⟩ := hc
    simp only [Rpm.Free.interp_query, StateT.run_bind]
    rcases q with q | ⟨shape, words⟩ | ⟨handle, n, ask⟩
    · simp only [EnvQuery.callCost, EnvQuery.commitCost, Nat.sub_zero] at hq hk hkc
      simp only [lazyAnswer, StateT.run_lift, bind_assoc, pure_bind]
      refine (liftL_bind_cost (Rpm.Free.ask q) (Rpm.permutationCallCost q)
        (Q - Rpm.permutationCallCost q + 2 ^ 33 * (2 * cm + liveCount S)) (fun _ r ↦ r = 0)
        ⟨le_rfl, fun r ↦ Nat.sub_self _⟩ _ fun a r hr ↦ ?_).mono (by omega)
      rw [hr, Nat.zero_add]
      exact ih a _ cm S (hk a) (hkc a) hv
    · simp only [EnvQuery.callCost, EnvQuery.commitCost, Nat.sub_zero] at hq hk hkc hcq
      simp only [lazyAnswer, StateT.run]
      split
      · next hvalid =>
        obtain ⟨levels, hl, hfacts⟩ := ladder_facts hvalid
        obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
          rcases levels with _ | ⟨f, r⟩
          · have := hfacts.three_le_length
            simp at this
          · exact ⟨f, r, rfl⟩
        have hle := plant_ood_le hvalid hl
        simp only [↓reduceIte, pure_bind, bind_assoc]
        have hcont : ∀ (fl : Array (Array Digest256)) (o : List E × List E), Common.QueryCostAtMost
            ((Rpm.Free.interp (lazyAnswer lazyOps true pick) (k (some
              ⟨firstRoot shape fl, (multilinearEval (words.toList.map ofK) o.1,
                multilinearEval (words.toList.map ofK) o.2)⟩))).run
              (S ++ [.live ⟨shape, words, ⟨firstRoot shape fl,
                (multilinearEval (words.toList.map ofK) o.1,
                  multilinearEval (words.toList.map ofK) o.2)⟩, fl, none⟩]))
            hashCost (Q + 2 ^ 33 * (2 * (cm - 1) + liveCount S + 1)) := fun fl o ↦ by
          refine (ih _ Q (cm - 1) _ (hk _) (hkc _)
            (validSlots_append hv fun e he ↦ by cases he; exact hvalid)).mono ?_
          rw [liveCount_append]
          simp only [LazySlot.isLive, ite_true]
          omega
        exact Calls.cost_bind (plantFirst_cost shape hl) (fun fl ↦ Calls.cost_bind
          (Calls.oodPointsWith_cost hashCost_lazyOps _ _) (fun o ↦ hcont fl o) le_rfl)
          (by omega)
      · simp only [pure_bind]
        refine (ih _ Q (cm - 1) _ (hk _) (hkc _)
          (validSlots_append hv fun e he ↦ by cases he)).mono ?_
        rw [liveCount_append]
        simp only [LazySlot.isLive, Bool.false_eq_true, ite_false]
        omega
    · simp only [EnvQuery.callCost, EnvQuery.commitCost, Nat.sub_zero] at hq hk hkc
      simp only [lazyAnswer, StateT.run]
      split
      · next e hS =>
        split
        · next hn =>
          simp only [↓reduceIte, bind_assoc, pure_bind]
          have hvalid := hv e (List.mem_of_getElem? hS)
          have hcount := liveCount_set hS ⟨[], true, []⟩
          refine ((lazyProve_le hvalid _ _ _ _ _).bind
            (b := Q + 2 ^ 33 * (2 * cm + (liveCount S - 1))) fun r ↦
              (ih r.1 Q cm (S.set handle (.opened (e.view r.2))) (hk _) (hkc _)
                (validSlots_set hv handle _)).mono (by
                  have := liveCount_set hS (e.view r.2)
                  omega)).mono (by omega)
        · simp only [pure_bind]
          exact ih _ Q cm S (hk _) (hkc _) hv
      · simp only [pure_bind]
        exact ih _ Q cm S (hk _) (hkc _) hv

/-! ## The planted leaves of an environment -/

theorem noNote_bind_mem {β : Type} {X : OracleComp LSpec β} (hX : NoNote X)
    (f : β → OracleComp LSpec Unit) (s : QState) (r : Unit × NState)
    (hr : r ∈ support ((nRun (X >>= f)).run (s, []))) :
    ∃ b s', r ∈ support ((nRun (f b)).run (s', [])) := by
  rw [nRun_bind, StateT.run_bind, hX.run, bind_map_left, mem_support_bind_iff] at hr
  obtain ⟨b, -, hb⟩ := hr
  exact ⟨_, _, hb⟩

/-- An opening then a continuation plant the opening's leaves, then the continuation's. -/
theorem opening_planted_le (o : Opening) (first : Level) (rest : List Level)
    (hlevels : ladder o.shape.n o.shape.logInvRate = some (first :: rest))
    (f : Option Proof → OracleComp LSpec Unit) (s : QState) (M : Nat)
    (hf : ∀ p s', ∀ r ∈ support ((nRun (f p)).run (s', [])),
      r.2.2.flatten.Nodup → r.2.2.flatten.length ≤ M) :
    ∀ r ∈ support ((nRun (tailPre o first rest >>= f)).run (s, [])),
      r.2.2.flatten.Nodup → r.2.2.flatten.length ≤ 2 ^ 31 + M := by
  intro r hr hnd
  rw [nRun_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨p, hp, hr⟩ := hr
  have e := nRun_shift (f p.1) [] p.2.2 (p.2.1, [])
  simp only [nShift, List.nil_append, List.append_nil] at e
  rw [e, support_map] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  simp only [List.flatten_append, List.nodup_append, List.length_append] at hnd ⊢
  exact Nat.add_le_add (tailPre_planted_le o first rest hlevels s p hp hnd.1)
    (hf _ _ r' hr' hnd.2.1)

/-- **The late game of an environment plants at most `j 2^31` distinct leaves**, from handles of
valid shapes with at most `j` live handles and commitments to come. -/
theorem envUnit_planted_le {α : Type} (c : EnvComp α) :
    ∀ (cm j : Nat) (S : List LazySlot) (s : QState), c.CommitsAtMost cm → ValidSlots S →
      liveCount S + cm ≤ j → ∀ r ∈ support ((nRun (envUnit c S)).run (s, [])),
        r.2.2.flatten.Nodup → r.2.2.flatten.length ≤ j * 2 ^ 31 := by
  induction c with
  | pure a =>
    intro cm j S s _ _ _ r hr _
    simp only [envUnit, Rpm.Free.interp_pure, StateT.run_pure, map_pure, nRun_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    simp
  | query q k ih =>
    intro cm j S s hc hv hj r hr
    obtain ⟨hcq, hkc⟩ := hc
    rw [envUnit_query] at hr
    rcases q with q | ⟨shape, words⟩ | ⟨handle, n, ask⟩
    · simp only [EnvQuery.commitCost, Nat.sub_zero] at hkc
      simp only [lazyAnswer, StateT.run_lift, bind_assoc, pure_bind] at hr
      obtain ⟨a, s', hr⟩ := noNote_bind_mem (noNote_lift _) _ s r hr
      exact ih a cm j S s' (hkc a) hv hj r hr
    · simp only [EnvQuery.commitCost] at hkc hcq
      simp only [lazyAnswer, StateT.run] at hr
      split at hr
      · next hvalid =>
        simp only [↓reduceIte, pure_bind, bind_assoc] at hr
        obtain ⟨fl, s', hr⟩ := noNote_bind_mem (noNote_plantFirst _) _ s r hr
        obtain ⟨o, s'', hr⟩ := noNote_bind_mem (noNote_oodPointsWith _ _) _ s' r hr
        refine ih _ (cm - 1) j _ s'' (hkc _)
          (validSlots_append hv fun e he ↦ by cases he; exact hvalid) ?_ r hr
        rw [liveCount_append]
        simp only [LazySlot.isLive, ite_true]
        omega
      · simp only [pure_bind] at hr
        refine ih _ (cm - 1) j _ s (hkc _) (validSlots_append hv fun e he ↦ by cases he) ?_ r hr
        rw [liveCount_append]
        simp only [LazySlot.isLive, Bool.false_eq_true, ite_false]
        omega
    · simp only [EnvQuery.commitCost, Nat.sub_zero] at hkc
      simp only [lazyAnswer, StateT.run] at hr
      split at hr
      · next e hS =>
        split at hr
        · next hn =>
          simp only [↓reduceIte, bind_assoc, pure_bind] at hr
          have hvalid := hv e (List.mem_of_getElem? hS)
          have hcount := liveCount_set_none hS
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          obtain ⟨levels, hl, hfacts⟩ := ladder_facts hvalid
          obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
            rcases levels with _ | ⟨f, r⟩
            · have := hfacts.three_le_length
              simp at this
            · exact ⟨f, r, rfl⟩
          have herase : (fun r : Option Proof × ProveView ↦
              envUnit (k r.1) (S.set handle (.opened (e.view r.2)))) =
              fun r ↦ envUnit (k r.1) (S.set handle .none) :=
            funext fun r ↦ envUnit_erase _ (by simp only [List.map_set]; rfl)
          rw [herase, lazyProve_bind _ _ _ _ _ hl
            (fun p ↦ envUnit (k p) (S.set handle .none))] at hr
          obtain ⟨ood, s', hr⟩ := noNote_bind_mem (noNote_oodPointsWith _ _) _ s r hr
          obtain ⟨seed, s'', hr⟩ := noNote_bind_mem (noNote_claimSeedWith _ _ _) _ s' r hr
          have h1 := opening_planted_le ⟨e.shape, hvalid, e.words, e.commitment,
            ⟨hn ▸ ask, (hn ▸ ask).valueOf e.words⟩, e.firstLevels, ood, seed,
            fun _ ↦ pure true⟩ first rest hl (fun p ↦ envUnit (k p) (S.set handle .none)) s''
            (j' * 2 ^ 31) fun p s₀ ↦ ih p cm j' _ s₀ (hkc _) (validSlots_set_none hv handle)
              (by omega)
          simp only [tailPre, bind_assoc] at h1
          intro hnd
          have := h1 r hr hnd
          omega
        · simp only [pure_bind] at hr
          exact ih _ cm j S s (hkc _) hv hj r hr
      · simp only [pure_bind] at hr
        exact ih _ cm j S s (hkc _) hv hj r hr

/-! ## The late world's log -/

/-- The late world's run read with its planted trees apart. -/
def lateSplit (z : ((Bool × List LazySlot) × RomSim) × (RomCache × List LazyEvent)) :
    Unit × NState :=
  ((), ((z.1.2, (splitLog z.2).1), (splitLog z.2).2))

/-- **The late world's run, its planted trees apart, is the run of `envUnit` on `noteBase`.** -/
theorem late_nRun (env : EnvComp Bool) :
    lateSplit <$> runL (lazyEnvGame true (fun _ ↦ realPick) env) σ₀ (∅, []) =
      (nRun (envUnit env [])).run ((σ₀, (∅, [])), []) := by
  have h := run_noteBase (lazyEnvGame true (fun _ ↦ realPick) env) σ₀ (∅, [])
  rw [nRun_run]
  dsimp only
  rw [envUnit, simulateQ_map, StateT.run_map, StateT.run_map, Functor.map_map]
  change _ = _ <$> ((simulateQ (lazyImpl noteBase) (lazyEnvGame true (fun _ ↦ realPick) env)).run
    σ₀).run (splitLog ((∅ : RomCache), ([] : List LazyEvent)))
  rw [← h, Functor.map_map]
  rfl

/-- **The late world's log is bad (`M1` or `M2`) with probability at most `k · hitBound N`**,
`N = Q + k 2^34 + k 2^31`, for at most `Q` calls of `π` and `π⁻¹` and `k` commitments. -/
theorem late_bad_le (env : EnvComp Bool) (Q k : Nat) (hQ : env.CallsAtMost Q)
    (hk : env.CommitsAtMost k) :
    Pr{let w ← lateLogged env}[M1 w.2 ∨ M2 w.2] ≤
      k * hitBound (Q + k * 2 ^ 34 + k * 2 ^ 31) := by
  have hcost := lazyEnv_hashCost (fun _ ↦ realPick) env Q k [] hQ hk (fun e he ↦ by cases he)
  rw [lateLogged, prEvent_map]
  refine (prEvent_mono_of_support _ _ (fun z ↦ NBad (Q + k * 2 ^ 34) (lateSplit z))
    fun z hz h ↦ ⟨logBad_of_M _ h, ?_⟩).trans ?_
  · have := hashedCount_le_of_cost _ _ hcost σ₀ (∅, []) z hz
    simp only [lateSplit, splitLog, hashedOf_quietOf, hashedOf_length]
    simp only [hashedCount, List.filter_nil, List.length_nil, liveCount, Nat.zero_add] at this
    simp only [hashedCount]
    omega
  · have h1 := prEvent_map (runL (lazyEnvGame true (fun _ ↦ realPick) env) σ₀ (∅, [])) lateSplit
      (NBad (Q + k * 2 ^ 34))
    rw [← h1, late_nRun]
    exact envUnit_bad_le env k k [] _ _ hk (fun e he ↦ by cases he) (by simp [liveCount])

/-- **The late world's log offers at most `Q + k 2^34 + k 2^31` guesses** when its planted
leaves are distinct. -/
theorem late_guesses_le (env : EnvComp Bool) (Q k : Nat) (hQ : env.CallsAtMost Q)
    (hk : env.CommitsAtMost k) :
    ∀ w ∈ support (lateLogged env), (w.2.flatMap LazyEvent.leaves).Nodup →
      (logGuesses w.2).length ≤ Q + k * 2 ^ 34 + k * 2 ^ 31 := by
  intro w hw hnd
  have hcost := lazyEnv_hashCost (fun _ ↦ realPick) env Q k [] hQ hk (fun e he ↦ by cases he)
  simp only [lateLogged, support_map, Set.mem_image] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  have h1 := hashedCount_le_of_cost _ _ hcost σ₀ (∅, []) z hz
  have hmem : lateSplit z ∈ support ((nRun (envUnit env [])).run ((σ₀, (∅, [])), [])) := by
    rw [← late_nRun, support_map]
    exact ⟨z, hz, rfl⟩
  have h2 := envUnit_planted_le env k k [] _ hk (fun e he ↦ by cases he) (by simp [liveCount])
    _ hmem
  simp only [lateSplit, splitLog, ← flatMap_leaves] at h2
  have h2 := h2 hnd
  simp only [logGuesses, List.length_append, hashedOf_length]
  simp only [hashedCount, List.filter_nil, List.length_nil, liveCount, Nat.zero_add] at h1
  simp only [hashedCount]
  omega

end LeanPcs.Zk

end
