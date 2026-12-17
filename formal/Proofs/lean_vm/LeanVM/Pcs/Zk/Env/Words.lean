module

public import LeanVM.Pcs.Zk.Env.Hybrids
public import LeanVM.Pcs.Zk.Steps.Close

/-!
# The words' step of an environment, a handle at a time

`env_words_untilBad`: the Merkle-lazy worlds of an environment, the coins drawn late, with the
handles before `j` on the simulator's words and the others on the distinguisher's
(`pickUpTo j`), and with handle `j` too on the simulator's (`pickUpTo (j + 1)`), output `true` with
probabilities within that of a bad view of handle `j` (`JBad`) in the first. The two runs agree
but at the opening of handle `j`, which agree until bad (`openRun_untilBad`); a handle opened
stays opened with its view, and the runs after it agree.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec

/-- **The run of the Merkle-lazy world of an environment** from handles and a state, the coins
drawn late, on the words `pick` gives. -/
noncomputable def wRun {α : Type} (pick : Nat → Picker) (c : EnvComp α)
    (st : List LazySlot × RomState) : ProbComp (α × (List LazySlot × RomState)) :=
  (c.interp fun q ↦ flat (lazyAnswer lazyOps true pick q)).run st

/-- **Handle `j` has a bad view**: it is opened, and its view is bad (`TrimBad`). -/
def JBad {α : Type} (j : Nat) (r : α × (List LazySlot × RomState)) : Prop :=
  ∃ v, r.2.1[j]? = some (.opened v) ∧ TrimBad (some v)

/-- Every live handle has a valid shape. -/
def ValidSlots (slots : List LazySlot) : Prop :=
  ∀ e, LazySlot.live e ∈ slots → e.shape.Valid

/-- The pickers agree off handle `j`. -/
theorem pickUpTo_of_ne {j h : Nat} (hne : h ≠ j) : pickUpTo j h = pickUpTo (j + 1) h := by
  unfold pickUpTo
  by_cases h1 : h < j
  · simp [h1, Nat.lt_succ_of_lt h1]
  · simp [h1, show ¬ h < j + 1 by omega]

/-- A step reads the picker only at the handle it opens, if live. -/
theorem step_eq_of_not_live (j : Nat) (q : EnvQuery) (S : List LazySlot)
    (h : ∀ n ask, q = .prove j n ask → ∀ e, S[j]? = some (.live e) → n ≠ e.shape.n) :
    (lazyAnswer lazyOps true (pickUpTo j) q).run S =
      (lazyAnswer lazyOps true (pickUpTo (j + 1)) q).run S := by
  rcases q with q | ⟨shape, words⟩ | ⟨handle, n, ask⟩
  · rfl
  · rfl
  · simp only [lazyAnswer, StateT.run]
    by_cases hj : handle = j
    · subst hj
      rcases hS : S[handle]? with _ | x
      · rfl
      · rcases x with _ | e | v
        · rfl
        · simp only [h n ask rfl e hS, ↓reduceDIte]
        · rfl
    · rw [pickUpTo_of_ne hj]

/-- A value of the random-oracle run is one the computation can return. -/
theorem romRun_output_mem {α : Type} (x : OracleComp LSpec α) (s : RomState) :
    ∀ r ∈ support ((romRun x).run s), r.1 ∈ support x := by
  induction x using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro r hr
    simp only [romRun_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    simp
  | query_bind t k ih =>
    intro r hr
    rw [romRun_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨z, -, hr⟩ := hr
    rw [mem_support_bind_iff]
    exact ⟨z.1, by simp, ih _ _ r hr⟩

/-- A value of the flattened run is one the computation can return. -/
theorem flat_output_mem {D α : Type} (x : StateT D (OracleComp LSpec) α) (st : D × RomState) :
    ∀ r ∈ support ((flat x).run st), (r.1, r.2.1) ∈ support (x.run st.1) := by
  intro r hr
  rw [flat_run, support_map] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  exact romRun_output_mem _ _ z hz

/-- **The handles after a step of the Merkle-lazy world**: as they were, one more (live only at a
valid shape), or a live handle opened. -/
theorem step_slots (pick : Nat → Picker) (q : EnvQuery) (S : List LazySlot) :
    ∀ r ∈ support ((lazyAnswer lazyOps true pick q).run S),
      r.2 = S ∨ (∃ x, r.2 = S ++ [x] ∧ ∀ e, x = .live e → e.shape.Valid) ∨
        ∃ h e v, S[h]? = some (.live e) ∧ r.2 = S.set h (.opened v) := by
  intro r hr
  rcases q with q | ⟨shape, words⟩ | ⟨handle, n, ask⟩
  · simp only [lazyAnswer, StateT.run_lift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hr
    obtain ⟨_, -, rfl⟩ := hr
    exact Or.inl rfl
  · simp only [lazyAnswer, StateT.run] at hr
    split at hr
    · next hvalid =>
      simp only [↓reduceIte, pure_bind, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hr
      obtain ⟨_, -, _, -, rfl⟩ := hr
      exact Or.inr (Or.inl ⟨_, rfl, fun e he ↦ by cases he; exact hvalid⟩)
    · simp only [support_pure, Set.mem_singleton_iff] at hr
      exact Or.inr (Or.inl ⟨_, by rw [hr], fun e he ↦ by cases he⟩)
  · simp only [lazyAnswer, StateT.run] at hr
    split at hr
    · next e hS =>
      split at hr
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        obtain ⟨_, -, rfl⟩ := hr
        exact Or.inr (Or.inr ⟨handle, e, _, hS, rfl⟩)
      · simp only [support_pure, Set.mem_singleton_iff] at hr
        exact Or.inl (by rw [hr])
    · simp only [support_pure, Set.mem_singleton_iff] at hr
      exact Or.inl (by rw [hr])

/-- An opened handle stays opened through a step. -/
theorem step_opened (pick : Nat → Picker) (q : EnvQuery) (S : List LazySlot) (j : Nat)
    (v : TrimView) (hj : S[j]? = some (.opened v)) :
    ∀ r ∈ support ((lazyAnswer lazyOps true pick q).run S), r.2[j]? = some (.opened v) := by
  intro r hr
  rcases step_slots pick q S r hr with h | ⟨x, h, -⟩ | ⟨h', e, v', hS, h⟩ <;> rw [h]
  · exact hj
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
    exact hj
  · have hne : h' ≠ j := fun he ↦ by rw [he, hj] at hS; cases hS
    rw [List.getElem?_set_ne hne]
    exact hj

/-- A handle that is not live stays so through a step, the handles no fewer. -/
theorem step_not_live (pick : Nat → Picker) (q : EnvQuery) (S : List LazySlot) (j : Nat)
    (hj : j < S.length) (hl : ∀ e, S[j]? ≠ some (.live e)) :
    ∀ r ∈ support ((lazyAnswer lazyOps true pick q).run S),
      j < r.2.length ∧ ∀ e, r.2[j]? ≠ some (.live e) := by
  intro r hr
  rcases step_slots pick q S r hr with h | ⟨x, h, -⟩ | ⟨h', e, v', hS, h⟩ <;> rw [h]
  · exact ⟨hj, hl⟩
  · refine ⟨by simp; omega, fun e ↦ ?_⟩
    rw [List.getElem?_append_left hj]
    exact hl e
  · refine ⟨by simpa using hj, fun e' ↦ ?_⟩
    by_cases hne : h' = j
    · subst hne
      rw [List.getElem?_set_self hj]
      simp
    · rw [List.getElem?_set_ne hne]
      exact hl e'

/-- Live handles keep valid shapes through a step. -/
theorem step_valid (pick : Nat → Picker) (q : EnvQuery) (S : List LazySlot) (hv : ValidSlots S) :
    ∀ r ∈ support ((lazyAnswer lazyOps true pick q).run S), ValidSlots r.2 := by
  intro r hr e he
  rcases step_slots pick q S r hr with h | ⟨x, h, hx⟩ | ⟨h', e', v', hS, h⟩ <;> rw [h] at he
  · exact hv e he
  · rcases List.mem_append.mp he with he | he
    · exact hv e he
    · exact hx e (List.mem_singleton.mp he).symm
  · rcases List.mem_or_eq_of_mem_set he with he | he
    · exact hv e he
    · cases he

/-- Handles opened stay opened, with their views. -/
theorem wRun_opened {α : Type} (pick : Nat → Picker) (c : EnvComp α) :
    ∀ (st : List LazySlot × RomState) (j : Nat) (v : TrimView), st.1[j]? = some (.opened v) →
      ∀ r ∈ support (wRun pick c st), r.2.1[j]? = some (.opened v) := by
  induction c with
  | pure a =>
    intro st j v hj r hr
    simp only [wRun, Rpm.Free.interp_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hr
    rw [hr]
    exact hj
  | query q k ih =>
    intro st j v hj r hr
    simp only [wRun, Rpm.Free.interp_query, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨z, hz, hr⟩ := hr
    exact ih z.1 z.2 j v (step_opened pick q st.1 j v hj _ (flat_output_mem _ st z hz)) r hr

/-- **After handle `j` is opened**, the two worlds run alike. -/
theorem wRun_eq {α : Type} (j : Nat) (c : EnvComp α) :
    ∀ st : List LazySlot × RomState, j < st.1.length → (∀ e, st.1[j]? ≠ some (.live e)) →
      wRun (pickUpTo j) c st = wRun (pickUpTo (j + 1)) c st := by
  induction c with
  | pure a => intros; simp only [wRun, Rpm.Free.interp_pure]
  | query q k ih =>
    intro st hj hl
    simp only [wRun, Rpm.Free.interp_query, StateT.run_bind]
    have hstep : (flat (lazyAnswer lazyOps true (pickUpTo j) q)).run st =
        (flat (lazyAnswer lazyOps true (pickUpTo (j + 1)) q)).run st := by
      simp only [flat_run, step_eq_of_not_live j q st.1 fun _ _ _ e he ↦ absurd he (hl e)]
    rw [hstep]
    refine bind_congr_of_forall_mem_support _ fun z hz ↦ ?_
    have h := step_not_live (pickUpTo (j + 1)) q st.1 j hj hl _ (flat_output_mem _ st z hz)
    exact ih z.1 z.2 h.1 h.2

/-- **The two worlds agree until handle `j` has a bad view**, from any handles of valid shapes. -/
theorem wRun_untilBad (hequiv : WordsEquiv) (j : Nat) {α : Type} (c : EnvComp α) :
    ∀ st : List LazySlot × RomState, ValidSlots st.1 →
      UntilBad (wRun (pickUpTo j) c st) (wRun (pickUpTo (j + 1)) c st) (JBad j) := by
  induction c with
  | pure a =>
    intro st _
    simp only [wRun, Rpm.Free.interp_pure]
    exact .refl _ _
  | query q k ih =>
    intro st hv
    simp only [wRun, Rpm.Free.interp_query, StateT.run_bind]
    by_cases hq : ∃ n ask e, q = .prove j n ask ∧ st.1[j]? = some (.live e) ∧ n = e.shape.n
    · obtain ⟨n, ask, e, rfl, hS, rfl⟩ := hq
      have hj : j < st.1.length := (List.getElem?_eq_some_iff.mp hS).1
      have hstep : ∀ pick : Nat → Picker,
          (flat (lazyAnswer lazyOps true pick (.prove j e.shape.n ask))).run st =
            (fun r ↦ (r.1.1, (st.1.set j (.opened (e.view r.1.2)), r.2))) <$>
              openRun (pick j) e.shape e.words e.commitment ⟨ask, ask.valueOf e.words⟩
                e.firstLevels st.2 := by
        intro pick
        rw [flat_run]
        simp only [lazyAnswer, StateT.run, hS, dite_true, ite_true, bind_pure_comp, romRun_map]
        change _ <$> (_ <$> romRun _).run st.2 = _
        rw [StateT.run_map, Functor.map_map]
        rfl
      have hpj : pickUpTo j j = realPick := by
        show (if j < j then fakePick else realPick) = realPick
        simp only [lt_irrefl, ite_false]
      have hpj1 : pickUpTo (j + 1) j = fakePick := by
        show (if j < j + 1 then fakePick else realPick) = fakePick
        simp only [Nat.lt_succ_self, ite_true]
      have hreal := hstep (pickUpTo j)
      rw [hpj] at hreal
      have hfake := hstep (pickUpTo (j + 1))
      rw [hpj1] at hfake
      have hcont : ∀ r : (Option Proof × ProveView) × RomState,
          wRun (pickUpTo (j + 1)) (k r.1.1) (st.1.set j (.opened (e.view r.1.2)), r.2) =
            wRun (pickUpTo j) (k r.1.1) (st.1.set j (.opened (e.view r.1.2)), r.2) :=
        fun r ↦ (wRun_eq j _ _ (by rw [List.length_set]; exact hj) fun e' ↦ by
          rw [List.getElem?_set_self hj]
          exact fun h ↦ by cases h).symm
      rw [hreal, hfake, bind_map_left, bind_map_left]
      show UntilBad (openRun realPick e.shape e.words e.commitment ⟨ask, ask.valueOf e.words⟩
          e.firstLevels st.2 >>= fun r ↦
            wRun (pickUpTo j) (k r.1.1) (st.1.set j (.opened (e.view r.1.2)), r.2))
        (openRun fakePick e.shape e.words e.commitment ⟨ask, ask.valueOf e.words⟩
          e.firstLevels st.2 >>= fun r ↦
            wRun (pickUpTo (j + 1)) (k r.1.1) (st.1.set j (.opened (e.view r.1.2)), r.2))
        (JBad j)
      simp only [hcont]
      refine (openRun_untilBad hequiv (hv e (List.mem_of_getElem? hS)) e.words e.commitment _ rfl
        e.firstLevels st.2).bind_right _ fun r _ hbad y hy ↦ ⟨e.view r.1.2, wRun_opened _ _ _ j _
          (by simp [List.getElem?_set_self hj]) y hy, hbad⟩
    · have hstep : (flat (lazyAnswer lazyOps true (pickUpTo j) q)).run st =
          (flat (lazyAnswer lazyOps true (pickUpTo (j + 1)) q)).run st := by
        simp only [flat_run, step_eq_of_not_live j q st.1 fun n ask hq' e he hn ↦
          hq ⟨n, ask, e, hq', he, hn⟩]
      rw [hstep]
      exact .bind _ fun z hz ↦ ih z.1 z.2 (step_valid _ q st.1 hv _ (flat_output_mem _ st z hz))

/-- The Merkle-lazy world of an environment is its run from no handle and the first state. -/
theorem lazyEnvWorld_eq_wRun (pick : Nat → Picker) (env : EnvComp Bool) :
    lazyEnvWorld true pick env =
      (fun r ↦ (r.1, r.2.1)) <$> wRun pick env ([], (Common.SimState.init Common.KState.zero, ∅)) := by
  have h := romRun_interp (lazyAnswer lazyOps true pick) env [] (Common.SimState.init
    Common.KState.zero, ∅)
  rw [romRun_run] at h
  calc lazyEnvWorld true pick env
      = Prod.fst <$> ((fun r ↦ (r.1.1, (r.1.2, r.2))) <$> ((simulateQ (lazyImpl plainBase)
          (lazyEnvGame true pick env)).run (Common.SimState.init Common.KState.zero)).run ∅) := by
        simp only [lazyEnvWorld, runRom, StateT.run'_eq, StateT.run_map, Functor.map_map]
    _ = _ := by
        rw [lazyEnvGame, h, Functor.map_map]
        rfl

/-- **The words' step of handle `j`**: the worlds with the handles before `j`, and before `j + 1`,
on the simulator's words output `true` with probabilities within that of a bad view of handle
`j` in the first, both ways. -/
theorem env_words_untilBad (j : Nat) (env : EnvComp Bool) :
    Pr{let r ← lazyEnvWorld true (pickUpTo j) env}[r.1 = true] ≤
        Pr{let r ← lazyEnvWorld true (pickUpTo (j + 1)) env}[r.1 = true] +
          Pr{let r ← wRun (pickUpTo j) env ([], (Common.SimState.init Common.KState.zero, ∅))}[
            JBad j r] ∧
      Pr{let r ← lazyEnvWorld true (pickUpTo (j + 1)) env}[r.1 = true] ≤
        Pr{let r ← lazyEnvWorld true (pickUpTo j) env}[r.1 = true] +
          Pr{let r ← wRun (pickUpTo j) env ([], (Common.SimState.init Common.KState.zero, ∅))}[
            JBad j r] := by
  have h := wRun_untilBad
    (fun hvalid _ _ hlevels commitment claim oodPoints hood words words' hleak ↦
      fixedAnswer_equiv hvalid hlevels commitment claim oodPoints hood words words' hleak)
    j env ([], (Common.SimState.init Common.KState.zero, ∅)) (fun e he ↦ by cases he) Bool
    (fun r ↦ pure r.1) (· = true)
  simpa only [lazyEnvWorld_eq_wRun, prEvent_map, bind_pure_comp] using h

end LeanPcs.Zk

end
