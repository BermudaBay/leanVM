module

public import LeanVM.Pcs.Zk.Env.Words
public import LeanVM.Pcs.Zk.Steps.TrimBad

/-!
# The bad views of an environment are unlikely

`jBad_le`: in the Merkle-lazy world of an environment, the coins drawn late, on any words, handle
`j` has a bad view (`JBad`) with probability at most the freshness flag's (`flag_le`) at the
world's permutation calls. A run that ends with the flag down has no bad view (`slotsGood_interp`):
a live handle keeps the out-of-domain points of its commitment, which its opening recomputes
(`replays_oodPointsWith`); the opening hears no zero challenge (`reach_lazyProve`) and no other
opening than the verifier's (`lazyProve_openings`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open Rpm.Free (EverBad)
open scoped ENNReal

/-! ## The handles along a flagged run -/

/-- **A live handle is good**: its shape is valid, and its commitment holds its words' values at
out-of-domain points computed from a good state that the run extends. -/
def LiveGood (e : LazyEntry) (st : RomState × Bool) : Prop :=
  e.shape.Valid ∧ ∃ st2 y, Inv st2 ∧ Reach (oodPointsWith lazyOps.perm e.shape e.commitment.root) st2 y ∧
    Ext y.2 st ∧ e.commitment.oodValues = (multilinearEval (e.words.toList.map ofK) y.1.1,
      multilinearEval (e.words.toList.map ofK) y.1.2)

/-- **The handles are good**: the live ones, and the opened ones have no bad view while the flag
is down. -/
def SlotsGood (S : List LazySlot) (st : RomState × Bool) : Prop :=
  ∀ x ∈ S, (∀ e, x = .live e → LiveGood e st) ∧ (∀ v, x = .opened v → st.2 = false → ¬ TrimBad (some v))

theorem SlotsGood.mono {S : List LazySlot} {st st' : RomState × Bool} (h : SlotsGood S st)
    (he : Ext st st') : SlotsGood S st' := by
  intro x hx
  refine ⟨fun e hxe ↦ ?_, fun v hxv hf ↦ (h x hx).2 v hxv (he.flag hf)⟩
  obtain ⟨hv, st2, y, hi, hy, hext, hood⟩ := (h x hx).1 e hxe
  exact ⟨hv, st2, y, hi, hy, hext.trans he, hood⟩

/-- **An opening of a good live handle with the flag down has no bad view.** -/
theorem view_good {e : LazyEntry} {st : RomState × Bool} (hlive : LiveGood e st) (hi : Inv st)
    {claim : AskClaim e.shape.n} {usedWords : List E × List E → Vector K (2 ^ e.shape.n)}
    {z : (Option Proof × ProveView) × (RomState × Bool)}
    (hz : Reach (lazyProve lazyOps e.shape e.commitment claim e.firstLevels none usedWords) st z)
    (hflag : z.2.2 = false) : ¬ TrimBad (some (e.view z.1.2)) := by
  obtain ⟨hvalid, st2, y, hi2, hy, hext, hood⟩ := hlive
  obtain ⟨levels, hl, hfacts⟩ := ladder_facts hvalid
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
    cases levels with
    | nil => exact absurd hfacts.three_le_length (by simp)
    | cons a l => exact ⟨a, l, rfl⟩
  have hext' := (reach_inv _ _ _ hz hi).2
  have hflag0 : st.2 = false := hext'.flag hflag
  rintro (hc | ⟨τ, ⟨rest', hτ⟩, hzero | ⟨before, opening, rfl, hne⟩⟩)
  · -- the recomputed points are the commitment's
    obtain ⟨y', hy', hood'⟩ := reach_lazyProve_ood hl hz
    have hrep := replays_oodPointsWith _ _ st2 y hy hi2 st hext hi hflag0 y' hy'
    rw [hrep] at hood'
    simp only [LazyEntry.view, hood', ← hood, decide_true] at hc
    exact Bool.noConfusion hc
  · have h0 := mem_zero_of_zeroBeta (first :: rest) (fun l hl ↦ (hfacts.before_last l hl).1) _
      (by simpa [LazyEntry.view, hl] using hzero)
    refine reach_lazyProve _ _ _ _ _ hz hi hflag ?_
    simp only [LazyEntry.view] at hτ
    rw [← hτ, challengesOf, List.filterMap_append]
    exact List.mem_append_left _ h0
  · have hopen := lazyProve_openings hl _ _ _ _
      (mem_support_of_mem_support_simulateQ_run _ _ _ hz)
    exact hne (by simpa [LazyEntry.view, hl] using hopen before opening ⟨rest', hτ⟩)

/-- **A step keeps the handles good.** -/
theorem slotsGood_step (pick : Nat → Picker) (q : EnvQuery) (S : List LazySlot)
    {st : RomState × Bool} {z : (q.Answer × List LazySlot) × (RomState × Bool)}
    (hz : Reach ((lazyAnswer lazyOps true pick q).run S) st z) (hi : Inv st)
    (hg : SlotsGood S st) : SlotsGood z.1.2 z.2 := by
  rcases q with q | ⟨shape, words⟩ | ⟨handle, n, ask⟩
  · simp only [lazyAnswer, StateT.run_lift] at hz
    obtain ⟨y, -, hz, -, he, -⟩ := reach_bind' hz hi
    rw [reach_pure] at hz
    subst hz
    exact hg.mono he
  · simp only [lazyAnswer, StateT.run] at hz
    split at hz
    · next hvalid =>
      simp only [↓reduceIte, pure_bind] at hz
      obtain ⟨y1, -, hz, hi1, he1, -⟩ := reach_bind' hz hi
      obtain ⟨y2, hy2, hz, -, he2, -⟩ := reach_bind' hz hi1
      rw [reach_pure] at hz
      subst hz
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (hg.mono (he1.trans he2)) x hx
      · rw [List.mem_singleton] at hx
        subst hx
        refine ⟨fun e he ↦ ?_, fun v hv ↦ by cases hv⟩
        cases he
        exact ⟨hvalid, y1.2, y2, hi1, hy2, Ext.refl _, rfl⟩
    · rw [reach_pure] at hz
      subst hz
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hg x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨fun e he ↦ (by cases he), fun v hv ↦ (by cases hv)⟩
  · simp only [lazyAnswer, StateT.run] at hz
    split at hz
    · next e hS =>
      split at hz
      · simp only [↓reduceIte] at hz
        obtain ⟨y, hy, hz, -, he, -⟩ := reach_bind' hz hi
        rw [reach_pure] at hz
        subst hz
        intro x hx
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact (hg.mono he) x hx
        · refine ⟨fun e' he' ↦ (by cases he'), fun v hv hf ↦ ?_⟩
          cases hv
          exact view_good ((hg _ (List.mem_of_getElem? hS)).1 e rfl) hi hy hf
      · rw [reach_pure] at hz
        subst hz
        exact hg
    · rw [reach_pure] at hz
      subst hz
      exact hg

/-- **A run keeps the handles good.** -/
theorem slotsGood_interp (pick : Nat → Picker) {α : Type} (c : EnvComp α) :
    ∀ (S : List LazySlot) (st : RomState × Bool) (z : (α × List LazySlot) × (RomState × Bool)),
      Reach ((c.interp (lazyAnswer lazyOps true pick)).run S) st z → Inv st → SlotsGood S st →
        SlotsGood z.1.2 z.2 := by
  induction c with
  | pure a =>
    intro S st z hz _ hg
    simp only [Rpm.Free.interp_pure, StateT.run_pure] at hz
    rw [reach_pure] at hz
    subst hz
    exact hg
  | query q k ih =>
    intro S st z hz hi hg
    simp only [Rpm.Free.interp_query, StateT.run_bind] at hz
    obtain ⟨y, hy, hz, hi', -, -⟩ := reach_bind' hz hi
    exact ih y.1.1 y.1.2 y.2 z hz hi' (slotsGood_step pick q S hy hi hg)

/-! ## The calls of the permutation -/

/-- Whether a handle is live. -/
def LazySlot.isLive : LazySlot → Bool
  | .live _ => true
  | _ => false

/-- The live handles. -/
def liveCount (S : List LazySlot) : Nat := (S.filter LazySlot.isLive).length

theorem liveCount_append (S : List LazySlot) (x : LazySlot) :
    liveCount (S ++ [x]) = liveCount S + if x.isLive then 1 else 0 := by
  unfold liveCount
  cases x <;> simp [LazySlot.isLive, List.filter_cons]

theorem liveCount_set {S : List LazySlot} {h : Nat} {e : LazyEntry} (hS : S[h]? = some (.live e))
    (v : TrimView) : liveCount (S.set h (.opened v)) + 1 = liveCount S := by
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

theorem validSlots_append {S : List LazySlot} (hv : ValidSlots S) {x : LazySlot}
    (hx : ∀ e, x = .live e → e.shape.Valid) : ValidSlots (S ++ [x]) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hv e he
  · exact hx e (List.mem_singleton.mp he).symm

theorem validSlots_set {S : List LazySlot} (hv : ValidSlots S) (h : Nat) (v : TrimView) :
    ValidSlots (S.set h (.opened v)) := by
  intro e he
  rcases List.mem_or_eq_of_mem_set he with he | he
  · exact hv e he
  · cases he

/-- **The permutation calls of the Merkle-lazy world of an environment**, from handles: at most
`Q + 2^34 (2 c + live)` for at most `Q` calls of `π` and `π⁻¹` and `c` commitments, `2^34` a
commitment and an opening. -/
theorem lazyEnv_piCost (pick : Nat → Picker) {α : Type} (c : EnvComp α) :
    ∀ (Q cm : Nat) (S : List LazySlot), c.CallsAtMost Q → c.CommitsAtMost cm → ValidSlots S →
      Common.QueryCostAtMost ((c.interp (lazyAnswer lazyOps true pick)).run S) piCost
        (Q + 2 ^ 34 * (2 * cm + liveCount S)) := by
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
      refine (lift_bind_cost (Rpm.Free.ask q) (Rpm.permutationCallCost q)
        (Q - Rpm.permutationCallCost q + 2 ^ 34 * (2 * cm + liveCount S)) (fun _ r ↦ r = 0)
        ⟨le_rfl, fun r ↦ Nat.sub_self _⟩ _ fun a r hr ↦ ?_).mono (by omega)
      rw [hr, Nat.zero_add]
      exact ih a _ cm S (hk a) (hkc a) hv
    · simp only [EnvQuery.callCost, EnvQuery.commitCost, Nat.sub_zero] at hq hk hkc hcq
      simp only [lazyAnswer, StateT.run]
      split
      · next hvalid =>
        obtain ⟨levels, hl, -⟩ := ladder_facts hvalid
        have h1 := (Calls.calls_le hvalid hl).1
        have hn : 2 * shape.n ≤ 2 ^ 33 := by
          have := hvalid.2.1
          unfold maxVariables at this
          omega
        simp only [↓reduceIte, pure_bind, bind_assoc]
        have hcont : ∀ (fl : Array (Array Digest256)) (o : List E × List E), Common.QueryCostAtMost
            ((Rpm.Free.interp (lazyAnswer lazyOps true pick) (k (some
              ⟨firstRoot shape fl, (multilinearEval (words.toList.map ofK) o.1,
                multilinearEval (words.toList.map ofK) o.2)⟩))).run
              (S ++ [.live ⟨shape, words, ⟨firstRoot shape fl,
                (multilinearEval (words.toList.map ofK) o.1,
                  multilinearEval (words.toList.map ofK) o.2)⟩, fl, none⟩]))
            piCost (Q + 2 ^ 34 * (2 * (cm - 1) + liveCount S + 1)) := fun fl o ↦ by
          refine (ih _ Q (cm - 1) _ (hk _) (hkc _)
            (validSlots_append hv fun e he ↦ by cases he; exact hvalid)).mono ?_
          rw [liveCount_append]
          simp only [LazySlot.isLive, ite_true]
          omega
        exact Calls.cost_bind (plantFirst_piCost shape) (fun fl ↦ Calls.cost_bind
          (Calls.oodPointsWith_cost hashCost_piCost _ _) (fun o ↦ hcont fl o) le_rfl)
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
          refine ((lazyProve_piCost hvalid _ _ _ _).bind
            (b := Q + 2 ^ 34 * (2 * cm + (liveCount S - 1))) fun r ↦
              (ih r.1 Q cm (S.set handle (.opened (e.view r.2))) (hk _) (hkc _)
                (validSlots_set hv handle _)).mono (by
                  have := liveCount_set hS (e.view r.2)
                  omega)).mono (by omega)
        · simp only [pure_bind]
          exact ih _ Q cm S (hk _) (hkc _) hv
      · simp only [pure_bind]
        exact ih _ Q cm S (hk _) (hkc _) hv

/-! ## The bound -/

/-- **The run from no handle is the flagged run, the flag dropped.** -/
theorem wRun_eq_flagged (pick : Nat → Picker) (env : EnvComp Bool) :
    wRun pick env ([], romInit) = (fun z ↦ (z.1.1, (z.1.2, z.2.1))) <$>
      (simulateQ (withFlag flatImpl violation) (lazyEnvGame true pick env)).run (romInit, false) := by
  have h := romRun_interp (lazyAnswer lazyOps true pick) env [] romInit
  change _ = (fun r ↦ ((r.1, r.2.1), r.2.2)) <$> wRun pick env ([], romInit) at h
  have h2 : (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> ((fun r ↦ ((r.1, r.2.1), r.2.2)) <$>
      wRun pick env ([], romInit)) = wRun pick env ([], romInit) := by
    rw [Functor.map_map]
    exact id_map _
  rw [← h2, ← h, romRun_run, ← run_simulateQ_flatImpl,
    ← run_simulateQ_withFlag flatImpl violation _ (romInit, false), Functor.map_map]
  rfl

/-- **Handle `j` has a bad view with probability at most `N / 2^189`**, for an environment of at
most `Q` calls of `π` and `π⁻¹` and `k` commitments, `N = Q + k 2^35`. -/
theorem jBad_le (pick : Nat → Picker) (j : Nat) (env : EnvComp Bool) (Q k : Nat)
    (hQ : env.CallsAtMost Q) (hk : env.CommitsAtMost k) :
    Pr{let r ← wRun pick env ([], romInit)}[JBad j r] ≤
      ENNReal.ofReal (((Q + k * 2 ^ 35 : ℕ) : ℝ) / 2 ^ 189) := by
  rw [wRun_eq_flagged, prEvent_map]
  have hcost : Common.QueryCostAtMost (lazyEnvGame true pick env) piCost (Q + k * 2 ^ 35) :=
    (lazyEnv_piCost pick env Q k [] hQ hk fun e he ↦ by cases he).mono (by
      simp [liveCount]
      omega)
  have h1 := flag_le (lazyEnvGame true pick env) (Q + k * 2 ^ 35) hcost
  refine (le_inf ((prEvent_mono_of_support _ _ _ fun z hz hbad ↦ ?_).trans h1)
    (prEvent_le_one _)).trans (flagBound_le_div _)
  by_contra hflag
  rw [Bool.not_eq_true] at hflag
  obtain ⟨v, hv, hb⟩ := hbad
  have hg := slotsGood_interp pick env [] (romInit, false) z hz inv_romInit
    (fun x hx ↦ by cases hx)
  exact (hg _ (List.mem_of_getElem? hv)).2 v rfl hflag hb

end LeanPcs.Zk

end
