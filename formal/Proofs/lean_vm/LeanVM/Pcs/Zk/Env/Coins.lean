module

public import LeanVM.Pcs.Zk.Env.Hybrids
public import LeanVM.Pcs.Zk.Steps.MerkleBadCoins

/-!
# The coins of `commit` drawn late, in an environment

`lazyEqOn_lazyEnvGame`: on a base in which a coin reads no state (`CoinFree`), the Merkle-lazy
game of an environment that draws the coins of each commitment there and the one that draws them
in the opening have one law, the bit and the last states. A commitment of the Merkle-lazy world
reads no coin of its own, so the draw moves past everything up to the opening of its handle, where
`lazyEqOn_lazyProve` takes it in. By induction on the environment, from handles whose coins are
drawn first (`prefill`), the coins of `commit` dropped from the handles compared (`LazySlot.strip`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanPcs.Prover
open OracleComp OracleSpec

/-! ## The coins of the handles -/

/-- A handle without its coins of `commit`. -/
def LazySlot.strip : LazySlot → LazySlot
  | .live e => .live { e with early := Option.none }
  | s => s

/-- The coins of `commit` of a live handle, drawn. -/
def fillSlot : LazySlot → Rpm.Coins LazySlot
  | .live e => (fun r ↦ .live { e with early := some r }) <$> sampleCommitRandomness e.shape
  | s => pure s

/-- **The coins of `commit` of every live handle, drawn.** -/
def prefill (slots : List LazySlot) : Rpm.Coins (List LazySlot) := slots.mapM fillSlot

theorem strip_of_mem_fillSlot (x : LazySlot) :
    ∀ y ∈ support (fillSlot x).toProbComp, y.strip = x.strip := by
  intro y hy
  rcases x with _ | e | v
  · simp only [fillSlot, toProbComp_pure, support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
  · simp only [fillSlot, Rpm.Coins.toProbComp_map, support_map, Set.mem_image] at hy
    obtain ⟨r, -, rfl⟩ := hy
    rfl
  · simp only [fillSlot, toProbComp_pure, support_pure, Set.mem_singleton_iff] at hy
    rw [hy]

theorem prefill_cons (x : LazySlot) (slots : List LazySlot) :
    prefill (x :: slots) = fillSlot x >>= fun y ↦ prefill slots >>= fun S ↦ pure (y :: S) := by
  simp [prefill, List.mapM_cons]

theorem prefill_append (slots : List LazySlot) (x : LazySlot) :
    prefill (slots ++ [x]) = prefill slots >>= fun S ↦ fillSlot x >>= fun y ↦ pure (S ++ [y]) := by
  rw [prefill, List.mapM_append]
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  rfl

theorem strip_of_mem_prefill : ∀ (slots : List LazySlot),
    ∀ S ∈ support (prefill slots).toProbComp, S.map LazySlot.strip = slots.map LazySlot.strip
  | [], S, hS => by simpa [prefill] using hS
  | x :: slots, S, hS => by
    rw [prefill_cons] at hS
    simp only [toProbComp_bind, toProbComp_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hS
    obtain ⟨y, hy, S', hS', rfl⟩ := hS
    simp [strip_of_mem_fillSlot x y hy, strip_of_mem_prefill slots S' hS']

/-- **Moving one handle's draw last**: the coins of the handle `h` drawn after the others'. -/
theorem prefill_set_evalDistEq : ∀ (slots : List LazySlot) (h : Nat) (x : LazySlot),
    slots[h]? = some x →
      (prefill slots).toProbComp =ᵈ
        (prefill (slots.set h .none) >>= fun S ↦ fillSlot x >>= fun y ↦ pure (S.set h y)).toProbComp
  | [], _, _, hx => by simp at hx
  | y :: slots, 0, x, hx => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    simp only [List.set_cons_zero, prefill_cons, toProbComp_bind, toProbComp_pure, fillSlot,
      pure_bind, bind_assoc, List.set_cons_zero]
    exact EvalDistEq.bind_bind_swap _ _ _
  | y :: slots, h + 1, x, hx => by
    simp only [List.getElem?_cons_succ] at hx
    simp only [List.set_cons_succ, prefill_cons, toProbComp_bind, toProbComp_pure, bind_assoc,
      pure_bind, List.set_cons_succ]
    refine EvalDistEq.bind_right _ fun y' ↦ ?_
    refine ((prefill_set_evalDistEq slots h x hx).bind fun S ↦ EvalDistEq.rfl).trans ?_
    simp only [toProbComp_bind, toProbComp_pure, bind_assoc, pure_bind]
    exact EvalDistEq.rfl

/-! ## Coins in the run on a base -/

section Base

variable {τ : Type} {base : RomBase (StateT τ ProbComp)}

/-- Coins with one law have one law in the run. -/
theorem LazyEqOn.coins_congr (hfree : CoinFree base) {α β : Type} {c c' : Rpm.Coins α}
    (h : c.toProbComp =ᵈ c'.toProbComp) (f : α → OracleComp LSpec β) :
    LazyEqOn base (lazyOps.lift (Rpm.liftCoins c) >>= f) (lazyOps.lift (Rpm.liftCoins c') >>= f) :=
  fun s t ↦ by
    simp only [simulateQ_bind, StateT.run_bind, hfree c s t, hfree c' s t, bind_map_left]
    exact h.bind fun a ↦ EvalDistEq.rfl

/-- Continuations with one law on the values the coins can draw. -/
theorem LazyEqOn.coins_bind_congr (hfree : CoinFree base) {α β : Type} (c : Rpm.Coins α)
    {f g : α → OracleComp LSpec β} (h : ∀ a ∈ support c.toProbComp, LazyEqOn base (f a) (g a)) :
    LazyEqOn base (lazyOps.lift (Rpm.liftCoins c) >>= f) (lazyOps.lift (Rpm.liftCoins c) >>= g) :=
  fun s t ↦ by
    simp only [simulateQ_bind, StateT.run_bind, hfree c s t, bind_map_left]
    exact EvalDistEq.bind_congr_of_support _ fun a ha ↦ h a ha s t

/-- One law, either way. -/
theorem LazyEqOn.symm {α : Type} {a b : OracleComp LSpec α} (h : LazyEqOn base a b) :
    LazyEqOn base b a := fun s t ↦ (h s t).symm

/-- One law, both sides mapped. -/
theorem LazyEqOn.map {α β : Type} {a b : OracleComp LSpec α} (h : LazyEqOn base a b) (f : α → β) :
    LazyEqOn base (f <$> a) (f <$> b) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind fun x ↦ LazyEqOn.refl _

/-- A draw of coins mapped. -/
theorem lift_liftCoins_map {α β : Type} (c : Rpm.Coins α) (f : α → β) :
    lazyOps.lift (Rpm.liftCoins (f <$> c)) = f <$> lazyOps.lift (Rpm.liftCoins c) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact lift_liftCoins_bind c _

theorem length_of_mem_prefill (slots : List LazySlot) (S : List LazySlot)
    (hS : S ∈ support (prefill slots).toProbComp) : S.length = slots.length := by
  have := congrArg List.length (strip_of_mem_prefill slots S hS)
  simpa using this

theorem getElem?_of_mem_prefill (slots : List LazySlot) (S : List LazySlot)
    (hS : S ∈ support (prefill slots).toProbComp) (h : Nat) :
    (S[h]?).map LazySlot.strip = (slots[h]?).map LazySlot.strip := by
  have := congrArg (fun l ↦ l[h]?) (strip_of_mem_prefill slots S hS)
  simpa [List.getElem?_map] using this

/-- An inert handle in place of the `h`-th: drawn as `none`, then set. -/
theorem prefill_set_inert : ∀ (slots : List LazySlot) (h : Nat) (z : LazySlot),
    fillSlot z = pure z →
      prefill (slots.set h z) = (fun S ↦ S.set h z) <$> prefill (slots.set h .none)
  | [], _, _, _ => rfl
  | x :: slots, 0, z, hz => by
    rw [List.set_cons_zero, List.set_cons_zero, prefill_cons, prefill_cons, hz,
      show fillSlot LazySlot.none = pure LazySlot.none from rfl]
    simp only [pure_bind, map_bind, map_pure, List.set_cons_zero]
  | x :: slots, h + 1, z, hz => by
    simp only [List.set_cons_succ, prefill_cons, map_bind, map_pure, List.set_cons_succ,
      prefill_set_inert slots h z hz, bind_map_left]

end Base

section Main

variable {τ : Type} {base : RomBase (StateT τ ProbComp)}

/-- The answers drawing the coins of `commit` there. -/
abbrev earlyAnswer := lazyAnswer lazyOps false (fun _ ↦ realPick)

/-- The answers drawing them in the opening. -/
abbrev lateAnswer := lazyAnswer lazyOps true (fun _ ↦ realPick)

/-- The claim of an opening is the claim of a stripped entry. -/
theorem view_with_early (e : LazyEntry) (r : Option (LaneRandomness K)) (v : ProveView) :
    ({ e with early := r } : LazyEntry).view v = e.view v := rfl

/-- **A refused opening**: the run continues from the same handles. -/
theorem refuse_aux (hfree : CoinFree base) {α : Type} (slots : List LazySlot)
    (F : List LazySlot → OracleComp LSpec (Option Proof × List LazySlot))
    (K : Option Proof → List LazySlot → OracleComp LSpec (α × List LazySlot))
    {R : OracleComp LSpec (α × List LazySlot)}
    (hF : ∀ S ∈ support (prefill slots).toProbComp, F S = pure (none, S))
    (h : LazyEqOn base (lazyOps.lift (Rpm.liftCoins (prefill slots)) >>= fun S ↦ K none S) R) :
    LazyEqOn base (lazyOps.lift (Rpm.liftCoins (prefill slots)) >>= fun S ↦
      F S >>= fun p ↦ K p.1 p.2) R := by
  refine LazyEqOn.trans (LazyEqOn.coins_bind_congr hfree _ fun S hS ↦ ?_) h
  rw [hF S hS, pure_bind]
  exact LazyEqOn.refl _

/-- **The coins of `commit` drawn late, from any handles**: the run drawing them at each
commitment, from the handles with their coins drawn first, and the run drawing them in each
opening then the coins of `commit` of the live handles left, have one law. -/
theorem lazyEqOn_interp (hfree : CoinFree base) {α : Type} (c : EnvComp α) :
    ∀ slots : List LazySlot, LazyEqOn base
      (lazyOps.lift (Rpm.liftCoins (prefill slots)) >>= fun S ↦ (c.interp earlyAnswer).run S)
      ((c.interp lateAnswer).run slots >>= fun r ↦
        lazyOps.lift (Rpm.liftCoins (prefill r.2)) >>= fun S ↦ pure (r.1, S)) := by
  induction c with
  | pure a =>
    intro slots
    simp only [Rpm.Free.interp_pure, StateT.run_pure, pure_bind]
    exact LazyEqOn.refl _
  | query q k ih =>
    intro slots
    simp only [Rpm.Free.interp_query, StateT.run_bind, bind_assoc]
    rcases q with q | ⟨shape, words⟩ | ⟨handle, n, ask⟩
    · simp only [lazyAnswer, StateT.run_lift, bind_assoc, pure_bind]
      exact (LazyEqOn.coins_comm hfree _ _ _).trans (LazyEqOn.bind_right _ fun a ↦ ih a slots)
    · simp only [lazyAnswer, StateT.run]
      by_cases hvalid : shape.Valid
      · simp only [hvalid, ↓reduceIte, Bool.false_eq_true, bind_assoc, pure_bind, bind_map_left]
        refine (LazyEqOn.bind_right _ fun S ↦ LazyEqOn.coins_comm₂ hfree _ _ _ _).trans
          ((LazyEqOn.coins_comm₂ hfree _ _ _ _).trans
            (LazyEqOn.bind_right _ fun fl ↦ LazyEqOn.bind_right _ fun o ↦ ?_))
        refine LazyEqOn.trans ?_ (ih _ _)
        rw [prefill_append, lift_liftCoins_bind, bind_assoc]
        refine LazyEqOn.bind_right _ fun S ↦ ?_
        simp only [fillSlot, lift_liftCoins_bind, bind_map_left, bind_assoc,
          lift_liftCoins_pure, pure_bind]
        exact LazyEqOn.refl _
      · simp only [hvalid, ↓reduceIte, pure_bind]
        refine LazyEqOn.trans ?_ (ih _ _)
        rw [prefill_append, lift_liftCoins_bind, bind_assoc]
        refine LazyEqOn.bind_right _ fun S ↦ ?_
        simp only [fillSlot, lift_liftCoins_pure, pure_bind]
        exact LazyEqOn.refl _
    · simp only [lazyAnswer, StateT.run]
      have hget : ∀ S ∈ support (prefill slots).toProbComp,
          (S[handle]?).map LazySlot.strip = (slots[handle]?).map LazySlot.strip :=
        fun S hS ↦ getElem?_of_mem_prefill slots S hS handle
      rcases hL : slots[handle]? with _ | x
      · refine refuse_aux hfree slots _
            (fun p S ↦ ((k p).interp earlyAnswer).run S) (fun S hS ↦ ?_) (ih none slots)
        have h1 := hget S hS
        rw [hL] at h1
        rcases hS' : S[handle]? with _ | y
        · rfl
        · rw [hS'] at h1
          simp at h1
      · rcases x with _ | e | v
        · refine refuse_aux hfree slots _
              (fun p S ↦ ((k p).interp earlyAnswer).run S) (fun S hS ↦ ?_) (ih none slots)
          have h1 := hget S hS
          rw [hL] at h1
          rcases hS' : S[handle]? with _ | y
          · rfl
          · rw [hS'] at h1
            rcases y <;> simp_all [LazySlot.strip]
        · by_cases hn : n = e.shape.n
          · simp only [dite_eq_left_of_eq_true (eq_true hn), ↓reduceIte, bind_assoc, pure_bind]
            have hlen : handle < slots.length := (List.getElem?_eq_some_iff.mp hL).1
            -- the handle's coins drawn last, on the left
            refine (LazyEqOn.coins_congr hfree (prefill_set_evalDistEq slots handle _ hL) _).trans ?_
            rw [lift_liftCoins_bind, bind_assoc]
            refine (LazyEqOn.coins_bind_congr hfree _ (g := fun S0 ↦
              lazyOps.lift (Rpm.liftCoins (sampleCommitRandomness e.shape)) >>= fun c ↦
                lazyProve lazyOps e.shape e.commitment ⟨hn ▸ ask, (hn ▸ ask).valueOf e.words⟩
                  e.firstLevels (some c)
                  (realPick e.shape e.words e.commitment ⟨hn ▸ ask, (hn ▸ ask).valueOf e.words⟩) >>=
                fun r ↦
                  ((k r.1).interp earlyAnswer).run (S0.set handle (.opened (e.view r.2))))
              fun S0 hS0 ↦ ?_).trans ?_
            · have hlen0 : handle < S0.length := by
                rw [length_of_mem_prefill _ S0 hS0, List.length_set]
                exact hlen
              simp only [fillSlot, lift_liftCoins_bind, bind_map_left, lift_liftCoins_pure, pure_bind, bind_assoc, List.getElem?_set_self hlen0,
                List.set_set]
              refine LazyEqOn.bind_right _ fun c ↦ ?_
              simp only [dite_eq_left_of_eq_true (eq_true hn), Bool.false_eq_true, ↓reduceIte, bind_assoc,
                pure_bind]
              exact LazyEqOn.refl _
            -- the draw taken in by the opening, then moved past it
            refine (LazyEqOn.bind_right _ fun S0 ↦ (by
              rw [← bind_assoc]
              exact (lazyEqOn_lazyProve hfree _ _ _ _ _).bind fun r ↦ LazyEqOn.refl _)).trans ?_
            refine (LazyEqOn.coins_comm hfree _ _ _).trans (LazyEqOn.bind_right _ fun r ↦ ?_)
            refine LazyEqOn.trans ?_ (ih r.1 _)
            rw [prefill_set_inert slots handle (.opened (e.view r.2)) rfl, lift_liftCoins_map, bind_map_left]
            exact LazyEqOn.refl _
          · simp only [hn, ↓reduceDIte, pure_bind]
            refine refuse_aux hfree slots _
                (fun p S ↦ ((k p).interp earlyAnswer).run S) (fun S hS ↦ ?_) (ih none slots)
            have h1 := hget S hS
            rw [hL] at h1
            rcases hS' : S[handle]? with _ | y
            · rfl
            · rw [hS'] at h1
              rcases y with _ | e' | v'
              · simp [LazySlot.strip] at h1
              · have hsh : e'.shape = e.shape := by
                  simp only [Option.map_some, LazySlot.strip, Option.some.injEq,
                    LazySlot.live.injEq] at h1
                  have h2 := congrArg LazyEntry.shape h1
                  exact h2
                have hn' : ¬ n = e'.shape.n := hsh ▸ hn
                simp only [hn', ↓reduceDIte]
              · rfl
        · refine refuse_aux hfree slots _
              (fun p S ↦ ((k p).interp earlyAnswer).run S) (fun S hS ↦ ?_) (ih none slots)
          have h1 := hget S hS
          rw [hL] at h1
          rcases hS' : S[handle]? with _ | y
          · rfl
          · rw [hS'] at h1
            rcases y <;> simp_all [LazySlot.strip]

/-- **The Merkle-lazy game of an environment draws the coins of `commit` late with the same
law**, the coins of the live handles left drawn at the end. -/
theorem lazyEqOn_lazyEnvGame (hfree : CoinFree base) (env : EnvComp Bool) :
    LazyEqOn base (lazyEnvGame false (fun _ ↦ realPick) env)
      (lazyEnvGame true (fun _ ↦ realPick) env >>= fun r ↦
        lazyOps.lift (Rpm.liftCoins (prefill r.2)) >>= fun S ↦ pure (r.1, S)) := by
  have h := lazyEqOn_interp hfree env []
  simp only [prefill, List.mapM_nil, lift_liftCoins_pure, pure_bind] at h
  exact h

end Main

/-- A coin reads and writes no state of the random-oracle run. -/
theorem coinFree_plainBase : CoinFree plainBase := fun c ↦ coins_stateFree c

/-- **The coins of `commit` drawn late**: the Merkle-lazy worlds of an environment output `true`
with one probability. -/
theorem env_coins_commute (env : EnvComp Bool) :
    Pr{let r ← lazyEnvWorld false (fun _ ↦ realPick) env}[r.1 = true] =
      Pr{let r ← lazyEnvWorld true (fun _ ↦ realPick) env}[r.1 = true] := by
  have h2 : LazyEqOn plainBase ((fun r ↦ r.1) <$> (lazyEnvGame true (fun _ ↦ realPick) env >>=
      fun r ↦ lazyOps.lift (Rpm.liftCoins (prefill r.2)) >>= fun S ↦ pure (r.1, S)))
      ((fun r ↦ r.1) <$> lazyEnvGame true (fun _ ↦ realPick) env) := by
    rw [map_bind, map_eq_bind_pure_comp]
    refine LazyEqOn.bind_right _ fun r ↦ ?_
    rw [map_bind]
    simp only [map_pure, Function.comp_apply]
    exact LazyEqOn.coins_const coinFree_plainBase _ _
  have h := ((lazyEqOn_lazyEnvGame coinFree_plainBase env).map fun r ↦ r.1).trans h2
  have h' := (h (Common.SimState.init Common.KState.zero) ∅).map fun r ↦ r.1.1
  simp only [simulateQ_map, StateT.run_map, Functor.map_map] at h'
  simpa only [lazyEnvWorld, runRom, StateT.run'_eq, StateT.run_map, Functor.map_map, prEvent_map]
    using h'.prEvent_eq (· = true)

end LeanPcs.Zk

end
