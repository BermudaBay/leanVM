module

public import LeanVM.Pcs.Zk.Env
public import LeanVM.Pcs.Zk.Transfer
public import LeanVM.Pcs.Calls

/-!
# The real world of an environment, transferred

`realEnv_close_rom`: the real world of an environment of at most `Q` calls of `π` and `π⁻¹` and at
most `k` commitments, and the same world in the two-oracle random-oracle model (`romEnv`), output
`true` with probabilities within `(Q + k 2^34)² / 2^508`, both ways: `transfer_close` on the game
`zEnv` with Keccak-256 a call, which makes at most `Q + k 2^34` permutation calls, the honest
prover's `2^33` a commitment and an opening (`zEnv_cost`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Monad morphisms through a state -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] {σ : Type}
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))

/-- A monad morphism under a state. -/
def onState {α : Type} (x : StateT σ m α) : StateT σ n α := fun s ↦ φ (x.run s)

omit [LawfulMonad m] [LawfulMonad n] in
include hpure in
theorem onState_pure {α : Type} (a : α) : onState φ (pure a : StateT σ m α) = pure a :=
  funext fun s ↦ hpure (a, s)

omit [LawfulMonad m] [LawfulMonad n] in
include hbind in
theorem onState_bind {α β : Type} (x : StateT σ m α) (f : α → StateT σ m β) :
    onState φ (x >>= f) = onState φ x >>= fun a ↦ onState φ (f a) :=
  funext fun s ↦ hbind (x.run s) fun p ↦ (f p.1).run p.2

include hpure hbind in
/-- A monad morphism commutes with a map. -/
theorem map_natural {α β : Type} (f : α → β) (x : m α) : φ (f <$> x) = f <$> φ x := by
  rw [map_eq_bind_pure_comp, hbind, map_eq_bind_pure_comp]
  exact bind_congr fun a ↦ hpure _

include hpure hbind in
/-- **A monad morphism commutes with the honest prover's answers.** -/
theorem realAnswerWith_natural (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)
    (lift : ∀ {α : Type}, Rpm.Comp α → m α) (q : EnvQuery) :
    onState φ (realAnswerWith H F lift q) =
      realAnswerWith (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) (fun c ↦ φ (lift c)) q := by
  funext handles
  rcases q with q | ⟨shape, words⟩ | ⟨handle, k, ask⟩
  · simp only [onState, realAnswerWith, StateT.run_lift, hbind, hpure]
    rfl
  · simp only [onState, realAnswerWith, StateT.run]
    split
    · simp only [hbind, LeanPcs.Prover.commitWithHash_natural φ hpure hbind]
      refine bind_congr fun _ ↦ bind_congr fun c ↦ ?_
      rcases c with _ | _ <;> exact hpure _
    · exact hpure _
  · simp only [onState, realAnswerWith, StateT.run]
    split
    · split
      · simp only [hbind, LeanPcs.Prover.proveWithHash_natural φ hpure hbind]
        exact bind_congr fun _ ↦ bind_congr fun _ ↦ hpure _
      · exact hpure _
    · exact hpure _

include hpure hbind in
/-- **A monad morphism commutes with the real world of an environment.** -/
theorem realEnvWith_natural (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)
    (lift : ∀ {α : Type}, Rpm.Comp α → m α) (env : EnvComp Bool) :
    φ (realEnvWith H F lift env) =
      realEnvWith (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) (fun c ↦ φ (lift c)) env := by
  have h := Rpm.Free.map_interp (realAnswerWith H F lift) (fun x ↦ onState (σ := List RealHandle) φ x)
    (onState_pure φ hpure) (onState_bind φ hbind) env
  unfold realEnvWith
  rw [StateT.run'_eq, StateT.run'_eq, map_natural φ hpure hbind]
  have h' : φ ((env.interp (realAnswerWith H F lift)).run []) =
      (env.interp fun q ↦ onState φ (realAnswerWith H F lift q)).run [] :=
    congrArg (fun x ↦ StateT.run x []) h
  rw [h', show (fun q ↦ onState φ (realAnswerWith H F lift q)) =
    realAnswerWith (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) (fun c ↦ φ (lift c)) from
      funext (realAnswerWith_natural φ hpure hbind H F lift)]

end Natural

/-! ## The game with Keccak-256 a call -/

/-- **The real world of an environment with Keccak-256 a call**, on lanes. -/
def zEnv (env : EnvComp Bool) : OracleComp ZSpec Bool :=
  realEnvWith callH callPi liftZ env

/-- **The real world of an environment in the two-oracle random-oracle model.** -/
noncomputable def romEnv (env : EnvComp Bool) : ProbComp Bool :=
  romOf (zEnv env)

/-- **The real world of an environment, read in VCVio, is the game with Keccak-256 the
sponge.** -/
theorem toOracleComp_realEnv (env : EnvComp Bool) :
    Rpm.toOracleComp (realEnv env) = simulateQ toModel (zEnv env) := by
  rw [zEnv, realEnvWith_natural (fun x ↦ Rpm.toOracleComp x) (fun _ ↦ rfl) Rpm.toOracleComp_bind,
    realEnvWith_natural (fun x ↦ simulateQ toModel x) (fun _ ↦ simulateQ_pure _ _)
      (fun _ _ ↦ simulateQ_bind _ _ _)]
  have hL : (fun {α : Type} (c : Rpm.Comp α) ↦ simulateQ toModel (liftZ c)) =
      fun {α : Type} (c : Rpm.Comp α) ↦ Rpm.toOracleComp c := by
    funext α c
    rw [liftZ, Rpm.Free.map_interp askZ (m := OracleComp ZSpec)
      (n := OracleComp Common.RandomPermutationOracles) (fun x ↦ simulateQ toModel x)
      (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _), Rpm.toOracleComp]
    congr 1
    funext q
    rcases q with n | x | y <;> simp [askZ, toModel, Rpm.askOracle]
  have hH : (fun x ↦ simulateQ toModel (callH x)) = keccak256With Common.queryPermutation := by
    funext x; simp [callH, toModel]
  have hF : (fun x ↦ simulateQ toModel (callPi x)) = Common.queryPermutation := by
    funext x; simp [callPi, toModel, Common.queryPermutation]
  rw [hL, hH, hF]
  simp only [Rpm.toOracleComp_keccak256With, Rpm.toOracleComp_queryPermutation]

/-! ## The calls -/

/-- The handles not yet opened. -/
def openCount (handles : List RealHandle) : Nat := (handles.filter Option.isSome).length

/-- Every handle not yet opened has a valid shape. -/
def ValidHandles (handles : List RealHandle) : Prop :=
  ∀ h ∈ handles, ∀ p, h = some p → p.1.Valid

theorem openCount_append (handles : List RealHandle) (h : RealHandle) :
    openCount (handles ++ [h]) = openCount handles + if h.isSome then 1 else 0 := by
  unfold openCount
  cases h <;> simp

theorem openCount_set_none {handles : List RealHandle} {i : Nat} {p}
    (h : handles[i]? = some (some p)) : openCount (handles.set i none) + 1 = openCount handles := by
  unfold openCount
  induction handles generalizing i with
  | nil => simp at h
  | cons a l ih =>
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp
    · simp only [List.getElem?_cons_succ] at h
      have := ih h
      cases a <;> simp_all

theorem openCount_append_none (handles : List RealHandle) :
    openCount (handles ++ [none]) = openCount handles := by
  simp [openCount_append]

theorem openCount_append_some (handles : List RealHandle) (p) :
    openCount (handles ++ [some p]) = openCount handles + 1 := by
  simp [openCount_append]

theorem validHandles_append {handles : List RealHandle} (hv : ValidHandles handles) {h : RealHandle}
    (hh : ∀ p, h = some p → p.1.Valid) : ValidHandles (handles ++ [h]) := by
  intro x hx p hp
  rcases List.mem_append.mp hx with hx | hx
  · exact hv x hx p hp
  · rw [List.mem_singleton.mp hx] at hp
    exact hh p hp

theorem validHandles_set {handles : List RealHandle} (hv : ValidHandles handles) (i : Nat) :
    ValidHandles (handles.set i none) := by
  intro x hx p hp
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact hv x hx p hp
  · cases hp

/-- **The calls of the game from a state of the handles**: an environment of at most `Q` calls of
`π` and `π⁻¹` and at most `c` commitments, from `o` handles not yet opened, makes at most
`Q + 2^33 (2 c + o)` permutation calls, the honest prover's `2^33` a commitment and an opening. -/
theorem zEnv_run_cost {α : Type} (env : EnvComp α) :
    ∀ (Q c : Nat) (handles : List RealHandle), env.CallsAtMost Q → env.CommitsAtMost c →
      ValidHandles handles →
      Common.QueryCostAtMost ((env.interp (realAnswerWith callH callPi liftZ)).run handles) zCost
        (Q + 2 ^ 33 * (2 * c + openCount handles)) := by
  induction env with
  | pure a => intros; trivial
  | query q k ih =>
    intro Q c handles hQ hc hv
    obtain ⟨hq, hk⟩ := hQ
    obtain ⟨hcq, hkc⟩ := hc
    simp only [Rpm.Free.interp_query, StateT.run_bind]
    rcases q with q | ⟨shape, words⟩ | ⟨handle, n, ask⟩
    · simp only [realAnswerWith, StateT.run_lift, bind_assoc, pure_bind]
      have e : liftZ (Rpm.Free.ask q) = askZ q := by
        simp [liftZ]
      rw [e]
      simp only [EnvQuery.callCost, EnvQuery.commitCost, Nat.sub_zero] at hq hk hkc
      rcases q with n | x | y <;>
      · simp only [askZ]
        rw [Common.isWeightBound_query_bind_iff]
        refine ⟨?_, fun u ↦ ((ih u _ c handles (hk u) (hkc u) hv)).mono ?_⟩ <;>
          simp only [zCost, Rpm.permutationCallCost] at hq ⊢ <;> omega
    · simp only [EnvQuery.callCost, EnvQuery.commitCost, Nat.sub_zero] at hq hk hkc hcq
      simp only [realAnswerWith, StateT.run]
      split
      · next hvalid =>
        simp only [bind_assoc]
        refine liftZ_liftCoins_bind_cost _ _ _ fun r _ ↦ ?_
        refine (Calls.cost_bind_of_support (b := Q + 2 ^ 33 * (2 * (c - 1) + openCount handles + 1))
          (Calls.commitWithHash_le hashCost_zCost hvalid words r) fun x _ ↦ ?_).mono
            (by omega)
        rcases x with _ | committed
        · simp only [pure_bind]
          refine ((ih _ Q (c - 1) _ (hk _) (hkc _)
            (validHandles_append hv (by simp))).mono ?_)
          rw [openCount_append_none]; omega
        · simp only [pure_bind]
          refine ((ih _ Q (c - 1) _ (hk _) (hkc _)
            (validHandles_append hv (by rintro p ⟨⟩; exact hvalid))).mono ?_)
          rw [openCount_append_some]; omega
      · simp only [pure_bind]
        refine ((ih _ Q (c - 1) _ (hk _) (hkc _)
          (validHandles_append hv (by simp))).mono ?_)
        rw [openCount_append_none]; omega
    · simp only [EnvQuery.callCost, EnvQuery.commitCost, Nat.sub_zero] at hq hk hkc
      simp only [realAnswerWith, StateT.run]
      split
      · next shape committed hget =>
        split
        · next hn =>
          have hvalid : shape.Valid := hv _ (List.mem_of_getElem? hget) _ rfl
          simp only [bind_assoc]
          refine liftZ_liftCoins_bind_cost _ _ _ fun coins _ ↦ ?_
          have hopen := openCount_set_none hget
          refine (Calls.cost_bind_of_support
            (b := Q + 2 ^ 33 * (2 * c + openCount (handles.set handle none)))
            (Calls.proveWithHash_le hashCost_zCost hvalid committed _ coins) fun x _ ↦ ?_).mono
              (by omega)
          simp only [pure_bind]
          exact ih _ Q c _ (hk _) (hkc _) (validHandles_set hv handle)
        · simp only [pure_bind]
          exact ih _ Q c _ (hk _) (hkc _) hv
      · simp only [pure_bind]
        exact ih _ Q c _ (hk _) (hkc _) hv

/-- **The calls of the game**: at most `Q + k 2^34`. -/
theorem zEnv_cost {env : EnvComp Bool} {Q k : Nat} (hQ : env.CallsAtMost Q)
    (hk : env.CommitsAtMost k) : Common.QueryCostAtMost (zEnv env) zCost (Q + k * 2 ^ 34) := by
  have h := zEnv_run_cost env Q k [] hQ hk (by intro _ h; cases h)
  unfold zEnv realEnvWith
  rw [StateT.run'_eq]
  refine (Common.isWeightBound_map _ h).mono ?_
  simp [openCount]
  omega

/-! ## The transfer -/

/-- **From the real world of an environment to the random-oracle model**: within
`(Q + k 2^34)² / 2^508`, both ways. -/
theorem realEnv_close_rom (env : EnvComp Bool) (Q k : Nat) (hQ : env.CallsAtMost Q)
    (hk : env.CommitsAtMost k) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run (realEnv env)) (· = true)) ≤
        Pr{let b ← romEnv env}[b = true] + ((Q + k * 2 ^ 34 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 ∧
      Pr{let b ← romEnv env}[b = true] ≤
        ENNReal.ofReal (Rpm.Pr (Rpm.run (realEnv env)) (· = true)) +
          ((Q + k * 2 ^ 34 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 :=
  transfer_close (toOracleComp_realEnv env) _ (zEnv_cost hQ hk)

end LeanPcs.Zk

end
