module

public import LeanVM.ZkMode.Adaptive

/-!
# The zk proof's hybrids, per attempt and per message

From `attemptI` (the ideal world's attempt) to `simAttempt`, on the simulator's state (`CloseS`):

| step | lemma | distance |
| --- | --- | --- |
| A: the claims' values revealed, the key claim's the verifier's (`keyI_close_A`) | completeness | `0` |
| B: the key's OOD answers uniform (`keyIA_close_B`) | E, rank 6 | `0` |
| P: the auxiliary scalars uniform (`pre_close`, `shiftFn_close`) | P | `0` |
| S per message: the mask's sum, each round (`rounds_lazy`, `rounds_adaptive`), the sides (`tail_close`), in `outerFs_close` | S | `1/2^192` |
| P per message: each hidden scalar read (`padded_adaptive`, in `pre_close`) | P | `0` |
| the stack's OOD answers, then `T` (`attemptD_close_sim`, `joint_close`) | E, ranks 6 and 9 | `0` |

`attempt_close` composes them; `zeroKnowledge_holds` adds Lemma Z in the environment
(`zkReal_close_ideal`) and the attempts (`ideal_close_sim`).
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanPcs LeanPcs.Zk Classical


/-! ## The values as revealed values -/

theorem toList_toWords (n : Nat) (f : Nat → K) :
    (toWords n f).toList.map ofK = (List.range (2 ^ n)).map fun i ↦ ofK (f i) := by
  apply List.ext_getElem <;> simp [toWords]

theorem toList_toWeight (n : Nat) (W : Nat → E) : (toWeight n W).toList = (List.range (2 ^ n)).map W := by
  apply List.ext_getElem <;> simp [toWeight]

/-- **A weighted claim's value** is the revealed value. -/
theorem valueOf_toWords (n : Nat) (W : Nat → E) (b : Vector UInt8 32) (f : Nat → K) :
    (Ask.weighted (toWeight n W) b).valueOf (toWords n f) = reveal (2 ^ n) W f := by
  rw [Ask.valueOf, toList_toWords, toList_toWeight, dot_eq_reveal]

/-- **A commitment's OOD answers** are revealed values. -/
theorem commitOf_toWords (n : Nat) (root : Digest256) (f : Nat → K) (pts : List E × List E)
    (h₁ : pts.1.length = n) (h₂ : pts.2.length = n) :
    commitOf root (toWords n f) pts = ⟨root, (reveal (2 ^ n) (oodWeight n pts.1) f, reveal (2 ^ n) (oodWeight n pts.2) f)⟩ := by
  rw [commitOf, toList_toWords, multilinearEval_eq_reveal _ _ _ h₁, multilinearEval_eq_reveal _ _ _ h₂]

theorem always_mapM {α β : Type} (f : α → StateT SimWorld Coins β) :
    ∀ (l : List α) (W : SimWorld), Always ((l.mapM f).run W) fun r ↦ r.1.length = l.length
  | [], W => by
    rw [List.mapM_nil]
    exact rfl
  | a :: l, W => by
    rw [List.mapM_cons, StateT.run_bind]
    refine (Always.true _).bind fun r _ ↦ ?_
    rw [StateT.run_bind]
    refine (always_mapM f l r.2).bind fun t ht ↦ ?_
    change (r.1 :: t.1).length = (a :: l).length
    simp [ht]

/-- The OOD points have the shape's length. -/
def LenOk (sh : LeanPcs.Shape) (c : Digest256 × Array (Array Digest256) × (List E × List E)) : Prop :=
  c.2.2.1.length = sh.n ∧ c.2.2.2.length = sh.n

/-- The OOD points of a commitment have the shape's length. -/
theorem simCommit_len (sh : LeanPcs.Shape) (W : SimWorld) :
    Always ((simCommit sh).run W) fun c ↦ LenOk sh c.1 := by
  refine (Always.true _).bind fun r _ ↦ ?_
  unfold oodPointsWith
  rw [StateT.run_bind, bind_assoc]
  refine (always_mapM _ _ _).bind fun a ha ↦ ?_
  rw [StateT.run_bind, bind_assoc]
  refine (always_mapM _ _ _).bind fun b hb ↦ ?_
  change a.1.length = sh.n ∧ b.1.length = sh.n
  simp only [List.length_range] at ha hb
  exact ⟨ha, hb⟩

/-! ## The key's part -/

/-- **A walk's results on the simulator's state** are among the walk's. -/
theorem sim_returns {α : Type} {P : α → Prop} :
    ∀ {c : Rpm.Comp α}, c.Returns P → ∀ W, Always ((sim c).run W) fun r ↦ P r.1
  | .pure _, h, _ => h
  | .query q k, h, W => by
    change Always ((zkSimulator.handle q >>= fun r ↦ sim (k r)).run W) _
    rw [StateT.run_bind]
    exact Always.bind (Always.true _) fun r _ ↦ sim_returns (h r.1) r.2

theorem sim_ite {α : Type} (c : Prop) [Decidable c] (x y : Rpm.Comp α) :
    sim (if c then x else y) = if c then sim x else sim y := by
  split_ifs <;> rfl

theorem sim_dite {α : Type} (c : Prop) [Decidable c] (x : c → Rpm.Comp α) (y : ¬c → Rpm.Comp α) :
    sim (if h : c then x h else y h) = if h : c then sim (x h) else sim (y h) := by
  split_ifs <;> rfl

theorem CloseS.trans0 {α : Type} {X Y Z : StateT SimWorld Coins α} {δ : Rat} (h₁ : CloseS X Y 0)
    (h₂ : CloseS Y Z δ) : CloseS X Z δ := (h₁.trans h₂).mono (by simp)

/-! ## The outer proof -/

/-- **The honest rounds**: the prover's messages are `α g_i` plus the honest rounds at its
challenges. -/
theorem realRounds_honest (P : Hist → E × E → Rpm.Comp E) (α : E) :
    ∀ n A B C τ g h, (realRounds P α n A B C τ g h).Returns fun rr ↦
      rr.1 = fun i ↦ (α * (g i).1 + (honestRounds n A B C τ rr.2 i).1, α * (g i).2 + (honestRounds n A B C τ rr.2 i).2)
  | 0, _, _, _, _, _, _ => funext fun i ↦ Fin.elim0 i
  | n + 1, A, B, C, τ, g, h => by
    refine Free.returns_bind (P := fun _ ↦ True) (fun ρ _ ↦ Free.returns_bind (fun rest hr ↦ ?_)
      (realRounds_honest P α n _ _ _ _ _ _)) (Free.returns_true _)
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [honestRounds]
    · simp [honestRounds, hr, Fin.tail]

theorem outerProver_facts {l : Nat} {β : Type} (o : OuterFs l) (rows : Nat) (tab : Dummies → Fin 3 → Nat → E)
    (shr : (Fin l → E) → Fin 3 → E) (ok : E → (Fin l → E) → Prop)
    (out : E × (Fin l → E × E) → Dummies → (x : OuterCh l × OuterView l) → ok x.1.2.1 x.1.2.2.1 → β)
    {R : β → Prop} (hR : ∀ gc g d τ α (rr : (Fin l → E × E) × (Fin l → E)) γ h,
      rr.1 = (fun i ↦ (α * (g i).1 + (honestRounds l (tab d 0) (tab d 1) (tab d 2) τ rr.2 i).1,
        α * (g i).2 + (honestRounds l (tab d 0) (tab d 1) (tab d 2) τ rr.2 i).2)) →
      R (out (gc, g) d ((τ, α, rr.2, γ), ((gc + maskSum τ g, rr.1), sides (shr rr.2 0) (shr rr.2 1) (shr rr.2 2)
        (eqk (List.ofFn rr.2) rows) (eqk (List.ofFn rr.2) (rows + 1)) d)) h)) :
    (outerProver o rows tab shr ok out).Returns fun r ↦ ∀ b, r = some b → R b := by
  unfold outerProver outerAlpha outerRounds outerEnd
  refine Free.returns_bind (P := fun _ ↦ True) (fun gc _ ↦ Free.returns_bind (P := fun _ ↦ True) (fun g _ ↦
    Free.returns_bind (P := fun _ ↦ True) (fun d _ ↦ Free.returns_bind (P := fun _ ↦ True) (fun τ _ ↦
      Free.returns_bind (P := fun _ ↦ True) (fun α _ ↦ ?_) (Free.returns_true _)) (Free.returns_true _))
      (Free.returns_true _)) (Free.returns_true _)) (Free.returns_true _)
  split_ifs
  · intro b hb; cases hb
  · refine Free.returns_bind (fun rr hrr ↦ ?_) (realRounds_honest _ _ _ _ _ _ _ _ _)
    split_ifs with h
    · exact Free.returns_bind (P := fun _ ↦ True) (fun γ _ b hb ↦ by cases hb; exact hR _ _ _ _ _ _ _ _ hrr)
        (Free.returns_true _)
    · intro b hb; cases hb

section Outer

variable {l : Nat} {β : Type} (o : OuterFs l) (rows : Nat) (tab : Dummies → Fin 3 → Nat → E)
  (shr : (Fin l → E) → Fin 3 → E) (ok : E → (Fin l → E) → Prop)
  (out : (x : OuterCh l × OuterView l) → ok x.1.2.1 x.1.2.2.1 → β)

/-- `α` on the simulator's state, giving up at `0`, then `K`. -/
noncomputable def alphaS (τ : Fin l → E) (sg : E) (K : E → StateT SimWorld Coins (Option β)) :
    StateT SimWorld Coins (Option β) :=
  sim (o.alpha τ sg) >>= fun α ↦ if α = 0 then pure none else K α

theorem alphaS_close (τ : Fin l → E) (sg : E) {K K' : E → StateT SimWorld Coins (Option β)} {ε : Rat}
    (h0 : 0 ≤ ε) (h : ∀ α, α ≠ 0 → CloseS (K α) (K' α) ε) : CloseS (alphaS o τ sg K) (alphaS o τ sg K') ε :=
  CloseS.bind_right _ fun α ↦ CloseS.ite _ (fun _ ↦ (CloseS.of_eq rfl).mono h0) (h α)

theorem lift_alphaS {γ : Type} (c : Coins γ) (τ : Fin l → E) (sg : E) (K : γ → E → StateT SimWorld Coins (Option β)) :
    CloseS (StateT.lift c >>= fun a ↦ alphaS o τ sg (K a)) (alphaS o τ sg fun α ↦ StateT.lift c >>= fun a ↦ K a α) 0 :=
  ((CloseS.lift_comm _ _ _).trans (CloseS.bind_right (ε := 0) _ fun α ↦ CloseS.lift_ite _ _ _ _)).mono (by norm_num)

/-- The end: `ok` checked, the sides from the dummy rows `d`. -/
noncomputable def tailS (τ : Fin l → E) (sg α : E) (d : Dummies) (rr : (Fin l → E × E) × (Fin l → E)) :
    StateT SimWorld Coins (Option β) :=
  if h : ok α rr.2 then
    sim (outerEnd o ok out τ sg α rr h (sides (shr rr.2 0) (shr rr.2 1) (shr rr.2 2) (eqk (List.ofFn rr.2) rows)
      (eqk (List.ofFn rr.2) (rows + 1)) d))
  else pure none

/-- The end simulated: `ok` checked, the sides uniform. -/
noncomputable def tailU (τ : Fin l → E) (sg α : E) (rr : (Fin l → E × E) × (Fin l → E)) :
    StateT SimWorld Coins (Option β) :=
  if h : ok α rr.2 then StateT.lift uniformTriple >>= fun sd ↦ sim (outerEnd o ok out τ sg α rr h sd)
  else pure none

/-- **Lemma S at the sides** (`sides_close`), the dummy rows read only there. -/
theorem tail_close (hok : ∀ α ρ, ok α ρ → eqk (List.ofFn ρ) rows ≠ 0 ∧ eqk (List.ofFn ρ) (rows + 1) ≠ 0 ∧
      eqk (List.ofFn ρ) rows ≠ eqk (List.ofFn ρ) (rows + 1)) (τ : Fin l → E) (sg α : E)
    (rr : (Fin l → E × E) × (Fin l → E)) :
    CloseS (StateT.lift dummies >>= fun d ↦ tailS o rows shr ok out τ sg α d rr) (tailU o ok out τ sg α rr) (1 / 2 ^ 192) := by
  unfold tailS tailU
  refine ((CloseS.lift_dite _ _ _ _).trans (δ := 1 / 2 ^ 192) ?_).mono (by norm_num)
  refine CloseS.dite _ (fun h ↦ ?_) fun _ ↦ (CloseS.of_eq rfl).mono (by norm_num)
  obtain ⟨h₁, h₂, h₁₂⟩ := hok _ _ h
  rw [CloseS.lift_map_bind dummies _ (fun sd ↦ sim (outerEnd o ok out τ sg α rr h sd))]
  exact CloseS.lift_close (sides_close _ _ _ h₁ h₂ h₁₂) _

/-- The rounds and the end, the mask's pairs `g` and the dummy rows `d` the prover's. -/
noncomputable def roundsS (τ : Fin l → E) (sg α : E) (g : Fin l → E × E) (d : Dummies) :
    StateT SimWorld Coins (Option β) :=
  sim (realRounds (o.point τ sg α) α l (tab d 0) (tab d 1) (tab d 2) τ g []) >>= tailS o rows shr ok out τ sg α d

/-- **Lemma S per message**: the prover's outer proof and the simulated one are within `1/2^192`,
the mask's sum uniform by `g_c`, each round by its fresh pair (`rounds_lazy`, `rounds_adaptive`),
the sides by the dummy rows (`tail_close`), when `ok` gives the sides' predicates. -/
theorem outerFs_close (hok : ∀ α ρ, ok α ρ → eqk (List.ofFn ρ) rows ≠ 0 ∧ eqk (List.ofFn ρ) (rows + 1) ≠ 0 ∧
      eqk (List.ofFn ρ) rows ≠ eqk (List.ofFn ρ) (rows + 1)) :
    CloseS (sim (outerProver o rows tab shr ok fun _ _ ↦ out)) (sim (outerSim o ok out)) (1 / 2 ^ 192) := by
  have e0 : sim (outerProver o rows tab shr ok fun _ _ ↦ out) =
      StateT.lift LeanPcs.uniformElement >>= fun gc ↦ StateT.lift (uniformFn uniformPair l) >>= fun g ↦
        StateT.lift dummies >>= fun d ↦ sim o.tau >>= fun τ ↦
          alphaS o τ (gc + maskSum τ g) fun α ↦ roundsS o rows tab shr ok out τ (gc + maskSum τ g) α g d := by
    simp only [outerProver, outerAlpha, outerRounds, sim_bind, sim_liftCoins, sim_ite, sim_dite, alphaS, roundsS]
    rfl
  have e6 : sim (outerSim o ok out) = sim o.tau >>= fun τ ↦ StateT.lift LeanPcs.uniformElement >>= fun sg ↦
      alphaS o τ sg fun α ↦ runM (fun _ ↦ uniformPair) (roundsM (o.point τ sg α) l []) >>= tailU o ok out τ sg α := by
    simp only [outerSim, outerAlpha, sim_bind, sim_liftCoins, sim_ite, sim_dite, sim_toComp, alphaS]
    rfl
  rw [e0, e6]
  -- `g_c` past `g`, `d`, `τ`; the mask's sum uniform
  have h01 := (CloseS.lift_comm _ (StateT.lift (uniformFn uniformPair l)) _).trans0
    (CloseS.bind_right (ε := 0) _ fun g ↦ (CloseS.lift_comm _ (StateT.lift dummies) _).trans0
      (CloseS.bind_right (ε := 0) _ fun d ↦ (CloseS.lift_comm _ (sim o.tau) _).trans0 (CloseS.bind_right (ε := 0) _ fun τ ↦
        CloseS.shift_close (maskSum τ g) fun sg ↦ alphaS o τ sg fun α ↦ roundsS o rows tab shr ok out τ sg α g d)))
  -- `g` into the rounds; the rounds lazy, then uniform
  have h12 := CloseS.bind_right (ε := 0) (StateT.lift dummies) fun d ↦ CloseS.bind_right (ε := 0) (sim o.tau) fun τ ↦
    CloseS.bind_right (ε := 0) (StateT.lift LeanPcs.uniformElement) fun sg ↦ CloseS.trans0
      (lift_alphaS o (uniformFn uniformPair l) τ sg fun g α ↦ roundsS o rows tab shr ok out τ sg α g d)
      (alphaS_close o τ sg le_rfl (K := fun α ↦ StateT.lift (uniformFn uniformPair l) >>= fun g ↦
        roundsS o rows tab shr ok out τ sg α g d) (K' := fun α ↦ runM (fun _ ↦ uniformPair)
          (roundsM (o.point τ sg α) l []) >>= tailS o rows shr ok out τ sg α d) fun α hα ↦ by
        unfold roundsS
        simp only [← bind_assoc]
        exact (CloseS.bind_left (rounds_lazy _ α l _ _ _ τ []) _).trans0 (CloseS.bind_left
          (rounds_adaptive (fun _ ↦ α) _ _ (ReadsOn.mono (fun _ _ ↦ hα) (readsOn_true _))) _))
  -- `d` into the sides; Lemma S at the sides
  have h23 := CloseS.bind_right (ε := 1 / 2 ^ 192) (sim o.tau) fun τ ↦
    CloseS.bind_right (ε := 1 / 2 ^ 192) (StateT.lift LeanPcs.uniformElement) fun sg ↦ CloseS.trans0
      (lift_alphaS o dummies τ sg fun d α ↦
        runM (fun _ ↦ uniformPair) (roundsM (o.point τ sg α) l []) >>= tailS o rows shr ok out τ sg α d)
      (alphaS_close o τ sg (by norm_num) fun α _ ↦
        (CloseS.lift_comm _ (runM (fun _ ↦ uniformPair) (roundsM (o.point τ sg α) l [])) _).trans0
          (CloseS.bind_right _ fun rr ↦ tail_close o rows shr ok out hok τ sg α rr))
  refine h01.trans0 ?_
  refine ((CloseS.lift_comm (uniformFn uniformPair l) (StateT.lift dummies) _).trans0
    (CloseS.bind_right (ε := 0) _ fun d ↦ (CloseS.lift_comm _ (sim o.tau) _).trans0
      (CloseS.bind_right (ε := 0) _ fun τ ↦ CloseS.lift_comm _ (StateT.lift LeanPcs.uniformElement) _))).trans0 ?_
  refine h12.trans0 ?_
  refine (CloseS.lift_comm _ (sim o.tau) _).trans0 ?_
  refine (CloseS.bind_right (ε := 0) _ fun τ ↦ CloseS.lift_comm _ (StateT.lift LeanPcs.uniformElement) _).trans0 ?_
  exact h23

end Outer


variable (p : Proto) (s : FsSecret p.Ctx)

/-! ## The key's part -/

/-- The stack claim's value `T` at a walk and a stack mask. -/
def stackT (mS : Fin 16 → K) (w : Walk) : E :=
  reveal (2 ^ p.stackShape.n) w.stackWeight (placeMask s.stack p.stackMaskAt mS)

/-- **Hybrid A**: the claims' values and the key's OOD answers as revealed values, the key claim's
the verifier's (completeness). -/
noncomputable def keyIA (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) (F : Full p.Ctx p.stackShape.n p.stackMaskAt ptsS) :
    StateT SimWorld Coins (Nat ⊕ FsView) := do
  let n := p.stackShape.n
  let w := F.pre.1.1
  let sent := F.pre.1.2.1
  let oc := F.pre.1.2.2.1
  let r₀ := w.run n p.stackMaskAt ptsS oc ([], []) 0
  let shK : LeanPcs.Shape := ⟨r₀.keyVars, p.keyRate⟩
  let keys := sent + s.vals mS w F.log
  let mK ← StateT.lift (uniformFn LeanPcs.uniformWord 16)
  if shK.Valid then do
    let k ← simCommit shK
    if KeyGood (w.run n p.stackMaskAt ptsS oc k.2.2 0) then
      keyTail p lvS cS ptsS w sent oc F.pre.1.2.2.2 (stackT p s mS w) k
        (fun i ↦ reveal (2 ^ r₀.keyVars) (keyWeights r₀.keyVars k.2.2.1 k.2.2.2 i)
          (placeMask (r₀.keyWords F.g F.d keys) r₀.keyMaskAt mK))
    else pure (.inl 2)
  else pure (.inl 2)

theorem keyI_close_A (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) (F : Full p.Ctx p.stackShape.n p.stackMaskAt ptsS)
    (hrows : ∀ mS, F.pre.1.1.Holds (s.vals mS F.pre.1.1 F.log))
    (hov : F.pre.1.2.2.2 = (s.at F.pre.1.1 F.log p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).outer
      mS F.g F.d) :
    CloseS (keyI p s lvS mS cS ptsS F) (keyIA p s lvS mS cS ptsS F) 0 := by
  unfold keyI keyIA keyTail
  simp only [keyWeights, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine CloseS.bind_right _ fun mK ↦ ?_
  refine CloseS.ite _ (fun _ ↦ ?_) fun _ ↦ CloseS.of_eq rfl
  refine CloseS.bind_right_on _ (fun W ↦ simCommit_len _ W) fun k hk ↦ ?_
  rw [commitOf_toWords _ _ _ _ hk.1 hk.2]
  refine CloseS.ite _ (fun _ ↦ ?_) fun _ ↦ CloseS.of_eq rfl
  refine CloseS.bind_right _ fun fin ↦ ?_
  rw [valueOf_toWords]
  refine CloseS.of_eq ?_
  have hk : s.vals mS F.pre.1.1 F.log + (F.pre.1.2.1 + s.vals mS F.pre.1.1 F.log) = F.pre.1.2.1 := by
    funext i
    change s.vals mS F.pre.1.1 F.log i + (F.pre.1.2.1 i + s.vals mS F.pre.1.1 F.log i) = F.pre.1.2.1 i
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  have h0 := (s.at F.pre.1.1 F.log p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 k.2.2 fin.1).keyClaimComplete
    F.pre.2.2.2.2.2.1 hrows mS F.g F.d (F.pre.1.2.1 + s.vals mS F.pre.1.1 F.log) mK
  have e : reveal (2 ^ (F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).keyVars)
      (F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 k.2.2 fin.1).keyWeight
      (placeMask ((F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).keyWords F.g F.d
        (F.pre.1.2.1 + s.vals mS F.pre.1.1 F.log))
        (F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).keyMaskAt mK) =
      (F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 k.2.2 fin.1).keyClaimOf F.pre.1.2.1
        F.pre.1.2.2.2 := by
    rw [hov]
    exact h0.trans (congrArg₂ _ hk rfl)
  have e2 : (Ask.weighted (toWeight (F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 k.2.2 fin.1).keyVars
      (F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 k.2.2 fin.1).keyWeight) fin.2 :
        Ask (⟨(F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).keyVars, p.keyRate⟩ :
          LeanPcs.Shape).n).valueOf
      (toWords (F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).keyVars
        (placeMask ((F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).keyWords F.g F.d
          (F.pre.1.2.1 + s.vals mS F.pre.1.1 F.log))
          (F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).keyMaskAt mK)) =
      reveal (2 ^ (F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).keyVars)
        (F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 k.2.2 fin.1).keyWeight
        (placeMask ((F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).keyWords F.g F.d
          (F.pre.1.2.1 + s.vals mS F.pre.1.1 F.log))
          (F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).keyMaskAt mK) :=
    valueOf_toWords _ _ _ _
  rw [e2, e]
  rfl

/-- **Lemma E at the key** (rank 6): its OOD answers are uniform. -/
theorem keyIA_close_B (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) (F : Full p.Ctx p.stackShape.n p.stackMaskAt ptsS) :
    CloseS (keyIA p s lvS mS cS ptsS F)
      (keyK p lvS cS ptsS F.pre.1.1 F.pre.1.2.1 F.pre.1.2.2.1 (stackT p s mS F.pre.1.1) F.pre.1.2.2.2) 0 := by
  unfold keyIA keyK
  dsimp only
  by_cases hv : (⟨(F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).keyVars, p.keyRate⟩ :
    LeanPcs.Shape).Valid
  · simp only [hv, ↓reduceIte]
    refine ((CloseS.lift_comm _ _ _).trans (CloseS.bind_right (ε := 0) _ fun k ↦ ?_)).mono (by norm_num)
    by_cases hk : KeyGood (F.pre.1.1.run p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 k.2.2 0)
    · simp only [hk, ↓reduceIte]
      rw [CloseS.lift_map_bind (uniformFn LeanPcs.uniformWord 16) (fun mK i ↦ reveal _ _ _)]
      exact CloseS.lift_close (close_of_uniformOn (reveals_uniform _ _ _ (Run.key_fits _) hk)
        (uniformFn_uniformOn LeanPcs.uniformElement_uniformOn 2)) _
    · simp only [hk, ↓reduceIte]
      exact CloseS.lift_drop _ _
  · simp only [hv, ↓reduceIte]
    exact CloseS.lift_drop _ _

/-! ## The walk and the outer proof -/

/-- **What the prover's walk and outer proof give**: the record holds at the values, and the outer
proof is the witness's at its challenges. -/
theorem preReal_facts (hv : s.Valid p) (mS : Fin 16 → K) (cS : Commitment) (ptsS : List E × List E) :
    (preReal p s mS cS ptsS).Returns fun r ↦ ∀ F : Full p.Ctx p.stackShape.n p.stackMaskAt ptsS, r = some F → (∀ mS', F.pre.1.1.Holds (s.vals mS' F.pre.1.1 F.log)) ∧
      F.pre.1.2.2.2 = (s.at F.pre.1.1 F.log p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).outer
        mS F.g F.d := by
  unfold preReal walkProver
  apply Free.returns_bind (P := fun x ↦ ∀ mS', x.1.Holds (s.vals mS' x.1 x.2))
  · intro x hx
    apply Free.returns_bind (P := fun _ ↦ True)
    · intro ka _
      apply outerProver_facts (R := fun (F : Full p.Ctx p.stackShape.n p.stackMaskAt ptsS) ↦
        (∀ mS', F.pre.1.1.Holds (s.vals mS' F.pre.1.1 F.log)) ∧
          F.pre.1.2.2.2 = (s.at F.pre.1.1 F.log p.stackShape.n p.stackMaskAt ptsS F.pre.1.2.2.1 ([], []) 0).outer
            mS F.g F.d)
      intro gc g d τ α rr γ h hrr
      refine ⟨hx, ?_⟩
      change ((gc + maskSum τ g, rr.1), _) = _
      rw [hrr]
      rfl
    · exact Free.returns_true _
  · exact toComp_returns (hv cS)

theorem outerProver_map {l : Nat} {β γ : Type} (o : OuterFs l) (rows : Nat) (tab : Dummies → Fin 3 → Nat → E)
    (shr : (Fin l → E) → Fin 3 → E) (ok : E → (Fin l → E) → Prop)
    (out : E × (Fin l → E × E) → Dummies → (x : OuterCh l × OuterView l) → ok x.1.2.1 x.1.2.2.1 → β) (φ : β → γ) :
    Option.map φ <$> outerProver o rows tab shr ok out = outerProver o rows tab shr ok fun g d x h ↦ φ (out g d x h) := by
  simp only [outerProver, outerAlpha, outerRounds, outerEnd, map_bind, apply_ite, apply_dite, map_pure, Option.map_some,
    Option.map_none]

/-- **The walk and the outer proof, simulated** (Lemmas P and S per message): the auxiliary scalars
uniform by their keys, the outer proof by `outerFs_close`, then each hidden scalar read uniform by
its key (`padded_adaptive`). -/
theorem pre_close (mS : Fin 16 → K) (cS : Commitment) (ptsS : List E × List E) :
    CloseS (sim (Option.map Full.pre <$> preReal p s mS cS ptsS)) (sim (preSim p cS ptsS)) (1 / 2 ^ 192) := by
  have e : Option.map Full.pre <$> preReal p s mS cS ptsS = walkProver p s mS cS >>= fun x ↦
      liftCoins (uniformFn LeanPcs.uniformElement x.1.padded) >>= fun ka ↦
        outerProver (p.outer cS x.1 (sentOf x.1 x.2 (s.vals mS x.1 x.2 + ka))) x.1.rows
          (tableOf x.1 (s.vals mS x.1 x.2)) (shareOf x.1 (s.vals mS x.1 x.2)) (okOf p.stackShape.n p.stackMaskAt ptsS x.1)
          fun _ _ y h ↦ (⟨⟨x.1, sentOf x.1 x.2 (s.vals mS x.1 x.2 + ka), y.1, y.2⟩, h⟩ :
            Pre p.stackShape.n p.stackMaskAt ptsS) := by
    simp only [preReal, map_bind, outerProver_map]
  rw [e, sim_bind]
  simp only [preSim, walkProver, sim_bind, sim_liftCoins, sim_toComp]
  refine ((CloseS.bind_right (ε := 1 / 2 ^ 192) _ fun x ↦ ?_).trans
    (CloseS.bind_left (padded_adaptive _ _) _)).mono (by norm_num)
  exact (CloseS.shiftFn_close _ _ fun u ↦ sim (outerProver (p.outer cS x.1 (sentOf x.1 x.2 u)) x.1.rows
      (tableOf x.1 (s.vals mS x.1 x.2)) (shareOf x.1 (s.vals mS x.1 x.2)) (okOf p.stackShape.n p.stackMaskAt ptsS x.1)
      fun _ _ y h ↦ (⟨⟨x.1, sentOf x.1 x.2 u, y.1, y.2⟩, h⟩ : Pre p.stackShape.n p.stackMaskAt ptsS))).trans0
      (CloseS.bind_right _ fun u ↦ outerFs_close _ _ _ _ _ _ fun _ _ h ↦ ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2⟩)


/-! ## The stack's OOD answers and `T`, jointly -/

/-- **A uniform image's sum**: over a uniform draw `U`, a function `F` with `F <$> U` uniform sums
any test `|M|/|Y|` times its sum over `Y`. -/
theorem sum_of_uniform {M Y : Type} [Fintype M] [Fintype Y] {U : Coins M} (hU : U.UniformOn Set.univ)
    {F : M → Y} (hF : (F <$> U).UniformOn Set.univ) (f : Y → Rat) :
    ∑ m, f (F m) = (Fintype.card M : Rat) / Fintype.card Y * ∑ y, f y := by
  have h := Exp_univ hF f
  rw [Exp_map, Exp_univ hU] at h
  obtain ⟨m₀, -⟩ := hU.2.1
  have hM : (Fintype.card M : Rat) ≠ 0 := by
    have : Nonempty M := ⟨m₀⟩
    exact_mod_cast Fintype.card_ne_zero
  rw [div_eq_iff hM] at h
  simp only [Function.comp_apply] at h
  rw [h]
  ring

theorem sum_fiber_subst {M O R : Type} [Fintype M] [DecidableEq O] [AddCommMonoid R] (A : M → O)
    (g : O → M → R) (o : O) :
    ∑ m ∈ Finset.univ.filter (fun m ↦ A m = o), g (A m) m = ∑ m ∈ Finset.univ.filter (fun m ↦ A m = o), g o m :=
  Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.1 hm).2]

/-- **The joint step**: with `A` (the OOD answers) uniform and `(A, B γ)` uniform for every `γ` (rank
`9` at each walk), drawing the mask `U` and reading `A` first, `B γ` once `γ` is known, is drawing
`A` uniform, then `B γ` uniform. -/
theorem joint_close {M Γ β : Type} [Fintype M] {U : Coins M} (hU : U.UniformOn Set.univ)
    (A : M → Fin 2 → E) (hA : (A <$> U).UniformOn Set.univ) (B : Γ → M → E)
    (hAB : ∀ γ, ((fun m ↦ (A m, B γ m)) <$> U).UniformOn Set.univ)
    (pre : (Fin 2 → E) → StateT SimWorld Coins (Option Γ)) (ab : (Fin 2 → E) → StateT SimWorld Coins β)
    (K : (Fin 2 → E) → Γ → E → StateT SimWorld Coins β) :
    CloseS (StateT.lift U >>= fun m ↦ pre (A m) >>= fun x ↦ x.elim (ab (A m)) fun γ ↦ K (A m) γ (B γ m))
      (StateT.lift (uniformFn LeanPcs.uniformElement 2) >>= fun o ↦ pre o >>= fun x ↦
        x.elim (ab o) fun γ ↦ StateT.lift LeanPcs.uniformElement >>= K o γ) 0 := by
  intro W
  refine Close.of_exp_eq fun t ↦ ?_
  have hV := uniformFn_uniformOn LeanPcs.uniformElement_uniformOn 2
  simp only [StateT.run_bind, run_lift, bind_map_left, Exp_bind]
  rw [Exp_univ hU, Exp_univ hV]
  have hfib : ∀ o (r : Option Γ × SimWorld), ∑ m ∈ Finset.univ.filter (fun m ↦ A m = o),
      Exp ((r.1.elim (ab o) fun γ ↦ K o γ (B γ m)).run r.2) t =
      (Fintype.card M : Rat) / Fintype.card (Fin 2 → E) *
        Exp ((r.1.elim (ab o) fun γ ↦ StateT.lift LeanPcs.uniformElement >>= K o γ).run r.2) t := by
    rintro o ⟨_ | γ, S⟩
    · have h := sum_of_uniform hU hA (fun o' ↦ if o' = o then Exp ((ab o).run S) t else 0)
      dsimp only [Option.elim]
      rw [Finset.sum_filter, h, Finset.sum_ite_eq']
      simp
    · have h := sum_of_uniform hU (hAB γ) (fun q ↦ if q.1 = o then Exp ((K o γ q.2).run S) t else 0)
      dsimp only at h
      dsimp only [Option.elim]
      rw [Finset.sum_filter, h, Fintype.sum_prod_type]
      simp only [StateT.run_bind, run_lift, bind_map_left, Exp_bind,
        Exp_univ LeanPcs.uniformElement_uniformOn, Fintype.card_prod]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      push_cast
      ring
  have key : ∀ o, (∑ m ∈ Finset.univ.filter (fun m ↦ A m = o), Exp ((pre (A m)).run W) fun r ↦
      Exp ((r.1.elim (ab (A m)) fun γ ↦ K (A m) γ (B γ m)).run r.2) t) =
      (Fintype.card M : Rat) / Fintype.card (Fin 2 → E) * Exp ((pre o).run W) fun r ↦
        Exp ((r.1.elim (ab o) fun γ ↦ StateT.lift LeanPcs.uniformElement >>= K o γ).run r.2) t := by
    intro o
    rw [sum_fiber_subst A (fun o m ↦ Exp ((pre o).run W) fun r ↦
      Exp ((r.1.elim (ab o) fun γ ↦ K o γ (B γ m)).run r.2) t) o, ← Exp_sum,
      Exp_congr _ fun r ↦ (hfib o r).trans (mul_comm _ _), Exp_mul_const, mul_comm]
  rw [← Finset.sum_fiberwise Finset.univ A, Finset.sum_congr rfl fun o _ ↦ key o, ← Finset.mul_sum]
  obtain ⟨m₀, -⟩ := hU.2.1
  have : Nonempty M := ⟨m₀⟩
  have hM : (Fintype.card M : Rat) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Three uniform values as two and one. -/
theorem uniform_split3 {c : Coins (Fin 3 → E)} (h : c.UniformOn Set.univ) :
    ((fun v ↦ ((fun i : Fin 2 ↦ v i.castSucc), v 2)) <$> c).UniformOn Set.univ := by
  have hm := uniformOn_map h (f := fun v ↦ ((fun i : Fin 2 ↦ v i.castSucc), v 2)) fun v _ v' _ e ↦ by
    simp only [Prod.mk.injEq] at e
    funext j
    fin_cases j
    · exact congr_fun e.1 0
    · exact congr_fun e.1 1
    · exact e.2
  rwa [Set.image_univ_of_surjective fun q ↦ ⟨![q.1 0, q.1 1, q.2], by
    ext i
    · fin_cases i <;> rfl
    · rfl⟩] at hm

/-! ## The attempt -/

/-- The stack's OOD answers at points `pts`, as revealed values of the masked stack. -/
def oodS (pts : List E × List E) (mS : Fin 16 → K) : Fin 2 → E :=
  fun i ↦ reveal (2 ^ p.stackShape.n) (keyWeights p.stackShape.n pts.1 pts.2 i) (placeMask s.stack p.stackMaskAt mS)

/-- **The attempt after the hybrids A, B, S, P**: the stack's OOD answers as revealed values. -/
noncomputable def attemptD : StateT SimWorld Coins (Nat ⊕ FsView) := do
  let mS ← StateT.lift (uniformFn LeanPcs.uniformWord 16)
  if p.stackShape.Valid then do
    let c ← simCommit p.stackShape
    if OodGood p.stackShape.n p.stackMaskAt c.2.2 then do
      let x ← sim (preSim p ⟨c.1, (oodS p s c.2.2 mS 0, oodS p s c.2.2 mS 1)⟩ c.2.2)
      x.elim (pure (.inl 1)) fun γ ↦ keyK p c.2.1 ⟨c.1, (oodS p s c.2.2 mS 0, oodS p s c.2.2 mS 1)⟩ c.2.2
        γ.1.1 γ.1.2.1 γ.1.2.2.1 (stackT p s mS γ.1.1) γ.1.2.2.2
    else pure (.inl 1)
  else pure (.inl 1)

theorem attemptI_close_D (hv : s.Valid p) : CloseS (attemptI p s) (attemptD p s) (1 / 2 ^ 192) := by
  unfold attemptI attemptD
  refine CloseS.bind_right _ fun mS ↦ ?_
  refine CloseS.ite _ (fun _ ↦ ?_) fun _ ↦ (CloseS.of_eq rfl).mono (by norm_num)
  refine CloseS.bind_right_on _ (fun W ↦ simCommit_len _ W) fun c hc ↦ ?_
  dsimp only
  rw [commitOf_toWords _ _ _ _ hc.1 hc.2,
    show reveal (2 ^ p.stackShape.n) (oodWeight p.stackShape.n c.2.2.1) (placeMask s.stack p.stackMaskAt mS) =
      oodS p s c.2.2 mS 0 from rfl,
    show reveal (2 ^ p.stackShape.n) (oodWeight p.stackShape.n c.2.2.2) (placeMask s.stack p.stackMaskAt mS) =
      oodS p s c.2.2 mS 1 from rfl]
  refine CloseS.ite _ (fun _ ↦ ?_) fun _ ↦ (CloseS.of_eq rfl).mono (by norm_num)
  have e : (sim (preReal p s mS ⟨c.1, (oodS p s c.2.2 mS 0, oodS p s c.2.2 mS 1)⟩ c.2.2) >>= fun x ↦
      x.elim (pure (.inl 1)) fun F ↦ keyK p c.2.1 ⟨c.1, (oodS p s c.2.2 mS 0, oodS p s c.2.2 mS 1)⟩ c.2.2
        F.pre.1.1 F.pre.1.2.1 F.pre.1.2.2.1 (stackT p s mS F.pre.1.1) F.pre.1.2.2.2) =
      sim (Option.map Full.pre <$> preReal p s mS ⟨c.1, (oodS p s c.2.2 mS 0, oodS p s c.2.2 mS 1)⟩ c.2.2) >>=
        fun x ↦ x.elim (pure (.inl 1)) fun γ ↦ keyK p c.2.1 ⟨c.1, (oodS p s c.2.2 mS 0, oodS p s c.2.2 mS 1)⟩
          c.2.2 γ.1.1 γ.1.2.1 γ.1.2.2.1 (stackT p s mS γ.1.1) γ.1.2.2.2 := by
    rw [map_eq_pure_bind, sim_bind, bind_assoc]
    refine bind_congr fun x ↦ ?_
    rcases x with _ | F <;> rfl
  refine CloseS.trans0 (CloseS.bind_right_on _ (sim_returns (preReal_facts p s hv mS _ c.2.2))
    (g := fun x ↦ x.elim (pure (.inl 1)) fun F ↦ keyK p c.2.1 ⟨c.1, (oodS p s c.2.2 mS 0, oodS p s c.2.2 mS 1)⟩
      c.2.2 F.pre.1.1 F.pre.1.2.1 F.pre.1.2.2.1 (stackT p s mS F.pre.1.1) F.pre.1.2.2.2) fun x hx ↦ ?_) ?_
  · rcases x with _ | F
    · exact CloseS.of_eq rfl
    · exact (keyI_close_A p s _ mS _ _ F (hx F rfl).1 (hx F rfl).2).trans0 (keyIA_close_B p s _ mS _ _ F)
  · rw [e]
    exact CloseS.bind_left (pre_close p s mS _ _) _

/-- **The joint step at the stack** (rank 6 at its points, then rank 9 at each walk). -/
theorem attemptD_close_sim : CloseS (attemptD p s) (simAttempt p) 0 := by
  unfold attemptD simAttempt simWalk
  by_cases hv : p.stackShape.Valid
  · simp only [hv, ↓reduceIte]
    refine ((CloseS.lift_comm _ _ _).trans (CloseS.bind_right (ε := 0) _ fun c ↦ ?_)).mono (by norm_num)
    by_cases hg : OodGood p.stackShape.n p.stackMaskAt c.2.2
    · simp only [hg, ↓reduceIte]
      have hU := uniformFn_uniformOn LeanPcs.uniformWord_uniformOn 16
      have hA : (oodS p s c.2.2 <$> uniformFn LeanPcs.uniformWord 16).UniformOn Set.univ :=
        reveals_uniform (keyWeights p.stackShape.n c.2.2.1 c.2.2.2) s.stack p.stackMaskAt hg.2.2.1 hg.2.2.2
      have hAB : ∀ γ : Pre p.stackShape.n p.stackMaskAt c.2.2,
          ((fun mS ↦ (oodS p s c.2.2 mS, stackT p s mS γ.1.1)) <$> uniformFn LeanPcs.uniformWord 16).UniformOn
            Set.univ := fun γ ↦ by
        have h3 := uniform_split3 (reveals_uniform (stackWeights p.stackShape.n c.2.2.1 c.2.2.2
          γ.1.1.stackWeight) s.stack p.stackMaskAt hg.2.2.1 γ.2.2.2.2.1)
        rw [Functor.map_map] at h3
        convert h3 using 2
        funext mS
        refine Prod.ext (funext fun i ↦ ?_) rfl
        fin_cases i <;> rfl
      have hj := joint_close (β := Nat ⊕ FsView) (Γ := Pre p.stackShape.n p.stackMaskAt c.2.2) hU (oodS p s c.2.2) hA (fun γ mS ↦ stackT p s mS γ.1.1) hAB
        (fun o ↦ sim (preSim p ⟨c.1, (o 0, o 1)⟩ c.2.2)) (fun _ ↦ pure (.inl 1))
        (fun o γ T ↦ keyK p c.2.1 ⟨c.1, (o 0, o 1)⟩ c.2.2 γ.1.1 γ.1.2.1 γ.1.2.2.1 T γ.1.2.2.2)
      exact hj
    · simp only [hg, ↓reduceIte]
      exact CloseS.lift_drop _ _
  · simp only [hv, ↓reduceIte]
    exact CloseS.lift_drop _ _

/-- **One attempt**: the ideal world's and the simulator's are within `1/2^192`. -/
theorem attempt_close (hv : s.Valid p) : CloseS (attemptI p s) (simAttempt p) (1 / 2 ^ 192) :=
  ((attemptI_close_D p s hv).trans (attemptD_close_sim p s)).mono (by norm_num)

/-! ## Zero knowledge -/

/-- **The zero-knowledge bound**, concrete in the calls `Q` of `π` and `π⁻¹` (the attempts' and the
distinguisher's) and the attempts `n`: Lemma Z inside the zk proof's environment (`2 n` commitments,
`envZeroKnowledgeBound`) and Lemma S once an attempt. -/
def zkModeBound (Q n : Nat) : Rat :=
  ((Q + n * 2 ^ 35 : ℕ) : Rat) ^ 2 / 2 ^ 508 + 2 * n * (((Q + n * 2 ^ 36 : ℕ) : Rat) / 2 ^ 188) + n / 2 ^ 192

theorem envBound_eq (Q n : Nat) : envZeroKnowledgeBound Q (n * 2) + n / 2 ^ 192 = zkModeBound Q n := by
  unfold envZeroKnowledgeBound zkModeBound
  rw [show Q + n * 2 * 2 ^ 34 = Q + n * 2 ^ 35 by ring, show Q + n * 2 * 2 ^ 35 = Q + n * 2 ^ 36 by ring,
    Nat.cast_mul, Nat.cast_ofNat, mul_comm (n : Rat) 2]

/-- **zk-mode proofs are zero knowledge** in the random-permutation model. The honest prover's
world (`zkReal`: at most `n` attempts, each committing the masked stack, reading the walk's, the
outer proof's and `δ`'s Fiat–Shamir challenges by calls of `π`, sending the padded scalars and the
outer proof, committing the masked key vector, opening both with leanPCS, and giving up when a
predicate of `Run.Good` fails), then any distinguisher `D` of the view with `π` and `π⁻¹`, and the
simulator's world (`zkSim`: given only the public side `p`, programming `π`), output `true` with
probabilities within `zkModeBound (n A + Q_D) n`, `A = p.attemptCalls` the calls of an attempt
(`attempt_calls`), for a distinguisher of at most `Q_D` calls and a valid witness (`hv`: the record
holds at every walk the statement's walk stage produces, `Rec.rows_hold` from the plain walk). -/
theorem zeroKnowledge_holds_of_valid (p : Proto) (s : FsSecret p.Ctx) (hv : s.Valid p) (D : Option FsView → Rpm.Comp Bool)
    (n : Nat) {QD : Nat} (hD : ∀ v, (D v).QueryCostAtMost Rpm.permutationCallCost QD) :
    Pr (Rpm.run (realEnv (zkReal p s D n))) (· = true) - Pr (zkSim p D n) (· = true) ≤
        zkModeBound (n * p.attemptCalls + QD) n ∧
      Pr (zkSim p D n) (· = true) - Pr (Rpm.run (realEnv (zkReal p s D n))) (· = true) ≤
        zkModeBound (n * p.attemptCalls + QD) n := by
  have h1 := zkReal_close_ideal p s D n (attempt_calls p s) hD
  have h2 := (ideal_close_sim p s D n (attempt_close p s hv)).pr (· = true)
  have e : (n : Rat) * (1 / 2 ^ 192) = n / 2 ^ 192 := by ring
  rw [e] at h2
  rw [← envBound_eq]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end ZkMode

end

