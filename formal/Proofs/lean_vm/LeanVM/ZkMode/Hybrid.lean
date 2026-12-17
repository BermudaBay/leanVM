module

public import LeanVM.ZkMode.Ideal

/-!
# The zk proof's hybrids, per attempt

From `attemptI` (the ideal world's attempt) to `simAttempt`, on the simulator's state (`CloseS`):

| step | lemma | distance |
| --- | --- | --- |
| A: the claims' values revealed, the key claim's the verifier's (`keyI_close_A`) | completeness | `0` |
| B: the key's OOD answers uniform (`keyIA_close_B`) | E, rank 6 | `0` |
| S: the outer proof uniform (`keyIB_close_C`) | S | `1/2^192` |
| P: the padded scalars uniform (`walkB_close_T`) | P | `0` |
| the stack's OOD answers, then `T` (`attemptD_close_sim`, `joint_close`) | E, ranks 6 and 9 | `0` |

`attempt_close` composes them; `zeroKnowledge_holds` adds Lemma Z in the environment
(`zkReal_close_ideal`) and the attempts (`ideal_close_sim`).
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanPcs LeanPcs.Zk Classical

/-! ## Close computations on the simulator's state -/

/-- Within `ε` from every state. -/
def CloseS {α : Type} (X Y : StateT SimWorld Coins α) (ε : Rat) : Prop := ∀ W, Close (X.run W) (Y.run W) ε

namespace CloseS

variable {α β γ : Type}

theorem of_eq {X Y : StateT SimWorld Coins α} (h : X = Y) : CloseS X Y 0 := fun _ ↦ h ▸ Close.refl _

theorem trans {X Y Z : StateT SimWorld Coins α} {ε δ : Rat} (h₁ : CloseS X Y ε) (h₂ : CloseS Y Z δ) :
    CloseS X Z (ε + δ) := fun W ↦ (h₁ W).trans (h₂ W)

theorem mono {X Y : StateT SimWorld Coins α} {ε δ : Rat} (h : CloseS X Y ε) (hεδ : ε ≤ δ) : CloseS X Y δ :=
  fun W ↦ (h W).mono hεδ

theorem bind_right (X : StateT SimWorld Coins α) {f g : α → StateT SimWorld Coins β} {ε : Rat}
    (h : ∀ a, CloseS (f a) (g a) ε) : CloseS (X >>= f) (X >>= g) ε := fun W ↦ by
  rw [StateT.run_bind, StateT.run_bind]
  exact Close.bind_right _ fun r ↦ h r.1 r.2

theorem bind_right_on (X : StateT SimWorld Coins α) {P : α → Prop} (hX : ∀ W, Always (X.run W) fun r ↦ P r.1)
    {f g : α → StateT SimWorld Coins β} {ε : Rat} (h : ∀ a, P a → CloseS (f a) (g a) ε) :
    CloseS (X >>= f) (X >>= g) ε := fun W ↦ by
  rw [StateT.run_bind, StateT.run_bind]
  exact Close.bind_right_on _ (hX W) fun r hr ↦ h r.1 hr r.2

theorem bind_left {X Y : StateT SimWorld Coins α} {ε : Rat} (h : CloseS X Y ε) (f : α → StateT SimWorld Coins β) :
    CloseS (X >>= f) (Y >>= f) ε := fun W ↦ by
  rw [StateT.run_bind, StateT.run_bind]
  exact (h W).bind_left _

theorem ite (c : Prop) [Decidable c] {X Y X' Y' : StateT SimWorld Coins α} {ε : Rat} (h₁ : c → CloseS X Y ε)
    (h₂ : ¬c → CloseS X' Y' ε) : CloseS (if c then X else X') (if c then Y else Y') ε := by
  split_ifs with hc
  · exact h₁ hc
  · exact h₂ hc

/-- Coins commute with a computation on the state. -/
theorem lift_comm (c : Coins α) (X : StateT SimWorld Coins β) (f : α → β → StateT SimWorld Coins γ) :
    CloseS (StateT.lift c >>= fun a ↦ X >>= fun b ↦ f a b) (X >>= fun b ↦ StateT.lift c >>= fun a ↦ f a b) 0 :=
  fun W ↦ by
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    exact Close.bind_comm c (X.run W) fun a r ↦ (f a r.1).run r.2

/-- Coins never read are dropped. -/
theorem lift_drop (c : Coins α) (X : StateT SimWorld Coins β) : CloseS (StateT.lift c >>= fun _ ↦ X) X 0 :=
  fun W ↦ Close.of_exp_eq fun t ↦ by
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, Exp_bind, Exp_const]

/-- Close coins, the same continuation. -/
theorem lift_close {c d : Coins α} {ε : Rat} (h : Close c d ε) (f : α → StateT SimWorld Coins β) :
    CloseS (StateT.lift c >>= f) (StateT.lift d >>= f) ε := fun W ↦ by
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  exact h.bind_left _

/-- A map of coins moves into the draw. -/
theorem lift_map_bind (c : Coins α) (φ : α → β) (F : β → StateT SimWorld Coins γ) :
    (StateT.lift c >>= fun a ↦ F (φ a)) = StateT.lift (φ <$> c) >>= F := by
  funext W
  change (StateT.lift c >>= _).run W = (StateT.lift (φ <$> c) >>= F).run W
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, bind_map_left]

/-- Two draws, the second on the first, as one. -/
theorem lift_bind_lift {δ : Type} (c : Coins α) (d : Coins β) (φ : α → β → γ) (F : γ → StateT SimWorld Coins δ) :
    (StateT.lift c >>= fun a ↦ StateT.lift d >>= fun b ↦ F (φ a b)) =
      StateT.lift (do let a ← c; let b ← d; pure (φ a b)) >>= F := by
  funext W
  change (StateT.lift c >>= _).run W = (StateT.lift _ >>= F).run W
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]

end CloseS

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

variable (p : Proto) (s : FsSecret)

/-- **Hybrid A**: the claims' values and the key's OOD answers as revealed values, the key claim's
the verifier's (completeness). -/
noncomputable def keyIA (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) (w : Walk) (keys : Fin w.padded → E) (oc : OuterCh w.rounds) :
    StateT SimWorld Coins (Nat ⊕ FsView) := do
  let n := p.stackShape.n
  let r₀ := w.run n p.stackMaskAt ptsS oc ([], []) 0
  let shK : LeanPcs.Shape := ⟨r₀.keyVars, p.keyRate⟩
  let g ← StateT.lift (libraMask w.rounds)
  let d ← StateT.lift dummies
  let o := (s.at w n p.stackMaskAt ptsS oc ([], []) 0).outer mS g d
  let mK ← StateT.lift (uniformFn LeanPcs.uniformWord 16)
  if shK.Valid then do
    let k ← simCommit shK
    if KeyGood (w.run n p.stackMaskAt ptsS oc k.2.2 0) then
      keyTail p lvS cS ptsS w (s.values w mS + keys) oc o
        (reveal (2 ^ n) w.stackWeight (placeMask s.stack p.stackMaskAt mS)) k
        (fun i ↦ reveal (2 ^ r₀.keyVars) (keyWeights r₀.keyVars k.2.2.1 k.2.2.2 i)
          (placeMask (r₀.keyWords g d keys) r₀.keyMaskAt mK))
    else pure (.inl 2)
  else pure (.inl 2)

theorem keyI_close_A (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) (w : Walk) (hrows : ∀ mS, w.Holds (s.values w mS)) (keys : Fin w.padded → E)
    (oc : OuterCh w.rounds)
    (hα : (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).alpha ≠ 0) :
    CloseS (keyI p s lvS mS cS ptsS w keys oc) (keyIA p s lvS mS cS ptsS w keys oc) 0 := by
  unfold keyI keyIA keyTail
  simp only [keyWeights, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine CloseS.bind_right _ fun g ↦ CloseS.bind_right _ fun d ↦ CloseS.bind_right _ fun mK ↦ ?_
  refine CloseS.ite _ (fun _ ↦ ?_) fun _ ↦ CloseS.of_eq rfl
  refine CloseS.bind_right_on _ (fun W ↦ simCommit_len _ W) fun k hk ↦ ?_
  rw [commitOf_toWords _ _ _ _ hk.1 hk.2]
  refine CloseS.ite _ (fun _ ↦ ?_) fun _ ↦ CloseS.of_eq rfl
  refine CloseS.bind_right _ fun fin ↦ ?_
  rw [valueOf_toWords]
  refine CloseS.of_eq ?_
  have e : reveal (2 ^ (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).keyVars)
      (w.run p.stackShape.n p.stackMaskAt ptsS oc k.2.2 fin.1).keyWeight
      (placeMask ((w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).keyWords g d keys)
        (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).keyMaskAt mK) =
      (w.run p.stackShape.n p.stackMaskAt ptsS oc k.2.2 fin.1).keyClaimOf (s.values w mS + keys)
        ((s.at w p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).outer mS g d) :=
    (s.at w p.stackShape.n p.stackMaskAt ptsS oc k.2.2 fin.1).keyClaimComplete hα
      (fun mS' x ↦ hrows mS' x) mS g d keys mK
  have e2 : (Ask.weighted (toWeight (w.run p.stackShape.n p.stackMaskAt ptsS oc k.2.2 fin.1).keyVars
      (w.run p.stackShape.n p.stackMaskAt ptsS oc k.2.2 fin.1).keyWeight) fin.2 :
        Ask (⟨(w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).keyVars, p.keyRate⟩ : LeanPcs.Shape).n).valueOf
      (toWords (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).keyVars
        (placeMask ((w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).keyWords g d keys)
          (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).keyMaskAt mK)) =
      reveal (2 ^ (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).keyVars)
      (w.run p.stackShape.n p.stackMaskAt ptsS oc k.2.2 fin.1).keyWeight
      (placeMask ((w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).keyWords g d keys)
        (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).keyMaskAt mK) :=
    valueOf_toWords _ _ _ _
  rw [e2, e]

/-- **Hybrid B**: the key's OOD answers uniform. -/
noncomputable def keyIB (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) (w : Walk) (keys : Fin w.padded → E) (oc : OuterCh w.rounds) :
    StateT SimWorld Coins (Nat ⊕ FsView) := do
  let n := p.stackShape.n
  let g ← StateT.lift (libraMask w.rounds)
  let d ← StateT.lift dummies
  keyK p lvS cS ptsS w (s.values w mS + keys) oc (reveal (2 ^ n) w.stackWeight (placeMask s.stack p.stackMaskAt mS))
    ((s.at w n p.stackMaskAt ptsS oc ([], []) 0).outer mS g d)

/-- **Lemma E at the key** (rank 6): its OOD answers are uniform. -/
theorem keyIA_close_B (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) (w : Walk) (keys : Fin w.padded → E) (oc : OuterCh w.rounds) :
    CloseS (keyIA p s lvS mS cS ptsS w keys oc) (keyIB p s lvS mS cS ptsS w keys oc) 0 := by
  unfold keyIA keyIB keyK
  dsimp only
  refine CloseS.bind_right _ fun g ↦ CloseS.bind_right _ fun d ↦ ?_
  by_cases hv : (⟨(w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).keyVars, p.keyRate⟩ :
    LeanPcs.Shape).Valid
  · simp only [hv, ↓reduceIte]
    refine ((CloseS.lift_comm _ _ _).trans (CloseS.bind_right (ε := 0) _ fun k ↦ ?_)).mono (by norm_num)
    by_cases hk : KeyGood (w.run p.stackShape.n p.stackMaskAt ptsS oc k.2.2 0)
    · simp only [hk, ↓reduceIte]
      rw [CloseS.lift_map_bind (uniformFn LeanPcs.uniformWord 16) (fun mK i ↦ reveal _ _ _)]
      refine CloseS.lift_close (close_of_uniformOn (reveals_uniform _ _ _ (Run.key_fits _) ?_)
        (uniformFn_uniformOn LeanPcs.uniformElement_uniformOn 2)) _
      exact hk
    · simp only [hk, ↓reduceIte]
      exact CloseS.lift_drop _ _
  · simp only [hv, ↓reduceIte]
    exact CloseS.lift_drop _ _

/-- **Lemma S at the outer proof**: it is within `1/2^192` of uniform. -/
theorem keyIB_close_C (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) (w : Walk) (keys : Fin w.padded → E) (oc : OuterCh w.rounds)
    (hg : StackGood (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0)) :
    CloseS (keyIB p s lvS mS cS ptsS w keys oc)
      (simKey p lvS cS ptsS w (s.values w mS + keys) oc
        (reveal (2 ^ p.stackShape.n) w.stackWeight (placeMask s.stack p.stackMaskAt mS))) (1 / 2 ^ 192) := by
  unfold keyIB simKey
  dsimp only
  refine ((CloseS.lift_comm _ (StateT.lift dummies) fun g d ↦ keyK p lvS cS ptsS w (s.values w mS + keys) oc
    (reveal (2 ^ p.stackShape.n) w.stackWeight (placeMask s.stack p.stackMaskAt mS))
    ((s.at w p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).outer mS g d)).trans
      (δ := 1 / 2 ^ 192) ?_).mono (by norm_num)
  have e := CloseS.lift_bind_lift dummies (libraMask w.rounds) (fun d (g : E × (Fin w.rounds → E × E)) ↦
    (s.at w p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0).outer mS g d)
    (keyK p lvS cS ptsS w (s.values w mS + keys) oc
      (reveal (2 ^ p.stackShape.n) w.stackWeight (placeMask s.stack p.stackMaskAt mS)))
  erw [e]
  exact CloseS.lift_close (outer_close _ hg.2.2.2.2.1 _ _ _ _ _ hg.2.2.2.2.2.1 hg.2.2.2.2.2.2.1
    hg.2.2.2.2.2.2.2) _

/-! ## The walk's part -/

/-- The stack claim's value `T` at a walk and a stack mask. -/
def stackT (mS : Fin 16 → K) (w : Walk) : E :=
  reveal (2 ^ p.stackShape.n) w.stackWeight (placeMask s.stack p.stackMaskAt mS)

/-- **The walk's part after hybrids A, B, S**: the key part simulated but for `T`. -/
noncomputable def walkB (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) : StateT SimWorld Coins (Nat ⊕ FsView) := do
  let w ← sim (p.walk cS)
  let keys ← StateT.lift (uniformFn LeanPcs.uniformElement w.padded)
  let oc ← sim (p.outer cS w (s.values w mS + keys))
  if StackGood (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0) then
    simKey p lvS cS ptsS w (s.values w mS + keys) oc (stackT p s mS w)
  else pure (.inl 1)

theorem walkI_close_B (hv : s.Valid p) (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) : CloseS (walkI p s lvS mS cS ptsS) (walkB p s lvS mS cS ptsS) (1 / 2 ^ 192) := by
  unfold walkI walkB
  refine CloseS.bind_right_on _ (sim_returns (hv cS)) fun w hw ↦
    CloseS.bind_right _ fun keys ↦ CloseS.bind_right _ fun oc ↦ ?_
  refine CloseS.ite _ (fun hg ↦ ?_) fun _ ↦ (CloseS.of_eq rfl).mono (by norm_num)
  exact (((keyI_close_A p s lvS mS cS ptsS w hw keys oc hg.2.2.2.2.1).trans
    (keyIA_close_B p s lvS mS cS ptsS w keys oc)).trans (keyIB_close_C p s lvS mS cS ptsS w keys oc hg)).mono
    (by norm_num)

/-- **The simulator's walk part, `T` given** as a function of the walk. -/
noncomputable def walkT (lvS : Array (Array Digest256)) (cS : Commitment) (ptsS : List E × List E)
    (T : Walk → E) : StateT SimWorld Coins (Nat ⊕ FsView) := do
  let x ← walkPre p cS ptsS
  x.elim (pure (.inl 1)) fun γ ↦ simKey p lvS cS ptsS γ.1.1 γ.1.2.1 γ.1.2.2 (T γ.1.1)

theorem walkT_eq (lvS : Array (Array Digest256)) (cS : Commitment) (ptsS : List E × List E) (T : Walk → E) :
    walkT p lvS cS ptsS T = (do
      let w ← sim (p.walk cS)
      let sent ← StateT.lift (uniformFn LeanPcs.uniformElement w.padded)
      let oc ← sim (p.outer cS w sent)
      if StackGood (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0) then
        simKey p lvS cS ptsS w sent oc (T w)
      else pure (.inl 1)) := by
  unfold walkT walkPre
  simp only [bind_assoc]
  refine bind_congr fun w ↦ bind_congr fun sent ↦ bind_congr fun oc ↦ ?_
  split_ifs
  · rw [pure_bind]; rfl
  · rw [pure_bind]; rfl

/-- **Hybrid P**: the padded scalars uniform. -/
theorem walkB_close_T (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) : CloseS (walkB p s lvS mS cS ptsS) (walkT p lvS cS ptsS (stackT p s mS)) 0 := by
  rw [walkT_eq]
  unfold walkB
  refine CloseS.bind_right _ fun w ↦ ?_
  rw [CloseS.lift_map_bind _ (fun keys ↦ s.values w mS + keys) fun sent ↦ (do
    let oc ← sim (p.outer cS w sent)
    if StackGood (w.run p.stackShape.n p.stackMaskAt ptsS oc ([], []) 0) then
      simKey p lvS cS ptsS w sent oc (stackT p s mS w)
    else pure (.inl 1))]
  have hu := uniformFn_uniformOn LeanPcs.uniformElement_uniformOn w.padded
  exact CloseS.lift_close (close_of_uniformOn (uniformOn_map_self hu (fun _ _ ↦ trivial)
    fun _ _ _ _ h ↦ add_left_cancel h) hu) _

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

/-- **The attempt after the walk's hybrids**: the stack's OOD answers as revealed values. -/
noncomputable def attemptD : StateT SimWorld Coins (Nat ⊕ FsView) := do
  let mS ← StateT.lift (uniformFn LeanPcs.uniformWord 16)
  if p.stackShape.Valid then do
    let c ← simCommit p.stackShape
    if OodGood p.stackShape.n p.stackMaskAt c.2.2 then
      walkT p c.2.1 ⟨c.1, (oodS p s c.2.2 mS 0, oodS p s c.2.2 mS 1)⟩ c.2.2 (stackT p s mS)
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
  exact ((walkI_close_B p s hv _ _ _ _).trans (walkB_close_T p s _ _ _ _)).mono (by norm_num)

/-- **The joint step at the stack** (rank 6 at its points, then rank 9 at each walk). -/
theorem attemptD_close_sim : CloseS (attemptD p s) (simAttempt p) 0 := by
  unfold attemptD simAttempt simWalk walkT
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
        (fun o ↦ walkPre p ⟨c.1, (o 0, o 1)⟩ c.2.2) (fun _ ↦ pure (.inl 1))
        (fun o γ T ↦ simKey p c.2.1 ⟨c.1, (o 0, o 1)⟩ c.2.2 γ.1.1 γ.1.2.1 γ.1.2.2 T)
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
theorem zeroKnowledge_holds (p : Proto) (s : FsSecret) (hv : s.Valid p) (D : Option FsView → Rpm.Comp Bool)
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
