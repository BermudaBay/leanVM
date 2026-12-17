module

public import LeanVM.ZkMode.Ideal

/-!
# The zk proof's hybrids, per attempt

From `attemptI` (the ideal world's attempt) to `simAttempt`, on the simulator's state (`CloseS`).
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

/-- **The witness satisfies the record** at every walk and stack mask. -/
def FsSecret.RowsHold (s : FsSecret) : Prop :=
  ∀ (w : Walk) mS (x : Fin w.rows),
    (w.record x 0).eval (s.values w mS) * (w.record x 1).eval (s.values w mS) = (w.record x 2).eval (s.values w mS)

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

theorem keyI_close_A (hrows : s.RowsHold) (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) (w : Walk) (keys : Fin w.padded → E) (oc : OuterCh w.rounds)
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
      (fun mS' x ↦ hrows w mS' x) mS g d keys mK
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

theorem walkI_close_B (hrows : s.RowsHold) (lvS : Array (Array Digest256)) (mS : Fin 16 → K) (cS : Commitment)
    (ptsS : List E × List E) : CloseS (walkI p s lvS mS cS ptsS) (walkB p s lvS mS cS ptsS) (1 / 2 ^ 192) := by
  unfold walkI walkB
  refine CloseS.bind_right _ fun w ↦ CloseS.bind_right _ fun keys ↦ CloseS.bind_right _ fun oc ↦ ?_
  refine CloseS.ite _ (fun hg ↦ ?_) fun _ ↦ (CloseS.of_eq rfl).mono (by norm_num)
  exact (((keyI_close_A p s hrows lvS mS cS ptsS w keys oc hg.2.2.2.2.1).trans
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

end ZkMode

end
