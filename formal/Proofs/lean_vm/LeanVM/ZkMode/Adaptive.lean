module

public import LeanVM.ZkMode.Ideal

/-!
# Lemmas P and S per message, adaptively

The Rust's Fiat–Shamir transcript absorbs each message before the next challenge: the walk's hidden
reads `x + k` between its challenges (`crates/verifier/src/transcript.rs:232`), the outer proof's
mask sum, then each round's polynomial before `r_i` (`crates/verifier/src/zk/spartan.rs:67-88`).
The model's stages read messages (`MComp`, `Fs.lean`); on the simulator's state (`runM`), their
reads answered by any coins.

* `CloseS`: within `ε` from every state of the simulator, and its steps (coins commute with the
  state's computations, `lift_comm`; unread coins drop, `lift_drop`).
* `runM_close`: a stage's runs are equal in law when each read's answers are, at every context the
  stage reads on (`ReadsOn`): the challenges may be any functions of the messages before.
* `padded_adaptive` (Lemma P per scalar): each padded scalar `x(ctx) + k`, its key fresh, `x` any
  function of the context, against uniform scalars.
* `rounds_adaptive` (Lemma S's rounds): each round `(α g₀ + L, α g₁ + S)`, its mask pair fresh and its
  shares any functions of the context, against uniform pairs, the stage reading only where `α ≠ 0`.
* `rounds_lazy`: the prover's rounds, the mask's pairs drawn before them, are the rounds as a stage
  (`roundsM`), each pair drawn as its round is read.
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

theorem dite (c : Prop) [Decidable c] {X Y : c → StateT SimWorld Coins α} {X' Y' : ¬c → StateT SimWorld Coins α}
    {ε : Rat} (h₁ : ∀ h, CloseS (X h) (Y h) ε) (h₂ : ∀ h, CloseS (X' h) (Y' h) ε) :
    CloseS (if h : c then X h else X' h) (if h : c then Y h else Y' h) ε := by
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


/-- Coins drawn before a test move into the branch that reads them. -/
theorem lift_ite (c : Coins α) (b : Prop) [Decidable b] (X : StateT SimWorld Coins β)
    (Y : α → StateT SimWorld Coins β) :
    CloseS (StateT.lift c >>= fun a ↦ if b then X else Y a) (if b then X else StateT.lift c >>= Y) 0 := by
  split_ifs
  · exact lift_drop c X
  · exact of_eq rfl

theorem lift_dite (c : Coins α) (b : Prop) [Decidable b] (X : b → α → StateT SimWorld Coins β)
    (Y : StateT SimWorld Coins β) :
    CloseS (StateT.lift c >>= fun a ↦ if h : b then X h a else Y)
      (if h : b then StateT.lift c >>= X h else Y) 0 := by
  split_ifs
  · exact of_eq rfl
  · exact lift_drop c Y

/-- A fresh uniform value hides a shift. -/
theorem shift_close (x : E) (F : E → StateT SimWorld Coins β) :
    CloseS (StateT.lift LeanPcs.uniformElement >>= fun a ↦ F (a + x)) (StateT.lift LeanPcs.uniformElement >>= F) 0 := by
  rw [lift_map_bind _ (· + x) F]
  exact lift_close (close_of_uniformOn (uniformOn_map_self LeanPcs.uniformElement_uniformOn (fun _ _ ↦ trivial)
    fun _ _ _ _ h ↦ add_right_cancel h) LeanPcs.uniformElement_uniformOn) F

/-- Fresh uniform values hide a shift. -/
theorem shiftFn_close (n : Nat) (v : Fin n → E) (F : (Fin n → E) → StateT SimWorld Coins β) :
    CloseS (StateT.lift (uniformFn LeanPcs.uniformElement n) >>= fun a ↦ F (v + a))
      (StateT.lift (uniformFn LeanPcs.uniformElement n) >>= F) 0 := by
  rw [lift_map_bind _ (v + ·) F]
  have hu := uniformFn_uniformOn LeanPcs.uniformElement_uniformOn n
  exact lift_close (close_of_uniformOn (uniformOn_map_self hu (fun _ _ ↦ trivial)
    fun _ _ _ _ h ↦ add_left_cancel h) hu) F

theorem lift_bind_eq (c : Coins α) (f : α → Coins β) (F : β → StateT SimWorld Coins γ) :
    (StateT.lift (c >>= f) >>= F) = StateT.lift c >>= fun a ↦ StateT.lift (f a) >>= F := by
  funext W
  change (StateT.lift _ >>= F).run W = (StateT.lift c >>= _).run W
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]

theorem lift_pure_bind (a : α) (F : α → StateT SimWorld Coins γ) :
    (StateT.lift (pure a : Coins α) >>= F) = F a := by
  funext W
  change (StateT.lift _ >>= F).run W = (F a).run W
  simp only [StateT.run_bind, StateT.run_lift, pure_bind]


end CloseS

/-! ## Stages on the simulator's state -/

/-- The answers: the model's on the simulator's state, a read's by `ans`. -/
noncomputable def MQuery.handle {C M : Type} (ans : C → Coins M) :
    (q : MQuery C) → StateT SimWorld Coins (q.Answer M)
  | .base q => zkSimulator.handle q
  | .read ctx => StateT.lift (ans ctx)

/-- A stage on the simulator's state, its reads answered by `ans`. -/
noncomputable def runM {C M α : Type} (ans : C → Coins M) (c : MComp C M α) : StateT SimWorld Coins α :=
  c.interp (MQuery.handle ans)

theorem sim_bind {α β : Type} (x : Rpm.Comp α) (f : α → Rpm.Comp β) : sim (x >>= f) = sim x >>= fun a ↦ sim (f a) :=
  Free.interp_bind _ x f

theorem runM_bind {C M α β : Type} (ans : C → Coins M) (x : MComp C M α) (f : α → MComp C M β) :
    runM ans (x >>= f) = runM ans x >>= fun a ↦ runM ans (f a) :=
  Free.interp_bind _ x f

/-- **A stage answered by coins is the stage run on the simulator's state.** -/
theorem sim_toComp {C M α : Type} (ans : C → Coins M) :
    ∀ c : MComp C M α, sim (c.toComp fun ctx ↦ liftCoins (ans ctx)) = runM ans c
  | .pure _ => rfl
  | .query (.base q) k => by
    change sim (Free.ask q >>= fun r ↦ MComp.toComp _ (k r)) = zkSimulator.handle q >>= fun r ↦ runM ans (k r)
    rw [sim_bind]
    simp only [sim, Free.interp_ask]
    exact bind_congr fun r ↦ sim_toComp ans (k r)
  | .query (.read ctx) k => by
    change sim (liftCoins (ans ctx) >>= fun r ↦ MComp.toComp _ (k r)) = StateT.lift (ans ctx) >>= fun r ↦ runM ans (k r)
    rw [sim_bind, sim_liftCoins]
    exact bind_congr fun r ↦ sim_toComp ans (k r)

theorem runM_liftB {C M α : Type} (ans : C → Coins M) : ∀ c : Rpm.Comp α, runM ans (liftB c : MComp C M α) = sim c
  | .pure _ => rfl
  | .query q k => by
    change (zkSimulator.handle q >>= fun r ↦ runM ans (liftB (k r))) = zkSimulator.handle q >>= fun r ↦ sim (k r)
    exact bind_congr fun r ↦ runM_liftB ans (k r)

/-- **Per message**: reads answered alike in law at every context read on make equal stages. -/
theorem runM_close {C M α : Type} {P : C → Prop} {ans ans' : C → Coins M}
    (h : ∀ ctx, P ctx → Close (ans ctx) (ans' ctx) 0) :
    ∀ c : MComp C M α, ReadsOn P c → CloseS (runM ans c) (runM ans' c) 0
  | .pure _, _ => CloseS.of_eq rfl
  | .query (.base q) k, hc => by
    change CloseS (zkSimulator.handle q >>= fun r ↦ runM ans (k r))
      (zkSimulator.handle q >>= fun r ↦ runM ans' (k r)) 0
    exact CloseS.bind_right _ fun r ↦ runM_close h (k r) (hc r)
  | .query (.read ctx) k, hc => by
    change CloseS (StateT.lift (ans ctx) >>= fun r ↦ runM ans (k r))
      (StateT.lift (ans' ctx) >>= fun r ↦ runM ans' (k r)) 0
    exact ((CloseS.lift_close (h ctx hc.1) _).trans
      (CloseS.bind_right _ fun r ↦ runM_close h (k r) (hc.2 r))).mono (by norm_num)

theorem readsOn_true {C M α : Type} : ∀ c : MComp C M α, ReadsOn (fun _ ↦ True) c
  | .pure _ => trivial
  | .query (.base _) k => fun r ↦ readsOn_true (k r)
  | .query (.read _) k => ⟨trivial, fun r ↦ readsOn_true (k r)⟩

theorem readsOn_bind {C M α β : Type} {P : C → Prop} {f : α → MComp C M β} (hf : ∀ a, ReadsOn P (f a)) :
    ∀ {c : MComp C M α}, ReadsOn P c → ReadsOn P (c >>= f)
  | .pure a, _ => hf a
  | .query (.base _) k, hc => fun r ↦ readsOn_bind hf (c := k r) (hc r)
  | .query (.read _) k, hc => ⟨hc.1, fun r ↦ readsOn_bind hf (c := k r) (hc.2 r)⟩

theorem readsOn_liftB {C M α : Type} {P : C → Prop} : ∀ c : Rpm.Comp α, ReadsOn P (liftB c : MComp C M α)
  | .pure _ => trivial
  | .query _ k => fun r ↦ readsOn_liftB (k r)

/-- A fresh key hides one scalar. -/
theorem padded_close (x : E) : Close ((x + ·) <$> LeanPcs.uniformElement) LeanPcs.uniformElement 0 :=
  close_of_uniformOn (uniformOn_map_self LeanPcs.uniformElement_uniformOn (fun _ _ ↦ trivial)
    fun _ _ _ _ h ↦ add_left_cancel h) LeanPcs.uniformElement_uniformOn

/-- **Lemma P per scalar**: a stage reading padded scalars `x(ctx) + k`, each key fresh, `x` any
function of the context (the witness's values at the challenges so far), equals the stage reading
uniform scalars. -/
theorem padded_adaptive {C α : Type} (x : C → E) (c : MComp C E α) :
    CloseS (runM (fun ctx ↦ (x ctx + ·) <$> LeanPcs.uniformElement) c) (runM (fun _ ↦ LeanPcs.uniformElement) c) 0 :=
  runM_close (P := fun _ ↦ True) (fun ctx _ ↦ padded_close (x ctx)) c (readsOn_true c)

/-- A fresh mask pair hides one round when `α ≠ 0`. -/
theorem round_close {alpha : E} (h : alpha ≠ 0) (L S : E) :
    Close ((fun g : E × E ↦ (alpha * g.1 + L, alpha * g.2 + S)) <$> uniformPair) uniformPair 0 :=
  close_of_uniformOn (uniformOn_map_self uniformPair_uniformOn (fun _ _ ↦ trivial) fun g _ g' _ e ↦ by
    simp only [Prod.mk.injEq, add_left_inj] at e
    exact Prod.ext (mul_left_cancel₀ h e.1) (mul_left_cancel₀ h e.2)) uniformPair_uniformOn

/-- **Lemma S's rounds per message**: a stage reading Libra's rounds `(α g₀ + L, α g₁ + S)`, each mask
pair fresh, `α` and the rows' shares any functions of the context, equals the stage reading uniform
pairs, when it reads only where `α ≠ 0`. -/
theorem rounds_adaptive {C α : Type} (alpha : C → E) (share : C → E × E) (c : MComp C (E × E) α)
    (hc : ReadsOn (fun ctx ↦ alpha ctx ≠ 0) c) :
    CloseS (runM (fun ctx ↦ (fun g : E × E ↦ (alpha ctx * g.1 + (share ctx).1, alpha ctx * g.2 + (share ctx).2)) <$>
        uniformPair) c) (runM (fun _ ↦ uniformPair) c) 0 :=
  runM_close (fun _ h ↦ round_close h _ _) c hc

/-! ## The rounds drawn lazily -/

/-- **The rows' share of the round after the challenges `ρs`**: `roundMsg` of the tables folded by
them. -/
def shareAt : (n : Nat) → (A B C : Nat → E) → (Fin n → E) → List E → E × E
  | 0, _, _, _, _, _ => (0, 0)
  | _ + 1, A, B, C, τ, [] => roundMsg A B C (List.ofFn (Fin.tail τ))
  | n + 1, A, B, C, τ, ρ :: ρs => shareAt n (fold A ρ) (fold B ρ) (fold C ρ) (Fin.tail τ) ρs

/-- A round's message from a fresh pair, on the rounds so far past the first `k`. -/
def lazyAns (α : E) (n : Nat) (A B C : Nat → E) (τ : Fin n → E) (k : Nat) (h : Hist) : Coins (E × E) :=
  (fun x : E × E ↦ (α * x.1 + (shareAt n A B C τ ((h.drop k).map Prod.snd)).1,
    α * x.2 + (shareAt n A B C τ ((h.drop k).map Prod.snd)).2)) <$> uniformPair

theorem ReadsOn.mono {C M α : Type} {P Q : C → Prop} (h : ∀ c, P c → Q c) :
    ∀ {c : MComp C M α}, ReadsOn P c → ReadsOn Q c
  | .pure _, _ => trivial
  | .query (.base _) k, hc => fun r ↦ ReadsOn.mono h (c := k r) (hc r)
  | .query (.read _) k, hc => ⟨h _ hc.1, fun r ↦ ReadsOn.mono h (c := k r) (hc.2 r)⟩

/-- The rounds read only past the rounds so far. -/
theorem roundsM_reads (P : Hist → E × E → Rpm.Comp E) :
    ∀ n h, ReadsOn (fun h' ↦ h <+: h') (roundsM P n h)
  | 0, _ => trivial
  | n + 1, h => ⟨List.prefix_refl h, fun _ ↦ readsOn_bind (fun _ ↦ readsOn_bind (fun _ ↦ trivial)
      (ReadsOn.mono (fun _ hh ↦ (List.prefix_append h _).trans hh) (roundsM_reads P n _))) (readsOn_liftB _)⟩


theorem lazyAns_shift (α : E) (n : Nat) (A B C : Nat → E) (τ : Fin (n + 1) → E) (h : Hist) (m : E × E) (ρ : E)
    (h' : Hist) (hp : h ++ [(m, ρ)] <+: h') :
    lazyAns α (n + 1) A B C τ h.length h' =
      lazyAns α n (fold A ρ) (fold B ρ) (fold C ρ) (Fin.tail τ) (h ++ [(m, ρ)]).length h' := by
  obtain ⟨t, rfl⟩ := hp
  have e : List.drop (h.length + 1) (List.map Prod.snd h) = [] := List.drop_eq_nil_of_le (by simp)
  simp [lazyAns, shareAt, List.drop_append, e]

/-- **The rounds drawn lazily**: the mask's pairs drawn before the rounds are the rounds as a
stage, each pair drawn as its round is read. -/
theorem rounds_lazy (P : Hist → E × E → Rpm.Comp E) (α : E) :
    ∀ n A B C τ h, CloseS (StateT.lift (uniformFn uniformPair n) >>= fun g ↦ sim (realRounds P α n A B C τ g h))
      (runM (lazyAns α n A B C τ h.length) (roundsM P n h)) 0
  | 0, _, _, _, _, _ => by
    rw [show uniformFn uniformPair 0 = pure Fin.elim0 from rfl, CloseS.lift_pure_bind]
    exact CloseS.of_eq rfl
  | n + 1, A, B, C, τ, h => by
    rw [show uniformFn uniformPair (n + 1) = uniformPair >>= fun a ↦ uniformFn uniformPair n >>= fun f ↦
      pure (Fin.cons a f) from rfl, CloseS.lift_bind_eq]
    simp only [CloseS.lift_bind_eq, CloseS.lift_pure_bind, realRounds, sim_bind, Fin.cons_zero, Fin.tail_cons]
    have e : runM (lazyAns α (n + 1) A B C τ h.length) (roundsM P (n + 1) h) =
        StateT.lift uniformPair >>= fun a ↦ (fun m ↦ sim (P h m) >>= fun ρ ↦
          runM (lazyAns α (n + 1) A B C τ h.length) (roundsM P n (h ++ [(m, ρ)])) >>= fun rest ↦
            (pure (Fin.cons m rest.1, Fin.cons ρ rest.2) :
            StateT SimWorld Coins ((Fin (n + 1) → E × E) × (Fin (n + 1) → E))))
          (α * a.1 + (roundMsg A B C (List.ofFn (Fin.tail τ))).1,
            α * a.2 + (roundMsg A B C (List.ofFn (Fin.tail τ))).2) := by
      rw [CloseS.lift_map_bind uniformPair _ (fun m ↦ sim (P h m) >>= fun ρ ↦
          runM (lazyAns α (n + 1) A B C τ h.length) (roundsM P n (h ++ [(m, ρ)])) >>= fun rest ↦
            (pure (Fin.cons m rest.1, Fin.cons ρ rest.2) :
            StateT SimWorld Coins ((Fin (n + 1) → E × E) × (Fin (n + 1) → E))))]
      simp only [roundsM, runM_bind, runM_liftB]
      change (StateT.lift (lazyAns α (n + 1) A B C τ h.length h) >>= _) = _
      simp [lazyAns, shareAt]
      rfl
    rw [e]
    refine CloseS.bind_right _ fun a ↦ ?_
    refine ((CloseS.lift_comm _ _ _).trans (CloseS.bind_right (ε := 0) _ fun ρ ↦ ?_)).mono (by norm_num)
    simp only [← bind_assoc]
    refine ((CloseS.bind_left (rounds_lazy P α n _ _ _ _ _) _).trans
      (CloseS.bind_left (runM_close (P := fun h' ↦ h ++ [(_, ρ)] <+: h')
        (fun h' hp ↦ by rw [lazyAns_shift α n A B C τ h _ ρ h' hp]; exact Close.refl _) _
        (roundsM_reads P n _)) _)).mono (by norm_num)

end ZkMode

end
