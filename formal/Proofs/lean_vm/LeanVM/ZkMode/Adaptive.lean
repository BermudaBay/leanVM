module

public import LeanVM.ZkMode.Hybrid

/-!
# Lemmas P and S per message, adaptively

The Rust's Fiat–Shamir transcript absorbs each message before the next challenge: the walk's hidden
reads `x + k` between its challenges (`crates/verifier/src/transcript.rs:232`), the outer proof's
mask sum, then each round's polynomial before `r_i` (`crates/verifier/src/zk/spartan.rs:67-88`). A
stage that reads messages (`MComp`): calls of the model, and reads of the next message on a public
context the stage chose (its challenges so far). On the simulator's state (`runM`), its reads
answered by any coins.

* `runM_close`: a stage's runs are equal in law when each read's answers are, at every context the
  stage reads on (`ReadsOn`): the challenges may be any functions of the messages before.
* `padded_adaptive` (Lemma P per scalar): each padded scalar `x(ctx) + k`, its key fresh, `x` any
  function of the context, against uniform scalars.
* `rounds_adaptive` (Lemma S's rounds): each round `(α g₀ + L, α g₁ + S)`, its mask pair fresh and its
  shares any functions of the context, against uniform pairs, the stage reading only where `α ≠ 0`.
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM.Parameters LeanPcs.Zk Classical

/-- A query of a stage that reads messages: a call of the model, or the next message on a context. -/
inductive MQuery (C : Type) where
  | base (q : Rpm.Query)
  | read (ctx : C)

@[reducible] def MQuery.Answer {C : Type} (M : Type) : MQuery C → Type
  | .base q => q.Answer
  | .read _ => M

/-- **A stage that reads messages**. -/
abbrev MComp (C M α : Type) : Type := Free (MQuery C) (MQuery.Answer M) α

/-- Every read of the stage is on a context satisfying `P`. -/
def ReadsOn {C M α : Type} (P : C → Prop) : MComp C M α → Prop
  | .pure _ => True
  | .query (.base _) k => ∀ r, ReadsOn P (k r)
  | .query (.read ctx) k => P ctx ∧ ∀ r, ReadsOn P (k r)

/-- The answers: the model's on the simulator's state, a read's by `ans`. -/
noncomputable def MQuery.handle {C M : Type} (ans : C → Coins M) :
    (q : MQuery C) → StateT SimWorld Coins (q.Answer M)
  | .base q => zkSimulator.handle q
  | .read ctx => StateT.lift (ans ctx)

/-- A stage on the simulator's state, its reads answered by `ans`. -/
noncomputable def runM {C M α : Type} (ans : C → Coins M) (c : MComp C M α) : StateT SimWorld Coins α :=
  c.interp (MQuery.handle ans)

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

/-- A fresh key hides one scalar. -/
theorem padded_close (x : E) : Close ((x + ·) <$> LeanPcs.uniformElement) LeanPcs.uniformElement 0 :=
  close_of_uniformOn (uniformOn_map_self LeanPcs.uniformElement_uniformOn (fun _ _ ↦ trivial)
    fun _ _ _ _ h ↦ add_left_cancel h) LeanPcs.uniformElement_uniformOn

/-- **Lemma P per scalar**: a stage reading padded scalars `x(ctx) + k`, each key fresh, `x` any
function of the context (the witness's values at the challenges so far), equals the stage reading
uniform scalars. -/
theorem padded_adaptive {C α : Type} (x : C → E) (c : MComp C E α) :
    CloseS (runM (fun ctx ↦ (x ctx + ·) <$> LeanPcs.uniformElement) c) (runM (fun _ ↦ LeanPcs.uniformElement) c) 0 :=
  runM_close (P := fun _ ↦ True) (fun ctx _ ↦ padded_close (x ctx)) c (by
    induction c with
    | pure _ => trivial
    | query q k ih =>
      cases q with
      | base _ => exact ih
      | read _ => exact ⟨trivial, ih⟩)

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

end ZkMode

end
