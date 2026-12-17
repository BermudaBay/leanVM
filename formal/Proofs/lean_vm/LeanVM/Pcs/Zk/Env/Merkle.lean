module

public import LeanVM.Pcs.Zk.Env.Hybrids
public import LeanVM.Pcs.Zk.Steps.MerkleUntilBad

/-!
# The Merkle-lazy step of an environment

`envCoupled_game`: the real world of an environment in the random-oracle model and its Merkle-lazy
world, the coins of `commit` drawn there, are coupled: the same bit, unless the log is bad with the
leaves of level `0` of the live handles planted (`pendingS`). A step at a time, from handles
related (`MInv`): a call of the model is the same on both sides (`Coupled.ofZ`), a commitment
plants the tree of level `0` beside the tree built (`Coupled.plantFirstTree`), and an opening is
the Merkle-lazy opening beside the honest one (`Coupled.prove`), the other handles' leaves pending.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanPcs.Prover
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational

/-! ## The pending leaves -/

/-- The leaves of level `0` of a live handle with its coins of `commit`. -/
def LazyEntry.leaves (e : LazyEntry) : List Bytes :=
  match ladder e.shape.n e.shape.logInvRate, e.early with
  | some (first :: _), some r =>
    leafContents first.logDomain (encodeFirst first (levelLanes first e.words.toArray r))
  | _, _ => []

/-- The leaves of level `0` of a handle, if live. -/
def LazySlot.leaves : LazySlot → List Bytes
  | .live e => e.leaves
  | _ => []

/-- **The pending leaves**: those of level `0` of the live handles. -/
def pendingS (slots : List LazySlot) : List Bytes := slots.flatMap LazySlot.leaves

theorem pendingS_append (slots : List LazySlot) (x : LazySlot) :
    pendingS (slots ++ [x]) = pendingS slots ++ x.leaves := by
  simp [pendingS]

/-- The pending leaves with a handle replaced by one with no leaves, and the handle's own. -/
theorem pendingS_set_perm (slots : List LazySlot) (i : Nat) (x y : LazySlot)
    (hx : slots[i]? = some x) (hy : y.leaves = []) :
    (pendingS (slots.set i y) ++ x.leaves).Perm (pendingS slots) := by
  induction slots generalizing i with
  | nil => simp at hx
  | cons a slots ih =>
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      simp only [List.set_cons_zero, pendingS, List.flatMap_cons, hy, List.nil_append]
      exact List.perm_append_comm
    · simp only [List.getElem?_cons_succ] at hx
      simp only [List.set_cons_succ, pendingS, List.flatMap_cons, List.append_assoc]
      exact List.Perm.append_left _ (ih i hx)

/-- The pending leaves with a handle replaced by one with no leaves. -/
theorem pendingS_set_leaves_nil (slots : List LazySlot) (i : Nat) (y y' : LazySlot)
    (hy : y.leaves = []) (hy' : y'.leaves = []) :
    pendingS (slots.set i y) = pendingS (slots.set i y') := by
  induction slots generalizing i with
  | nil => rfl
  | cons a slots ih =>
    rcases i with _ | i
    · simp [pendingS, hy, hy']
    · simp only [List.set_cons_succ, pendingS, List.flatMap_cons] at ih ⊢
      rw [ih i]

/-! ## Planted leaves up to order -/

theorem Planted.perm {e e' : List Bytes} (h : e.Perm e') {log : List LazyEvent} {d : Bytes} :
    Planted e log d ↔ Planted e' log d := by
  simp only [Planted, h.mem_iff]

theorem Pending.perm {e e' : List Bytes} (h : e.Perm e') {log : List LazyEvent} {d : Bytes} :
    Pending e log d ↔ Pending e' log d := by
  simp only [Pending, Planted.perm h]

theorem BadX.perm {e e' : List Bytes} (h : e.Perm e') {log : List LazyEvent} :
    BadX e log ↔ BadX e' log := by
  simp only [BadX, M1X, M2X, Planted.perm h, ((List.Perm.refl _).append h).nodup_iff]

theorem CacheRel.perm {e e' : List Bytes} (h : e.Perm e') {c : RomCache}
    {s : RomCache × List LazyEvent} (hg : CacheRel e c s) : CacheRel e' c s where
  other := hg.other
  same d hd := hg.same d fun hp ↦ hd ((Pending.perm h).mp hp)
  hidden d hd := hg.hidden d ((Pending.perm h).mpr hd)
  touched := hg.touched
  opened := hg.opened

/-! ## The handles related -/

/-- The real answers on the calls of the Merkle-lazy game. -/
abbrev realLAnswer := realAnswerWith lazyOps.hash lazyOps.perm lazyOps.lift

/-- **A real handle beside a handle of the Merkle-lazy world**: none beside one refused or opened;
a committed one beside a live one with its shape, words, commitment, tree levels and coins, the
real cache holding its leaf digests. -/
def SlotRel (c : RomCache) : RealHandle → LazySlot → Prop
  | none, .none => True
  | none, .opened _ => True
  | some p, .live e => ∃ first rest, ladder p.1.n p.1.logInvRate = some (first :: rest) ∧
      p.1.Valid ∧ p.2.randomness ∈ support (sampleCommitRandomness p.1).toProbComp ∧
      e = ⟨p.1, p.2.words, p.2.commitment, p.2.tree.levels, some p.2.randomness⟩ ∧
      p.2.tree = ⟨first.logDomain,
        encodeFirst first (levelLanes first p.2.words.toArray p.2.randomness), p.2.tree.levels⟩ ∧
      LeavesIn c first.logDomain
        (encodeFirst first (levelLanes first p.2.words.toArray p.2.randomness)) p.2.tree.levels
  | _, _ => False

/-- Related handles stay related as the real cache grows. -/
theorem SlotRel.mono {c c' : RomCache} (hc : c ≤ c') {h : RealHandle} {x : LazySlot}
    (hr : SlotRel c h x) : SlotRel c' h x := by
  rcases h with _ | p <;> rcases x with _ | e | v <;> simp only [SlotRel] at hr ⊢
  obtain ⟨first, rest, h1, h2, h3, h4, h5, h6⟩ := hr
  exact ⟨first, rest, h1, h2, h3, h4, h5, h6.mono hc⟩

/-- **The states related**: the handles, a pair at a time, and the caches with the pending leaves
planted. -/
def MInv (hs : List RealHandle) (S : List LazySlot) (c : RomCache)
    (s : RomCache × List LazyEvent) : Prop :=
  List.Forall₂ (SlotRel c) hs S ∧ CacheRel (pendingS S) c s

theorem forall₂_mono {c c' : RomCache} (hc : c ≤ c') {hs : List RealHandle} {S : List LazySlot}
    (h : List.Forall₂ (SlotRel c) hs S) : List.Forall₂ (SlotRel c') hs S :=
  h.imp fun _ _ hr ↦ hr.mono hc

theorem forall₂_snoc {c : RomCache} {hs : List RealHandle} {S : List LazySlot} {h : RealHandle}
    {x : LazySlot} (hF : List.Forall₂ (SlotRel c) hs S) (hx : SlotRel c h x) :
    List.Forall₂ (SlotRel c) (hs ++ [h]) (S ++ [x]) :=
  List.rel_append hF (List.Forall₂.cons hx List.Forall₂.nil)

/-! ## Two runs of the environment coupled -/

/-- **Two runs of the environment coupled** from related states: the same value and the states
related, or the log bad with the pending leaves of the Merkle-lazy world's last handles. -/
def EnvCoupled {α : Type} (X : OracleComp LSpec (α × List RealHandle))
    (Y : OracleComp LSpec (α × List LazySlot)) (hs : List RealHandle) (S : List LazySlot) : Prop :=
  ∀ σ c s, MInv hs S c s → RelTriple (runR X σ c) (runL Y σ s) fun z w ↦
    BadX (pendingS w.1.1.2) w.2.2 ∨
      (z.1.2 = w.1.2 ∧ z.1.1.1 = w.1.1.1 ∧ MInv z.1.1.2 w.1.1.2 z.2 w.2)

/-- **A run of the Merkle-lazy world keeps a bad log bad**, with the pending leaves of its last
handles. -/
def LazyKeeps {α : Type} (g : List LazySlot → OracleComp LSpec (α × List LazySlot)) : Prop :=
  ∀ S σ s, BadX (pendingS S) s.2 → ∀ w ∈ support (runL (g S) σ s), BadX (pendingS w.1.1.2) w.2.2

theorem EnvCoupled.bind {α β : Type} {X : OracleComp LSpec (α × List RealHandle)}
    {Y : OracleComp LSpec (α × List LazySlot)} {hs : List RealHandle} {S : List LazySlot}
    {f : α → List RealHandle → OracleComp LSpec (β × List RealHandle)}
    {g : α → List LazySlot → OracleComp LSpec (β × List LazySlot)}
    (h₁ : EnvCoupled X Y hs S) (h₂ : ∀ a hs' S', EnvCoupled (f a hs') (g a S') hs' S')
    (hkeep : ∀ a, LazyKeeps (g a)) :
    EnvCoupled (X >>= fun p ↦ f p.1 p.2) (Y >>= fun p ↦ g p.1 p.2) hs S := by
  unfold EnvCoupled
  intro σ c s hinv
  rw [runR_bind, runL_bind]
  refine relTriple_bind (h₁ σ c s hinv) fun z w h ↦ ?_
  rcases h with hb | ⟨hσ, ha, hinv'⟩
  · exact relTriple_of_bad (hkeep w.1.1.1 w.1.1.2 w.1.2 w.2 hb)
  · rw [hσ, ha]
    exact h₂ _ _ _ _ _ _ hinv'

theorem runR_bind_pure {α β : Type} (X : OracleComp LSpec α) (f : α → β) (σ : RomSim)
    (c : RomCache) :
    runR (X >>= fun a ↦ pure (f a)) σ c = (fun z ↦ ((f z.1.1, z.1.2), z.2)) <$> runR X σ c := by
  rw [runR_bind, map_eq_bind_pure_comp]
  exact bind_congr fun z ↦ runR_pure _ _ _

theorem runL_bind_pure {α β : Type} (X : OracleComp LSpec α) (f : α → β) (σ : RomSim)
    (s : RomCache × List LazyEvent) :
    runL (X >>= fun a ↦ pure (f a)) σ s = (fun w ↦ ((f w.1.1, w.1.2), w.2)) <$> runL X σ s := by
  rw [runL_bind, map_eq_bind_pure_comp]
  exact bind_congr fun w ↦ runL_pure _ _ _

/-- The answers of the Merkle-lazy world with the coins of `commit` drawn there. -/
abbrev lazyEarly := lazyAnswer lazyOps false (fun _ ↦ realPick)

/-! ## The steps -/

/-- **A call of the model**, the same on both sides. -/
theorem envCoupled_base (q : Rpm.Query) (hs : List RealHandle) (S : List LazySlot) :
    EnvCoupled ((realLAnswer (.base q)).run hs) ((lazyEarly (.base q)).run S) hs S := by
  intro σ c s hinv
  obtain ⟨hF, hg⟩ := hinv
  simp only [realAnswerWith, lazyAnswer, StateT.run_lift]
  rw [runR_bind_pure, runL_bind_pure]
  refine relTriple_map (relTriple_post_mono (((Coupled.ofZ (isZ_lift (Rpm.Free.ask q))
    (pendingS S)).frame (isZ_lift _) (I := fun c _ ↦ List.Forall₂ (SlotRel c) hs S)
    (fun c c' _ _ hc _ h ↦ forall₂_mono hc h)) σ c s ⟨hg, hF⟩) fun z w h ↦ ?_)
  rcases h with hb | ⟨hσ, ⟨hab, hg'⟩, hF'⟩
  · exact Or.inl hb
  · exact Or.inr ⟨hσ, hab, hF', hg'⟩

/-- **Two runs coupled with fixed planted leaves**, the leaves those pending after. -/
theorem envCoupled_of_coupled {α : Type} {X : OracleComp LSpec (α × List RealHandle)}
    {Y : OracleComp LSpec (α × List LazySlot)} {hs : List RealHandle} {S : List LazySlot}
    (e : List Bytes) {pre : RomCache → RomCache × List LazyEvent → Prop}
    (hpre : ∀ c s, MInv hs S c s → pre c s)
    (h : Coupled e X Y pre fun a b c s ↦ a.1 = b.1 ∧ MInv a.2 b.2 c s)
    (he : ∀ y ∈ support Y, e.Perm (pendingS y.2)) : EnvCoupled X Y hs S := by
  intro σ c s hinv
  refine relTriple_post_mono (relTriple_support (h σ c s (hpre c s hinv))) fun z w h ↦ ?_
  obtain ⟨h, -, hw⟩ := h
  rcases h with hb | ⟨hσ, hab, hinv'⟩
  · exact Or.inl ((BadX.perm (he _ (runL_output_mem Y σ s w hw))).mp hb)
  · exact Or.inr ⟨hσ, hab, hinv'⟩

/-- **Coins drawn on both sides, then coupled runs.** -/
theorem envCoupled_coins_bind {α γ : Type} (cn : Rpm.Coins γ) {hs : List RealHandle}
    {S : List LazySlot} {f : γ → OracleComp LSpec (α × List RealHandle)}
    {g : γ → OracleComp LSpec (α × List LazySlot)}
    (h : ∀ r ∈ support cn.toProbComp, EnvCoupled (f r) (g r) hs S)
    (hgrow : ∀ r, ∀ y ∈ support (g r), (pendingS S).Sublist (pendingS y.2)) :
    EnvCoupled (lazyOps.lift (Rpm.liftCoins cn) >>= f) (lazyOps.lift (Rpm.liftCoins cn) >>= g)
      hs S := by
  intro σ c s hinv
  rw [runR_bind, runL_bind]
  refine relTriple_bind (Coupled.coins cn (pendingS S) (MInv hs S) σ c s hinv) fun z w h ↦ ?_
  rcases h with hb | ⟨hσ, hrr, hr, hinv'⟩
  · exact relTriple_of_bad fun w' hw' ↦ hb.mono (hgrow _ _ (runL_output_mem _ _ _ w' hw'))
      (runL_log_prefix _ _ _ w' hw')
  · rw [hσ, hrr]
    exact h _ (hrr ▸ hr) _ _ _ hinv'

/-- The leaves of a live handle of words with coins of `commit`. -/
theorem LazyEntry.leaves_eq {shape : Shape} {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest)) (words : Vector K (2 ^ shape.n))
    (commitment : Commitment) (levels : Array (Array Digest256)) (r : LaneRandomness K) :
    LazyEntry.leaves ⟨shape, words, commitment, levels, some r⟩ =
      leafContents first.logDomain (encodeFirst first (levelLanes first words.toArray r)) := by
  simp only [LazyEntry.leaves, hl]

/-- **A commitment**: the tree of level `0` planted beside the tree built. -/
theorem envCoupled_commit (shape : Shape) (words : Vector K (2 ^ shape.n)) (hs : List RealHandle)
    (S : List LazySlot) :
    EnvCoupled ((realLAnswer (.commit shape words)).run hs)
      ((lazyEarly (.commit shape words)).run S) hs S := by
  simp only [realAnswerWith, lazyAnswer, StateT.run]
  by_cases hvalid : shape.Valid
  · obtain ⟨levels, hl, hfacts⟩ := ladder_facts hvalid
    obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
      cases levels with
      | nil => have := hfacts.three_le_length; simp at this
      | cons first rest => exact ⟨first, rest, rfl⟩
    simp only [hvalid, ↓reduceIte, commitWithHash, LeanPcs.Zk.plantFirst, firstRoot, hl,
      bind_assoc, pure_bind, Bool.false_eq_true, map_eq_bind_pure_comp, Function.comp_def]
    refine envCoupled_coins_bind _ (fun r hr ↦ ?_) fun r y hy ↦ ?_
    · generalize hW : encodeFirst first (levelLanes first words.toArray r) = word
      have hmono : ∀ (c c' : RomCache) (l l' : List LazyEvent), c ≤ c' → l <+: l' →
          List.Forall₂ (SlotRel c) hs S → List.Forall₂ (SlotRel c') hs S :=
        fun _ _ _ _ hc _ h ↦ forall₂_mono hc h
      refine envCoupled_of_coupled (pendingS S ++ leafContents first.logDomain word)
        (pre := fun c s ↦ CacheRel (pendingS S) c s ∧ List.Forall₂ (SlotRel c) hs S)
        (fun c s h ↦ ⟨h.2, h.1⟩) ?_ fun y hy ↦ ?_
      · refine Coupled.bind' (mid := fun tree fl c s ↦ tree = ⟨first.logDomain, word, fl⟩ ∧
            CacheRel (pendingS S ++ leafContents first.logDomain word) c s ∧
            LeavesIn c first.logDomain word fl ∧ List.Forall₂ (SlotRel c) hs S)
          (((Coupled.plantFirstTree (e := pendingS S) first.logDomain word).frame
            (isZ_buildTree _ _) (I := fun c _ ↦ List.Forall₂ (SlotRel c) hs S) hmono).mono
              (fun c s h ↦ h) fun _ _ _ _ h ↦ ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩) fun tree fl ↦ ?_
        refine Coupled.of_pre (P := tree = ⟨first.logDomain, word, fl⟩) (fun c s h ↦ h.1)
          fun htree ↦ ?_
        subst htree
        refine Coupled.bind' (mid := fun o o' c s ↦ o = o' ∧
            CacheRel (pendingS S ++ leafContents first.logDomain word) c s ∧
            LeavesIn c first.logDomain word fl ∧ List.Forall₂ (SlotRel c) hs S)
          (((Coupled.ofZ (isZ_oodPoints _ _) _).frame (isZ_oodPoints _ _)
            (I := fun c _ ↦ LeavesIn c first.logDomain word fl ∧ List.Forall₂ (SlotRel c) hs S)
            fun c c' l l' hc hl h ↦ ⟨h.1.mono hc, hmono c c' l l' hc hl h.2⟩).mono
              (fun c s h ↦ ⟨h.2.1, h.2.2⟩) fun _ _ _ _ h ↦ ⟨h.1.1, h.1.2, h.2⟩) fun o o' ↦ ?_
        refine Coupled.of_pre (P := o = o') (fun c s h ↦ h.1) fun hoo ↦ ?_
        subst hoo
        refine Coupled.pure_pure fun c s h ↦ ⟨rfl, forall₂_snoc h.2.2.2
          ⟨first, rest, hl, hvalid, hr, rfl, by rw [hW], by rw [hW]; exact h.2.2.1⟩, ?_⟩
        rw [pendingS_append, LazySlot.leaves, LazyEntry.leaves_eq hl, hW]
        exact h.2.1
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
        obtain ⟨_, -, _, -, rfl⟩ := hy
        rw [pendingS_append, LazySlot.leaves, LazyEntry.leaves_eq hl, hW]
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
      obtain ⟨_, -, _, -, rfl⟩ := hy
      rw [pendingS_append]
      exact List.sublist_append_left _ _
  · simp only [hvalid, ↓reduceIte]
    refine envCoupled_of_coupled (pendingS S) (fun c s h ↦ h)
      (Coupled.pure_pure fun c s h ↦ ⟨rfl, ?_⟩) fun y hy ↦ ?_
    · refine ⟨forall₂_snoc h.1 trivial, ?_⟩
      rw [pendingS_append]
      simpa [LazySlot.leaves] using h.2
    · simp only [support_pure, Set.mem_singleton_iff] at hy
      rw [hy, pendingS_append]
      simp [LazySlot.leaves]

theorem forall₂_getElem? {c : RomCache} : ∀ {hs : List RealHandle} {S : List LazySlot},
    List.Forall₂ (SlotRel c) hs S → ∀ i : Nat,
      (hs[i]? = none ∧ S[i]? = none) ∨
        ∃ (h : RealHandle) (x : LazySlot), hs[i]? = some h ∧ S[i]? = some x ∧ SlotRel c h x
  | [], [], .nil, _ => Or.inl ⟨rfl, rfl⟩
  | _ :: _, _ :: _, .cons hr _, 0 => Or.inr ⟨_, _, rfl, rfl, hr⟩
  | _ :: _, _ :: _, .cons _ hF, i + 1 => forall₂_getElem? hF i

theorem forall₂_set {c : RomCache} : ∀ {hs : List RealHandle} {S : List LazySlot},
    List.Forall₂ (SlotRel c) hs S → ∀ i (x : LazySlot), SlotRel c none x →
      List.Forall₂ (SlotRel c) (hs.set i none) (S.set i x)
  | [], [], .nil, _, _, _ => .nil
  | _ :: _, _ :: _, .cons _ hF, 0, _, hx => .cons hx hF
  | _ :: _, _ :: _, .cons hr hF, i + 1, x, hx => .cons hr (forall₂_set hF i x hx)

/-- The honest opening is a computation of `ZSpec`. -/
theorem isZ_proveWithHash {shape : Shape} (committed : Committed shape) (ask : Ask shape.n)
    (coins : List SwitchRandomness) (fuel : Nat) :
    IsZ (proveWithHash lazyOps.hash lazyOps.perm committed ask coins fuel) :=
  ⟨proveWithHash callH callPi committed ask coins fuel, by
    rw [proveWithHash_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind, lazyOps_hash,
      lazyOps_perm]⟩

/-- **A refused opening** on both sides. -/
theorem envCoupled_refuse {hs : List RealHandle} {S : List LazySlot} :
    EnvCoupled (pure (none, hs) : OracleComp LSpec (Option Proof × List RealHandle))
      (pure (none, S)) hs S := by
  intro σ c s hinv
  rw [runR_pure, runL_pure]
  exact relTriple_pure_pure (Or.inr ⟨rfl, rfl, hinv⟩)

/-- **An opening**: the Merkle-lazy opening beside the honest one. -/
theorem envCoupled_prove (handle n : Nat) (ask : Ask n) (hs : List RealHandle)
    (S : List LazySlot) :
    EnvCoupled ((realLAnswer (.prove handle n ask)).run hs)
      ((lazyEarly (.prove handle n ask)).run S) hs S := by
  intro σ c s hinv
  have hrel := forall₂_getElem? hinv.1 handle
  simp only [realAnswerWith, lazyAnswer, StateT.run]
  rcases hrel with ⟨hh, hx⟩ | ⟨h, x, hh, hx, hr⟩
  · simp only [hh, hx]
    exact envCoupled_refuse σ c s hinv
  rcases h with _ | ⟨shape, committed⟩ <;> rcases x with _ | e | v <;>
    simp only [SlotRel] at hr <;> simp only [hh, hx]
  · exact envCoupled_refuse σ c s hinv
  · exact envCoupled_refuse σ c s hinv
  obtain ⟨first, rest, hl, hvalid, hrand, rfl, htree, hleaves⟩ := hr
  by_cases hn : n = shape.n
  · subst hn
    simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨words, r, commitment, ⟨th, tw, levels⟩⟩ := committed
    simp only [LeanVM.Prover.Tree.mk.injEq] at htree hrand hleaves
    obtain ⟨rfl, rfl, -⟩ := htree
    generalize hW : encodeFirst first (levelLanes first words.toArray r) = word at hleaves
    have hperm := pendingS_set_perm S handle _ .none hx rfl
    rw [LazySlot.leaves, LazyEntry.leaves_eq hl, hW] at hperm
    have hmono : ∀ (c c' : RomCache) (l l' : List LazyEvent), c ≤ c' → l <+: l' →
        (∀ v, List.Forall₂ (SlotRel c) (hs.set handle none) (S.set handle (.opened v))) →
          ∀ v, List.Forall₂ (SlotRel c') (hs.set handle none) (S.set handle (.opened v)) :=
      fun _ _ _ _ hc _ h v ↦ forall₂_mono hc (h v)
    refine envCoupled_of_coupled (pendingS (S.set handle .none))
      (pre := fun c s ↦ (CacheRel (pendingS (S.set handle .none) ++
          leafContents first.logDomain word) c s ∧ LeavesIn c first.logDomain word levels) ∧
        ∀ v, List.Forall₂ (SlotRel c) (hs.set handle none) (S.set handle (.opened v)))
      (fun c s h ↦ ?_) ?_ (fun y hy ↦ ?_) σ c s hinv
    · refine ⟨⟨CacheRel.perm hperm.symm h.2, ?_⟩, fun v ↦ forall₂_set h.1 handle (.opened v) trivial⟩
      rcases forall₂_getElem? h.1 handle with ⟨h1, -⟩ | ⟨h', x', h1, h2, hr'⟩
      · rw [hh] at h1
        cases h1
      · rw [hh, Option.some.injEq] at h1
        rw [hx, Option.some.injEq] at h2
        subst h1 h2
        obtain ⟨first', rest', hl', -, -, -, -, hlv⟩ := hr'
        rw [hl, Option.some.injEq, List.cons.injEq] at hl'
        obtain ⟨rfl, rfl⟩ := hl'
        rw [← hW]
        exact hlv
    · rw [← bind_assoc]
      refine Coupled.bind' (mid := fun proof r' c s ↦ (proof = r'.1 ∧
          CacheRel (pendingS (S.set handle .none)) c s) ∧
          ∀ v, List.Forall₂ (SlotRel c) (hs.set handle none) (S.set handle (.opened v)))
        (((hW ▸ Coupled.prove (e := pendingS (S.set handle .none)) hvalid hl words hrand levels
          commitment ask).frame (IsZ.bind (isZ_lift _) fun _ ↦ isZ_proveWithHash _ _ _ _)
          (I := fun c _ ↦ ∀ v, List.Forall₂ (SlotRel c) (hs.set handle none)
            (S.set handle (.opened v))) hmono).mono (fun c s h ↦ h) fun _ _ _ _ h ↦ h)
        fun proof r' ↦ ?_
      refine Coupled.of_pre (P := proof = r'.1) (fun c s h ↦ h.1.1) fun hp ↦ ?_
      subst hp
      refine Coupled.pure_pure fun c s h ↦ ⟨rfl, h.2 _, ?_⟩
      rw [pendingS_set_leaves_nil S handle _ .none rfl rfl]
      exact h.1.2
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
      obtain ⟨_, -, rfl⟩ := hy
      dsimp only
      rw [pendingS_set_leaves_nil S handle (.opened _) .none rfl rfl]
  · simp only [hn, ↓reduceDIte]
    exact envCoupled_refuse σ c s hinv

/-- **A step of the Merkle-lazy world keeps a bad log bad.** -/
theorem lazyKeeps_step (q : EnvQuery) : LazyKeeps fun S ↦ (lazyEarly q).run S := by
  intro S σ s hb w hw
  have hlog := runL_log_prefix _ σ s w hw
  have hout := runL_output_mem _ σ s w hw
  rcases q with q | ⟨shape, words⟩ | ⟨handle, n, ask⟩
  · simp only [lazyAnswer, StateT.run_lift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hout
    obtain ⟨a, -, ha⟩ := hout
    rw [ha]
    exact hb.mono (List.Sublist.refl _) hlog
  · simp only [lazyAnswer, StateT.run] at hout
    split at hout
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff, support_map, Set.mem_image] at hout
      obtain ⟨_, -, _, -, _, -, ha⟩ := hout
      rw [ha, pendingS_append]
      exact hb.mono (List.sublist_append_left _ _) hlog
    · simp only [support_pure, Set.mem_singleton_iff] at hout
      rw [hout, pendingS_append]
      exact hb.mono (List.sublist_append_left _ _) hlog
  · simp only [lazyAnswer, StateT.run] at hw
    rcases hS : S[handle]? with _ | x
    · simp only [hS, runL_pure, support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      exact hb
    rcases x with _ | e | v
    · simp only [hS, runL_pure, support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      exact hb
    · simp only [hS] at hw
      split at hw
      · -- the leaves of the handle recorded in the opening
        have hbE : BadX (pendingS (S.set handle .none) ++ e.leaves) s.2 :=
          (BadX.perm (pendingS_set_perm S handle (.live e) .none hS rfl)).mpr hb
        have hkeep : ∀ claim : AskClaim e.shape.n, BadKeeps
            (pendingS (S.set handle .none) ++ e.leaves) (pendingS (S.set handle .none))
            (lazyProve lazyOps e.shape e.commitment claim e.firstLevels e.early
              fun _ ↦ e.words) := by
          intro claim
          unfold LazyEntry.leaves
          rcases hl : ladder e.shape.n e.shape.logInvRate with _ | ⟨_ | ⟨first, rest⟩⟩ <;>
            rcases he : e.early with _ | r <;>
            simp only [List.append_nil] <;>
            first
            | exact badKeeps (List.Sublist.refl _) _
            | exact badKeeps_lazyProve hl _ _ _ r _
        simp only [Bool.false_eq_true, ↓reduceIte, runL_bind, mem_support_bind_iff] at hw
        obtain ⟨z, hz, hw⟩ := hw
        simp only [runL_pure, support_pure, Set.mem_singleton_iff] at hw
        rw [hw]
        simp only [pendingS_set_leaves_nil S handle (.opened _) .none rfl rfl]
        exact hkeep _ σ s hbE z hz
      · simp only [runL_pure, support_pure, Set.mem_singleton_iff] at hw
        rw [hw]
        exact hb
    · simp only [hS, runL_pure, support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      exact hb

/-- **A run of the Merkle-lazy world keeps a bad log bad.** -/
theorem lazyKeeps_interp {α : Type} (c : EnvComp α) :
    LazyKeeps fun S ↦ (c.interp lazyEarly).run S := by
  induction c with
  | pure a =>
    intro S σ s hb w hw
    simp only [Rpm.Free.interp_pure, StateT.run_pure, runL_pure, support_pure,
      Set.mem_singleton_iff] at hw
    subst hw
    exact hb
  | query q k ih =>
    intro S σ s hb w hw
    simp only [Rpm.Free.interp_query, StateT.run_bind, runL_bind, mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    exact ih z.1.1.1 z.1.1.2 z.1.2 z.2 (lazyKeeps_step q S σ s hb z hz) w hw

/-- **The real and the Merkle-lazy run of an environment, coupled.** -/
theorem envCoupled_interp {α : Type} (c : EnvComp α) :
    ∀ hs S, EnvCoupled ((c.interp realLAnswer).run hs) ((c.interp lazyEarly).run S) hs S := by
  induction c with
  | pure a =>
    intro hs S σ c s hinv
    simp only [Rpm.Free.interp_pure, StateT.run_pure, runR_pure, runL_pure]
    exact relTriple_pure_pure (Or.inr ⟨rfl, rfl, hinv⟩)
  | query q k ih =>
    intro hs S
    simp only [Rpm.Free.interp_query, StateT.run_bind]
    refine EnvCoupled.bind ?_ (fun a hs' S' ↦ ih a hs' S') fun a ↦ lazyKeeps_interp (k a)
    rcases q with q | ⟨shape, words⟩ | ⟨handle, n, ask⟩
    · exact envCoupled_base q hs S
    · exact envCoupled_commit shape words hs S
    · exact envCoupled_prove handle n ask hs S

/-! ## The step -/

/-- **The Merkle-lazy world of an environment with its log**, from the given coins' placement:
the bit and the handles, and the log. -/
noncomputable def lazyEnvLogged (late : Bool) (env : EnvComp Bool) :
    ProbComp ((Bool × List LazySlot) × List LazyEvent) :=
  (fun w ↦ (w.1.1, w.2.2)) <$>
    runL (lazyEnvGame late (fun _ ↦ realPick) env) (Common.SimState.init Common.KState.zero) (∅, [])

/-- **The bad event of the Merkle-lazy step of an environment**: the log is bad with the pending
leaves of the last handles planted. -/
def EnvBad (r : (Bool × List LazySlot) × List LazyEvent) : Prop := BadX (pendingS r.1.2) r.2

/-- The real world of an environment, read among the computations of `LSpec`. -/
theorem embedZ_zEnv (env : EnvComp Bool) :
    embedZ (zEnv env) = (env.interp realLAnswer).run' [] := by
  show _ = (env.interp (realAnswerWith lazyOps.hash lazyOps.perm lazyOps.lift)).run' []
  rw [zEnv, realEnvWith_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind, lazyOps_hash,
    lazyOps_perm]
  have hL : (fun {α : Type} (c : Rpm.Comp α) ↦ embedZ (liftZ c)) =
      fun {α : Type} (c : Rpm.Comp α) ↦ lazyOps.lift c := by
    funext α c
    exact (lazyOps_lift c).symm
  rw [hL]
  rfl

/-- **The real world and the Merkle-lazy world of an environment agree until a bad event**
(`EnvBad`), both ways. -/
theorem env_merkle_untilBad (env : EnvComp Bool) :
    Pr{let b ← romEnv env}[b = true] ≤
        Pr{let r ← lazyEnvWorld false (fun _ ↦ realPick) env}[r.1 = true] +
          Pr{let r ← lazyEnvLogged false env}[EnvBad r] ∧
      Pr{let r ← lazyEnvWorld false (fun _ ↦ realPick) env}[r.1 = true] ≤
        Pr{let b ← romEnv env}[b = true] + Pr{let r ← lazyEnvLogged false env}[EnvBad r] := by
  set σ₀ : RomSim := Common.SimState.init Common.KState.zero with hσ₀
  set R := (env.interp realLAnswer).run [] with hR
  set L := lazyEnvGame false (fun _ ↦ realPick) env with hL
  have hrom : romEnv env = (fun z ↦ z.1.1.1) <$> runR R σ₀ ∅ := by
    rw [romEnv, romOf_eq, embedZ_zEnv]
    simp [runRom, runR, StateT.run'_eq, hσ₀, hR]
  have hhyb : lazyEnvWorld false (fun _ ↦ realPick) env = (fun z ↦ z.1.1) <$> runR L σ₀ ∅ := by
    simp [lazyEnvWorld, runRom, runR, StateT.run'_eq, hσ₀, hL]
  have hlog : lazyEnvLogged false env = (fun w ↦ (w.1.1, w.2.2)) <$> runL L σ₀ (∅, []) := rfl
  have hinv : MInv [] [] ∅ (∅, []) := ⟨List.Forall₂.nil, cacheRel_empty⟩
  have hcoupled : RelTriple (runR R σ₀ ∅) (runL L σ₀ (∅, []))
      fun z w ↦ EnvBad (w.1.1, w.2.2) ∨ z.1.1.1 = w.1.1.1 :=
    relTriple_post_mono (envCoupled_interp env [] [] σ₀ ∅ (∅, []) hinv)
      fun z w h ↦ h.imp id fun h ↦ h.2.1
  have herase : Pr{let z ← runR L σ₀ ∅}[z.1.1.1 = true] =
      Pr{let w ← runL L σ₀ (∅, [])}[w.1.1.1 = true] := by
    have h := relTriple_runR_runL L σ₀ (∅, [])
    refine le_antisymm (prEvent_le_of_relTriple h fun z w hzw hz ↦ by rw [← hzw.1]; exact hz)
      (prEvent_le_of_relTriple (relTriple_symm h) fun w z hzw hw ↦ by rw [hzw.1]; exact hw)
  rw [hrom, hhyb, hlog]
  simp only [prEvent_map]
  rw [herase]
  exact close_of_relTriple (X := runR R σ₀ ∅) (Y := runL L σ₀ (∅, [])) (fun z ↦ z.1.1.1)
    (fun w ↦ w.1.1.1) _ hcoupled

end LeanPcs.Zk

end
