module

public import LeanVM.ZkMode.Accept

/-!
# Several zk-mode proofs under one permutation

A distinguisher (`MultiComp ι`) interleaves its calls of `π`, `π⁻¹` and its coins with proof requests
`prove i`, each answered by a proof of statement `P i` with witness `S i`. It picks each `i` after the
proofs and answers before, so statement and witness are chosen adaptively. All the proofs run under one
random permutation.

* `multiEnv`: the honest prover's world as one environment of Lemma Z (`EnvComp`). Each request runs
  `triesH`, which is `tries` that also returns the next free handle.
* `multiSim`: the simulator's world. Each request runs `simTries (P i)`, from the public side alone, on
  the one state that also answers the distinguisher's `π` and `π⁻¹`.
* `zeroKnowledge_multi`: the two worlds are within `zkMultiBound QD k n A = zkModeBound (QD + k n A) (k n)`
  when every witness `Accepts`, for at most `QD` distinguisher calls, `k` requests, `n` attempts a proof
  and `A` calls an attempt.

The structure follows upstream leanPCS's multi-proof argument: requests chosen after earlier calls (its
"pre" phase), a hybrid over the requests, and one shared programmed permutation. Two steps differ here.
* Upstream's Lemma C bounds how often a simulated proof programs a bad edge. Here that bound is the
  environment form of Lemma Z (`envZeroKnowledge`), which covers every commitment and opening of every
  proof on one simulator state: `2 k n` commitments, `QD + k n A` calls.
* The hybrid is `attempt_close`, which holds from every simulator state (`CloseS`). So replacing request
  `j` costs `n / 2^192` whatever came before it (`multi_ideal_close`).
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM LeanPcs.Zk Classical

/-! ## The game -/

/-- **A query of a multi-proof distinguisher**: one of the model's, or a proof of statement `i`. -/
inductive MultiQuery (ι : Type) where
  | base (q : Rpm.Query)
  | prove (i : ι)

/-- The answers: the model's, or the proof's view (`none` when every attempt gave up). -/
@[reducible] def MultiQuery.Answer {ι : Type} : MultiQuery ι → Type
  | .base q => q.Answer
  | .prove _ => Option FsView

/-- **A multi-proof distinguisher.** -/
abbrev MultiComp (ι : Type) := Free (MultiQuery ι) MultiQuery.Answer

/-- A call of `π` or `π⁻¹` costs one. -/
def MultiQuery.callCost {ι : Type} : MultiQuery ι → Nat
  | .base q => permutationCallCost q
  | .prove _ => 0

/-- A proof request costs one. -/
def MultiQuery.proveCost {ι : Type} : MultiQuery ι → Nat
  | .base _ => 0
  | .prove _ => 1

variable (p : Proto) (s : FsSecret p.Ctx)

/-- **At most `n` attempts from handle `h`**, `tries` with the next free handle. -/
noncomputable def triesH : Nat → Nat → EnvComp (Option FsView × Nat)
  | 0, h => pure (none, h)
  | n + 1, h => do
    match ← attempt p s h with
    | .inl k => triesH n (h + k)
    | .inr v => pure (some v, h + 2)

variable {ι : Type} (P : ι → Proto) (S : (i : ι) → FsSecret (P i).Ctx) (n : Nat)

/-- **The honest prover's world** from handle `h`: each request `i` answered by at most `n` attempts
of `P i` with witness `S i`. -/
noncomputable def multiEnv {α : Type} : MultiComp ι α → Nat → EnvComp α
  | .pure a, _ => pure a
  | .query (.base q) k, h => Free.query (EnvQuery.base q) fun r ↦ multiEnv (k r) h
  | .query (.prove i) k, h => triesH (P i) (S i) n h >>= fun r ↦ multiEnv (k r.1) r.2

/-- **The real world**: the honest prover over the lazily sampled permutation. -/
noncomputable def multiReal (D : MultiComp ι Bool) : Coins Bool := Rpm.run (realEnv (multiEnv P S n D 0))

/-- The simulator's answers: the model's by `zkSimulator`, a request `i` by `simTries (P i)`. -/
noncomputable def multiAnswer : (q : MultiQuery ι) → StateT SimWorld Coins q.Answer
  | .base q => zkSimulator.handle q
  | .prove i => simTries (P i) n

/-- **The simulator's world**: from the public sides `P` alone, one state for every request and call. -/
noncomputable def multiSim (D : MultiComp ι Bool) : Coins Bool :=
  (D.interp (multiAnswer P n)).run' SimWorld.start

/-- **The multi-proof bound**: `zkModeBound` at the total calls and `k n` attempts,
`(Q + k n 2^35)² / 2^508 + 2 k n (Q + k n 2^36) / 2^188 + k n / 2^192`, `Q = QD + k n A`. -/
def zkMultiBound (QD k n A : Nat) : Rat := zkModeBound (QD + k * (n * A)) (k * n)

/-! ## The handles -/

theorem tries_eq_triesH : ∀ n h, tries p s n h = Prod.fst <$> triesH p s n h
  | 0, _ => rfl
  | n + 1, h => by
    rw [tries_succ, triesH, map_bind]
    refine bind_congr fun r ↦ ?_
    rcases r with k | v
    · exact tries_eq_triesH n (h + k)
    · rfl

theorem always_len {X L : Type} {h : Nat} {u : X → Nat} {A : Coins (X × SimWorld × List L)}
    {B : Coins (X × SimWorld)} (heq : (fun r ↦ (r.1, r.2.1, r.2.2.length)) <$> A = (fun r ↦ (r.1, r.2, h + u r.1)) <$> B) :
    Always A fun r ↦ r.2.2.length = h + u r.1 :=
  always_of_map_eq heq (Q := fun x ↦ x.2.2 = h + u x.1) fun _ ↦ rfl

/-- **The next free handle is the handles' count** after the ideal world's attempts. -/
theorem triesH_len (n : Nat) : ∀ h W (hs : List (Option IdealEntry)), hs.length = h →
    Always (((triesH p s n h).interp idealAnswer).run (W, hs)) fun r ↦ r.2.2.length = r.1.2 := by
  induction n with
  | zero => intro h W hs hlen; exact hlen
  | succ n ih =>
    intro h W hs hlen
    have ha := @always_len _ _ h used _ _ (attempt_ideal p s h W hs hlen)
    rw [triesH, interp_bind', StateT.run_bind]
    generalize ((attempt p s h).interp idealAnswer).run (W, hs) = A at ha ⊢
    refine ha.bind fun r hr ↦ ?_
    rcases r with ⟨k | v, W', hs'⟩
    · exact ih (h + k) W' hs' hr
    · exact hr

theorem triesH_close {ε : Rat} (hA : ∀ W, Close ((attemptI p s).run W) ((simAttempt p).run W) ε) (n h : Nat)
    (W : SimWorld) (hs : List (Option IdealEntry)) (hlen : hs.length = h) :
    Close ((fun r ↦ (r.1.1, r.2.1)) <$> ((triesH p s n h).interp idealAnswer).run (W, hs))
      ((simTries p n).run W) (n * ε) := by
  have := tries_close p s hA n h W hs hlen
  rwa [tries_eq_triesH, Free.interp_map, StateT.run_map, Functor.map_map] at this

/-! ## The ideal world against the simulator's -/

theorem multiEnv_base {α : Type} (q : Rpm.Query) (c : q.Answer → MultiComp ι α) (h : Nat) :
    multiEnv P S n (.query (.base q) c) h = Free.query (EnvQuery.base q) fun r ↦ multiEnv P S n (c r) h := by
  rw [multiEnv]

theorem multiEnv_prove {α : Type} (i : ι) (c : Option FsView → MultiComp ι α) (h : Nat) :
    multiEnv P S n (.query (.prove i) c) h = triesH (P i) (S i) n h >>= fun r ↦ multiEnv P S n (c r.1) r.2 := by
  rw [multiEnv]

theorem idealAnswer_base (q : Rpm.Query) (W : SimWorld) (hs : List (Option IdealEntry)) :
    (idealAnswer (.base q)).run (W, hs) = (fun r ↦ (r.1, (r.2, hs))) <$> (zkSimulator.handle q).run W := rfl

/-- **The hybrid over the requests**: with attempts within `ε` from every state, the ideal world of
`multiEnv` and the simulator's are within `k n ε` for at most `k` requests. -/
theorem multi_ideal_close {ε : Rat} (hε : 0 ≤ ε)
    (hA : ∀ i W, Close ((attemptI (P i) (S i)).run W) ((simAttempt (P i)).run W) ε) {α : Type} :
    ∀ (D : MultiComp ι α) (k : Nat), D.QueryCostAtMost MultiQuery.proveCost k →
      ∀ h W (hs : List (Option IdealEntry)), hs.length = h →
        Close ((fun r ↦ (r.1, r.2.1)) <$> ((multiEnv P S n D h).interp idealAnswer).run (W, hs))
          ((D.interp (multiAnswer P n)).run W) (k * (n * ε))
  | .pure a, k, _, h, W, hs, _ => by
    rw [multiEnv]
    exact (Close.refl _).mono (by positivity)
  | .query (.base q) c, k, hk, h, W, hs, hlen => by
    rw [multiEnv_base, Free.interp_query, Free.interp_query, StateT.run_bind, StateT.run_bind, idealAnswer_base,
      bind_map_left, map_bind]
    exact Close.bind_right _ fun r ↦
      multi_ideal_close hε hA (c r.1) k (by simpa [MultiQuery.proveCost] using hk.2 r.1) h r.2 hs hlen
  | .query (.prove i) c, k, hk, h, W, hs, hlen => by
    obtain ⟨hk1, hkc⟩ := hk
    change 1 ≤ k at hk1
    rw [multiEnv_prove, interp_bind', Free.interp_query, StateT.run_bind, StateT.run_bind, map_bind]
    set A := ((triesH (P i) (S i) n h).interp idealAnswer).run (W, hs)
    set G : Option FsView × SimWorld → Coins (α × SimWorld) := fun x ↦ ((c x.1).interp (multiAnswer P n)).run x.2
    have h1 := Close.bind_right_on A (triesH_len (P i) (S i) n h W hs hlen) (g := fun x ↦ G (x.1.1, x.2.1))
      fun r hr ↦ multi_ideal_close hε hA (c r.1.1) (k - 1) (hkc r.1.1) r.1.2 r.2.1 r.2.2 hr
    have h2 := (triesH_close (P i) (S i) (hA i) n h W hs hlen).bind_left G
    rw [bind_map_left] at h2
    refine (h1.trans h2).mono ?_
    rw [Nat.cast_sub hk1]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : Rat) ≤ n) hε]

/-! ## Costs -/

theorem triesH_cost (cost : EnvQuery → Nat) {A : Nat} (hA : ∀ h, (attempt p s h).QueryCostAtMost cost A) :
    ∀ n h, (triesH p s n h).QueryCostAtMost cost (n * A)
  | 0, _ => trivial
  | n + 1, h => by
    rw [show (n + 1) * A = A + n * A by ring]
    refine Free.queryCostAtMost_bind (fun x ↦ ?_) (hA h)
    rcases x with k | v
    · exact triesH_cost cost hA n _
    · trivial

/-- **The prover's world costs the distinguisher's and `k` requests'**: a base query as the
distinguisher's `dc`, a request at most `T`. -/
theorem multiEnv_cost (cost : EnvQuery → Nat) (dc : MultiQuery ι → Nat) (hdc : ∀ q, cost (.base q) = dc (.base q))
    (hdp : ∀ i, dc (.prove i) = 0)
    {T : Nat} (hT : ∀ i h, (triesH (P i) (S i) n h).QueryCostAtMost cost T) {α : Type} :
    ∀ (D : MultiComp ι α) (B k h : Nat), D.QueryCostAtMost dc B → D.QueryCostAtMost MultiQuery.proveCost k →
      (multiEnv P S n D h).QueryCostAtMost cost (B + k * T)
  | .pure _, _, _, _, _, _ => trivial
  | .query (.base q) c, B, k, h, hB, hk =>
    ⟨by rw [hdc]; have := hB.1; omega, fun r ↦ Free.queryCostAtMost_mono
      (multiEnv_cost cost dc hdc hdp hT (c r) _ k h (hB.2 r) (by simpa [MultiQuery.proveCost] using hk.2 r))
      (by rw [hdc]; have := hB.1; omega)⟩
  | .query (.prove i) c, B, k, h, hB, hk => by
    have hk1 : 1 ≤ k := hk.1
    refine Free.queryCostAtMost_mono (Free.queryCostAtMost_bind (fun r ↦
      multiEnv_cost cost dc hdc hdp hT (c r.1) B (k - 1) r.2 ?_ (hk.2 r.1)) (hT i h)) ?_
    · simpa [hdp] using hB.2 r.1
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul, one_mul]
      omega

theorem queryCostAtMost_zero {Q : Type} {A : Q → Type} {α : Type} :
    ∀ c : Free Q A α, c.QueryCostAtMost (fun _ ↦ 0) 0
  | .pure _ => trivial
  | .query _ k => ⟨le_rfl, fun r ↦ queryCostAtMost_zero (k r)⟩

/-! ## Zero knowledge -/

/-- **Several zk-mode proofs are zero knowledge under one permutation.** A distinguisher `D` interleaves
at most `QD` calls of `π`, `π⁻¹` with at most `k` proof requests, each statement `P i` and witness
`S i` picked after the earlier proofs. The honest prover's world (`multiReal`: at most `n` attempts a
request, over the model's `π`) and the simulator's (`multiSim`: `simTries (P i)` a request, from the
public sides alone, on one state that programs `π`) output `true` with probabilities within
`zkMultiBound QD k n A`, `A` bounding every statement's `attemptCalls`, when every witness is an
accepting leanVM execution (`FsSecret.Accepts`). -/
theorem zeroKnowledge_multi (P : ι → Proto) (S : (i : ι) → FsSecret (P i).Ctx) (hS : ∀ i, (S i).Accepts (P i))
    (D : MultiComp ι Bool) (n : Nat) {QD k A : Nat} (hQ : D.QueryCostAtMost MultiQuery.callCost QD)
    (hk : D.QueryCostAtMost MultiQuery.proveCost k) (hA : ∀ i, (P i).attemptCalls ≤ A) :
    Pr (multiReal P S n D) (· = true) - Pr (multiSim P n D) (· = true) ≤ zkMultiBound QD k n A ∧
      Pr (multiSim P n D) (· = true) - Pr (multiReal P S n D) (· = true) ≤ zkMultiBound QD k n A := by
  have hcalls := multiEnv_cost P S n EnvQuery.callCost MultiQuery.callCost (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun i h ↦ triesH_cost (P i) (S i) _ (fun h ↦ Free.queryCostAtMost_mono (attempt_calls (P i) (S i) h) (hA i))
      n h) D QD k 0 hQ hk
  have hcommits := multiEnv_cost P S n EnvQuery.commitCost (fun _ ↦ 0) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun i h ↦ triesH_cost (P i) (S i) _ (attempt_commits (P i) (S i)) n h) D 0 k 0 (queryCostAtMost_zero D) hk
  have h1 := envZeroKnowledge _ _ _ hcalls (by rwa [zero_add] at hcommits)
  have h2 := (multi_ideal_close P S n (ε := 1 / 2 ^ 192) (by norm_num)
    (fun i ↦ attempt_close (P i) (S i) (FsSecret.valid_of_accepts (hS i))) D k hk 0 SimWorld.start [] rfl).pr
    (fun r ↦ r.1 = true)
  have e1 : idealEnv (multiEnv P S n D 0) = (fun r ↦ (r.1, r.2.1)) <$>
      ((multiEnv P S n D 0).interp idealAnswer).run (SimWorld.start, []) >>= fun r ↦ pure r.1 := by
    simp only [idealEnv, StateT.run'_eq, bind_pure_comp, Functor.map_map]
  have e2 : multiSim P n D = (D.interp (multiAnswer P n)).run SimWorld.start >>= fun r ↦ pure r.1 := by
    simp only [multiSim, StateT.run'_eq, bind_pure_comp]
  have p1 : ∀ c : Coins (Bool × SimWorld), Pr (c >>= fun r ↦ pure r.1) (· = true) = Pr c fun r ↦ r.1 = true := by
    intro c
    rw [Pr_eq_exp, Pr_eq_exp, Exp_bind]
    rfl
  rw [e1, p1] at h1
  rw [e2, p1]
  have e3 : envZeroKnowledgeBound (QD + k * (n * A)) (k * (n * 2)) + k * (n * (1 / 2 ^ 192)) =
      zkMultiBound QD k n A := by
    rw [zkMultiBound, ← envBound_eq, show k * (n * 2) = k * n * 2 by ring]
    push_cast
    ring
  rw [← e3]
  unfold multiReal
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end ZkMode

end
