module

public import LeanVM.ZkMode.Hybrid
public import LeanVM.ZkMode.Extracted.Walk

/-!
# The witness: an accepting plain walk

* `pull_eval`: the pull-back keeps `Σ_{i<m} w_i v_i + Σ_v k(v) V(v) + c` when each node's value is its
  operands' (`Node.evalAt`). So a node's affine form (`affOf`) evaluates to its value at its
  variables' values (`affOf_node_eval`).
* `PInv`: the prover's record (`Rec.run` with keys `k`, hidden `j` sent as `x_j + k_j`) keeps each
  node's value its operands', each hidden variable's node `x_i + k_i`, each auxiliary one at its place.
* `record_holds`: if the plain walk (`Rec.prun`) accepts `x`, every row of that record holds at the
  variables' values as affine forms: `Rec.rows_hold` and `affOf_node_eval`.
* `FsSecret.Accepts`: at every walk and reads of the walk stage, the walk's record is that of a
  program the plain walk accepts on the hidden values read, the auxiliary values the recorder's.
  `FsSecret.valid_of_accepts`: it gives `FsSecret.Valid`; `zeroKnowledge_holds` assumes it.
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM.Parameters Finset Extracted LeanPcs.Zk

/-! ## The pull-back evaluates the nodes -/

/-- Node `n`'s operands are below `i`. -/
def Rec.Node.RefsBelow (i : Nat) : Rec.Node → Prop
  | .var _ _ => True
  | .lin _ a b => a.1 < i ∧ ∀ b' ∈ b, b'.1 < i

/-- A node's value from its operands' `val` and its variable's `V`. -/
def Rec.Node.evalAt (val : Nat → E) (V : Rec.Var → E) : Rec.Node → E
  | .var v c => c + V v
  | .lin c a b => c + val a.1 * a.2 + (b.map fun b ↦ val b.1 * b.2).getD 0

theorem sum_bump (w val : Nat → E) (x : E) (a : Nat × E) {m : Nat} (ha : a.1 < m) :
    ∑ i ∈ range m, Rec.bump w x a i * val i = ∑ i ∈ range m, w i * val i + x * a.2 * val a.1 := by
  simp only [bump_apply, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range, ha,
    ite_true]

/-- **The pull-back invariant.** -/
theorem pull_eval {nodes : List Rec.Node} {val : Nat → E} {V : Rec.Var → E} {H A : Nat}
    (hc : ∀ n nd, nodes[n]? = some nd → nd.RefsBelow n ∧ val n = nd.evalAt val V)
    (hr : ∀ (n : Nat) v c, nodes[n]? = some (Rec.Node.var v c) → InRange H A v) :
    ∀ m, m ≤ nodes.length → ∀ st : PState, ∑ i ∈ range m, st.1 i * val i + phi H A V st.2.1 + st.2.2 =
      phi H A V (Rec.pull nodes m st).2.1 + (Rec.pull nodes m st).2.2 := by
  intro m
  induction m with
  | zero => intros; simp [Rec.pull]
  | succ m ih =>
    intro hm st
    rw [pull_succ, ← ih (by omega)]
    rcases st with ⟨w, k, c⟩
    obtain ⟨nd, hnd⟩ : ∃ nd, nodes[m]? = some nd := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hb, hv⟩ := hc m nd hnd
    simp only [pstep, hnd, sum_range_succ]
    rcases nd with ⟨v, c'⟩ | ⟨c', a, _ | b⟩
    · rw [phi_update (hr m v c' hnd), hv]; simp only [Rec.Node.evalAt]; ring
    · simp only [Rec.Node.RefsBelow] at hb
      simp only [Option.map_none, Option.getD_none]
      rw [sum_bump _ _ _ _ hb.1, hv]; simp only [Rec.Node.evalAt, Option.map_none, Option.getD_none]; ring
    · simp only [Rec.Node.RefsBelow] at hb
      simp only [Option.map_some, Option.getD_some]
      rw [sum_bump _ _ _ _ (hb.2 b rfl), sum_bump _ _ _ _ hb.1, hv]
      simp only [Rec.Node.evalAt, Option.map_some, Option.getD_some]; ring

theorem skel_zeroVar (nd : Rec.Node) : (zeroVar nd).skel = nd.skel := by
  cases nd <;> rfl

/-- **A node's affine form evaluates to its value**, at its variables' values `V`. -/
theorem affOf_node_eval {nodes : List Rec.Node} {val : Nat → E} {V : Rec.Var → E} {H A p : Nat}
    (hp : p = H + A) (hc : ∀ n nd, nodes[n]? = some nd → nd.RefsBelow n ∧ val n = (zeroVar nd).evalAt val V)
    (hr : ∀ (n : Nat) v c, nodes[n]? = some (Rec.Node.var v c) → InRange H A v) {j : Nat} (hj : j < nodes.length) :
    (affOf nodes H p (.node j)).eval (fun i ↦ V (varOf H i)) = val j := by
  have hc' : ∀ n nd, (nodes.map zeroVar)[n]? = some nd → nd.RefsBelow n ∧ val n = nd.evalAt val V := by
    intro n nd h
    simp only [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨nd', h', rfl⟩ := h
    obtain ⟨hb, hv⟩ := hc n nd' h'
    exact ⟨by cases nd' <;> exact hb, hv⟩
  have hr' : ∀ (n : Nat) v c, (nodes.map zeroVar)[n]? = some (Rec.Node.var v c) → InRange H A v := by
    intro n v c h
    simp only [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨nd', h', e⟩ := h
    cases nd' with
    | var v' c' => simp only [zeroVar, Rec.Node.var.injEq] at e; exact e.1 ▸ hr n v' c' h'
    | lin => simp [zeroVar] at e
  have e := pull_eval hc' hr' nodes.length (by simp) (Extracted.unit j)
  have hk : (Rec.pull nodes nodes.length (Extracted.unit j)).2.1 = (Rec.pull (nodes.map zeroVar) nodes.length (Extracted.unit j)).2.1 := by
    have e1 := congrArg Prod.snd (Rec.pull_keys nodes nodes.length (Pi.single j 1) 0 0)
    have e2 := congrArg Prod.snd (Rec.pull_keys (nodes.map zeroVar) nodes.length (Pi.single j 1) 0 0)
    simp only [List.map_map] at e1 e2
    rw [show Rec.Node.skel ∘ zeroVar = Rec.Node.skel from funext skel_zeroVar] at e2
    exact e1.trans e2.symm
  simp only [Extracted.unit, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, hj, ite_true,
    phi, Pi.zero_apply, mul_zero, sum_const_zero, add_zero] at e
  simp only [affOf, Affine.eval, Extracted.unit, Fin.sum_univ_eq_sum_range (fun i ↦ (Rec.pull nodes nodes.length
    (Pi.single j 1, 0, 0)).2.1 (varOf H i) * V (varOf H i)), hp]
  simp only [Extracted.unit] at hk
  rw [e, hk, add_comm]
  congr 1
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

/-! ## The prover's record -/

/-- **The prover's record**: each node's value is its operands', each hidden variable's node is sent
`x_i + k_i`, each auxiliary variable's node is at its place. -/
structure PInv (x : Nat → E) (k : Rec.Keys) (r : Rec.Recorder) : Prop where
  coh : ∀ n nd, r.nodes[n]? = some nd → nd.RefsBelow n ∧ r.values.getD n 0 = r.nodeValue k nd
  hid : ∀ (n : Nat) i c, r.nodes[n]? = some (Rec.Node.var (.hidden i) c) → c = x i + k.hidden i ∧ i < r.hidden
  aux : ∀ (n : Nat) j c, r.nodes[n]? = some (Rec.Node.var (.aux j) c) → j < r.aux.length ∧ auxPos r.aux j = n

theorem nodeValue_app {r : Rec.Recorder} (l : List E) (k : Rec.Keys) {nd : Rec.Node} {n : Nat}
    (hb : nd.RefsBelow n) (hn : n ≤ r.values.length) :
    ({ r with values := r.values ++ l } : Rec.Recorder).nodeValue k nd = r.nodeValue k nd := by
  have g : ∀ i, i < r.values.length → (r.values ++ l).getD i 0 = r.values.getD i 0 := fun i hi ↦ by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  rcases nd with ⟨v, c⟩ | ⟨c, a, _ | b⟩
  · rfl
  · simp only [Rec.Recorder.nodeValue, Option.map_none, Option.getD_none,
      g a.1 (by simp only [Rec.Node.RefsBelow] at hb; omega)]
  · simp only [Rec.Node.RefsBelow] at hb
    simp only [Rec.Recorder.nodeValue, Option.map_some, Option.getD_some, g a.1 (by omega),
      g b.1 (by have := hb.2 b rfl; omega)]

theorem push_eq {k : Rec.Keys} {r : Rec.Recorder} (hg : r.Good k) (nd : Rec.Node) :
    (r.push nd).2 = { r with nodes := r.nodes ++ [nd], values := r.values ++ [r.nodeValue k nd] } := by
  simp [Rec.Recorder.push, hg.keys]

/-- A pushed node keeps the values its operands'. -/
theorem push_coh {k : Rec.Keys} {r : Rec.Recorder} (hg : r.Good k)
    (hc : ∀ n nd, r.nodes[n]? = some nd → nd.RefsBelow n ∧ r.values.getD n 0 = r.nodeValue k nd)
    {nd : Rec.Node} (hb : nd.RefsBelow r.nodes.length) :
    ∀ n nd', (r.nodes ++ [nd])[n]? = some nd' →
      nd'.RefsBelow n ∧ (r.values ++ [r.nodeValue k nd]).getD n 0 =
        ({ r with values := r.values ++ [r.nodeValue k nd] } : Rec.Recorder).nodeValue k nd' := by
  intro n nd' h
  rw [getElem?_snoc] at h
  split_ifs at h with h1 h2
  · obtain ⟨hb', hv⟩ := hc n nd' h
    refine ⟨hb', ?_⟩
    rw [nodeValue_app _ k hb' (by rw [hg.len]; omega), ← hv]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show n < r.values.length by rw [hg.len]; exact h1)]
  · simp only [Option.some.injEq] at h; subst h h2
    refine ⟨hb, ?_⟩
    rw [nodeValue_app _ k hb (by rw [hg.len])]
    simp [List.getD_eq_getElem?_getD, ← hg.len]

theorem PInv.push {x : Nat → E} {k : Rec.Keys} {r : Rec.Recorder} (hg : r.Good k) (h : PInv x k r)
    {nd : Rec.Node} (hb : nd.RefsBelow r.nodes.length) (hv : ∀ v c, nd ≠ .var v c) : PInv x k (r.push nd).2 := by
  rw [push_eq hg]
  refine ⟨push_coh hg h.coh hb, fun n i c hn ↦ ?_, fun n j c hn ↦ ?_⟩
  · rw [getElem?_snoc] at hn
    split_ifs at hn
    · exact h.hid n i c hn
    · exact absurd (Option.some.inj hn) (hv _ _)
  · rw [getElem?_snoc] at hn
    split_ifs at hn
    · exact h.aux n j c hn
    · exact absurd (Option.some.inj hn) (hv _ _)

theorem PInv.read {x : Nat → E} {k : Rec.Keys} {r : Rec.Recorder} (hg : r.Good k) (h : PInv x k r) :
    PInv x k (r.read (x r.hidden + k.hidden r.hidden)).2 := by
  simp only [Rec.Recorder.read, push_eq hg]
  refine ⟨push_coh hg h.coh trivial, fun n i c hn ↦ ?_, fun n j c hn ↦ ?_⟩
  · simp only [getElem?_snoc] at hn
    split_ifs at hn
    · exact ⟨(h.hid n i c hn).1, by have := (h.hid n i c hn).2; simp only; omega⟩
    · simp only [Option.some.injEq, Rec.Node.var.injEq, Rec.Var.hidden.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn; simp
  · simp only [getElem?_snoc] at hn
    split_ifs at hn
    · exact h.aux n j c hn
    · simp at hn

theorem PInv.newAux {x : Nat → E} {k : Rec.Keys} {r : Rec.Recorder} (hg : r.Good k) (h : PInv x k r)
    (kind : Rec.AuxKind) (value : E) : PInv x k (r.newAux kind value).2 := by
  simp only [Rec.Recorder.newAux_eq hg, push_eq hg]
  refine ⟨push_coh hg h.coh trivial, fun n i c hn ↦ ?_, fun n j c hn ↦ ?_⟩
  · simp only [getElem?_snoc] at hn
    split_ifs at hn
    · exact h.hid n i c hn
    · simp at hn
  · simp only [getElem?_snoc] at hn
    split_ifs at hn with h1 h2
    · obtain ⟨hj, hp⟩ := h.aux n j c hn
      exact ⟨by simp; omega, by rw [auxPos_snoc _ hj, hp]⟩
    · simp only [Option.some.injEq, Rec.Node.var.injEq, Rec.Var.aux.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      exact ⟨by simp, by simp [auxPos, List.getD_eq_getElem?_getD, h2]⟩

theorem below_refs {k : Rec.Keys} {r : Rec.Recorder} (hg : r.Good k) {n : Nat}
    (h : (Rec.Sym.node n).Below r.values.length) : n < r.nodes.length := by
  rw [← hg.len]; exact h

theorem PInv.add {x : Nat → E} {k : Rec.Keys} {r : Rec.Recorder} (hg : r.Good k) (h : PInv x k r)
    {a b : Rec.Sym} (ha : a.Below r.values.length) (hb : b.Below r.values.length) : PInv x k (r.add a b).2 := by
  cases a <;> cases b <;> simp only [Rec.Recorder.add]
  · exact h
  · exact h.push hg ⟨below_refs hg hb, by simp⟩ (by intro _ _ e; cases e)
  · exact h.push hg ⟨below_refs hg ha, by simp⟩ (by intro _ _ e; cases e)
  · exact h.push hg ⟨below_refs hg ha, by simpa using below_refs hg hb⟩ (by intro _ _ e; cases e)

theorem PInv.smul {x : Nat → E} {k : Rec.Keys} {r : Rec.Recorder} (hg : r.Good k) (h : PInv x k r)
    {a : Rec.Sym} (ha : a.Below r.values.length) (e : E) : PInv x k (r.smul a e).2 := by
  cases a <;> simp only [Rec.Recorder.smul]
  · exact h
  · exact h.push hg ⟨below_refs hg ha, by simp⟩ (by intro _ _ e; cases e)

theorem PInv.mul {x : Nat → E} {k : Rec.Keys} {r : Rec.Recorder} (hg : r.Good k) (h : PInv x k r)
    {a b : Rec.Sym} (ha : a.Below r.values.length) (hb : b.Below r.values.length) : PInv x k (r.mul a b).2 := by
  rcases a with _ | i <;> rcases b with _ | j <;> simp only [Rec.Recorder.mul]
  · exact h.smul hg hb _
  · exact h.smul hg hb _
  · exact h.smul hg ha _
  · have := h.newAux hg .product (r.valueOf (.node i) * r.valueOf (.node j))
    exact ⟨this.coh, this.hid, this.aux⟩

theorem PInv.step {x : Nat → E} {k : Rec.Keys} {r : Rec.Recorder} {env : List Rec.Sym} {penv : List E}
    (hI : Rec.Inv k r env penv) (h : PInv x k r) (i : Rec.Instr)
    {y : List Rec.Sym × Rec.Recorder} (hy : Rec.step (fun j ↦ x j + k.hidden j) env r i = some y) :
    PInv x k y.2 := by
  have hg := hI.good
  cases i with
  | read => simp only [Rec.step, Option.some.injEq] at hy; subst hy; exact h.read hg
  | add a b => simp only [Rec.step, Option.some.injEq] at hy; subst hy; exact h.add hg (hI.res_below a) (hI.res_below b)
  | smul a e => simp only [Rec.step, Option.some.injEq] at hy; subst hy; exact h.smul hg (hI.res_below a) e
  | mul a b => simp only [Rec.step, Option.some.injEq] at hy; subst hy; exact h.mul hg (hI.res_below a) (hI.res_below b)
  | requireEq a b =>
    simp only [Rec.step, Option.map_eq_some_iff] at hy
    obtain ⟨r', hr', rfl⟩ := hy
    have hu := hI.res_below a; have hv := hI.res_below b
    revert hr' hu hv; generalize a.res env = u; generalize b.res env = v; intro hr' hu hv
    cases u <;> cases v
    · simp only [Rec.Recorder.requireEq, Rec.Recorder.check, Option.ite_none_right_eq_some,
        Option.some.injEq] at hr'
      obtain ⟨-, rfl⟩ := hr'; exact h
    all_goals
      simp only [Rec.Recorder.requireEq, Option.some.injEq] at hr'
      subst hr'
      have := h.add hg hu hv
      exact ⟨this.coh, this.hid, this.aux⟩
  | requireNonzero a =>
    simp only [Rec.step, Option.map_eq_some_iff] at hy
    obtain ⟨r', hr', rfl⟩ := hy
    have hu := hI.res_below a
    revert hr' hu; generalize a.res env = u; intro hr' hu
    cases u with
    | const c =>
      simp only [Rec.Recorder.requireNonzero, Rec.Recorder.check, Option.ite_none_right_eq_some,
        Option.some.injEq] at hr'
      obtain ⟨-, rfl⟩ := hr'; exact h
    | node n =>
      simp only [Rec.Recorder.requireNonzero, Option.some.injEq] at hr'
      subst hr'
      have := h.newAux hg .inverse (r.valueOf (.node n))⁻¹
      exact ⟨this.coh, this.hid, this.aux⟩

/-- **An accepted walk keeps the prover's record.** -/
theorem pinv_run (x : Nat → E) (k : Rec.Keys) :
    ∀ (p : List Rec.Instr) {env : List Rec.Sym} {r : Rec.Recorder} {penv : List E} {h : Nat}
      {y : List Rec.Sym × Rec.Recorder} {py : List E × Nat}, Rec.Inv k r env penv → PInv x k r → r.hidden = h →
      Rec.run (fun j ↦ x j + k.hidden j) env r p = some y → Rec.prun x penv h p = some py → PInv x k y.2
  | [], _, _, _, _, _, _, _, hP, _, hy, _ => by
    simp only [Rec.run, Option.some.injEq] at hy; subst hy; exact hP
  | i :: is, _, _, _, _, _, _, hI, hP, hh, hy, hp => by
    simp only [Rec.run, Option.bind_eq_some_iff] at hy; simp only [Rec.prun, Option.bind_eq_some_iff] at hp
    obtain ⟨y₁, hy₁, hy⟩ := hy
    obtain ⟨p₁, hp₁, hp⟩ := hp
    obtain ⟨hI', hh'⟩ := Rec.step_inv x hI hh i hy₁ hp₁
    exact pinv_run x k is hI' (hP.step hI i hy₁) hh' hy hp

/-- The variables' values in the prover's record: hidden `i` is `x_i`, auxiliary `j` its node's. -/
def varVal (x : Nat → E) (r : Rec.Recorder) : Rec.Var → E
  | .hidden i => x i
  | .aux j => r.values.getD (auxPos r.aux j) 0

/-- **Lemma Rec, validity, as affine forms**: if the plain walk of a program accepts `x`, every row
of the prover's record holds at the variables' values as affine forms in the `H + A` padded
scalars (`affOf`, what the outer proof weighs). -/
theorem record_holds (x : Nat → E) (k : Rec.Keys) (p : List Rec.Instr) {y : List Rec.Sym × Rec.Recorder}
    {py : List E × Nat} (hy : Rec.run (fun j ↦ x j + k.hidden j) [] (Rec.Recorder.start k) p = some y)
    (hp : Rec.prun x [] 0 p = some py) {P : Nat} (hP : P = y.2.hidden + y.2.aux.length) :
    ∀ t ∈ y.2.rows, (affOf y.2.nodes y.2.hidden P t.1).eval (fun i ↦ varVal x y.2 (varOf y.2.hidden i)) *
        (affOf y.2.nodes y.2.hidden P t.2.1).eval (fun i ↦ varVal x y.2 (varOf y.2.hidden i)) =
      (affOf y.2.nodes y.2.hidden P t.2.2).eval (fun i ↦ varVal x y.2 (varOf y.2.hidden i)) := by
  have := instCharPE
  have h0 : Rec.Inv k (Rec.Recorder.start k) [] [] :=
    ⟨⟨rfl, rfl, rfl, fun _ h ↦ by simp [Rec.Recorder.start] at h⟩, by simp, rfl⟩
  have hI := Rec.run_inv x k p h0 rfl hy hp
  have hP' := pinv_run x k p h0 ⟨fun _ _ h ↦ by simp [Rec.Recorder.start] at h,
    fun _ _ _ h ↦ by simp [Rec.Recorder.start] at h, fun _ _ _ h ↦ by simp [Rec.Recorder.start] at h⟩ rfl hy hp
  have hg := hI.good
  have side : ∀ s : Rec.Sym, s.Below y.2.values.length →
      (affOf y.2.nodes y.2.hidden P s).eval (fun i ↦ varVal x y.2 (varOf y.2.hidden i)) = y.2.valueOf s := by
    intro s hs
    cases s with
    | const v => simp [affOf, Affine.eval, Rec.Recorder.valueOf]
    | node j =>
      refine affOf_node_eval (val := fun n ↦ y.2.values.getD n 0) (V := varVal x y.2) hP (fun n nd hn ↦ ?_) (fun n v c hn ↦ ?_) (below_refs hg hs)
      · obtain ⟨hb, hv⟩ := hP'.coh n nd hn
        refine ⟨hb, hv.trans ?_⟩
        rcases nd with ⟨_ | j', c⟩ | _
        · obtain ⟨rfl, -⟩ := hP'.hid n _ c hn
          simp only [Rec.Recorder.nodeValue, Rec.Keys.of, zeroVar, Rec.Node.evalAt, varVal, zero_add]
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · obtain ⟨-, hpos⟩ := hP'.aux n j' c hn
          simp only [zeroVar, Rec.Node.evalAt, varVal, zero_add, hpos, ← hv]
        · rfl
      · rcases v with i | j'
        · exact (hP'.hid n i c hn).2
        · exact (hP'.aux n j' c hn).1
  intro t ht
  obtain ⟨h1, h2, h3, h4⟩ := hg.rows t ht
  rw [side _ h1, side _ h2, side _ h3, h4]

/-! ## The witness's validity from an accepting walk -/

/-- The hidden values read, in order. -/
def FsSecret.hiddenOf {C : Type} (s : FsSecret C) (mS : Fin 16 → K) (log : List (C × E)) (i : Nat) : E :=
  (log.map fun c ↦ s.hidden mS c.1).getD i 0

/-- **The witness is an accepting leanVM execution**: at every walk and reads the statement's walk
stage can produce and every stack mask, the walk's record is the prover's record (`Rec.run`, any
keys `k`) of a program whose plain walk (`Rec.prun`) accepts the hidden values read, as affine forms
in the padded scalars (`affOf`): the hidden ones read, then the auxiliary ones, which are the
witness's (`s.aux`, the products and inverses the walk computes). -/
def FsSecret.Accepts (p : Proto) (s : FsSecret p.Ctx) : Prop :=
  ∀ cS, ((p.walk cS).logged).Returns fun x ↦ ∀ mS, ∃ (prog : List Rec.Instr) (k : Rec.Keys)
    (y : List Rec.Sym × Rec.Recorder) (py : List E × Nat),
    Rec.prun (s.hiddenOf mS x.2) [] 0 prog = some py ∧
    Rec.run (fun j ↦ s.hiddenOf mS x.2 j + k.hidden j) [] (Rec.Recorder.start k) prog = some y ∧
    y.2.hidden = x.2.length ∧ x.1.padded = y.2.hidden + y.2.aux.length ∧ x.1.rows = y.2.rows.length ∧
    s.aux mS x.1 (x.2.map Prod.fst) = (List.range y.2.aux.length).map (fun j ↦ y.2.values.getD (auxPos y.2.aux j) 0) ∧
    x.1.record = fun r i ↦ affOf y.2.nodes y.2.hidden x.1.padded (sideAt (y.2.rows.getD r.val default) i.val)

/-- **`FsSecret.Valid` from an accepting walk.** -/
theorem FsSecret.valid_of_accepts {p : Proto} {s : FsSecret p.Ctx} (h : s.Accepts p) : s.Valid p := by
  intro cS
  unfold FsSecret.Accepts at h
  refine (h cS).imp fun x hx mS ↦ ?_
  obtain ⟨prog, k, y, py, hp, hy, hH, hpad, hrows, haux, hrec⟩ := hx mS
  have hv : s.vals mS x.1 x.2 = fun (i : Fin x.1.padded) ↦ varVal (s.hiddenOf mS x.2) y.2 (varOf y.2.hidden i) := by
    funext i
    have hi := i.isLt
    simp only [FsSecret.vals, haux, varOf]
    split_ifs with h1
    · simp only [varVal, FsSecret.hiddenOf, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show i.val < (x.2.map fun c ↦ s.hidden mS c.1).length by simp; omega)]
    · simp only [varVal, List.getD_eq_getElem?_getD, List.getElem?_append_right
        (show (x.2.map fun c ↦ s.hidden mS c.1).length ≤ i.val by simp; omega), List.length_map,
        List.getElem?_map, List.getElem?_range (show i.val - x.2.length < y.2.aux.length by omega),
        Option.map_some, Option.getD_some, hH]
  intro r
  rw [hv, hrec]
  dsimp only
  have hall := record_holds _ k prog hy hp hpad
  have hr : r.val < y.2.rows.length := hrows ▸ r.isLt
  rw [List.getD_eq_getElem _ _ hr]
  exact hall _ (List.getElem_mem hr)

/-- **zk-mode proofs are zero knowledge** (`zeroKnowledge_holds_of_valid`) for a witness that is
an accepting leanVM execution (`FsSecret.Accepts`). -/
theorem zeroKnowledge_holds (p : Proto) (s : FsSecret p.Ctx) (hv : s.Accepts p) (D : Option FsView → Rpm.Comp Bool)
    (n : Nat) {QD : Nat} (hD : ∀ v, (D v).QueryCostAtMost Rpm.permutationCallCost QD) :
    Pr (Rpm.run (realEnv (zkReal p s D n))) (· = true) - Pr (zkSim p D n) (· = true) ≤
        zkModeBound (n * p.attemptCalls + QD) n ∧
      Pr (zkSim p D n) (· = true) - Pr (Rpm.run (realEnv (zkReal p s D n))) (· = true) ≤
        zkModeBound (n * p.attemptCalls + QD) n :=
  zeroKnowledge_holds_of_valid p s (FsSecret.valid_of_accepts hv) D n hD

end ZkMode

end
