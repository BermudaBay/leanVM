module

public import LeanVM.ZkMode.Extracted.Verify

/-!
# The whole walk: the key nodes carry the sent values (`SentBy`)

The verifier's walk (`Rec.run`, keys absent) keeps `WalkInv`: a hidden variable's node has the
sent value `sH i` as its constant, the `j`-th auxiliary value's node sits at `aux[j].1` with
constant `0` (`walkInv_run`). `read_aux` then sets each auxiliary node to the next sent value
(`readAux`; the positions are distinct, each holding its own variable), so the read record has
`SentBy` with `sentVar sH sent` (`sentBy_of_walkInv`), the hypothesis `outer_verify_refines` asks
(`outer_verify_walk`).
-/

@[expose] public section

namespace ZkMode.Extracted

open Aeneas Aeneas.Std Result LeanVM.Parameters verifier

/-- Where the `j`-th auxiliary value's node is. -/
abbrev auxPos (aux : List (Nat × Rec.AuxKind)) (j : Nat) : Nat := (aux.getD j (0, .product)).1

/-- The sent values by variable: hidden `i` the walk's, auxiliary `j` the `j`-th read after it. -/
def sentVar (sH : Nat → E) (sA : List E) : Rec.Var → E
  | .hidden i => sH i
  | .aux j => sA.getD j 0

/-- **The walk's invariant**, keys absent. -/
structure WalkInv (sH : Nat → E) (r : Rec.Recorder) : Prop where
  keys : r.keys = none
  hid : ∀ (n i : Nat) (c : E), r.nodes[n]? = some (Rec.Node.var (.hidden i) c) → c = sH i ∧ i < r.hidden
  aux : ∀ (n j : Nat) (c : E), r.nodes[n]? = some (Rec.Node.var (.aux j) c) → c = 0 ∧ j < r.aux.length ∧ auxPos r.aux j = n
  auxAt : ∀ j : Nat, j < r.aux.length → r.nodes[auxPos r.aux j]? = some (Rec.Node.var (.aux j) 0)

theorem WalkInv.congr {sH : Nat → E} {r r' : Rec.Recorder} (h : WalkInv sH r) (hn : r'.nodes = r.nodes)
    (ha : r'.aux = r.aux) (hh : r'.hidden = r.hidden) (hk : r'.keys = r.keys) : WalkInv sH r' :=
  ⟨hk.trans h.keys, fun n i c hc ↦ hh ▸ h.hid n i c (hn ▸ hc),
    fun n j c hc ↦ ha ▸ h.aux n j c (hn ▸ hc), fun j hj ↦ hn ▸ ha ▸ h.auxAt j (ha ▸ hj)⟩

theorem getElem?_snoc {α : Type} (l : List α) (x : α) (n : Nat) :
    (l ++ [x])[n]? = if n < l.length then l[n]? else if n = l.length then some x else none := by
  split_ifs with h1 h2
  · exact List.getElem?_append_left h1
  · subst h2; simp
  · rw [List.getElem?_eq_none]; simp; omega

theorem lt_of_getElem? {α : Type} {l : List α} {n : Nat} {x : α} (h : l[n]? = some x) : n < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem push_none {r : Rec.Recorder} (hk : r.keys = none) (n : Rec.Node) :
    r.push n = (.node r.nodes.length, { r with nodes := r.nodes ++ [n] }) := by
  simp [Rec.Recorder.push, hk]

/-- A pushed node that is not a variable keeps the invariant. -/
theorem push_inv {sH : Nat → E} {r : Rec.Recorder} (h : WalkInv sH r) {n : Rec.Node}
    (hn : ∀ v c, n ≠ .var v c) : WalkInv sH (r.push n).2 := by
  rw [push_none h.keys]
  refine ⟨h.keys, fun m i c hc ↦ ?_, fun m j c hc ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [getElem?_snoc] at hc
    split_ifs at hc
    · exact h.hid m i c hc
    · exact absurd (Option.some.inj hc) (hn _ _)
  · simp only [getElem?_snoc] at hc
    split_ifs at hc
    · exact h.aux m j c hc
    · exact absurd (Option.some.inj hc) (hn _ _)
  · have e := h.auxAt j hj
    simp only [getElem?_snoc, lt_of_getElem? e, ite_true]; exact e

theorem read_inv {sH : Nat → E} {r : Rec.Recorder} (h : WalkInv sH r) :
    WalkInv sH (r.read (sH r.hidden)).2 := by
  simp only [Rec.Recorder.read, push_none h.keys]
  refine ⟨h.keys, fun m i c hc ↦ ?_, fun m j c hc ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [getElem?_snoc] at hc
    split_ifs at hc
    · exact ⟨(h.hid m i c hc).1, by have := (h.hid m i c hc).2; simp only; omega⟩
    · simp only [Option.some.injEq, Rec.Node.var.injEq, Rec.Var.hidden.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc; simp
  · simp only [getElem?_snoc] at hc
    split_ifs at hc
    · exact h.aux m j c hc
    · simp at hc
  · have e := h.auxAt j hj
    simp only [getElem?_snoc, lt_of_getElem? e, ite_true]; exact e

theorem auxPos_snoc {aux : List (Nat × Rec.AuxKind)} {j : Nat} (a : Nat × Rec.AuxKind) (hj : j < aux.length) :
    auxPos (aux ++ [a]) j = auxPos aux j := by
  simp [auxPos, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem newAux_inv {sH : Nat → E} {r : Rec.Recorder} (h : WalkInv sH r) (kind : Rec.AuxKind) (value : E) :
    WalkInv sH (r.newAux kind value).2 := by
  simp only [Rec.Recorder.newAux, h.keys, push_none h.keys]
  refine ⟨rfl, fun m i c hc ↦ ?_, fun m j c hc ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [getElem?_snoc] at hc
    split_ifs at hc
    · exact h.hid m i c hc
    · simp at hc
  · simp only [getElem?_snoc] at hc
    split_ifs at hc with h1 h2
    · obtain ⟨hc0, hj, hp⟩ := h.aux m j c hc
      exact ⟨hc0, by simp; omega, by rw [auxPos_snoc _ hj, hp]⟩
    · simp only [Option.some.injEq, Rec.Node.var.injEq, Rec.Var.aux.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      refine ⟨rfl, by simp, ?_⟩
      simp [auxPos, List.getD_eq_getElem?_getD, h2]
  · simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · have e := h.auxAt j hj
      simp only [auxPos_snoc _ hj, getElem?_snoc, lt_of_getElem? e, ite_true]; exact e
    · simp [auxPos, List.getD_eq_getElem?_getD]

theorem add_inv {sH : Nat → E} {r : Rec.Recorder} (h : WalkInv sH r) (u v : Rec.Sym) :
    WalkInv sH (r.add u v).2 := by
  cases u <;> cases v <;> simp only [Rec.Recorder.add]
  · exact h
  all_goals exact push_inv h (by intro _ _ e; cases e)

theorem smul_inv {sH : Nat → E} {r : Rec.Recorder} (h : WalkInv sH r) (u : Rec.Sym) (e : E) :
    WalkInv sH (r.smul u e).2 := by
  cases u <;> simp only [Rec.Recorder.smul]
  · exact h
  · exact push_inv h (by intro _ _ e; cases e)

theorem mul_inv {sH : Nat → E} {r : Rec.Recorder} (h : WalkInv sH r) (u v : Rec.Sym) :
    WalkInv sH (r.mul u v).2 := by
  cases u <;> cases v <;> simp only [Rec.Recorder.mul]
  · exact smul_inv h _ _
  · exact smul_inv h _ _
  · exact smul_inv h _ _
  · exact (newAux_inv h _ _).congr rfl rfl rfl rfl

theorem check_inv {sH : Nat → E} {r r' : Rec.Recorder} (h : WalkInv sH r) {ok : Bool}
    (hc : r.check ok = some r') : WalkInv sH r' := by
  unfold Rec.Recorder.check at hc
  split_ifs at hc
  simp only [Option.some.injEq] at hc; exact hc ▸ h

theorem step_inv {sH : Nat → E} {env env' : List Rec.Sym} {r r' : Rec.Recorder} (h : WalkInv sH r)
    {i : Rec.Instr} (hs : Rec.step sH env r i = some (env', r')) : WalkInv sH r' := by
  cases i <;> simp only [Rec.step, Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff] at hs
  · exact hs.2 ▸ read_inv h
  · exact hs.2 ▸ add_inv h _ _
  · exact hs.2 ▸ smul_inv h _ _
  · exact hs.2 ▸ mul_inv h _ _
  · obtain ⟨r1, h1, ⟨-, rfl⟩⟩ := hs
    revert h1; unfold Rec.Recorder.requireEq; split
    · exact check_inv h
    · intro h1; simp only [Option.some.injEq] at h1; subst h1
      exact (add_inv h _ _).congr rfl rfl rfl rfl
  · obtain ⟨r1, h1, ⟨-, rfl⟩⟩ := hs
    revert h1; unfold Rec.Recorder.requireNonzero; split
    · exact check_inv h
    · intro h1; simp only [Option.some.injEq] at h1; subst h1
      exact (newAux_inv h _ _).congr rfl rfl rfl rfl

/-- **The walk keeps the invariant.** -/
theorem walkInv_run (sH : Nat → E) :
    ∀ (p : List Rec.Instr) (env : List Rec.Sym) (r : Rec.Recorder) {env' : List Rec.Sym} {r' : Rec.Recorder},
      WalkInv sH r → Rec.run sH env r p = some (env', r') → WalkInv sH r'
  | [], _, _, _, _, h, hr => by simp only [Rec.run, Option.some.injEq, Prod.mk.injEq] at hr; exact hr.2 ▸ h
  | i :: p, env, r, _, _, h, hr => by
    simp only [Rec.run, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨env1, r1⟩, h1, h2⟩ := hr
    exact walkInv_run sH p env1 r1 (step_inv h h1) h2

/-! ## `read_aux` -/

/-- `read_aux`'s progress: the first `t` auxiliary nodes carry their sent values, the rest `0`. -/
structure ReadInv (sH : Nat → E) (sA : List E) (aux : List (Nat × Rec.AuxKind)) (H A t : Nat)
    (nodes : List Rec.Node) : Prop where
  hid : ∀ (n i : Nat) (c : E), nodes[n]? = some (Rec.Node.var (.hidden i) c) → c = sH i ∧ i < H
  auxv : ∀ (n j : Nat) (c : E), nodes[n]? = some (Rec.Node.var (.aux j) c) →
    j < A ∧ auxPos aux j = n ∧ c = if j < t then sA.getD j 0 else 0
  pending : ∀ j : Nat, t ≤ j → j < A → ∃ c, nodes[auxPos aux j]? = some (Rec.Node.var (.aux j) c)

theorem readInv_step {sH : Nat → E} {sA : List E} {aux : List (Nat × Rec.AuxKind)} {H A t : Nat}
    {nodes : List Rec.Node} (h : ReadInv sH sA aux H A t nodes) (ht : t < A) :
    ReadInv sH sA aux H A (t + 1) (nodes.modify (auxPos aux t) (setSent (sA.getD t 0))) := by
  obtain ⟨c0, hc0⟩ := h.pending t le_rfl ht
  refine ⟨fun n i c hc ↦ ?_, fun n j c hc ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
  · rw [List.getElem?_modify] at hc
    by_cases hP : auxPos aux t = n
    · rw [← hP, hc0] at hc; simp [setSent] at hc
    · obtain ⟨y, hy, hc⟩ := Option.map_eq_some_iff.mp hc
      simp only [hP, ite_false] at hc; subst hc
      exact h.hid n i c hy
  · rw [List.getElem?_modify] at hc
    by_cases hP : auxPos aux t = n
    · rw [← hP, hc0] at hc
      simp [setSent] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨ht, hP, by simp⟩
    · obtain ⟨y, hy, hc⟩ := Option.map_eq_some_iff.mp hc
      simp only [hP, ite_false] at hc; subst hc
      obtain ⟨hj, hp, hc⟩ := h.auxv n j c hy
      have hjt : j ≠ t := by rintro rfl; exact hP hp
      refine ⟨hj, hp, hc.trans ?_⟩
      simp only [show j < t + 1 ↔ j < t by omega]
  · obtain ⟨c, hc⟩ := h.pending j (by omega) hj2
    refine ⟨c, ?_⟩
    rw [List.getElem?_modify, hc]
    by_cases hP : auxPos aux t = auxPos aux j
    · rw [hP, hc] at hc0; simp at hc0; omega
    · simp [hP]

theorem readInv_readAux {sH : Nat → E} {sA : List E} {aux : List (Nat × Rec.AuxKind)} {H A : Nat} :
    ∀ m t (nodes : List Rec.Node), t + m = A → ReadInv sH sA aux H A t nodes →
      ReadInv sH sA aux H A A (readAux aux t m (sA.drop t) nodes)
  | 0, t, nodes, hm, h => by simp only [Nat.add_zero] at hm; subst hm; exact h
  | m + 1, t, nodes, hm, h => by
    simp only [readAux, List.tail_drop]
    have e : (sA.drop t).getD 0 0 = sA.getD t 0 := by simp [List.getD_eq_getElem?_getD]
    rw [e]
    exact readInv_readAux m (t + 1) _ (by omega) (readInv_step h (by omega))

/-- **After `read_aux` the key nodes carry the sent values**: hidden `i` the walk's `sH i`,
auxiliary `j` the `j`-th value read. -/
theorem sentBy_of_walkInv {sH : Nat → E} {r : Rec.Recorder} (h : WalkInv sH r) (sA : List E) :
    SentBy (readAux r.aux 0 r.aux.length sA r.nodes) r.hidden r.aux.length (sentVar sH sA) := by
  have h0 : ReadInv sH sA r.aux r.hidden r.aux.length 0 r.nodes :=
    ⟨h.hid, fun n j c hc ↦ by obtain ⟨rfl, hj, hp⟩ := h.aux n j c hc; exact ⟨hj, hp, by simp⟩,
      fun j _ hj ↦ ⟨0, h.auxAt j hj⟩⟩
  have hA := readInv_readAux r.aux.length 0 r.nodes (by simp) h0
  rw [List.drop_zero] at hA
  intro n v c hn
  cases v with
  | hidden i => obtain ⟨rfl, hi⟩ := hA.hid n i c hn; exact ⟨rfl, hi⟩
  | aux j =>
    obtain ⟨hj, -, rfl⟩ := hA.auxv n j c hn
    exact ⟨by simp [hj, sentVar], hj⟩

/-- **`outer::verify` after the walk**: when the walk (`Rec.run`, from a record with no nodes or
auxiliary values, keys absent) left the extracted recorder `r`, the read record has `SentBy` with
`sentVar sH tr.sent`, and `outer_verify_refines`' claims hold at those sent values. -/
theorem outer_verify_walk {tr tr' : transcript.Transcript} {r r' : zk.record.Recorder}
    {sh : zk.outer.KeyShape} {out : Array (alloc.vec.Vec field.E × field.E) 2#usize}
    (h : zk.outer.verify tr r sh = .ok (.Ok out, tr', r')) (sH : Nat → E) (p : List Rec.Instr)
    {r₀ : Rec.Recorder} {env env' : List Rec.Sym} (h₀ : r₀.nodes = [] ∧ r₀.aux = [] ∧ r₀.keys = none)
    (hrun : Rec.run sH env r₀ p = some (env', lift r)) (R : Run) (hrows : R.rows = r.rows.val.length)
    (hpad : R.padded = sh.hidden.val + sh.aux.val) (hrounds : R.rounds = Rec.logRows (R.rows + 2))
    (hrec : ∀ x k, R.record x k = affOf (lift r').nodes sh.hidden.val R.padded (sideAt (rowOf r' x) k))
    (htau : ∀ i, R.tau i = tr.coins i) (halpha : R.alpha = tr.coins R.rounds)
    (hpoint : ∀ i, R.point i = tr.coins (i + 1 + R.rounds))
    (hgamma : R.gamma = tr.coins (R.rounds + 1 + R.rounds)) (o : OuterView R.rounds)
    (hsg : o.1.1 = (tr.sent.drop sh.aux.val).getD 0 0)
    (hmsg : ∀ i, o.1.2 i = ((tr.sent.drop sh.aux.val).getD (1 + 2 * i) 0,
      (tr.sent.drop sh.aux.val).getD (2 + 2 * i) 0))
    (hsides : o.2 = (((tr.sent.drop (sh.aux.val + (1 + 2 * R.rounds))).getD 0 0,
      (tr.sent.drop (sh.aux.val + (1 + 2 * R.rounds))).getD 1 0),
      (tr.sent.drop (sh.aux.val + (1 + 2 * R.rounds))).getD 2 0)) :
    SentBy (lift r').nodes sh.hidden.val sh.aux.val (sentVar sH tr.sent) ∧
      ∃ p m, out.val = [p, m] ∧ (∀ e, p.1.val.getD e 0 = R.rowEntry e) ∧
        p.2 = R.rowValue (fun i ↦ sentVar sH tr.sent (varOf sh.hidden.val i)) o ∧
        (∀ e, m.1.val.getD e 0 = R.maskEntry e) ∧ m.2 = R.maskValue o := by
  have hw := walkInv_run sH p env r₀
    ⟨h₀.2.2, fun n i c hc ↦ by simp [h₀.1] at hc, fun n j c hc ↦ by simp [h₀.1] at hc,
      fun j hj ↦ by simp [h₀.2.1] at hj⟩ hrun
  obtain ⟨hks, -, hnodes, -, -, -, -, -, hout⟩ := outer_verify_refines h R hrows hpad hrounds hrec htau
    halpha hpoint hgamma o hsg hmsg hsides
  obtain ⟨hH, hA, -⟩ := of_refines hks
  have hs : SentBy (lift r').nodes sh.hidden.val sh.aux.val (sentVar sH tr.sent) := by
    rw [hnodes, hH, hA]; exact sentBy_of_walkInv hw tr.sent
  exact ⟨hs, hout _ hs⟩

end ZkMode.Extracted

end
