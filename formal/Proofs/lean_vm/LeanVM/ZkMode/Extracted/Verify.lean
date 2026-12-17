module

public import LeanVM.ZkMode.Extracted.Outer

/-!
# The extracted `outer::verify` refines the model

`read_aux` sets each auxiliary value's node to its sent value, in order (`read_aux_refines`);
`verify` is then `spartan::verify`, the mask's placement and `row_claim` on the recorder so set
(`verify_refines'`).
-/

@[expose] public section

namespace ZkMode.Extracted

open Aeneas Aeneas.Std Result LeanVM.Parameters verifier

/-! ## `read_aux` -/

/-- `set_aux_sent` on a node: a variable takes the sent value as its constant. -/
def setSent (c : E) : Rec.Node → Rec.Node
  | .var v _ => .var v c
  | n => n

/-- `read_aux` on the model's nodes: the auxiliary values `j..j+m` take the next `m` sent values. -/
def readAux (aux : List (Nat × Rec.AuxKind)) : Nat → Nat → List E → List Rec.Node → List Rec.Node
  | _, 0, _, nodes => nodes
  | j, m + 1, sent, nodes =>
    readAux aux (j + 1) m sent.tail (nodes.modify (aux.getD j (0, .product)).1 (setSent (sent.getD 0 0)))

/-- **`set_aux_sent` sets the auxiliary value's node to the sent value**, nothing else. -/
theorem set_aux_sent_refines {r r' : zk.record.Recorder} {j : Usize} {c : field.E}
    (h : zk.record.Recorder.set_aux_sent r j c = .ok r') :
    ∃ nodes, r' = { r with nodes := nodes } ∧
      (lift r').nodes = (lift r).nodes.modify ((lift r).aux.getD j.val (0, .product)).1 (setSent c) := by
  unfold zk.record.Recorder.set_aux_sent at h
  obtain ⟨⟨i, k⟩, hi, h1⟩ := bind_eq_ok'.mp h
  obtain ⟨idx, hidx, h2⟩ := bind_eq_ok'.mp h1
  obtain ⟨⟨n, back⟩, hn, h3⟩ := bind_eq_ok'.mp h2
  obtain ⟨hn', rfl⟩ := vec_index_mut_eq_ok hn
  have hi := index_eq_ok hi (0#u32, .Product)
  simp only [Std.lift, Result.ok.injEq] at hidx
  subst hidx
  rcases n with ⟨v, _⟩ | _
  · have h4 : (ok { r with nodes := r.nodes.set (UScalar.cast .Usize i) (.Var v c) } : Result _) = ok r' := h3
    simp only [Result.ok.injEq] at h4
    subst h4
    refine ⟨_, rfl, ?_⟩
    have hd : ((lift r).aux.getD j.val (0, .product)).1 = i.val := by
      simp only [lift, List.getD_eq_getElem?_getD, List.getElem?_map] at hi ⊢
      rcases hj : r.aux.val[j.val]? with _ | a <;> simp_all [liftAux]
      obtain ⟨rfl, -⟩ := hi; rfl
    rw [hd]
    have hc : (UScalar.cast .Usize i).val = i.val := U32.cast_Usize_val_eq i
    simp only [hc] at hn'
    simp only [lift, alloc.vec.Vec.set_val_eq, List.map_set, List.modify_eq_set_getElem?,
      List.getElem?_map, hc, hn', Option.map_some]
    simp [setSent, liftNode]
  · exact absurd h3 fail_not_ok

/-- **`read_aux` reads `aux - j` sent values onto the auxiliary values' nodes** (`readAux`), the
recorder otherwise unchanged. -/
theorem read_aux_refines (m : Nat) : ∀ (tr tr' : transcript.Transcript) (r r' : zk.record.Recorder)
    (j aux : Usize), aux.val = j.val + m → zk.outer.read_aux tr r j aux = .ok (.Ok (), tr', r') →
    m ≤ tr.sent.length ∧ tr' = { tr with sent := tr.sent.drop m } ∧ (∃ nodes, r' = { r with nodes := nodes }) ∧
      (lift r').nodes = readAux (lift r).aux j.val m tr.sent (lift r).nodes := by
  induction m with
  | zero =>
    intro tr tr' r r' j aux hm h
    rw [zk.outer.read_aux] at h
    have hj : j = aux := by scalar_tac
    simp only [hj, ite_true, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact ⟨Nat.zero_le _, by simp, ⟨_, rfl⟩, rfl⟩
  | succ m ih =>
    intro tr tr' r r' j aux hm h
    rw [zk.outer.read_aux] at h
    have hj : ¬ j = aux := by intro e; subst e; omega
    simp only [hj, ite_false] at h
    obtain ⟨⟨x, tr1⟩, h1, h2⟩ := bind_eq_ok'.mp h
    rcases next_scalar_ok h1 with ⟨v, rest, hs, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · obtain ⟨cf, hcf, h3⟩ := bind_eq_ok'.mp h2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq] at hcf
      subst hcf
      obtain ⟨r1, h3, h4⟩ := bind_eq_ok'.mp h3
      obtain ⟨i, hi, h5⟩ := bind_eq_ok'.mp h4
      obtain ⟨nodes, rfl, hn⟩ := set_aux_sent_refines h3
      obtain ⟨hl, rfl, ⟨nodes', rfl⟩, hn'⟩ := ih _ tr' _ r' i aux (by rw [add_eq_ok hi]; simp; omega) h5
      refine ⟨by simp [hs]; omega, by simp [hs], ⟨_, rfl⟩, ?_⟩
      rw [hn', add_eq_ok hi, hs, show (1#usize : Usize).val = 1 by simp, readAux, List.tail_cons,
        List.getD_cons_zero, ← hn]
      rfl
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h2

/-! ## `verify` -/

/-! ## `read_aux` leaves the affine forms alone -/

theorem zeroVar_setSent (c : E) (n : Rec.Node) : zeroVar (setSent c n) = zeroVar n := by
  cases n <;> rfl

theorem skel_zeroVar (n : Rec.Node) : (zeroVar n).skel = n.skel := by
  cases n <;> rfl

theorem readAux_zeroVar (aux : List (Nat × Rec.AuxKind)) :
    ∀ j m sent nodes, (readAux aux j m sent nodes).map zeroVar = nodes.map zeroVar
  | _, 0, _, _ => rfl
  | j, m + 1, sent, nodes => by
    rw [readAux, readAux_zeroVar]
    apply List.ext_getElem?; intro i
    simp only [List.getElem?_map, List.getElem?_modify]
    rcases nodes[i]? with _ | n
    · rfl
    · simp only [Option.map_eq_map, Option.map_some, Option.some.injEq]
      split_ifs
      exacts [zeroVar_setSent _ _, rfl]

/-- **Nodes alike but for their sent values have one affine form**: the constant is read without
them (`zeroVar`), the key weights never read a constant (`Rec.pull_keys`). -/
theorem affOf_congr {nodes nodes' : List Rec.Node} (h : nodes.map zeroVar = nodes'.map zeroVar)
    (H p : Nat) : affOf nodes H p = affOf nodes' H p := by
  have hl : nodes.length = nodes'.length := by simpa using congrArg List.length h
  have hs : nodes.map Rec.Node.skel = nodes'.map Rec.Node.skel := by
    have e : ∀ l : List Rec.Node, l.map Rec.Node.skel = (l.map zeroVar).map Rec.Node.skel := by
      intro l; simp [Function.comp_def, skel_zeroVar]
    rw [e, h, ← e]
  have ek : ∀ (l : List Rec.Node) j, (Rec.pull l l.length (unit j)).2.1 =
      (Rec.spull (l.map Rec.Node.skel) l.length (Pi.single j 1, 0)).2 :=
    fun l j ↦ congrArg Prod.snd (Rec.pull_keys l _ _ _ _)
  funext x
  cases x with
  | const v => rfl
  | node j => simp only [affOf]; rw [ek, ek, hs, hl, h]

/-- **`read_aux` keeps every side's affine form.** -/
theorem affOf_readAux (aux : List (Nat × Rec.AuxKind)) (j m : Nat) (sent : List E)
    (nodes : List Rec.Node) (H p : Nat) : affOf (readAux aux j m sent nodes) H p = affOf nodes H p :=
  affOf_congr (readAux_zeroVar aux j m sent nodes) H p

theorem keyShape_eq_ok {a b : zk.outer.KeyShape} {c : Bool}
    (h : zk.outer.KeyShape.Insts.CoreCmpPartialEqKeyShape.eq a b = .ok c) : c = true → a = b := by
  unfold zk.outer.KeyShape.Insts.CoreCmpPartialEqKeyShape.eq at h
  rcases a with ⟨_, _, _⟩; rcases b with ⟨_, _, _⟩
  split_ifs at h <;> simp only [Result.ok.injEq] at h <;> subst h <;> simp_all

theorem ofFn_point {R : Run} {l : Nat} {c : Nat → E} (hl : l = R.rounds) (hp : ∀ i, R.point i = c (i + 1 + l)) :
    List.ofFn R.point = List.ofFn fun j : Fin l ↦ c (j + 1 + l) := by
  subst hl; congr 1; funext i; exact hp i

/-- **`outer::verify` is the model's outer verifier.** When it accepts: the record has the announced
shape, the auxiliary values' nodes carry the next sent values (`readAux`), and on the scalars sent
after them, with the `Run`'s challenges the transcript's, Lemma S's checks hold, the row claim is
`Run.rowEntry`/`Run.rowValue` and the mask claim `Run.maskEntry`/`Run.maskValue`, for sent values
`s` that the read record's key nodes carry (`SentBy`, the walk's: `outer_verify_walk`). -/
theorem outer_verify_refines {tr tr' : transcript.Transcript} {r r' : zk.record.Recorder}
    {sh : zk.outer.KeyShape} {out : Array (alloc.vec.Vec field.E × field.E) 2#usize}
    (h : zk.outer.verify tr r sh = .ok (.Ok out, tr', r')) (R : Run) (hrows : R.rows = r.rows.val.length)
    (hpad : R.padded = sh.hidden.val + sh.aux.val) (hrounds : R.rounds = Rec.logRows (R.rows + 2))
    (hrec : ∀ x k, R.record x k = affOf (lift r).nodes sh.hidden.val R.padded (sideAt (rowOf r x) k))
    (htau : ∀ i, R.tau i = tr.coins i) (halpha : R.alpha = tr.coins R.rounds)
    (hpoint : ∀ i, R.point i = tr.coins (i + 1 + R.rounds))
    (hgamma : R.gamma = tr.coins (R.rounds + 1 + R.rounds)) (o : OuterView R.rounds)
    (hsg : o.1.1 = (tr.sent.drop sh.aux.val).getD 0 0)
    (hmsg : ∀ i, o.1.2 i = ((tr.sent.drop sh.aux.val).getD (1 + 2 * i) 0,
      (tr.sent.drop sh.aux.val).getD (2 + 2 * i) 0))
    (hsides : o.2 = (((tr.sent.drop (sh.aux.val + (1 + 2 * R.rounds))).getD 0 0,
      (tr.sent.drop (sh.aux.val + (1 + 2 * R.rounds))).getD 1 0),
      (tr.sent.drop (sh.aux.val + (1 + 2 * R.rounds))).getD 2 0)) :
    zk.outer.KeyShape.of r = .ok sh ∧ (∃ nodes, r' = { r with nodes := nodes }) ∧
      (lift r').nodes = readAux (lift r).aux 0 sh.aux.val tr.sent (lift r).nodes ∧
      R.alpha ≠ 0 ∧ R.e₁ ≠ 0 ∧ R.e₂ ≠ 0 ∧ R.e₁ ≠ R.e₂ ∧
      tr'.sent = tr.sent.drop (sh.aux.val + (1 + 2 * R.rounds) + 3) ∧
      ∀ s, SentBy (lift r').nodes sh.hidden.val sh.aux.val s →
      ∃ p m, out.val = [p, m] ∧ (∀ e, p.1.val.getD e 0 = R.rowEntry e) ∧
        p.2 = R.rowValue (fun i ↦ s (varOf sh.hidden.val i)) o ∧
        (∀ e, m.1.val.getD e 0 = R.maskEntry e) ∧ m.2 = R.maskValue o := by
  unfold zk.outer.verify at h
  obtain ⟨ks, hks, h1⟩ := bind_eq_ok'.mp h
  obtain ⟨b, hb, h2⟩ := bind_eq_ok'.mp h1
  obtain ⟨x, hx, h3⟩ := bind_eq_ok'.mp h2
  obtain ⟨cf, hcf, h4⟩ := bind_eq_ok'.mp h3
  rw [require_ok hx] at hcf
  cases b
  · simp only [Bool.false_eq_true, ite_false, core.result.Result.Insts.CoreOpsTry.branch,
      Result.ok.injEq] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h4
  have hsh := keyShape_eq_ok hb rfl
  subst hsh
  simp only [ite_true, core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq] at hcf
  subst hcf
  obtain ⟨⟨y, tr1, r1⟩, hra, h5⟩ := bind_eq_ok'.mp h4
  obtain ⟨cf, hcf, h6⟩ := bind_eq_ok'.mp h5
  rcases y with ⟨⟩ | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h6
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq] at hcf
  subst hcf
  obtain ⟨hlen, rfl, ⟨nodes, rfl⟩, hnodes⟩ := read_aux_refines ks.aux.val tr _ r _ 0#usize _ (by simp) hra
  obtain ⟨hH, hA, hR⟩ := of_refines hks
  simp only [lift, List.length_map] at hH hA hR
  obtain ⟨n, hn, h7⟩ := bind_eq_ok'.mp h6
  obtain ⟨⟨z, tr2⟩, hv, h8⟩ := bind_eq_ok'.mp h7
  obtain ⟨cf, hcf, h9⟩ := bind_eq_ok'.mp h8
  rcases z with ⟨rc, mc⟩ | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h9
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq] at hcf
  subst hcf
  unfold zk.outer.KeyShape.n_rows at hn
  have hn' := add_eq_ok hn
  simp only [show (2#usize : Usize).val = 2 by simp] at hn'
  obtain ⟨l, hl, hal, hv'⟩ := verify_refines hv
  obtain ⟨hl1, hl2, hl3⟩ := log_rows_refines hl
  have hlr : l.val = R.rounds := by
    rw [hrounds, hrows, ← logRows_eq hl1 hl2 hl3, hn', ← hR]
  obtain ⟨h2n, he1, he2, he12, hrp, hrg, hrv, hmw, hmv, htr⟩ := hv'
  simp only at h2n he1 he2 he12 hrp hrg hrv hmw hmv htr
  have hpt := ofFn_point (c := tr.coins) hlr (fun i ↦ by rw [hpoint, hlr])
  obtain ⟨i1, hi1, h10⟩ := bind_eq_ok'.mp h9
  simp only [field.E.ZERO, bind_ok] at h10
  obtain ⟨mw, hmw0, h11⟩ := bind_eq_ok'.mp h10
  obtain ⟨⟨e1, mw1⟩, hloop, h12⟩ := bind_eq_ok'.mp h11
  obtain ⟨p, hp, h13⟩ := bind_eq_ok'.mp h12
  simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h13
  obtain ⟨rfl, rfl, rfl⟩ := h13
  have hsh' : zk.outer.KeyShape.of { r with nodes := nodes } = .ok ks := hks
  obtain ⟨hme, hmentry⟩ := mask_weights_refines hloop (from_elem_zero hmw0) R (by rw [hmw, hpt])
  have hval : rc.value = o.2.1.1 + R.gamma * (o.2.1.2 + R.gamma * o.2.2) := by
    rw [hrv, hsides, hgamma, ← hlr]; simp [List.drop_drop, Nat.add_comm]
  refine ⟨hks, ⟨_, rfl⟩, hnodes, by rw [halpha, ← hlr]; exact hal, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Run.e₁ Run.eqr; rw [hpt, show R.rows = n.val - 2 by omega]; exact he1
  · unfold Run.e₂ Run.eqr; rw [hpt, show R.rows + 1 = n.val - 1 by omega]; exact he2
  · unfold Run.e₁ Run.e₂ Run.eqr; rw [hpt, show R.rows = n.val - 2 by omega,
      show n.val - 2 + 1 = n.val - 1 by omega]; exact he12
  · rw [htr, hlr]; simp [List.drop_drop]
  · intro s hs
    obtain ⟨hpe, hpv⟩ := row_claim_refines hp hsh' R hs hrows hpad hrounds (by rw [hrp, ← hpt])
      (by rw [hrg, hgamma, hlr])
      (fun x k ↦ by rw [hrec, hnodes, affOf_readAux]; rfl) o hval
    refine ⟨_, _, rfl, hpe, hpv, hmentry, ?_⟩
    refine hme.trans ?_
    exact verify_maskValue hv hl R o hlr.symm htau (by rw [halpha, hlr]) (by intro i; rw [hpoint, hlr])
      hsg hmsg (by rw [hsides, hlr]; simp [List.drop_drop])

end ZkMode.Extracted
