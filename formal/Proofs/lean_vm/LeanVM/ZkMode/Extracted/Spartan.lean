module

public import LeanVM.ZkMode.Extracted.Rec
public import LeanVM.ZkMode.Compose

/-!
# The extracted outer verifier refines the model

`Verifier/Funs.lean` holds `spartan.rs` as Charon and Aeneas extract it. When each function
returns, it returns the model's: `eq_row` is `eqk` (`Spartan.lean`), `challenges_hide` Lemma S's
predicate on the dummy rows' weights (`Run.Good`'s `e₁_ne`, `e₂_ne`, `e₁₂_ne`), `mask_weight` the
mask claim's weights (`Run.maskEntry`), `log_rows` the least `l ≥ 1` with `n ≤ 2^l`, and `verify`
the chain `sumcheckFinal` from `α s_g`, the mask claim `(claim + ab + c) / α` (`Run.maskValue`)
and the row claim `a + γ(b + γc)`, having checked `α ≠ 0` before the rounds (`Run.Good.alpha_ne`).
The transcript is modelled (`Verifier/FunsExternal.lean`): the scalars sent, the challenges drawn.
-/

@[expose] public section

namespace ZkMode.Extracted

open Aeneas Aeneas.Std Result LeanVM.Parameters verifier

/-! ## Scalar facts -/

theorem shr_eq_ok {x y z : Usize} (h : (x >>> y : Result Usize) = .ok z) : z.val = x.val >>> y.val := by
  by_cases hy : y.val < UScalarTy.Usize.numBits
  · have := UScalar.ShiftRight_spec x y hy
    rw [h, WP.spec_ok] at this
    exact this.1
  · simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight, hy,
      ite_false] at h
    exact absurd h fail_not_ok

theorem shl_eq_ok {x y z : Usize} (h : (x <<< y : Result Usize) = .ok z) :
    y.val < UScalarTy.Usize.numBits ∧ z.val = (x.val <<< y.val) % UScalar.size .Usize := by
  by_cases hy : y.val < UScalarTy.Usize.numBits
  · have := UScalar.ShiftLeft_spec x y _ hy rfl
    rw [h, WP.spec_ok] at this
    exact ⟨hy, this.1⟩
  · simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hy,
      ite_false] at h
    exact absurd h fail_not_ok

theorem slice_index_eq_ok {v : Slice field.E} {i : Usize} {x : field.E}
    (h : Slice.index_usize v i = .ok x) : v.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h <;> rename_i hi
  · exact absurd h fail_not_ok
  · simp only [Result.ok.injEq] at h; subst h; simpa using hi

theorem slice_index_val {v : Slice field.E} {i : Usize} {x : field.E} (hlt : i.val < v.val.length)
    (h : Slice.index_usize v i = .ok x) : v.val[i.val] = x := by
  have := slice_index_eq_ok h
  rw [List.getElem?_eq_getElem hlt] at this
  exact Option.some.inj this

theorem ne_eq_ok {a b : field.E} {c : Bool}
    (h : core.cmp.PartialEq.ne.trait_default field.E.Insts.CoreCmpPartialEqE a b = .ok c) :
    (c = true ↔ a ≠ b) := by
  have hs := core.cmp.PartialEq.ne.trait_default.spec field.E.Insts.CoreCmpPartialEqE a b
    (by simp [field.E.Insts.CoreCmpPartialEqE.eq])
  rw [h, WP.spec_ok] at hs
  simpa using hs

/-! ## `eq_row` and `challenges_hide` -/

theorem eq_row_loop_ok (r : Slice field.E) (row : Usize) :
    ∀ (n : Nat) (k : Usize) (acc out : field.E), r.length - k.val = n →
      zk.spartan.eq_row_loop 1 r row acc k = .ok out →
      out = acc * eqk (r.val.drop k.val) (row.val >>> k.val) := by
  intro n
  induction n with
  | zero =>
    intro k acc out hn h
    unfold zk.spartan.eq_row_loop at h
    rw [loop] at h
    unfold zk.spartan.eq_row_loop.body at h
    have hk : ¬ k < Slice.len r := by scalar_tac
    simp only [hk, ite_false, bind_ok, Result.ok.injEq] at h
    subst h
    have : r.val.drop k.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, eqk]
  | succ n ih =>
    intro k acc out hn h
    unfold zk.spartan.eq_row_loop at h
    rw [loop] at h
    unfold zk.spartan.eq_row_loop.body at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    have hk : k < Slice.len r := by scalar_tac
    simp only [hk, ite_true] at hcf
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok'.mp hcf
    have hv1 := shr_eq_ok hi1
    simp only [Std.lift, bind_ok] at hcf
    have hlt : k.val < r.val.length := by scalar_tac
    have hbit : (i1 &&& 1#usize) = 1#usize ↔ (row.val >>> k.val) % 2 = 1 := by
      rw [← hv1, UScalar.eq_equiv]; simp [Nat.and_one_is_mod]
    have key : ∃ f acc2 k1, cf = ControlFlow.cont (acc2, k1) ∧ k1.val = k.val + 1 ∧ acc2 = acc * f ∧
        f = (if (row.val >>> k.val) % 2 = 0 then 1 + r.val[k.val] else r.val[k.val]) := by
      by_cases hb : (row.val >>> k.val) % 2 = 1
      · simp only [hbit.mpr hb, ite_true] at hcf
        obtain ⟨e, he, hcf⟩ := bind_eq_ok'.mp hcf
        simp only [field.E.Insts.CoreOpsArithMulAssignE.mul_assign, bind_ok] at hcf
        obtain ⟨k1, hk1, hcf⟩ := bind_eq_ok'.mp hcf
        simp only [Result.ok.injEq] at hcf
        exact ⟨e, _, k1, hcf.symm, add_eq_ok hk1, rfl,
          by simp [← slice_index_val hlt he, show ¬ (row.val >>> k.val) % 2 = 0 by omega]⟩
      · have hb' : ¬ (i1 &&& 1#usize) = 1#usize := fun x ↦ hb (hbit.mp x)
        simp only [hb', ite_false] at hcf
        obtain ⟨x, hx, hcf⟩ := bind_eq_ok'.mp hcf
        obtain ⟨e, he, hcf⟩ := bind_eq_ok'.mp hcf
        simp only [field.E.Insts.CoreOpsArithAddEE.add, Result.ok.injEq] at he
        simp only [field.E.Insts.CoreOpsArithMulAssignE.mul_assign, bind_ok] at hcf
        obtain ⟨k1, hk1, hcf⟩ := bind_eq_ok'.mp hcf
        simp only [Result.ok.injEq] at hcf
        exact ⟨e, _, k1, hcf.symm, add_eq_ok hk1, rfl,
          by simp [← he, ← slice_index_val hlt hx, show (row.val >>> k.val) % 2 = 0 by omega]⟩
    obtain ⟨f, acc2, k1, rfl, hk1v, rfl, rfl⟩ := key
    simp only at h
    have h' := ih k1 _ out (by scalar_tac) (by unfold zk.spartan.eq_row_loop; exact h)
    rw [h', List.drop_eq_getElem_cons hlt, hk1v, eqk, Nat.shiftRight_succ, ← mul_assoc]

/-- **`eq_row` is `eq(r, row)`** (`eqk`). -/
theorem eq_row_refines {r : Slice field.E} {row : Usize} {e : field.E}
    (h : zk.spartan.eq_row r row = .ok e) : e = eqk r.val row.val := by
  unfold zk.spartan.eq_row at h
  simp only [field.E.ONE, bind_ok] at h
  simpa using eq_row_loop_ok r row _ 0#usize 1 e rfl h

/-- **`challenges_hide` is Lemma S's predicate on the dummy rows**, the last two of `n_rows`: their
weights `eq(r, n_rows - 2)`, `eq(r, n_rows - 1)` are nonzero and distinct (`Run.Good`'s `e₁_ne`,
`e₂_ne`, `e₁₂_ne` at `n_rows = rows + 2`). `α ≠ 0` is checked as `α` is drawn (`verify_refines`). -/
theorem challenges_hide_refines {r : Slice field.E} {n : Usize} {b : Bool}
    (h : zk.spartan.challenges_hide r n = .ok b) :
    2 ≤ n.val ∧ (b = true ↔ eqk r.val (n.val - 2) ≠ 0 ∧ eqk r.val (n.val - 1) ≠ 0 ∧
      eqk r.val (n.val - 2) ≠ eqk r.val (n.val - 1)) := by
  unfold zk.spartan.challenges_hide at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok'.mp h
  have hiv := sub_eq_ok hi
  have h2 : 2 ≤ n.val := by
    have := UScalar.sub_equiv n 2#usize
    rw [hi, Result.match.ok] at this
    exact this.1
  obtain ⟨e1, he1, h⟩ := bind_eq_ok'.mp h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok'.mp h
  have hi1v := sub_eq_ok hi1
  obtain ⟨e2, he2, h⟩ := bind_eq_ok'.mp h
  simp only [field.E.ZERO, bind_ok] at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok'.mp h
  have e1v := eq_row_refines he1
  have e2v := eq_row_refines he2
  simp only [hiv, hi1v] at e1v e2v
  simp at e1v e2v
  refine ⟨h2, ?_⟩
  rw [← e1v, ← e2v]
  have hb1' := ne_eq_ok hb1
  split at h
  · obtain ⟨b2, hb2, h⟩ := bind_eq_ok'.mp h
    have hb2' := ne_eq_ok hb2
    split at h
    · have := ne_eq_ok h
      simp_all
    · simp only [Result.ok.injEq] at h; subst h; simp_all
  · simp only [Result.ok.injEq] at h; subst h; simp_all

/-! ## `mask_weight` and `log_rows` -/

/-- The mask's weights past `1`: `r_i, r_i²` for each `i`. -/
def maskTail (r : List E) : List E := r.flatMap fun x ↦ [x, x * x]

theorem mask_weight_loop_ok (r : Slice field.E) :
    ∀ (n : Nat) (i : Usize) (w out : alloc.vec.Vec field.E), r.length - i.val = n →
      zk.spartan.mask_weight_loop r w i = .ok out → out.val = w.val ++ maskTail (r.val.drop i.val) := by
  intro n
  induction n with
  | zero =>
    intro i w out hn h
    unfold zk.spartan.mask_weight_loop at h
    rw [loop] at h
    unfold zk.spartan.mask_weight_loop.body at h
    have hk : ¬ i < Slice.len r := by scalar_tac
    simp only [hk, ite_false, bind_ok, Result.ok.injEq] at h
    subst h
    have : r.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, maskTail]
  | succ n ih =>
    intro i w out hn h
    unfold zk.spartan.mask_weight_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold zk.spartan.mask_weight_loop.body at hcf
    have hk : i < Slice.len r := by scalar_tac
    simp only [hk, ite_true] at hcf
    obtain ⟨e, he, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨w1, hw1, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [field.E.square, bind_ok] at hcf
    obtain ⟨w2, hw2, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok'.mp hcf
    simp only [Result.ok.injEq] at hcf
    subst hcf
    simp only at h
    have h' := ih i2 w2 out (by have := add_eq_ok hi2; scalar_tac)
      (by unfold zk.spartan.mask_weight_loop; exact h)
    have hlt : i.val < r.val.length := by scalar_tac
    rw [h', push_eq_ok hw2, push_eq_ok hw1, add_eq_ok hi2, List.drop_eq_getElem_cons hlt,
      slice_index_val hlt he]
    simp [maskTail]

/-- **`mask_weight` is the mask claim's weights** `1, r_0, r_0², r_1, …` (`Run.maskEntry` past the
dummies' six entries). -/
theorem mask_weight_refines {r : Slice field.E} {w : alloc.vec.Vec field.E}
    (h : zk.spartan.mask_weight r = .ok w) : w.val = 1 :: maskTail r.val := by
  unfold zk.spartan.mask_weight at h
  obtain ⟨_, -, h⟩ := bind_eq_ok'.mp h
  simp only [field.E.ONE, bind_ok] at h
  obtain ⟨w1, hw1, h⟩ := bind_eq_ok'.mp h
  rw [mask_weight_loop_ok r _ 0#usize w1 w rfl h, push_eq_ok hw1]
  simp [alloc.vec.Vec.with_capacity]

theorem log_rows_loop_ok (n : Usize) :
    ∀ (m : Nat) (log out : Usize), UScalarTy.Usize.numBits - log.val = m →
      zk.spartan.log_rows_loop n log = .ok out →
      log.val ≤ out.val ∧ n.val ≤ 2 ^ out.val ∧ (out.val = log.val ∨ 2 ^ (out.val - 1) < n.val) := by
  intro m
  induction m with
  | zero =>
    intro log out hm h
    unfold zk.spartan.log_rows_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, -⟩ := bind_eq_ok'.mp h
    unfold zk.spartan.log_rows_loop.body at hcf
    obtain ⟨i, hi, -⟩ := bind_eq_ok'.mp hcf
    have := (shl_eq_ok hi).1
    omega
  | succ m ih =>
    intro log out hm h
    unfold zk.spartan.log_rows_loop at h
    rw [loop] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok'.mp h
    unfold zk.spartan.log_rows_loop.body at hcf
    obtain ⟨i, hi, hcf⟩ := bind_eq_ok'.mp hcf
    obtain ⟨hlog, hiv⟩ := shl_eq_ok hi
    have hpow : i.val = 2 ^ log.val := by
      rw [hiv, show (1#usize).val = 1 from rfl, Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; exact Nat.pow_lt_pow_right (by norm_num) hlog)
    split at hcf
    · rename_i hlt
      obtain ⟨log1, hl1, hcf⟩ := bind_eq_ok'.mp hcf
      simp only [Result.ok.injEq] at hcf
      subst hcf
      simp only at h
      have hl1v := add_eq_ok hl1
      obtain ⟨h1, h2, h3⟩ := ih log1 out (by scalar_tac)
        (by unfold zk.spartan.log_rows_loop; exact h)
      have hlt' : 2 ^ log.val < n.val := by rw [← hpow]; scalar_tac
      refine ⟨by scalar_tac, h2, Or.inr ?_⟩
      rcases h3 with h3 | h3
      · rw [h3, hl1v]; simpa using hlt'
      · exact h3
    · rename_i hge
      simp only [Result.ok.injEq] at hcf
      subst hcf
      simp only [Result.ok.injEq] at h
      subst h
      refine ⟨le_rfl, ?_, Or.inl rfl⟩
      rw [← hpow]; scalar_tac

/-- **`log_rows` is the outer proof's variables**: the least `l ≥ 1` with `n ≤ 2^l` (`Run.rounds`,
`rows_fit` at `n = rows + 2`). -/
theorem log_rows_refines {n l : Usize} (h : zk.spartan.log_rows n = .ok l) :
    1 ≤ l.val ∧ n.val ≤ 2 ^ l.val ∧ (l.val = 1 ∨ 2 ^ (l.val - 1) < n.val) := by
  simpa using log_rows_loop_ok n _ 1#usize l rfl h

/-! ## The rounds -/

/-- The rounds' `(τ_i, (c₁, c₂), r_i)` from `τ`, the sent scalars and the challenges. -/
def chain : List E → List E → (Nat → E) → List (E × (E × E) × E)
  | [], _, _ => []
  | t :: ts, s, c => (t, (s.getD 0 0, s.getD 1 0), c 0) :: chain ts (s.drop 2) fun k ↦ c (k + 1)

/-- One read: the next sent scalar, or the proof exhausted. -/
theorem next_scalar_ok {tr tr' : transcript.Transcript} {x : core.result.Result field.E VerifierError}
    (h : transcript.Transcript.next_scalar tr = .ok (x, tr')) :
    (∃ v rest, tr.sent = v :: rest ∧ x = .Ok v ∧ tr' = { tr with sent := rest }) ∨
      (tr.sent = [] ∧ x = .Err .ProofExhausted ∧ tr' = tr) := by
  unfold transcript.Transcript.next_scalar at h
  split at h <;> simp only [Result.ok.injEq, Prod.mk.injEq] at h <;> simp_all

theorem rounds_ok (tau : Slice field.E) :
    ∀ (n : Nat) (tr : transcript.Transcript) (i : Usize) (claim : field.E) (r : alloc.vec.Vec field.E)
      (out : field.E) (tr' : transcript.Transcript) (r' : alloc.vec.Vec field.E),
      tau.length - i.val = n → i.val ≤ tau.length →
      zk.spartan.rounds tr tau i claim r = .ok (.Ok out, tr', r') →
      out = sumcheckFinal claim (chain (tau.val.drop i.val) tr.sent tr.coins) ∧
        tr'.sent = tr.sent.drop (2 * n) ∧ tr'.coins = (fun k ↦ tr.coins (k + n)) ∧
        r'.val = r.val ++ List.ofFn (fun j : Fin n ↦ tr.coins j) := by
  intro n
  induction n with
  | zero =>
    intro tr i claim r out tr' r' hn hi h
    rw [zk.spartan.rounds] at h
    have hk : i = Slice.len tau := by scalar_tac
    subst hk
    simp only [ite_true, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [chain, sumcheckFinal]
  | succ n ih =>
    intro tr i claim r out tr' r' hn hi h
    rw [zk.spartan.rounds] at h
    have hk : ¬ i = Slice.len tau := by intro e; subst e; scalar_tac
    simp only [hk, ite_false] at h
    obtain ⟨⟨x1, tr1⟩, h1, hA⟩ := bind_eq_ok'.mp h
    rcases next_scalar_ok h1 with ⟨v1, s1, hs1, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at hA
      obtain ⟨⟨x2, tr2⟩, h2, hB⟩ := bind_eq_ok'.mp hA
      rcases next_scalar_ok h2 with ⟨v2, s2, hs2, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · simp [field.E.Insts.CoreOpsArithAddEE.add, field.E.Insts.CoreOpsArithMulEE.mul,
          transcript.Transcript.sample] at hB hs2
        obtain ⟨e1, he1, hC⟩ := bind_eq_ok'.mp hB
        obtain ⟨r3, hr3, hD⟩ := bind_eq_ok'.mp hC
        obtain ⟨i2, hi2, hE⟩ := bind_eq_ok'.mp hD
        have hi2v := add_eq_ok hi2
        have hlt : i.val < tau.val.length := by scalar_tac
        obtain ⟨ho, hs, hc, hr⟩ := ih _ i2 _ r3 out tr' r' (by scalar_tac) (by scalar_tac) hE
        subst hs2
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ho, List.drop_eq_getElem_cons hlt, ← slice_index_val hlt he1, hi2v]
          simp only [chain, hs1, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
            List.getD_cons_succ, sumcheckFinal]
          congr 1
          ring
        · rw [hs, hs1]; simp [Nat.mul_succ, Nat.add_comm]
        · rw [hc]; funext k; simp only; congr 1
        · rw [hr, push_eq_ok hr3]
          simp [List.ofFn_succ]
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hB
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hA

/-! ## `verify` -/

@[simp] theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem require_ok {b : Bool} {e : VerifierError} {x : core.result.Result Unit VerifierError}
    (h : require b e = .ok x) : x = if b then .Ok () else .Err e := by
  unfold require at h; split at h <;> simp_all

/-- **`verify` is the outer proof's verifier of the model.** When it accepts, on a transcript that
sends `s` and draws `c`, with `l = log_rows n` (`log_rows_refines`): `τ = c_0..c_(l-1)`, `α = c_l`
is nonzero (checked before the rounds), the rounds' point is `r_i = c_(l+1+i)`, `γ = c_(2l+1)`,
`s_g = s_0`, the rounds' coefficients `s_1..s_(2l)` and the sides `a, b, c'` the next three.
Lemma S's predicate holds on `r` (`challenges_hide_refines`), the mask claim's value is
`(sumcheckFinal (α s_g) rounds + a b + c') / α` and its weights `1, r_0, r_0², …` (`Run.maskValue`,
`Run.maskEntry`), the row claim is `a + γ(b + γc')` at `(r, γ)` (`Run.rowValue`'s first part). -/
theorem verify_refines {tr tr' : transcript.Transcript} {n : Usize} {rc : zk.spartan.RowClaim}
    {mc : zk.spartan.MaskClaim} (h : zk.spartan.verify tr n = .ok (.Ok (rc, mc), tr')) :
    ∃ l : Usize, zk.spartan.log_rows n = .ok l ∧
      tr.coins l.val ≠ 0 ∧
      (let r := List.ofFn fun j : Fin l.val ↦ tr.coins (j + 1 + l.val)
       let rest := tr.sent.drop (1 + 2 * l.val)
       let γ := tr.coins (l.val + 1 + l.val)
       2 ≤ n.val ∧ eqk r (n.val - 2) ≠ 0 ∧ eqk r (n.val - 1) ≠ 0 ∧ eqk r (n.val - 2) ≠ eqk r (n.val - 1) ∧
       rc.point.val = r ∧ rc.gamma = γ ∧
       rc.value = rest.getD 0 0 + γ * (rest.getD 1 0 + γ * rest.getD 2 0) ∧
       mc.weight.val = 1 :: maskTail r ∧
       mc.value = (sumcheckFinal (tr.coins l.val * tr.sent.getD 0 0)
           (chain (List.ofFn fun j : Fin l.val ↦ tr.coins j) (tr.sent.drop 1)
             fun k ↦ tr.coins (k + 1 + l.val)) +
         rest.getD 0 0 * rest.getD 1 0 + rest.getD 2 0) * (tr.coins l.val)⁻¹ ∧
       tr'.sent = rest.drop 3) := by
  unfold zk.spartan.verify at h
  obtain ⟨l, hl, hA⟩ := bind_eq_ok'.mp h
  refine ⟨l, hl, ?_⟩
  simp [Std.lift, transcript.grinding_bits, transcript.Transcript.grind_check,
    core.result.Result.Insts.CoreOpsTry.branch, transcript.Transcript.samples] at hA
  obtain ⟨⟨x1, tr1⟩, h1, hB⟩ := bind_eq_ok'.mp hA
  rcases next_scalar_ok h1 with ⟨v1, s1, hs1, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hB
  simp [transcript.Transcript.sample, field.E.ZERO, field.E.Insts.CoreOpsArithMulEE.mul] at hB
  obtain ⟨b, hb, hC⟩ := bind_eq_ok'.mp hB
  obtain ⟨x2, hx2, hD⟩ := bind_eq_ok'.mp hC
  rw [require_ok hx2] at hD
  have hb' := ne_eq_ok hb
  cases b
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hD
  have hα : tr.coins l.val ≠ 0 := hb'.mp rfl
  refine ⟨hα, ?_⟩
  simp at hD hs1
  obtain ⟨⟨x4, tr5, r5⟩, h4, hE⟩ := bind_eq_ok'.mp hD
  cases x4 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hE
  | Ok val1 =>
  obtain ⟨ho, hs, hc, hr⟩ := rounds_ok _ l.val _ 0#usize _ _ val1 tr5 r5 (by simp [alloc.vec.Vec.from_val]) (by simp) h4
  simp at hE
  obtain ⟨b1, hb1, hF⟩ := bind_eq_ok'.mp hE
  obtain ⟨x6, hx6, hG⟩ := bind_eq_ok'.mp hF
  rw [require_ok hx6] at hG
  cases b1
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hG
  simp at hG
  obtain ⟨⟨x7, tr6⟩, h7, hH⟩ := bind_eq_ok'.mp hG
  rcases next_scalar_ok h7 with ⟨v2, s2, hs2, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hH
  simp at hH
  obtain ⟨⟨x8, tr7⟩, h8, hI⟩ := bind_eq_ok'.mp hH
  rcases next_scalar_ok h8 with ⟨v3, s3, hs3, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hI
  simp at hI
  obtain ⟨⟨x9, tr8⟩, h9, hJ⟩ := bind_eq_ok'.mp hI
  rcases next_scalar_ok h9 with ⟨v4, s4, hs4, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hJ
  simp [field.E.Insts.CoreOpsArithAddEE.add, field.E.inv] at hJ
  obtain ⟨v, hv, hK⟩ := bind_eq_ok'.mp hJ
  obtain ⟨v1', hv1, hL⟩ := bind_eq_ok'.mp hK
  simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hL
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hL
  have hvv : v.val = r5.val := by
    unfold alloc.vec.CloneVec.clone at hv
    obtain ⟨s', hs', hv'⟩ := bind_eq_ok.mp hv
    have := Slice.clone_spec (clone := field.E.Insts.CoreCloneClone.clone) (s := r5.slice)
      (fun _ _ ↦ rfl)
    rw [hs', WP.spec_ok] at this
    simp only [Result.ok.injEq] at hv'
    subst hv' this
    rfl
  simp only [alloc.vec.Vec.from_val, alloc.vec.Vec.with_capacity] at hr ho
  simp at hr hs hc hs3 hs4
  have hrv : r5.val = List.ofFn fun j : Fin l.val ↦ tr.coins (j + 1 + l.val) := hr
  have hch := challenges_hide_refines hb1
  simp only [deref_val, hrv] at hch
  have hmw := mask_weight_refines hv1
  simp only [deref_val, hrv] at hmw
  have hrest : tr.sent.drop (1 + 2 * l.val) = v2 :: v3 :: v4 :: s4 := by
    rw [hs1, show 1 + 2 * l.val = 2 * l.val + 1 by omega, List.drop_succ_cons, ← hs, hs2, hs3, hs4]
  simp only [hrest]
  refine ⟨hch.1, (hch.2.mp trivial).1, (hch.2.mp trivial).2.1, (hch.2.mp trivial).2.2, ?_, ?_, ?_, hmw, ?_, rfl⟩
  · rw [hvv, hrv]
  · simp [hc]
  · simp [hc]
  · simp [ho, hs1, Nat.add_comm]

/-! ## Against `Run` -/

theorem chain_ofFn : ∀ (m : Nat) (τ : Fin m → E) (s : List E) (c : Nat → E),
    chain (List.ofFn τ) s c = List.ofFn fun i ↦ (τ i, (s.getD (2 * i) 0, s.getD (2 * i + 1) 0), c i) := by
  intro m
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro τ s c
    rw [List.ofFn_succ, chain, ih, List.ofFn_succ]
    congr 2
    funext i
    simp only [Fin.val_succ, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [show 2 * ((i : Nat) + 1) = 2 + 2 * i by ring, Nat.add_assoc]

/-- **`verify`'s mask claim is `Run.maskValue`**: for a run whose challenges are those drawn
(`τ_i = c_i`, `α = c_l`, `r_i = c_(l+1+i)`) and an outer view of the scalars sent (`s_g = s_0`,
round `i`'s coefficients `s_(1+2i)`, `s_(2+2i)`, then the sides), the mask claim's value is the
model's. -/
theorem verify_maskValue {tr tr' : transcript.Transcript} {n : Usize} {rc : zk.spartan.RowClaim}
    {mc : zk.spartan.MaskClaim} (h : zk.spartan.verify tr n = .ok (.Ok (rc, mc), tr')) {l : Usize}
    (hl : zk.spartan.log_rows n = .ok l) (run : Run) (o : OuterView run.rounds)
    (hrounds : run.rounds = l.val) (htau : ∀ i, run.tau i = tr.coins i) (halpha : run.alpha = tr.coins l.val)
    (hpoint : ∀ i, run.point i = tr.coins (i + 1 + l.val)) (hsg : o.1.1 = tr.sent.getD 0 0)
    (hmsg : ∀ i, o.1.2 i = (tr.sent.getD (1 + 2 * i) 0, tr.sent.getD (2 + 2 * i) 0))
    (hsides : o.2 = (((tr.sent.drop (1 + 2 * l.val)).getD 0 0, (tr.sent.drop (1 + 2 * l.val)).getD 1 0),
      (tr.sent.drop (1 + 2 * l.val)).getD 2 0)) :
    mc.value = run.maskValue o := by
  obtain ⟨l', hl', -, hv⟩ := verify_refines h
  rw [hl, Result.ok.injEq] at hl'
  subst hl'
  rw [hv.2.2.2.2.2.2.2.2.1, Run.maskValue, hsides, hsg, halpha, chain_ofFn]
  congr 4
  rcases run with ⟨_, _, _, _, _, _, _, _, rounds, _, tau, _, point, _, _⟩
  simp only at hrounds htau hpoint hmsg ⊢
  subst hrounds
  congr 1; funext i
  simp only [htau, hpoint, hmsg, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [show 1 + (2 * (i : Nat) + 1) = 2 + 2 * i by ring, Nat.add_comm 1]

end ZkMode.Extracted