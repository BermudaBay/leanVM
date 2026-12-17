module

public import LeanVM.Pcs.Zk.Env.Flag
public import LeanVM.Pcs.Zk.Env.Coins
public import LeanVM.Pcs.Zk.Env.Merkle
public import LeanVM.Pcs.Zk.Steps.MerkleBad

/-!
# The bad event of the Merkle-lazy step, the coins drawn late

`EnvBad` of the world drawing the coins of `commit` at each commitment has the law of `BadX` of the
world drawing them in each opening, the live handles' coins drawn at the end (`envBad_late`). That
splits (`badX_split`) into `M1` or `M2` of the late log, and fresh leaves of the live handles
hitting the log or each other (`FreshHit`), which `prefill_fresh_le` bounds.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The split -/

/-- **Fresh leaves hit**: two of the leaves `e` have the same bytes, or one is a guess. -/
def FreshHit (e guesses : List Bytes) : Prop := ¬ e.Nodup ∨ ∃ d ∈ e, d ∈ guesses

/-- The guesses a log offers fresh leaves: its queries of `H` and its planted leaves. -/
def logGuesses (log : List LazyEvent) : List Bytes :=
  hashedOf log ++ log.flatMap LazyEvent.leaves

/-- **`BadX` is `M1` or `M2` of the log, or the leaves `e` hit.** -/
theorem badX_split (e : List Bytes) (log : List LazyEvent) (h : BadX e log) :
    (M1 log ∨ M2 log) ∨ FreshHit e (logGuesses log) := by
  rcases h with ⟨data, before, after, hlog, hopen, hpl | ⟨event, hev, hd⟩⟩ | h
  · refine .inr (.inr ⟨data, hpl, List.mem_append_left _ ?_⟩)
    subst hlog
    simp [hashedOf]
  · exact .inl (.inl ⟨data, before, after, hlog, hopen, event, hev, hd⟩)
  · unfold M2X at h
    rw [List.nodup_append] at h
    by_cases hL : (log.flatMap LazyEvent.leaves).Nodup
    · by_cases he : e.Nodup
      · refine .inr (.inr ?_)
        by_contra hno
        refine h ⟨hL, he, fun a ha b hb hab ↦ hno ⟨b, hb, List.mem_append_right _ ?_⟩⟩
        exact hab ▸ ha
      · exact .inr (.inl he)
    · exact .inl (.inr hL)

/-- Fresh leaves after others hit if either part hits, the second with the first as guesses. -/
theorem freshHit_append {a b guesses : List Bytes} (h : FreshHit (a ++ b) guesses) :
    FreshHit a guesses ∨ FreshHit b (guesses ++ a) := by
  rcases h with h | ⟨d, hd, hg⟩
  · rw [List.nodup_append] at h
    by_cases ha : a.Nodup
    · by_cases hb : b.Nodup
      · refine .inr (.inr ?_)
        by_contra hno
        exact h ⟨ha, hb, fun x hx y hy hxy ↦ hno ⟨y, hy, List.mem_append_right _ (hxy ▸ hx)⟩⟩
      · exact .inr (.inl hb)
    · exact .inl (.inl ha)
  · rcases List.mem_append.mp hd with hd | hd
    · exact .inl (.inr ⟨d, hd, hg⟩)
    · exact .inr (.inr ⟨d, hd, List.mem_append_left _ hg⟩)

/-! ## The fresh leaves of a handle -/

/-- The matrix of level `0` before any answer is the oracle of level `0`. -/
theorem wordsAlong_nil_zero {shape : Shape} {first : Level} (rest : List Level)
    (weights : List (List E)) (words : Vector K (2 ^ shape.n))
    (coins : LaneRandomness K × List SwitchRandomness) :
    ((wordsAlong (first :: rest) weights [] (coinsInput words coins)).getD 0 fun _ ↦ []) =
      encodeFirst first (levelLanes first words.toArray coins.1) := by
  have h := iopRun_words_getElem?
    (proveWhirWith (first :: rest) (levelLanes first words.toArray coins.1) weights coins.2)
    ⟨[encodeFirst first (levelLanes first words.toArray coins.1)],
      challengesOf [], openingsOf [], []⟩ 0 Nat.zero_lt_one
  rw [List.getD_eq_getElem?_getD]
  exact congrArg (·.getD fun _ ↦ []) h

/-- The coins of `commit` are the first of the prover's coins. -/
theorem proverCoins_fst (shape : Shape) :
    (fun c ↦ c.1) <$> (proverCoins shape).toProbComp =ᵈ
      (sampleCommitRandomness shape).toProbComp := by
  simp only [proverCoins, toProbComp_bind, toProbComp_pure, map_bind, map_pure]
  conv_rhs => rw [← bind_pure (sampleCommitRandomness shape).toProbComp]
  exact EvalDistEq.bind_right _ fun r ↦ OracleComp.EvalDistEq.bind_const _ _

/-- The levels of a valid shape: the oracle of level `0` has at most `2^31` leaves. -/
theorem first_le {shape : Shape} (hv : shape.Valid) {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest)) :
    2 ^ first.logDomain ≤ 2 ^ 31 := by
  have h := length_leafSlots_le hv hl
  rw [length_leafSlots, List.map_cons, List.sum_cons] at h
  omega

/-- **The fresh leaves of a live handle hit with probability at most `2^31 (G + 2^31)` times
`leafBound`**, for `G` guesses: `newHit_le` at the first move. -/
theorem entry_fresh_le (e : LazyEntry) (hv : e.shape.Valid) (guesses : List Bytes) :
    Pr{let r ← (sampleCommitRandomness e.shape).toProbComp}[
        FreshHit ({ e with early := some r } : LazyEntry).leaves guesses] ≤
      ((2 ^ 31 * (guesses.length + 2 ^ 31) : ℕ) : ℝ≥0∞) * leafBound := by
  obtain ⟨levels, hl, hf⟩ := ladder_facts hv
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
    rcases levels with _ | ⟨f, r⟩
    · have := hf.three_le_length
      simp at this
    · exact ⟨f, r, rfl⟩
  have hnew := newHit_le hv hl [] e.words [] (fun _ ↦ True) (fun _ _ _ _ _ ↦ Iff.rfl) .sample
    guesses
  have hsize : newSize (first :: rest) [] .sample = 2 ^ first.logDomain := by
    simp [newSize, newAt, domainOf]
  rw [hsize] at hnew
  have hP := (proverCoins_fst e.shape).prEvent_eq
    (fun r ↦ FreshHit ({ e with early := some r } : LazyEntry).leaves guesses)
  rw [prEvent_map] at hP
  rw [← hP]
  refine (prEvent_mono _ _ _ fun c hc ↦ ⟨trivial, ?_⟩).trans (hnew.trans ?_)
  · calc ((2 ^ first.logDomain * (guesses.length + 2 ^ 31) : ℕ) : ℝ≥0∞) * leafBound *
          Pr{let c ← (proverCoins e.shape).toProbComp}[True]
        ≤ ((2 ^ first.logDomain * (guesses.length + 2 ^ 31) : ℕ) : ℝ≥0∞) * leafBound * 1 :=
          mul_le_mul' le_rfl (prEvent_le_one _)
      _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul' (by exact_mod_cast Nat.mul_le_mul_right _ (first_le hv hl)) le_rfl
  · simp only [LazyEntry.leaves, hl, leafContents] at hc
    rw [← wordsAlong_nil_zero rest [] e.words c] at hc
    refine ⟨0, by simp [newAt], first, ?_⟩
    rcases hc with hc | ⟨d, hd, hg⟩
    · rw [List.nodup_map_iff_inj_on List.nodup_range] at hc
      push Not at hc
      obtain ⟨x, hx, x', hx', hxx, hne⟩ := hc
      refine ⟨x, rfl, by simp [openedOf, openingsOf], List.mem_range.mp hx, .inr (.inl
        ⟨x', List.mem_range.mp hx', fun h ↦ hne (h ▸ rfl), flatMap_toBytes_injective _ _ hxx⟩)⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      exact ⟨x, rfl, by simp [openedOf, openingsOf], List.mem_range.mp hx, .inl hg⟩

/-! ## The fresh leaves of the live handles -/

/-- The leaves of a handle of a valid shape number at most `2^31`. -/
theorem slot_leaves_length_le (x : LazySlot) (hv : ∀ e, x = .live e → e.shape.Valid) :
    x.leaves.length ≤ 2 ^ 31 := by
  rcases x with _ | e | v
  · simp [LazySlot.leaves]
  · simp only [LazySlot.leaves, LazyEntry.leaves]
    split
    · rename_i first _ _ hl _
      simpa [leafContents] using first_le (hv e rfl) hl
    · simp
  · simp [LazySlot.leaves]

/-- Drawing a handle's coins keeps its shape. -/
theorem fillSlot_valid {x y : LazySlot} (hy : y ∈ support (fillSlot x).toProbComp)
    (hv : ∀ e, x = .live e → e.shape.Valid) : ∀ e, y = .live e → e.shape.Valid := by
  rintro e' rfl
  have h := strip_of_mem_fillSlot x _ hy
  rcases x with _ | e | v <;> simp only [LazySlot.strip, reduceCtorEq, LazySlot.live.injEq] at h
  have := congrArg LazyEntry.shape h
  simp only at this
  exact this ▸ hv e rfl

/-- The bound on fresh leaves of a handle against `g` guesses. -/
noncomputable def freshB (g : Nat) : ℝ≥0∞ := ((2 ^ 31 * (g + 2 ^ 31) : ℕ) : ℝ≥0∞) * leafBound

theorem freshB_mono {g g' : Nat} (h : g ≤ g') : freshB g ≤ freshB g' :=
  mul_le_mul' (by exact_mod_cast Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)) le_rfl

/-- **The coins of `commit` of the live handles, drawn, give fresh leaves that hit with
probability at most `freshB` a handle**, against the guesses and the leaves of the handles
before. -/
theorem prefill_fresh_le : ∀ (slots : List LazySlot) (G : List Bytes), ValidSlots slots →
    Pr{let S ← (prefill slots).toProbComp}[FreshHit (pendingS S) G] ≤
      slots.length * freshB (G.length + slots.length * 2 ^ 31)
  | [], G, _ => by
    simp [prefill, pendingS, FreshHit]
  | x :: slots, G, hv => by
    have hvx : ∀ e, x = .live e → e.shape.Valid := fun e he ↦ hv e (he ▸ List.mem_cons_self)
    have hvs : ValidSlots slots := fun e he ↦ hv e (List.mem_cons_of_mem _ he)
    set B := freshB (G.length + (slots.length + 1) * 2 ^ 31)
    rw [prefill_cons, toProbComp_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun y ↦ FreshHit y.leaves G) _
      (ε := slots.length * B) fun y hy hno ↦ ?_).trans ?_
    · have hlen := slot_leaves_length_le y (fillSlot_valid hy hvx)
      rw [bind_pure_comp, Rpm.Coins.toProbComp_map, prEvent_map]
      refine (prEvent_mono _ (fun S ↦ FreshHit (pendingS (y :: S)) G)
        (fun S ↦ FreshHit (pendingS S) (G ++ y.leaves)) fun S hS ↦ ?_).trans
        ((prefill_fresh_le slots (G ++ y.leaves) hvs).trans (mul_le_mul' le_rfl
          (freshB_mono (by simp only [List.length_append]; omega))))
      have h : pendingS (y :: S) = y.leaves ++ pendingS S := by simp [pendingS]
      rw [h] at hS
      exact (freshHit_append hS).resolve_left hno
    · have h1 : Pr{let y ← (fillSlot x).toProbComp}[FreshHit y.leaves G] ≤ B := by
        refine le_trans ?_ (freshB_mono (Nat.le_add_right G.length _))
        rcases x with _ | e | v
        · simp [fillSlot, LazySlot.leaves, FreshHit]
        · simp only [fillSlot, Rpm.Coins.toProbComp_map, prEvent_map, LazySlot.leaves]
          exact entry_fresh_le e (hvx e rfl) G
        · simp [fillSlot, LazySlot.leaves, FreshHit]
      calc _ ≤ B + slots.length * B := add_le_add h1 le_rfl
        _ = _ := by
          simp only [List.length_cons, B]
          push_cast
          ring

end LeanPcs.Zk

end
