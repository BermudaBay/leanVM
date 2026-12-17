module

public import LeanVM.ZkMode.MaskRank
public import LeanVM.ZkMode.Spartan

/-!
# zk-mode proofs are zero knowledge

`doc/zk-mode-192.md` §4: the composition of Lemmas Z, E, P and S by hybrids, at fixed public
challenges (honest-verifier zero knowledge of the public-coin protocol), then over any law of the
challenges that keeps the predicates (`zeroKnowledge_of_good`); the headline, with the prover's
rejection as the protocol, is `zeroKnowledge_holds` (`Reject.lean`).

**The model.** What the statement, the shape and the challenges fix is a `Run`: the stack's
variables, OOD points, claim weight and mask place, the key commitment's OOD points, the count of
padded scalars (hidden and auxiliary), the record (its rows, each side an affine form in the padded
scalars' values), the outer proof's rounds and challenges `τ`, `α`, `r`, `γ`, the key claim's `δ`,
and the two leanPCS openings. The key vector's layout and place (`Run.keyWords`, `Run.keyMaskAt`),
the key claim's weight (`Run.keyWeight`) and the verifier's value of it (`Run.keyClaimOf`) are
defined from these as `crates/zk` and `crates/verifier/src/zk` compute them. The witness fixes a
`Secret`: the plain stack and the padded scalars' values, a function of the stack's mask too (`μ`
is); the outer proof's rounds and sides are the honest prover's on the record's rows
(`Secret.outer`, `Spartan.lean`). The prover (`real`):

1. commits the stack with a uniform mask `m_S` at its place, revealing the two OOD answers and the
   claim's value `T` (`Run.stackClaim`), and opens it (`Opening.prove`);
2. sends every padded scalar as `x + k`, a fresh uniform key `k` each (Lemma P);
3. sends the outer proof: Libra's messages of a uniform mask `g` and the sides of uniform dummy rows
   `d` (Lemma S);
4. commits the key vector (dummy rows, `g`, keys; layout `Run.keyWords`) with a uniform mask `m_K`,
   revealing its two OOD answers, and opens it on the key claim.

**The simulator** (`ideal`) is given only the `Run`, that is the statement, the shape (`log_memory`,
the table heights and the rate: the documented shape leak, which fixes the counts, Lemma Rec) and
the challenges. It samples the stack's three values, the padded scalars, the sides, the Libra
messages and the key's two OOD answers uniformly, computes the key claim's value as the verifier does
(`Run.keyClaimOf`), and runs each opening's simulator on its claim.

**The hybrids**, with their distances:

| step | lemma | distance |
| --- | --- | --- |
| `real` → `hybrid₁`: the key opening simulated | Z (`hZK`) | `εK` |
| `hybrid₁` → `hybrid₂`: the stack opening simulated | Z (`hZS`) | `εS` |
| `hybrid₂` → `hybrid₃`: the key's OOD answers uniform | E, rank 6 | `0` |
| `hybrid₃` → `hybrid₄`: the padded scalars uniform | P | `0` |
| `hybrid₄` → `hybrid₅`: the outer proof uniform | S | `1/2^192` |
| `hybrid₅` → `ideal`: the stack's three values uniform | E, rank 9 | `0` |

**Hypotheses.** `Run.Good`, the predicates the prover checks and the simulator keeps alike (§4.1):
every challenge keeps them (`zeroKnowledge_of_good`, the prover's rejection), or they fail with
probability at most `δ`, which adds `δ` (`zeroKnowledge_of_bad_le`), or the prover draws again
and the verifier rejects on a failure, which adds nothing (`zeroKnowledge_holds`,
`Reject.lean`); their ranks are reached at every size (`stack_rank_witness`, `key_rank_witness`,
`Witness.lean`), and for uniform public coins
`δ ≤ 60/2^64 + (2 m_S + 2 m_K + 3 l + 2)/2^192` (`pr_not_good_le`, `zeroKnowledge_of_uniform`,
`Delta.lean`). And three named ones:

* `hZS`, `hZK : Opening.Zk`: each leanPCS opening is `ε`-simulatable from its claim, for every
  committed vector. This is Lemma Z in this model's form. `LeanPcs.Zk.zeroKnowledge_holds` and
  `LeanPcs.Zk.weightedZeroKnowledge_holds` prove it in the random-permutation model, one opening of
  one fresh commitment against a distinguisher of `Q` permutation calls, with
  `ε = zeroKnowledgeBound Q`; deriving `Opening.Zk` from them for the two openings of one zk proof,
  whose simulator shares the permutation with the walk's Fiat-Shamir, is not done here.
* `Secret.RowsHold`: the witness satisfies the record, each row `a * b = c` at its values (the
  plain walk's completeness). With `α ≠ 0` it gives `Secret.KeyClaimComplete`, the outer Spartan's
  completeness (`Secret.keyClaimComplete`): the honest key claim's value is the verifier's function
  of the sent padded scalars and the revealed outer proof.

Lemma Rec is in the model's types: the counts, the record's rows, the weights and the places are the
`Run`'s, so the witness cannot change them. `Rec.lean` proves it of a transcription of the Rust's
recorder: the record's shape is its program's, its counts its Const/Node tags', the keys' weights in
`pull_back` and the key vector's place the shape's (`Rec.run_shape`, `Rec.srun_counts`, `Rec.keys_eq`,
`Rec.keyPlace_eq`). `README.md` cites the Rust for `x + k` and lists what stays modelled;
`cli/ZkViewCheck.lean` compares this model's view with one Rust proof's.
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM.Parameters LeanVM.Protocol.Verifier

/-! ## The model -/

/-- **A leanPCS opening** of a committed vector, real and simulated from its claim. -/
structure Opening (Claim Proof : Type) where
  prove : (Nat → K) → Coins Proof
  simulate : Claim → Coins Proof

/-- **Lemma Z in the model's form**: for every committed vector, the real opening is within `ε` of
the simulator's on the vector's claim. -/
def Opening.Zk {Claim Proof : Type} (o : Opening Claim Proof) (claim : (Nat → K) → Claim) (ε : Rat) :
    Prop :=
  ∀ words, Close (o.prove words) (o.simulate (claim words)) ε

/-- The outer proof's revealed values: Libra's messages and the sides. -/
abbrev OuterView (rounds : Nat) : Type := (E × (Fin rounds → E × E)) × ((E × E) × E)

/-- **An affine form** `c + Σ_i λ_i v_i` in the padded scalars' values. -/
abbrev Affine (n : Nat) : Type := E × (Fin n → E)

def Affine.eval {n : Nat} (f : Affine n) (v : Fin n → E) : E := f.1 + ∑ i, f.2 i * v i

theorem Affine.eval_add {n : Nat} (f : Affine n) (v w : Fin n → E) :
    f.eval (v + w) = f.eval v + ∑ i, f.2 i * w i := by
  simp only [Affine.eval, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc]

/-- The dummy row `(u, v, uv)`. -/
def dummyRow (uv : E × E) : Fin 3 → E := ![uv.1, uv.2, uv.1 * uv.2]

/-- **What the statement, the shape and the challenges fix.** -/
structure Run (PS PK : Type) where
  /-- The stack's variables, OOD points, claim weight `W` and mask place. -/
  stackVars : Nat
  stackOod : List E × List E
  stackWeight : Nat → E
  stackMaskAt : Nat
  /-- The key commitment's OOD points. -/
  keyOod : List E × List E
  /-- The padded scalars, hidden then auxiliary. -/
  padded : Nat
  /-- The record's rows `a * b = c`, each side an affine form in the padded scalars' values
  `sent + key`: its nodes expanded onto the keys, as `Recorder::pull_back` does (`record.rs:205`). -/
  rows : Nat
  record : Fin rows → Fin 3 → Affine padded
  /-- The outer proof's variables, room for the record's rows and the two dummy rows (`log_rows`,
  `spartan.rs:33`). -/
  rounds : Nat
  rows_fit : rows + 2 ≤ 2 ^ rounds
  /-- The outer proof's challenges `τ`, `α`, the rounds' `r`, `γ`, then the key claim's `δ`. -/
  tau : Fin rounds → E
  alpha : E
  point : Fin rounds → E
  gamma : E
  delta : E
  stackOpening : Opening (Fin 3 → E) PS
  keyOpening : Opening ((Fin 2 → E) × E) PK

namespace Run

variable {PS PK : Type} (r : Run PS PK)

/-- `eq(r, x)`. -/
def eqr (x : Nat) : E := eqk (List.ofFn r.point) x

/-- The dummy rows' weights `e₁ = eq(r, rows)` and `e₂ = eq(r, rows + 1)` (`outer.rs:82`). -/
def e₁ : E := r.eqr r.rows

def e₂ : E := r.eqr (r.rows + 1)

/-- Where the keys start in the key vector, past the 6 dummy entries and the mask's `1 + 2l`
(`KeyShape::keys_at`, `outer.rs:52`), and its length (`KeyShape::entries`, `outer.rs:57`). -/
def keysAt : Nat := 6 + (1 + 2 * r.rounds)

def entries : Nat := r.keysAt + r.padded

/-- The key commitment's variables and mask place (`key_stack`, `verify.rs:46`). -/
def keyVars : Nat := (keyPlace r.entries).1

def keyMaskAt : Nat := (keyPlace r.entries).2

/-- The dummy rows' six entries `u₁, v₁, u₁v₁, u₂, v₂, u₂v₂`. -/
def dummyEntry (d : (E × E) × (E × E)) : Nat → E
  | 0 => d.1.1 | 1 => d.1.2 | 2 => d.1.1 * d.1.2 | 3 => d.2.1 | 4 => d.2.2 | _ => d.2.1 * d.2.2

/-- **The key vector's entry `e`** (`outer.rs:6-7`): the dummy rows, the mask `g_c, g_00, g_01, …`,
the keys. -/
def keyEntry (g : E × (Fin r.rounds → E × E)) (d : (E × E) × (E × E)) (keys : Fin r.padded → E)
    (e : Nat) : E :=
  if e < 6 then dummyEntry d e
  else if e = 6 then g.1
  else if h : 6 < e ∧ e < r.keysAt then
    (if (e - 7) % 2 = 0 then Prod.fst else Prod.snd) (g.2 ⟨(e - 7) / 2, by unfold keysAt at h; omega⟩)
  else if h : r.keysAt ≤ e ∧ e < r.entries then keys ⟨e - r.keysAt, by unfold entries at h; omega⟩ else 0

/-- **The key vector's words** (§2.3): entry `e`'s limbs at words `4e`, `4e + 1`, `4e + 2`, word
`4e + 3` zero. -/
def keyWords (g : E × (Fin r.rounds → E × E)) (d : (E × E) × (E × E)) (keys : Fin r.padded → E)
    (i : Nat) : K :=
  match i % 4 with
  | 0 => (r.keyEntry g d keys (i / 4)).limb 0
  | 1 => (r.keyEntry g d keys (i / 4)).limb 1
  | 2 => (r.keyEntry g d keys (i / 4)).limb 2
  | _ => 0

/-- The row claim's weight on padded scalar `i`: `Σ_x eq(r, x) Σ_s γ^s λ_(x,s,i)` (`row_claim`,
`outer.rs:68-80`). -/
def keyPull (i : Fin r.padded) : E :=
  ∑ x : Fin r.rows, r.eqr x * ∑ k : Fin 3, r.gamma ^ (k : Nat) * (r.record x k).2 i

/-- **The row claim's weight on entry `e`** (`outer.rs:81-89`): `eq(r, rows + k) γ^s` on dummy row
`k`'s side `s`, the pull-back on the keys. -/
def rowEntry (e : Nat) : E :=
  if e < 6 then r.eqr (r.rows + e / 3) * r.gamma ^ (e % 3)
  else if h : r.keysAt ≤ e ∧ e < r.entries then r.keyPull ⟨e - r.keysAt, by unfold entries at h; omega⟩
  else 0

/-- **The mask claim's weight on entry `e`**: `1, r_0, r_0², r_1, …` (`mask_weight`, `spartan.rs:44`)
on the mask's entries (`outer.rs:107`). -/
def maskEntry (e : Nat) : E :=
  if e = 6 then 1
  else if h : 6 < e ∧ e < r.keysAt then
    r.point ⟨(e - 7) / 2, by unfold keysAt at h; omega⟩ ^ ((e - 7) % 2 + 1)
  else 0

/-- **The key claim's weight on the words**: entry `e` weighs `c_e`, the row claim's plus `δ` the
mask claim's (`verify.rs:258`), as `(c_e, c_e y, c_e y², 0)` on words `4e .. 4e + 3`
(`key_word_weights`, `verify.rs:56`). -/
def keyWeight (i : Nat) : E :=
  if i % 4 < 3 then (r.rowEntry (i / 4) + r.delta * r.maskEntry (i / 4)) * y ^ (i % 4) else 0

/-- **The mask claim's value** (`spartan.rs:63-74`): the rounds' chain from `α s_g`, then
`g(r) = (claim + ab + c) / α`. -/
def maskValue (o : OuterView r.rounds) : E :=
  (sumcheckFinal (r.alpha * o.1.1) (List.ofFn fun i ↦ (r.tau i, o.1.2 i, r.point i)) +
    o.2.1.1 * o.2.1.2 + o.2.2) * r.alpha⁻¹

/-- **The row claim's value** (`spartan.rs:80`, `outer.rs:90`): `a + γ(b + γc)` plus the record's
share at the sent scalars, pulled back (the constants and the sent values of `pull_back`). -/
def rowValue (sent : Fin r.padded → E) (o : OuterView r.rounds) : E :=
  o.2.1.1 + r.gamma * (o.2.1.2 + r.gamma * o.2.2) +
    ∑ x : Fin r.rows, r.eqr x * ∑ k : Fin 3, r.gamma ^ (k : Nat) * (r.record x k).eval sent

/-- **The verifier's value of the key claim** (`verify.rs:259`), from the padded scalars and the outer
proof: the row claim's plus `δ` the mask claim's. -/
def keyClaimOf (sent : Fin r.padded → E) (o : OuterView r.rounds) : E :=
  r.rowValue sent o + r.delta * r.maskValue o

/-- The stack's three revealed values: its two OOD answers and `T`. -/
def stackClaim (w : Nat → K) : Fin 3 → E :=
  fun k ↦ reveal (2 ^ r.stackVars) (stackWeights r.stackVars r.stackOod.1 r.stackOod.2 r.stackWeight k) w

/-- The key commitment's two OOD answers. -/
def keyOodOf (w : Nat → K) : Fin 2 → E :=
  fun k ↦ reveal (2 ^ r.keyVars) (keyWeights r.keyVars r.keyOod.1 r.keyOod.2 k) w

/-- The key opening's claim: the OOD answers and `⟨W_K, words⟩`. -/
def keyClaim (w : Nat → K) : (Fin 2 → E) × E := (r.keyOodOf w, reveal (2 ^ r.keyVars) r.keyWeight w)

/-- The key commitment's mask fits its words. -/
theorem key_fits : r.keyMaskAt + 16 ≤ 2 ^ r.keyVars := keyPlace_fits r.entries

/-- **The predicates on public values** the prover checks, proving again on a failure, and the
simulator keeps alike (§4.1): the masks fit and have full rank (Lemma E), `α ≠ 0`, `e₁, e₂ ≠ 0` and
`e₁ ≠ e₂` (Lemma S). -/
structure Good : Prop where
  stackOod_length : r.stackOod.1.length = r.stackVars ∧ r.stackOod.2.length = r.stackVars
  stack_fits : r.stackMaskAt + 16 ≤ 2 ^ r.stackVars
  stack_rank :
    (maskMatrix 16 (stackWeights r.stackVars r.stackOod.1 r.stackOod.2 r.stackWeight) r.stackMaskAt).rank = 9
  key_rank : (maskMatrix 16 (keyWeights r.keyVars r.keyOod.1 r.keyOod.2) r.keyMaskAt).rank = 6
  alpha_ne : r.alpha ≠ 0
  e₁_ne : r.e₁ ≠ 0
  e₂_ne : r.e₂ ≠ 0
  e₁₂_ne : r.e₁ ≠ r.e₂

end Run

/-- **What the witness fixes**, at the stack mask `m_S`: the plain stack and the padded scalars'
values. -/
structure Secret {PS PK : Type} (r : Run PS PK) where
  stack : Nat → K
  values : (Fin 16 → K) → Fin r.padded → E

namespace Secret

variable {PS PK : Type} {r : Run PS PK} (s : Secret r)

/-- Side `k` of the outer system's row `x`: the record's at the values, the two dummy rows, then
zeros. -/
def table (mS : Fin 16 → K) (d : (E × E) × (E × E)) (k : Fin 3) (x : Nat) : E :=
  if h : x < r.rows then (r.record ⟨x, h⟩ k).eval (s.values mS)
  else if x = r.rows then dummyRow d.1 k
  else if x = r.rows + 1 then dummyRow d.2 k else 0

/-- The record rows' share of side `k` at `r`: `Σ_(x < rows) eq(r, x) side_x`. -/
def share (mS : Fin 16 → K) (k : Fin 3) : E := ∑ x : Fin r.rows, r.eqr x * (r.record x k).eval (s.values mS)

/-- **The honest rounds** of `A B + C` over the outer system's rows (`spartan.rs:139-158`). -/
def rounds (mS : Fin 16 → K) (d : (E × E) × (E × E)) : Fin r.rounds → E × E :=
  honestRounds r.rounds (s.table mS d 0) (s.table mS d 1) (s.table mS d 2) r.tau r.point

/-- The outer proof's revealed values at the stack mask `mS`, Libra mask `g` and dummy rows `d`. -/
def outer (mS : Fin 16 → K) (g : E × (Fin r.rounds → E × E)) (d : (E × E) × (E × E)) :
    OuterView r.rounds :=
  (libraMessages r.tau r.alpha (fun i ↦ (s.rounds mS d i).1) (fun i ↦ (s.rounds mS d i).2) g,
    sides (s.share mS 0) (s.share mS 1) (s.share mS 2) r.e₁ r.e₂ d)

/-- **The witness satisfies the record**: its rows `a * b = c` hold at the values. -/
def RowsHold : Prop :=
  ∀ mS (x : Fin r.rows),
    (r.record x 0).eval (s.values mS) * (r.record x 1).eval (s.values mS) = (r.record x 2).eval (s.values mS)

/-- **The outer Spartan's completeness**: the honest key claim's value is the verifier's, from the
sent padded scalars and the revealed outer proof. -/
def KeyClaimComplete : Prop :=
  ∀ (mS : Fin 16 → K) g d (keys : Fin r.padded → E) (mK : Fin 16 → K),
    reveal (2 ^ r.keyVars) r.keyWeight (placeMask (r.keyWords g d keys) r.keyMaskAt mK) =
      r.keyClaimOf (s.values mS + keys) (s.outer mS g d)

end Secret

/-! ## The outer Spartan's completeness -/

section Complete

open Finset

theorem sum_range_four_mul {M : Type} [AddCommMonoid M] (f : Nat → M) (m : Nat) :
    ∑ i ∈ range (4 * m), f i = ∑ e ∈ range m, (f (4 * e) + f (4 * e + 1) + f (4 * e + 2) + f (4 * e + 3)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    abel

/-- A weight that vanishes from the mask's place on reveals the data alone. -/
theorem reveal_placeMask_of_zero {m N : Nat} (c : Nat → E) (data : Nat → K) (start : Nat) (mask : Fin m → K)
    (hc : ∀ i, start ≤ i → c i = 0) : reveal N c (placeMask data start mask) = reveal N c data := by
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : start ≤ i
  · rw [hc i h, zero_mul, zero_mul]
  · simp [placeMask, h]

theorem fin_mk_eq {n a : Nat} (h : a < n) (j : Fin n) (e : a = j) : (⟨a, h⟩ : Fin n) = j := Fin.ext e

namespace Run

variable {PS PK : Type} (r : Run PS PK) (g : E × (Fin r.rounds → E × E)) (d : (E × E) × (E × E))
  (keys : Fin r.padded → E)

theorem rowEntry_past {e : Nat} (h : r.entries ≤ e) : r.rowEntry e = 0 := by
  unfold rowEntry entries keysAt at *
  split_ifs <;> first | rfl | (exfalso; omega)

theorem maskEntry_past {e : Nat} (h : r.entries ≤ e) : r.maskEntry e = 0 := by
  unfold maskEntry entries keysAt at *
  split_ifs <;> first | rfl | (exfalso; omega)

/-- **The key claim's value is `Σ_e c_e entry_e`**: the mask's words weigh zero, and each entry's
three words carry its limbs. -/
theorem reveal_keyWeight (mK : Fin 16 → K) :
    reveal (2 ^ r.keyVars) r.keyWeight (placeMask (r.keyWords g d keys) r.keyMaskAt mK) =
      ∑ e ∈ range r.entries, (r.rowEntry e + r.delta * r.maskEntry e) * r.keyEntry g d keys e := by
  have hpast : ∀ i, 4 * r.entries ≤ i → r.keyWeight i = 0 := fun i hi ↦ by
    unfold keyWeight
    split_ifs
    · rw [r.rowEntry_past (by omega), r.maskEntry_past (by omega)]; simp
    · rfl
  have hstart := keyPlace_past r.entries
  have hN : 4 * r.entries ≤ 2 ^ r.keyVars := by
    have := r.key_fits; unfold keyMaskAt at this; omega
  rw [reveal_placeMask_of_zero _ _ _ _ fun i hi ↦ hpast i (by unfold keyMaskAt at hi; omega), reveal,
    ← sum_range_add_sum_Ico _ hN, sum_eq_zero (s := Ico _ _) fun i hi ↦ by
      rw [hpast i (mem_Ico.mp hi).1, zero_mul], add_zero, sum_range_four_mul]
  refine sum_congr rfl fun e _ ↦ ?_
  have h0 : 4 * e % 4 = 0 := by omega
  have h1 : (4 * e + 1) % 4 = 1 := by omega
  have h2 : (4 * e + 2) % 4 = 2 := by omega
  have h3 : (4 * e + 3) % 4 = 3 := by omega
  have q0 : 4 * e / 4 = e := by omega
  have q1 : (4 * e + 1) / 4 = e := by omega
  have q2 : (4 * e + 2) / 4 = e := by omega
  simp only [keyWeight, keyWords, h0, h1, h2, h3, q0, q1, q2]
  conv_rhs => rw [E.eq_sum_limbs (r.keyEntry g d keys e)]
  simp only [Nat.ofNat_pos, Nat.one_lt_ofNat, ite_true, ite_false, pow_zero, pow_one,
    lt_self_iff_false, zero_mul, add_zero, show (2 : Nat) < 3 by norm_num]
  ring

/-- **The key vector by blocks**: the dummy rows, `g_c`, the mask's pairs, the keys. -/
theorem sum_entries (f : Nat → E) :
    ∑ e ∈ range r.entries, f e = ∑ e ∈ range 6, f e + f 6 +
      ∑ j : Fin r.rounds, (f (7 + 2 * j) + f (8 + 2 * j)) + ∑ i : Fin r.padded, f (r.keysAt + i) := by
  rw [entries, sum_range_add, keysAt, sum_range_add, sum_range_add, sum_range_one, sum_range_two_mul,
    Finset.sum_range, Finset.sum_range]
  rw [Finset.sum_range fun x ↦ f (6 + (1 + 2 * r.rounds) + x), add_zero, ← add_assoc]
  congr 2
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  rw [show 6 + (1 + 2 * (j : Nat)) = 7 + 2 * j by ring, show 6 + (1 + (2 * (j : Nat) + 1)) = 8 + 2 * j by ring]

theorem keyEntry_lo (j : Fin r.rounds) : r.keyEntry g d keys (7 + 2 * j) = (g.2 j).1 := by
  unfold keyEntry keysAt
  split_ifs <;> first | (exfalso; omega) | rw [fin_mk_eq _ j (by omega)]

theorem keyEntry_hi (j : Fin r.rounds) : r.keyEntry g d keys (8 + 2 * j) = (g.2 j).2 := by
  unfold keyEntry keysAt
  split_ifs <;> first | (exfalso; omega) | rw [fin_mk_eq _ j (by omega)]

theorem keyEntry_key (i : Fin r.padded) : r.keyEntry g d keys (r.keysAt + i) = keys i := by
  have h₁ : r.keysAt = 7 + 2 * r.rounds := by unfold keysAt; omega
  have h₂ : r.entries = r.keysAt + r.padded := rfl
  unfold keyEntry
  split_ifs <;> first | (exfalso; omega) | rw [fin_mk_eq _ i (by omega)]

theorem rowEntry_mid {e : Nat} (h₁ : 6 ≤ e) (h₂ : e < r.keysAt) : r.rowEntry e = 0 := by
  unfold rowEntry
  split_ifs <;> first | rfl | (exfalso; omega)

theorem rowEntry_key (i : Fin r.padded) : r.rowEntry (r.keysAt + i) = r.keyPull i := by
  have h₁ : r.keysAt = 7 + 2 * r.rounds := by unfold keysAt; omega
  have h₂ : r.entries = r.keysAt + r.padded := rfl
  unfold rowEntry
  split_ifs <;> first | (exfalso; omega) | rw [fin_mk_eq _ i (by omega)]

theorem maskEntry_lo (j : Fin r.rounds) : r.maskEntry (7 + 2 * j) = r.point j := by
  unfold maskEntry keysAt
  split_ifs <;> first | (exfalso; omega) |
    rw [show (7 + 2 * (j : Nat) - 7) % 2 + 1 = 1 by omega, pow_one, fin_mk_eq _ j (by omega)]

theorem maskEntry_hi (j : Fin r.rounds) : r.maskEntry (8 + 2 * j) = r.point j ^ 2 := by
  unfold maskEntry keysAt
  split_ifs <;> first | (exfalso; omega) |
    rw [show (8 + 2 * (j : Nat) - 7) % 2 + 1 = 2 by omega, fin_mk_eq _ j (by omega)]

theorem rowEntry_lo (j : Fin r.rounds) : r.rowEntry (7 + 2 * j) = 0 :=
  r.rowEntry_mid (by omega) (by unfold keysAt; omega)

theorem rowEntry_hi (j : Fin r.rounds) : r.rowEntry (8 + 2 * j) = 0 :=
  r.rowEntry_mid (by omega) (by unfold keysAt; omega)

theorem maskEntry_key (i : Fin r.padded) : r.maskEntry (r.keysAt + i) = 0 := by
  unfold maskEntry keysAt
  split_ifs <;> first | rfl | (exfalso; omega)

/-- **The key claim's value, by parts**: the dummy rows' share of the row claim, the keys', and `δ`
the mask claim's `g(r)`. -/
theorem keyClaim_parts (mK : Fin 16 → K) :
    reveal (2 ^ r.keyVars) r.keyWeight (placeMask (r.keyWords g d keys) r.keyMaskAt mK) =
      r.e₁ * (d.1.1 + r.gamma * d.1.2 + r.gamma ^ 2 * (d.1.1 * d.1.2)) +
        r.e₂ * (d.2.1 + r.gamma * d.2.2 + r.gamma ^ 2 * (d.2.1 * d.2.2)) + ∑ i, r.keyPull i * keys i +
        r.delta * (g.1 + ∑ j, ((g.2 j).1 + (g.2 j).2 * r.point j) * r.point j) := by
  rw [r.reveal_keyWeight, sum_entries]
  simp only [keyEntry_lo, keyEntry_hi, keyEntry_key, maskEntry_lo, maskEntry_hi, maskEntry_key, rowEntry_key,
    rowEntry_lo, rowEntry_hi, r.rowEntry_mid (show 6 ≤ 6 by omega) (by unfold keysAt; omega)]
  simp [sum_range_succ, rowEntry, maskEntry, keyEntry, dummyEntry, e₁, e₂]
  rw [mul_add r.delta, mul_sum, sum_congr rfl fun j _ ↦ show r.delta * (((g.2 j).1 + (g.2 j).2 * r.point j) *
    r.point j) = r.delta * r.point j * (g.2 j).1 + r.delta * r.point j ^ 2 * (g.2 j).2 by ring]
  ring

end Run

namespace Secret

variable {PS PK : Type} {r : Run PS PK} (s : Secret r) (mS : Fin 16 → K) (d : (E × E) × (E × E))

/-- **The outer system's sum is zero** when the witness satisfies the record: every row, the dummy
rows too, has `a b + c = 0`. -/
theorem zeroSum_table (h : s.RowsHold) :
    zeroSum (s.table mS d 0) (s.table mS d 1) (s.table mS d 2) (List.ofFn r.tau) = 0 := by
  refine sum_eq_zero fun x _ ↦ ?_
  unfold table
  split_ifs
  · rw [h mS, CharTwo.add_self_eq_zero, mul_zero]
  all_goals simp [dummyRow, CharTwo.add_self_eq_zero]

/-- **A side's multilinear extension at `r`**: the record's share and the dummy rows'. -/
theorem sum_table (k : Fin 3) :
    ∑ x ∈ range (2 ^ r.rounds), r.eqr x * s.table mS d k x =
      s.share mS k + r.e₁ * dummyRow d.1 k + r.e₂ * dummyRow d.2 k := by
  rw [← sum_range_add_sum_Ico _ r.rows_fit, sum_eq_zero (s := Ico _ _) fun x hx ↦ by
    have := mem_Ico.mp hx
    simp only [table]
    split_ifs <;> first | (exfalso; omega) | simp, add_zero, sum_range_succ, sum_range_succ, Finset.sum_range]
  simp [table, share, Run.e₁, Run.e₂]

/-- **The mask claim's value at the honest outer proof is `g(r)`**: the chain ends at
`F(r) + α g(r)`, `F(r) = ab + c` (`sumcheck_complete`). -/
theorem maskValue_outer (hα : r.alpha ≠ 0) (h : s.RowsHold) (g : E × (Fin r.rounds → E × E)) :
    r.maskValue (s.outer mS g d) = g.1 + ∑ j, ((g.2 j).1 + (g.2 j).2 * r.point j) * r.point j := by
  have hc := sumcheck_complete r.rounds (s.table mS d 0) (s.table mS d 1) (s.table mS d 2) r.tau r.point
    r.alpha g.1 g.2
  rw [s.zeroSum_table mS d h, zero_add, foldN_zero, foldN_zero, foldN_zero] at hc
  have h0 := s.sum_table mS d 0
  have h1 := s.sum_table mS d 1
  have h2 := s.sum_table mS d 2
  simp only [Run.eqr] at h0 h1 h2
  rw [h0, h1, h2] at hc
  unfold Run.maskValue outer libraMessages rounds
  dsimp only
  rw [hc]
  have key : ∀ P Q W G : E, (P * Q + W + r.alpha * G + P * Q + W) * r.alpha⁻¹ = G := fun P Q W G ↦ by
    rw [show P * Q + W + r.alpha * G + P * Q + W = r.alpha * G by
      linear_combination (P * Q + W) * CharTwo.two_eq_zero (R := E), mul_comm, inv_mul_cancel_left₀ hα]
  simp only [sides, dummyRow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact key _ _ _ _

/-- **The row claim's value at the honest outer proof**: the record's shares cancel, leaving the
dummy rows' and the keys' parts. -/
theorem rowValue_outer (g : E × (Fin r.rounds → E × E)) (keys : Fin r.padded → E) :
    r.rowValue (s.values mS + keys) (s.outer mS g d) =
      r.e₁ * (d.1.1 + r.gamma * d.1.2 + r.gamma ^ 2 * (d.1.1 * d.1.2)) +
        r.e₂ * (d.2.1 + r.gamma * d.2.2 + r.gamma ^ 2 * (d.2.1 * d.2.2)) + ∑ i, r.keyPull i * keys i := by
  have hs : ∑ x : Fin r.rows, r.eqr x * ∑ k : Fin 3, r.gamma ^ (k : Nat) * (r.record x k).eval (s.values mS) =
      s.share mS 0 + r.gamma * s.share mS 1 + r.gamma ^ 2 * s.share mS 2 := by
    simp only [share, mul_sum, ← sum_add_distrib, Fin.sum_univ_three]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  have hk : ∑ x : Fin r.rows, r.eqr x * ∑ k : Fin 3, r.gamma ^ (k : Nat) * ∑ i, (r.record x k).2 i * keys i =
      ∑ i, r.keyPull i * keys i := by
    simp only [Run.keyPull, sum_mul, mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset (Fin r.padded)))]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun i _ ↦ by ring
  simp only [Run.rowValue, outer, sides, Affine.eval_add, mul_add, sum_add_distrib]
  rw [hs, hk]
  linear_combination (s.share mS 0 + r.gamma * s.share mS 1 + r.gamma ^ 2 * s.share mS 2) *
    CharTwo.two_eq_zero (R := E)

/-- **The outer Spartan is complete**: when the witness satisfies the record, the honest key claim's
value is the verifier's, from the sent padded scalars and the revealed outer proof (`α ≠ 0`, a
predicate of `Run.Good`). -/
theorem keyClaimComplete (hα : r.alpha ≠ 0) (h : s.RowsHold) : s.KeyClaimComplete := by
  intro mS g d keys mK
  rw [r.keyClaim_parts, Run.keyClaimOf, s.rowValue_outer, s.maskValue_outer mS d hα h]

end Secret

end Complete

/-- **The view** of a zk proof: the stack's three values and opening, the padded scalars, the outer
proof, the key's two OOD answers and opening. -/
abbrev View {PS PK : Type} (r : Run PS PK) : Type :=
  (Fin 3 → E) × PS × (Fin r.padded → E) × OuterView r.rounds × (Fin 2 → E) × PK

variable {PS PK : Type}

/-- **The honest prover's view**. -/
def real (r : Run PS PK) (s : Secret r) : Coins (View r) := do
  let mS ← uniformFn LeanPcs.uniformWord 16
  let πS ← r.stackOpening.prove (placeMask s.stack r.stackMaskAt mS)
  let keys ← uniformFn LeanPcs.uniformElement r.padded
  let d ← dummies
  let g ← libraMask r.rounds
  let mK ← uniformFn LeanPcs.uniformWord 16
  let πK ← r.keyOpening.prove (placeMask (r.keyWords g d keys) r.keyMaskAt mK)
  pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, s.values mS + keys, s.outer mS g d,
    r.keyOodOf (placeMask (r.keyWords g d keys) r.keyMaskAt mK), πK)

/-- **The simulator's view**, from the `Run` alone. -/
def ideal (r : Run PS PK) : Coins (View r) := do
  let cS ← uniformFn LeanPcs.uniformElement 3
  let πS ← r.stackOpening.simulate cS
  let sent ← uniformFn LeanPcs.uniformElement r.padded
  let t ← uniformTriple
  let m ← libraMask r.rounds
  let oK ← uniformFn LeanPcs.uniformElement 2
  let πK ← r.keyOpening.simulate (oK, r.keyClaimOf sent (m, t))
  pure (cS, πS, sent, (m, t), oK, πK)

/-! ## The hybrids -/

/-- The key opening simulated. -/
def hybrid₁ (r : Run PS PK) (s : Secret r) : Coins (View r) := do
  let mS ← uniformFn LeanPcs.uniformWord 16
  let πS ← r.stackOpening.prove (placeMask s.stack r.stackMaskAt mS)
  let keys ← uniformFn LeanPcs.uniformElement r.padded
  let d ← dummies
  let g ← libraMask r.rounds
  let mK ← uniformFn LeanPcs.uniformWord 16
  let πK ← r.keyOpening.simulate (r.keyOodOf (placeMask (r.keyWords g d keys) r.keyMaskAt mK),
    r.keyClaimOf (s.values mS + keys) (s.outer mS g d))
  pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, s.values mS + keys, s.outer mS g d,
    r.keyOodOf (placeMask (r.keyWords g d keys) r.keyMaskAt mK), πK)

/-- Both openings simulated. -/
def hybrid₂ (r : Run PS PK) (s : Secret r) : Coins (View r) := do
  let mS ← uniformFn LeanPcs.uniformWord 16
  let πS ← r.stackOpening.simulate (r.stackClaim (placeMask s.stack r.stackMaskAt mS))
  let keys ← uniformFn LeanPcs.uniformElement r.padded
  let d ← dummies
  let g ← libraMask r.rounds
  let mK ← uniformFn LeanPcs.uniformWord 16
  let πK ← r.keyOpening.simulate (r.keyOodOf (placeMask (r.keyWords g d keys) r.keyMaskAt mK),
    r.keyClaimOf (s.values mS + keys) (s.outer mS g d))
  pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, s.values mS + keys, s.outer mS g d,
    r.keyOodOf (placeMask (r.keyWords g d keys) r.keyMaskAt mK), πK)

/-- The key's OOD answers uniform. -/
def hybrid₃ (r : Run PS PK) (s : Secret r) : Coins (View r) := do
  let mS ← uniformFn LeanPcs.uniformWord 16
  let πS ← r.stackOpening.simulate (r.stackClaim (placeMask s.stack r.stackMaskAt mS))
  let keys ← uniformFn LeanPcs.uniformElement r.padded
  let d ← dummies
  let g ← libraMask r.rounds
  let oK ← uniformFn LeanPcs.uniformElement 2
  let πK ← r.keyOpening.simulate (oK, r.keyClaimOf (s.values mS + keys) (s.outer mS g d))
  pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, s.values mS + keys, s.outer mS g d, oK, πK)

/-- The padded scalars uniform. -/
def hybrid₄ (r : Run PS PK) (s : Secret r) : Coins (View r) := do
  let mS ← uniformFn LeanPcs.uniformWord 16
  let πS ← r.stackOpening.simulate (r.stackClaim (placeMask s.stack r.stackMaskAt mS))
  let sent ← uniformFn LeanPcs.uniformElement r.padded
  let d ← dummies
  let g ← libraMask r.rounds
  let oK ← uniformFn LeanPcs.uniformElement 2
  let πK ← r.keyOpening.simulate (oK, r.keyClaimOf sent (s.outer mS g d))
  pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, sent, s.outer mS g d, oK, πK)

/-- The outer proof uniform. -/
def hybrid₅ (r : Run PS PK) (s : Secret r) : Coins (View r) := do
  let mS ← uniformFn LeanPcs.uniformWord 16
  let πS ← r.stackOpening.simulate (r.stackClaim (placeMask s.stack r.stackMaskAt mS))
  let sent ← uniformFn LeanPcs.uniformElement r.padded
  let t ← uniformTriple
  let m ← libraMask r.rounds
  let oK ← uniformFn LeanPcs.uniformElement 2
  let πK ← r.keyOpening.simulate (oK, r.keyClaimOf sent (m, t))
  pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, sent, (m, t), oK, πK)

section Steps

variable (r : Run PS PK) (s : Secret r)

theorem real_close_hybrid₁ {εK : Rat} (hZK : r.keyOpening.Zk r.keyClaim εK)
    (hcomp : s.KeyClaimComplete) : Close (real r s) (hybrid₁ r s) εK := by
  refine Close.bind_right _ fun mS ↦ Close.bind_right _ fun πS ↦ Close.bind_right _ fun keys ↦
    Close.bind_right _ fun d ↦ Close.bind_right _ fun g ↦ Close.bind_right _ fun mK ↦ ?_
  have h := hZK (placeMask (r.keyWords g d keys) r.keyMaskAt mK)
  rw [Run.keyClaim, hcomp mS g d keys mK] at h
  exact h.bind_left _

theorem hybrid₁_close_hybrid₂ {εS : Rat} (hZS : r.stackOpening.Zk r.stackClaim εS) :
    Close (hybrid₁ r s) (hybrid₂ r s) εS :=
  Close.bind_right _ fun mS ↦ (hZS (placeMask s.stack r.stackMaskAt mS)).bind_left _

theorem hybrid₂_close_hybrid₃ (hr : r.Good) : Close (hybrid₂ r s) (hybrid₃ r s) 0 := by
  refine Close.bind_right _ fun mS ↦ Close.bind_right _ fun πS ↦ Close.bind_right _ fun keys ↦
    Close.bind_right _ fun d ↦ Close.bind_right _ fun g ↦ ?_
  have hE := reveals_uniform (keyWeights r.keyVars r.keyOod.1 r.keyOod.2) (r.keyWords g d keys)
    r.keyMaskAt r.key_fits hr.key_rank
  have h := (close_of_uniformOn hE (uniformFn_uniformOn LeanPcs.uniformElement_uniformOn 2)).bind_left
    fun oK ↦ (do
      let πK ← r.keyOpening.simulate (oK, r.keyClaimOf (s.values mS + keys) (s.outer mS g d))
      pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, s.values mS + keys, s.outer mS g d,
        oK, πK) : Coins (View r))
  rw [bind_map_left] at h
  exact h

theorem hybrid₃_close_hybrid₄ : Close (hybrid₃ r s) (hybrid₄ r s) 0 := by
  refine Close.bind_right _ fun mS ↦ Close.bind_right _ fun πS ↦ ?_
  have hP : ((s.values mS + ·) <$> uniformFn LeanPcs.uniformElement r.padded).UniformOn Set.univ :=
    uniformOn_map_self (uniformFn_uniformOn LeanPcs.uniformElement_uniformOn r.padded)
      (fun _ _ ↦ trivial) fun a _ b _ h ↦ add_left_cancel h
  have h := (close_of_uniformOn hP (uniformFn_uniformOn LeanPcs.uniformElement_uniformOn r.padded)).bind_left
    fun sent ↦ (do
      let d ← dummies
      let g ← libraMask r.rounds
      let oK ← uniformFn LeanPcs.uniformElement 2
      let πK ← r.keyOpening.simulate (oK, r.keyClaimOf sent (s.outer mS g d))
      pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, sent, s.outer mS g d, oK, πK) :
        Coins (View r))
  rw [bind_map_left] at h
  exact h

theorem hybrid₄_close_hybrid₅ (hr : r.Good) : Close (hybrid₄ r s) (hybrid₅ r s) (1 / 2 ^ 192) := by
  refine Close.bind_right _ fun mS ↦ Close.bind_right _ fun πS ↦ Close.bind_right _ fun sent ↦ ?_
  have h := (outer_close r.tau hr.alpha_ne (fun d i ↦ (s.rounds mS d i).1) (fun d i ↦ (s.rounds mS d i).2)
    (s.share mS 0) (s.share mS 1) (s.share mS 2) hr.e₁_ne hr.e₂_ne hr.e₁₂_ne).bind_left fun o ↦ (do
      let oK ← uniformFn LeanPcs.uniformElement 2
      let πK ← r.keyOpening.simulate (oK, r.keyClaimOf sent o)
      pure (r.stackClaim (placeMask s.stack r.stackMaskAt mS), πS, sent, o, oK, πK) : Coins (View r))
  simp only [bind_assoc, pure_bind] at h
  exact h

theorem hybrid₅_close_ideal (hr : r.Good) : Close (hybrid₅ r s) (ideal r) 0 := by
  have hE := reveals_uniform (stackWeights r.stackVars r.stackOod.1 r.stackOod.2 r.stackWeight) s.stack
    r.stackMaskAt hr.stack_fits hr.stack_rank
  have h := (close_of_uniformOn hE (uniformFn_uniformOn LeanPcs.uniformElement_uniformOn 3)).bind_left
    fun cS ↦ (do
      let πS ← r.stackOpening.simulate cS
      let sent ← uniformFn LeanPcs.uniformElement r.padded
      let t ← uniformTriple
      let m ← libraMask r.rounds
      let oK ← uniformFn LeanPcs.uniformElement 2
      let πK ← r.keyOpening.simulate (oK, r.keyClaimOf sent (m, t))
      pure (cS, πS, sent, (m, t), oK, πK) : Coins (View r))
  rw [bind_map_left] at h
  exact h

end Steps

/-! ## The theorem -/

/-- **zk-mode proofs are zero knowledge, at fixed challenges**: when the public predicates hold
(`Run.Good`), the honest prover's view is within `εS + εK + 1/2^192` of the simulator's, which is
given only the statement, the shape and the challenges (the `Run`). The hypotheses: Lemma Z for the
two openings (`hZS`, `hZK`) and the witness satisfying the record (`hrows`). -/
theorem zeroKnowledge_at (r : Run PS PK) (hr : r.Good) (s : Secret r) {εS εK : Rat}
    (hZS : r.stackOpening.Zk r.stackClaim εS) (hZK : r.keyOpening.Zk r.keyClaim εK)
    (hrows : s.RowsHold) : Close (real r s) (ideal r) (εS + εK + 1 / 2 ^ 192) := by
  have h := ((((real_close_hybrid₁ r s hZK (s.keyClaimComplete hr.alpha_ne hrows)).trans
    (hybrid₁_close_hybrid₂ r s hZS)).trans
    (hybrid₂_close_hybrid₃ r s hr)).trans (hybrid₃_close_hybrid₄ r s)).trans
    (hybrid₄_close_hybrid₅ r s hr) |>.trans (hybrid₅_close_ideal r s hr)
  exact h.mono (by linarith)

/-- Every value of `c` satisfies `P`. -/
def Always {α : Type} : Coins α → (α → Prop) → Prop
  | .pure a, P => P a
  | .query _ k, P => ∀ i, Always (k i) P

/-- A common prefix whose values all satisfy `P`, continuations within `ε` where `P` holds. -/
theorem Close.bind_right_on {α β : Type} (c : Coins α) {P : α → Prop} (hc : Always c P)
    {f g : α → Coins β} {ε : Rat} (h : ∀ a, P a → Close (f a) (g a) ε) : Close (c >>= f) (c >>= g) ε := by
  induction c with
  | pure a => exact h a hc
  | query n k ih =>
    intro t ht
    have hk := fun i ↦ ih i (hc i) t ht
    show Exp (Free.query n fun i ↦ k i >>= f) t - Exp (Free.query n fun i ↦ k i >>= g) t ≤ ε ∧
      Exp (Free.query n fun i ↦ k i >>= g) t - Exp (Free.query n fun i ↦ k i >>= f) t ≤ ε
    simp only [Exp_query, List.sum_ofFn]
    have hn : (0 : Rat) < n + 1 := by positivity
    rw [← sub_div, ← sub_div, div_le_iff₀ hn, div_le_iff₀ hn, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    constructor
    · calc _ ≤ ∑ _i : Fin (n + 1), ε := Finset.sum_le_sum fun i _ ↦ (hk i).1
        _ = ε * (n + 1) := by simp; ring
    · calc _ ≤ ∑ _i : Fin (n + 1), ε := Finset.sum_le_sum fun i _ ↦ (hk i).2
        _ = ε * (n + 1) := by simp; ring

/-- **The public input**: the statement and the shape, all the simulator is given. The shape is
`log_memory`, the table heights and the rate (`doc/zk-mode-192.md` §1). -/
structure ZkPublic (Statement : Type) where
  statement : Statement
  logMemory : Nat
  tableHeights : List Nat
  logInvRate : Nat

section Game

variable {Statement Witness Ch : Type}

/-- **The prover's game**: the challenges of the public input's law, then the honest view of the
witness at them. -/
def proverView (challenges : ZkPublic Statement → Coins Ch) (run : ZkPublic Statement → Ch → Run PS PK)
    (secret : (pub : ZkPublic Statement) → Witness → (ch : Ch) → Secret (run pub ch))
    (pub : ZkPublic Statement) (w : Witness) : Coins (Σ ch, View (run pub ch)) := do
  let ch ← challenges pub
  let v ← real (run pub ch) (secret pub w ch)
  pure ⟨ch, v⟩

/-- **The simulator**: given only the public input, the challenges of its law, then `ideal`. -/
def simulatorView (challenges : ZkPublic Statement → Coins Ch) (run : ZkPublic Statement → Ch → Run PS PK)
    (pub : ZkPublic Statement) : Coins (Σ ch, View (run pub ch)) := do
  let ch ← challenges pub
  let v ← ideal (run pub ch)
  pure ⟨ch, v⟩

/-- **zk-mode proofs are zero knowledge.** For a zk-mode protocol in this model, given by the
challenges' law and the `Run` the public input and the challenges fix (`run`), and the witness's
`Secret` (`secret`): if every challenge the law gives keeps the predicates (`Run.Good`, the
prover's rejection, §4.1), Lemma Z holds for both openings within `εS` and `εK`, and the witness
satisfies the record, then the view of a proof of the witness, with its challenges, is within
`εS + εK + 1/2^192` of the simulator's, which is given only the public input: the statement and the
shape. -/
theorem zeroKnowledge_of_good (challenges : ZkPublic Statement → Coins Ch)
    (run : ZkPublic Statement → Ch → Run PS PK)
    (secret : (pub : ZkPublic Statement) → Witness → (ch : Ch) → Secret (run pub ch))
    (pub : ZkPublic Statement) (w : Witness) {εS εK : Rat}
    (hgood : Always (challenges pub) fun ch ↦ (run pub ch).Good)
    (hZS : ∀ ch, (run pub ch).stackOpening.Zk (run pub ch).stackClaim εS)
    (hZK : ∀ ch, (run pub ch).keyOpening.Zk (run pub ch).keyClaim εK)
    (hrows : ∀ ch, (secret pub w ch).RowsHold) :
    Close (proverView challenges run secret pub w) (simulatorView challenges run pub)
      (εS + εK + 1 / 2 ^ 192) :=
  Close.bind_right_on (challenges pub) hgood fun ch hch ↦
    (zeroKnowledge_at (run pub ch) hch (secret pub w ch) (hZS ch) (hZK ch) (hrows ch)).bind_left _

/-- The mean of a constant plus a test. -/
theorem Exp_const_add {α : Type} (c : Coins α) (a : Rat) (h : α → Rat) :
    Exp c (fun x ↦ a + h x) = a + Exp c h := by
  induction c with
  | pure x => rfl
  | query n k ih =>
    simp only [Exp_query, ih, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    push_cast
    ring

theorem Exp_nonneg {α : Type} (c : Coins α) {h : α → Rat} (hh : ∀ x, 0 ≤ h x) : 0 ≤ Exp c h := by
  induction c with
  | pure x => exact hh x
  | query n k ih =>
    rw [Exp_query, List.sum_ofFn]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ ih i) (by positivity)

theorem Exp_mono {α : Type} (c : Coins α) {u v : α → Rat} (h : ∀ x, u x ≤ v x) : Exp c u ≤ Exp c v := by
  have := Exp_nonneg c (h := fun x ↦ v x - u x) fun x ↦ by linarith [h x]
  rw [Exp_sub] at this
  linarith

/-- **A common prefix whose bad values have probability at most `δ`**: continuations within `ε`
where `P` holds give binds within `ε + δ`. -/
theorem Close.bind_right_err {α β : Type} (c : Coins α) {P : α → Prop} {δ : Rat}
    (hc : Pr c (fun a ↦ ¬ P a) ≤ δ) {f g : α → Coins β} {ε : Rat} (hε : 0 ≤ ε)
    (h : ∀ a, P a → Close (f a) (g a) ε) : Close (c >>= f) (c >>= g) (ε + δ) := by
  classical
  intro t ht
  rw [Exp_bind, Exp_bind]
  have hbound : ∀ a, (Exp (f a) t - Exp (g a) t ≤ ε + (if ¬ P a then 1 else 0)) ∧
      (Exp (g a) t - Exp (f a) t ≤ ε + (if ¬ P a then 1 else 0)) := by
    intro a
    by_cases hP : P a
    · simpa [hP] using h a hP t ht
    · have h1 := Exp_mem (f a) ht; have h2 := Exp_mem (g a) ht
      simp only [hP, not_false_eq_true, ite_true]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hPr : Exp c (fun a ↦ ε + (if ¬ P a then 1 else 0)) = ε + Pr c (fun a ↦ ¬ P a) := by
    rw [Exp_const_add, Pr_eq_exp]
    congr 1
    exact Exp_congr _ fun a ↦ by by_cases hP : P a <;> simp [hP]
  constructor
  · rw [← Exp_sub]
    exact (Exp_mono c fun a ↦ (hbound a).1).trans (by rw [hPr]; linarith)
  · rw [← Exp_sub]
    exact (Exp_mono c fun a ↦ (hbound a).2).trans (by rw [hPr]; linarith)

/-- **zk-mode proofs are zero knowledge, without rejection**: as `zeroKnowledge_of_good`, but a
challenge may break the predicates (`Run.Good`) with probability at most `δ`, which adds `δ`. -/
theorem zeroKnowledge_of_bad_le (challenges : ZkPublic Statement → Coins Ch)
    (run : ZkPublic Statement → Ch → Run PS PK)
    (secret : (pub : ZkPublic Statement) → Witness → (ch : Ch) → Secret (run pub ch))
    (pub : ZkPublic Statement) (w : Witness) {εS εK δ : Rat} (hεS : 0 ≤ εS) (hεK : 0 ≤ εK)
    (hbad : Pr (challenges pub) (fun ch ↦ ¬ (run pub ch).Good) ≤ δ)
    (hZS : ∀ ch, (run pub ch).stackOpening.Zk (run pub ch).stackClaim εS)
    (hZK : ∀ ch, (run pub ch).keyOpening.Zk (run pub ch).keyClaim εK)
    (hrows : ∀ ch, (secret pub w ch).RowsHold) :
    Close (proverView challenges run secret pub w) (simulatorView challenges run pub)
      (εS + εK + 1 / 2 ^ 192 + δ) :=
  Close.bind_right_err (challenges pub) hbad (by positivity) fun ch hch ↦
    (zeroKnowledge_at (run pub ch) hch (secret pub w ch) (hZS ch) (hZK ch) (hrows ch)).bind_left _

end Game

end ZkMode

end
