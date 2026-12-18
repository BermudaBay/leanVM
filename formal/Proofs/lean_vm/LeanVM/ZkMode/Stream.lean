module

public import LeanVM.ZkMode.Multi

/-!
# The deployed coins: one Keccak stream per proof

The review branch's prover (`crates/lean_vm_zk/src/stream.rs`, `ZkStream`) draws every random word of a
proof (the stack's mask, the key vector, the key's mask, then leanPCS's own coins,
`crates/prover/lean_vm_core/src/zk.rs:218-234`) from one stream:
- block `b` is `Keccak-256("leanvm-zk-stream" ‖ seed ‖ b as 8 little-endian bytes)`, read as four
  little-endian words;
- the 32-byte seed is fresh and secret (`ZkStream::from_os`) and serves one proof, all of its attempts
  (`prove_zk`'s loop over `MAX_ZK_ATTEMPTS`).
The theorems take these coins uniform. Here, the link:

* `nextWord`: `ZkStream::next_word`. `withStream`: a computation whose word coins (`2^64` answers, all
  of the prover's: `uniformWord`, `uniformElement`'s three) are read from a fresh stream. The stream's
  Keccak calls are the model's `π`.
* `multiRealWith`: the honest prover's world with each proof's coins from a coin source.
  `multiRealWith_id`: with the identity source (uniform coins) it is the model's (`multiReal`).
* `streamAdvantage`: how far the deployed world (`withStream`) is from the model's on a distinguisher.
  This is the distinguishing advantage, against the stream keyed by a fresh 256-bit seed, of the
  multi-proof game as its reduction: Keccak-256 in counter mode as a PRF. It is not proved here.
* `zeroKnowledge_multi_stream`: the deployed prover's world and the simulator's are within
  `zkMultiBound QD k n A + streamAdvantage`. `zeroKnowledge_multi_prg` takes the advantage bounded by
  a hypothesis `ε`.
-/

@[expose] public section

namespace ZkMode

open Rpm LeanVM LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanPcs.Zk Classical

/-! ## The stream -/

/-- The stream's tag, `b"leanvm-zk-stream"`. -/
def streamTag : List UInt8 := "leanvm-zk-stream".toList.map fun c ↦ c.toNat.toUInt8

/-- **Block `b` of the stream** of `seed`: `Keccak-256(tag ‖ seed ‖ b)` over the model's `π`, its four
words. -/
def streamBlock (seed : Vector UInt8 32) (b : Nat) : Comp Digest256 :=
  keccak256With queryPermutation (streamTag ++ seed.toList ++ wordBytes b.toUInt64)

/-- **`ZkStream::next_word`** on the next block and the current block's unread words: the next
unread word, after hashing a new block when the current one is spent. -/
def nextWord (seed : Vector UInt8 32) : StateT (Nat × List UInt64) Comp UInt64 := fun st ↦
  match st.2 with
  | w :: ws => pure (w, (st.1, ws))
  | [] => do
    let d ← streamBlock seed st.1
    pure (d[0], (st.1 + 1, [d[1], d[2], d[3]]))

/-- **A query on the stream**: a word coin (`2^64` answers) is the next word; any other coin, which
the prover never draws, and `π`, `π⁻¹` are asked of the model. -/
def streamAnswer (seed : Vector UInt8 32) : (q : Query) → StateT (Nat × List UInt64) Comp q.Answer
  | .coin n =>
    if n = 2 ^ 64 - 1 then (fun w ↦ ⟨w.toNat % (n + 1), Nat.mod_lt _ n.succ_pos⟩) <$> nextWord seed
    else StateT.lift (Free.ask (Query.coin n))
  | .permutation q => StateT.lift (Free.ask (Query.permutation q))

/-- A uniform seed of 32 bytes (`ZkStream::from_os`). -/
def seedCoins : Coins (Vector UInt8 32) :=
  (fun f ↦ Vector.ofFn fun i ↦ (f i).val.toUInt8) <$> uniformFn (coin 255) 32

/-- **A coin source** for one proof: how its computation's coins are drawn. -/
abbrev CoinSource : Type 1 := ∀ {α : Type}, Comp α → Comp α

/-- **The deployed source** (`ZkStream::from_os`): a fresh secret seed, then each word coin read from
the stream, which starts at block `0` with no word read. -/
def withStream : CoinSource := fun c ↦ do
  let seed ← liftCoins seedCoins
  (c.interp (streamAnswer seed)).run' (0, [])

/-! ## The prover's world on a coin source -/

/-- The honest prover's answers over the model's `π` (`realEnv`'s). -/
abbrev realAns : (q : EnvQuery) → StateT (List RealHandle) Comp q.Answer :=
  realAnswerWith (keccak256With queryPermutation) queryPermutation fun c ↦ c

variable {ι : Type} (P : ι → Proto) (S : (i : ι) → FsSecret (P i).Ctx) (n : Nat)

/-- **The honest prover's world, each proof on the source `T`**: a request runs all its attempts
under one `T`; the distinguisher's queries are asked of the model. -/
noncomputable def multiRealWith (T : CoinSource) {α : Type} : MultiComp ι α → Nat → StateT (List RealHandle) Comp α
  | .pure a, _ => pure a
  | .query (.base q) k, h => StateT.lift (Free.ask q) >>= fun r ↦ multiRealWith T (k r) h
  | .query (.prove i) k, h =>
    (fun hs ↦ T (((triesH (P i) (S i) n h).interp realAns).run hs)) >>= fun r ↦ multiRealWith T (k r.1) r.2

/-- The world on the source `T`, over the lazily sampled permutation. -/
noncomputable def multiRealOn (T : CoinSource) (D : MultiComp ι Bool) : Coins Bool :=
  Rpm.run ((multiRealWith P S n T D 0).run' [])

theorem multiEnv_interp {α : Type} :
    ∀ (D : MultiComp ι α) (h : Nat), (multiEnv P S n D h).interp realAns = multiRealWith P S n (fun c ↦ c) D h
  | .pure a, h => by rw [multiEnv, multiRealWith]; rfl
  | .query (.base q) c, h => by
    rw [multiEnv_base, multiRealWith, Free.interp_query]
    exact congrArg _ (funext fun r ↦ multiEnv_interp (c r) h)
  | .query (.prove i) c, h => by
    rw [multiEnv_prove, multiRealWith]
    refine (Free.interp_bind _ _ _).trans ?_
    exact congrArg _ (funext fun r ↦ multiEnv_interp (c r.1) r.2)

/-- **The identity source is the model's**: uniform coins give `multiReal`. -/
theorem multiRealWith_id (D : MultiComp ι Bool) : multiRealOn P S n (fun c ↦ c) D = multiReal P S n D := by
  rw [multiRealOn, multiReal, realEnv, realEnvWith, multiEnv_interp]

/-! ## The deployed prover -/

/-- **The stream's distinguishing advantage** on `D`: how far the deployed world (each proof's coins
from a fresh `ZkStream`) is from the model's (uniform coins). This is a PRF advantage of Keccak-256
in counter mode, keyed by a fresh 256-bit secret seed, against the multi-proof game as its reduction.
It is an explicit term, not proved here. -/
noncomputable def streamAdvantage (D : MultiComp ι Bool) : Rat :=
  |Pr (multiRealOn P S n withStream D) (· = true) - Pr (multiReal P S n D) (· = true)|

/-- **The deployed zk-mode prover is zero knowledge for several proofs, up to its stream.** Each
proof's coins come from a fresh `ZkStream` (`withStream`), as in the review branch's prover. Its
world and the simulator's output `true` with probabilities within
`zkMultiBound QD k n A + streamAdvantage P S n D`. The hypotheses are those of `zeroKnowledge_multi`. -/
theorem zeroKnowledge_multi_stream (P : ι → Proto) (S : (i : ι) → FsSecret (P i).Ctx) (hS : ∀ i, (S i).Accepts (P i))
    (D : MultiComp ι Bool) (n : Nat) {QD k A : Nat} (hQ : D.QueryCostAtMost MultiQuery.callCost QD)
    (hk : D.QueryCostAtMost MultiQuery.proveCost k) (hA : ∀ i, (P i).attemptCalls ≤ A) :
    Pr (multiRealOn P S n withStream D) (· = true) - Pr (multiSim P n D) (· = true) ≤
        zkMultiBound QD k n A + streamAdvantage P S n D ∧
      Pr (multiSim P n D) (· = true) - Pr (multiRealOn P S n withStream D) (· = true) ≤
        zkMultiBound QD k n A + streamAdvantage P S n D := by
  have h := zeroKnowledge_multi P S hS D n hQ hk hA
  unfold streamAdvantage
  have h1 := le_abs_self (Pr (multiRealOn P S n withStream D) (· = true) - Pr (multiReal P S n D) (· = true))
  have h2 := neg_abs_le (Pr (multiRealOn P S n withStream D) (· = true) - Pr (multiReal P S n D) (· = true))
  constructor <;> linarith [h.1, h.2]

/-- **With the stream's advantage at most `ε`** (Keccak-256's PRF assumption), the deployed world and
the simulator's are within `zkMultiBound QD k n A + ε`. -/
theorem zeroKnowledge_multi_prg (P : ι → Proto) (S : (i : ι) → FsSecret (P i).Ctx) (hS : ∀ i, (S i).Accepts (P i))
    (D : MultiComp ι Bool) (n : Nat) {QD k A : Nat} (hQ : D.QueryCostAtMost MultiQuery.callCost QD)
    (hk : D.QueryCostAtMost MultiQuery.proveCost k) (hA : ∀ i, (P i).attemptCalls ≤ A) {ε : Rat}
    (hprg : streamAdvantage P S n D ≤ ε) :
    Pr (multiRealOn P S n withStream D) (· = true) - Pr (multiSim P n D) (· = true) ≤ zkMultiBound QD k n A + ε ∧
      Pr (multiSim P n D) (· = true) - Pr (multiRealOn P S n withStream D) (· = true) ≤ zkMultiBound QD k n A + ε := by
  have h := zeroKnowledge_multi_stream P S hS D n hQ hk hA
  constructor <;> linarith [h.1, h.2]

end ZkMode

end
