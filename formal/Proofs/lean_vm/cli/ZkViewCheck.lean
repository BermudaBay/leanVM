import LeanVM.ZkMode.Compose
import LeanVM.ZkMode.Rec
import Std.Data.HashMap
import Fast.FieldCopy
import Fast.Copy

-- The statement's and the model's definitions this check calls, compiled with the fast forms.
fast_copy_modules Spec LeanVM.ZkMode LeanVM.Protocol

/-!
# `zk-view-check`: the zk mode's model against one Rust proof

`lake exe zk-view-check <dump>` reads the view of one honest zk proof that the review branch's test
`scripts/zk-view/view_dump.rs` writes (format `leanvm-zk-view 1`; `scripts/zk-view/run.sh` makes it
and runs this): the seed's masks and keys, the record's rows as affine forms in the padded scalars'
values (`pull_back`), the challenges, and what the proof sends. It builds the model's `Run` and
`Secret` from them and compares the model's view (`Compose.lean`'s `real`, at those coins) with the
proof's:

* the key vector's place, `Run.keyVars`/`keyMaskAt` and `Rec.entries`, against `key_stack`;
* the record's rows hold at the values (`Secret.RowsHold` on this run), and are the Rust prover's;
* the padded scalars sent, `Secret.values + keys` (Lemma P's `x + k`): for the auxiliary values this
  compares the prover's values, for the hidden ones it is the verifier's reading `sent + key`;
* the key commitment's OOD answers, `Run.keyOodOf` of `Run.keyWords`;
* the outer proof, `Secret.outer`: Libra's messages over `honestRounds` and the sides;
* the key claim: `Run.keyClaimOf` of the sent scalars and the outer proof, and `⟨Run.keyWeight,
  words⟩`, against the Rust verifier's value;
* Lemma S's predicate on the challenges.

A check of one run, not a proof. Not checked: the stack's three values (the plain stack is not
reachable from a test) and the openings. Sums over the key vector stop at the mask's end, past which
the words are zero (`reveal_trunc`); the outer tables are tabulated before `honestRounds` folds them.
-/

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd ZkMode

namespace ZkViewCheck

def hexNat (s : String) : Option Nat :=
  s.foldl (fun acc c ↦ acc.bind fun n ↦
    if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10)) else none) (some 0)

def parseE (s : String) : Option E :=
  match (s.splitOn ".").mapM hexNat with
  | some [a, b, c] => some ⟨K.ofBits a, K.ofBits b, K.ofBits c⟩
  | _ => none

/-- The dump's lines, in order. -/
def parse (text : String) : Except String (Array (String × Array E)) := do
  let lines := (text.splitOn "\n").filter (· ≠ "")
  unless lines.head? = some "leanvm-zk-view 1" do throw "not a leanvm-zk-view 1 dump"
  let entries ← lines.tail.mapM fun line ↦ do
    match line.splitOn " " with
    | name :: values =>
      match values.mapM parseE with
      | some vs => pure (name, vs.toArray)
      | none => throw s!"bad value on line {name}"
    | [] => throw "empty line"
  pure entries.toArray

def nat (e : E) : Nat := e.c0.lane.toNat

/-- An affine form from `c, i₁, w₁, i₂, w₂, …`. -/
def affine (n : Nat) (line : Array E) : Affine n :=
  let terms : Std.HashMap Nat E := (List.range ((line.size - 1) / 2)).foldl
    (fun m t ↦ m.insert (nat (line.getD (1 + 2 * t) 0)) (line.getD (2 + 2 * t) 0)) {}
  (line.getD 0 0, fun i ↦ terms.getD i.val 0)

def report (ok : Bool) (what : String) : IO Bool := do
  IO.println s!"{if ok then "ok  " else "FAIL"} {what}"
  (← IO.getStdout).flush
  pure ok

def check (dump : Array (String × Array E)) : IO Bool := do
  let names : Std.HashMap String (Array E) := dump.foldl (fun m (n, v) ↦ if m.contains n then m else m.insert n v) {}
  let get (name : String) : Array E := names.getD name #[]
  let sideLines := (dump.filter (·.1 == "side")).map (·.2)
  let shape := (get "shape").map nat
  let (nh, na, nRows) := (shape.getD 0 0, shape.getD 1 0, shape.getD 2 0)
  let l := Rec.logRows (nRows + 2)
  if h : nRows + 2 ≤ 2 ^ l then
  if sideLines.size ≠ 3 * nRows then return ← report false s!"{sideLines.size} row sides for {nRows} rows"
  let padded := nh + na
  let record : Array (Affine padded) := sideLines.map (affine padded)
  let gd := get "gamma_delta"
  let (tauA, rA, alpha) := (get "tau", get "r", (get "alpha").getD 0 0)
  let run : Run Unit Unit :=
    { stackVars := 0, stackOod := ([], []), stackWeight := 0, stackMaskAt := 0
      keyOod := ((get "key_ood_z0").toList, (get "key_ood_z1").toList)
      padded
      rows := nRows
      record := fun x k ↦ record.getD (3 * x + k) (0, 0)
      rounds := l
      rows_fit := h
      tau := fun i ↦ tauA.getD i 0
      alpha
      point := fun i ↦ rA.getD i 0
      gamma := gd.getD 0 0
      delta := gd.getD 1 0
      stackOpening := ⟨fun _ ↦ pure (), fun _ ↦ pure ()⟩
      keyOpening := ⟨fun _ ↦ pure (), fun _ ↦ pure ()⟩ }
  let keys := get "keys_hidden" ++ get "keys_aux"
  let keysFn : Fin padded → E := fun i ↦ keys.getD i 0
  let hiddenX := (get "hidden_sent").zipWith (· + ·) (get "keys_hidden")
  let values := hiddenX ++ get "aux_values"
  let secret : Secret run := { stack := 0, values := fun _ i ↦ values.getD i 0 }
  let mask := get "outer_mask"
  let g : E × (Fin l → E × E) := (mask.getD 0 0, fun i ↦ (mask.getD (1 + 2 * i) 0, mask.getD (2 + 2 * i) 0))
  let du := get "dummies"
  let d : (E × E) × (E × E) := ((du.getD 0 0, du.getD 1 0), (du.getD 2 0, du.getD 3 0))
  let mS : Fin 16 → K := fun j ↦ ((get "stack_mask").getD j 0).c0
  let mK : Fin 16 → K := fun j ↦ ((get "key_mask").getD j 0).c0
  let keyStack := (get "key_stack").map nat
  let mut ok := true
  ok := ok && (← report (#[run.keyVars, run.keyMaskAt] = keyStack ∧ run.entries = Rec.entries (nh, na, nRows))
    s!"Run.keyVars, Run.keyMaskAt = key_stack {keyStack}, Run.entries = Rec.entries")
  ok := ok && (← report (keys.size = padded ∧ values.size = padded)
    s!"{nh} hidden + {na} auxiliary keys and values, one per padded scalar")
  let x := secret.values mS
  ok := ok && (← report ((List.finRange nRows).all fun i ↦
      (run.record i 0).eval x * (run.record i 1).eval x = (run.record i 2).eval x)
    s!"Secret.RowsHold: the record's {nRows} rows hold at the values")
  let rowsRust := get "rows"
  ok := ok && (← report ((List.finRange nRows).all fun i ↦
      (List.finRange 3).all fun k ↦ (run.record i k).eval x = rowsRust.getD (3 * i + k) 0)
    "the record's sides at the values are the Rust prover's")
  let sent := x + keysFn
  ok := ok && (← report ((List.finRange padded).map sent = (get "hidden_sent" ++ get "aux_sent").toList)
    s!"the padded scalars sent: values + keys ({na} auxiliary values compared)")
  -- `Run.keyOodOf`, its sum stopped at the mask's end (`reveal_trunc`).
  let words := placeMask (run.keyWords g d keysFn) run.keyMaskAt mK
  let ood := fun k ↦ reveal (run.keyMaskAt + 16) (keyWeights run.keyVars run.keyOod.1 run.keyOod.2 k) words
  ok := ok && (← report (#[ood 0, ood 1] = get "key_ood")
    "the key commitment's OOD answers: Run.keyOodOf of Run.keyWords")
  -- `Secret.outer`, its tables tabulated.
  let t₀ ← IO.lazyPure fun _ ↦ (Array.range (2 ^ l)).map (secret.table mS d 0)
  let t₁ ← IO.lazyPure fun _ ↦ (Array.range (2 ^ l)).map (secret.table mS d 1)
  let t₂ ← IO.lazyPure fun _ ↦ (Array.range (2 ^ l)).map (secret.table mS d 2)
  let msgs := honestRounds l (t₀.getD · 0) (t₁.getD · 0) (t₂.getD · 0) run.tau run.point
  let o : OuterView l := (libraMessages run.tau run.alpha (fun i ↦ (msgs i).1) (fun i ↦ (msgs i).2) g,
    sides (secret.share mS 0) (secret.share mS 1) (secret.share mS 2) run.e₁ run.e₂ d)
  ok := ok && (← report (o.1.1 = (get "outer_sum").getD 0 0) "Libra's mask sum s_g")
  ok := ok && (← report ((List.finRange l).flatMap (fun i ↦ [(o.1.2 i).1, (o.1.2 i).2]) =
      (get "outer_rounds").toList)
    s!"Libra's {l} rounds: α g + honestRounds over the record's and the dummy rows")
  ok := ok && (← report (#[o.2.1.1, o.2.1.2, o.2.2] = get "outer_sides") "the sides a, b, c")
  let value := (get "key_value").getD 0 0
  ok := ok && (← report (run.keyClaimOf sent o = value) "Run.keyClaimOf of the sent scalars and the outer proof")
  ok := ok && (← report (reveal (run.keyMaskAt + 16) run.keyWeight words = value)
    "⟨Run.keyWeight, words⟩ is the verifier's key claim value (KeyClaimComplete on this run)")
  ok := ok && (← report (run.alpha ≠ 0 ∧ run.e₁ ≠ 0 ∧ run.e₂ ≠ 0 ∧ run.e₁ ≠ run.e₂) "Lemma S's predicate")
  pure ok
  else report false "the rows fit the outer proof's variables"

end ZkViewCheck

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: zk-view-check <dump>"; pure 2
  match ZkViewCheck.parse (← IO.FS.readFile path) with
  | .error e => IO.eprintln e; pure 2
  | .ok dump => pure (if ← ZkViewCheck.check dump then 0 else 1)
