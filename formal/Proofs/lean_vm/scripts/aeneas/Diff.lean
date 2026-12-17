import LeanVM.ZkMode.Extracted.Verifier.Funs
import LeanVM.ZkMode.Extracted.Zk.Funs
import LeanVM.ZkMode.Extracted.Pads.Funs
import LeanVM.ZkMode.Extracted.Terms.Funs

/-!
# The extraction's differential check

`lake env lean --run scripts/aeneas/Diff.lean <dir>` (`diff.sh`): runs the extracted functions on the vectors
the Rust tests `aeneas_vectors` write to `<dir>` (`record.txt`, `spartan.txt`, `zk.txt`, `pads.txt`,
`terms.txt`) and compares what they return with what the Rust returned. A line is `<kind> <input> | <output>`
(`record` has a third section, the pull-back's weights, before its output): numbers in decimal, `E` its three
limbs, a vector its length then its entries.
-/

open Aeneas Aeneas.Std Result LeanVM.Parameters

namespace AeneasDiff

abbrev P := StateT (List String) (Except String)

def nat : P Nat := do
  match ← get with
  | [] => throw "too few numbers"
  | t :: ts => set ts; match t.toNat? with
    | some n => pure n
    | none => throw s!"not a number: {t}"

def u64 : P U64 := return ⟨BitVec.ofNat 64 (← nat)⟩
def usize : P Usize := return ⟨BitVec.ofNat _ (← nat)⟩
def e : P E := return ⟨⟨(← nat).toUInt64⟩, ⟨(← nat).toUInt64⟩, ⟨(← nat).toUInt64⟩⟩
def list {α : Type} (p : P α) : P (List α) := do
  let n ← nat
  (List.range n).mapM fun _ ↦ p

def slice {α : Type} (l : List α) : Slice α :=
  if h : l.length ≤ Usize.max then Slice.from l h else Slice.from [] (Nat.zero_le _)
def vec {α : Type} (l : List α) : alloc.vec.Vec α := ⟨slice l⟩

def showE (x : E) : String := s!" {x.c0.lane.toNat} {x.c1.lane.toNat} {x.c2.lane.toNat}"
def showV (l : List E) : String := s!" {l.length}" ++ String.join (l.map showE)

def run {α : Type} (what : String) (r : Result α) : Except String α :=
  match r.match with
  | .ok a => pure a
  | _ => throw s!"{what} failed"

/-! ## The recorder -/

def showSym : verifier.zk.record.Sym → String
  | .Const c => " 0" ++ showE c
  | .Node n => s!" 1 {n.val}"

def operand (env : Array verifier.zk.record.Sym) : P verifier.zk.record.Sym := do
  if (← nat) = 0 then return .Const (← e) else return env.getD (← nat) (.Const 0)

def okTag {α : Type} : core.result.Result α verifier.VerifierError → Nat
  | .Ok _ => 1
  | .Err _ => 0

/-- Replays a walk's calls into the extracted recorder, checking each check's outcome against the Rust's. -/
partial def walk (r : verifier.zk.record.Recorder) (env : Array verifier.zk.record.Sym) :
    P (verifier.zk.record.Recorder × Array verifier.zk.record.Sym) := do
  if (← get).isEmpty then return (r, env)
  let push (x : Result (verifier.zk.record.Sym × verifier.zk.record.Recorder)) := do
    let (s, r) ← liftM (run "recorder" x)
    walk r (env.push s)
  let check (x : Result (core.result.Result Unit verifier.VerifierError × verifier.zk.record.Recorder)) := do
    let (res, r) ← liftM (run "recorder" x)
    if okTag res ≠ (← nat) then throw "a check's outcome differs"
    walk r env
  match ← nat with
  | 0 => let v ← e; push (r.read_hidden v ⟨BitVec.ofNat _ r.hidden.val⟩)
  | 1 => let a ← operand env; let b ← operand env; push (r.add a b)
  | 2 => let a ← operand env; let x ← e; push (r.scale a x)
  | 3 => let a ← operand env; let b ← operand env; push (r.mul a b)
  | 4 => let a ← operand env; let b ← operand env; check (r.require_eq a b .BytecodeValue)
  | _ => let a ← operand env; check (r.require_nonzero a .BusCountZero)
where liftM {β : Type} (x : Except String β) : P β := StateT.lift x

def record (input weights : List String) : Except String String := do
  let (keys, ops) ← (do
    let h ← nat
    let hidden ← (List.range h).mapM fun _ ↦ e
    let aux ← (List.range 64).mapM fun _ ↦ e
    let _ ← nat
    pure (verifier.zk.record.Keys.mk (vec hidden) (vec aux))).run input
  let r0 : verifier.zk.record.Recorder := ⟨vec [], vec [], vec [], ⟨0⟩, false, some keys, vec []⟩
  let ((r, env), _) ← (walk r0 #[]).run ops
  let (w, _) ← (list e).run weights
  let mut out := s!" {r.hidden.val} {r.rows.val.length}"
  for row in r.rows.val do
    out := out ++ String.join (row.val.map showSym)
  out := out ++ s!" {env.size}"
  for s in env do
    out := out ++ showSym s ++ showE (← run "evaluate" (r.evaluate s))
  out := out ++ showV (← run "aux_values" r.aux_values).val
  let (pulled, c) ← run "pull_back" (r.pull_back (vec w))
  for v in pulled.val do
    out := out ++ showV v.val
  return out ++ showE c

/-! ## The rest -/

def spartan (input : List String) : Except String String := do
  let ((n, sent, coins), _) ← (do pure (← usize, ← list e, ← list e)).run input
  let tr : verifier.transcript.Transcript := ⟨sent, fun i ↦ coins.getD i 0⟩
  match (← run "verify" (verifier.zk.spartan.verify tr n)).1 with
  | .Ok (rows, mask) =>
    return " 1" ++ showV rows.point.val ++ showE rows.gamma ++ showE rows.value ++ showV mask.weight.val ++
      showE mask.value
  | .Err _ => return " 0"

def hide (input : List String) : Except String String := do
  let ((stack, key), _) ← (do pure (← list (list e), ← list (list e))).run input
  let b ← run "masks_hide" (lean_vm_zk.masks_hide (slice (stack.map vec)) (slice (key.map vec)))
  return s!" {if b then 1 else 0}"

def claimWeights (input : List String) : Except String String := do
  let ((scale, p), _) ← (do pure (← e, ← list e)).run input
  return showV (← run "claim_mask_weights" (lean_vm_zk.claim_mask_weights scale (slice p))).val

def pad (input : List String) : Except String String := do
  let ((keys, hid, xs), _) ← (do pure (← list e, (← nat) == 1, ← list e)).run input
  let mut pads : fiat_shamir_prover.transcript.Pads := ⟨vec keys, ⟨0⟩, hid⟩
  let mut sent := []
  for x in xs do
    let (y, p) ← run "pad" (pads.pad x)
    pads := p
    sent := sent ++ [y]
  return showV sent

def terms (kind : String) (input : List String) : Except String String := do
  match kind with
  | "eq_table" =>
    let (r, _) ← (list e).run input
    return showV (← run kind (lean_pcs_prover.whir.terms.eq_table_seq (slice r))).val
  | "ring_sums" =>
    let ((words, first, b, lanes), _) ← (do pure (← list u64, ← usize, ← list e, ← usize)).run input
    let sums ← run kind (lean_pcs_prover.whir.terms.ring_sums_seq (slice words) first (slice b) lanes)
    return s!" {sums.val.length}" ++ String.join (sums.val.map fun x ↦ s!" {x.val}")
  | "evaluate_lanes" =>
    let ((words, point, fold), _) ← (do pure (← list u64, ← list e, ← usize)).run input
    return showV (← run kind (lean_pcs_prover.whir.terms.evaluate_lanes_seq (slice words) (slice point) fold)).val
  | "apply" =>
    let ((phi, x), _) ← (do pure (← list e, ← list e)).run input
    if h : phi.length = (192#usize : Usize).val then
      return showV [← run kind (lean_pcs_prover.whir.terms.apply_seq (Array.make 192#usize phi h) (x.getD 0 0))]
    else throw "apply: not 192 entries"
  | "value" =>
    let ((w, v), _) ← (do pure (← list (list e), ← list (list e))).run input
    return showV [← run kind (lean_pcs_prover.whir.terms.value (slice (w.map vec)) (slice (v.map vec)))]
  | _ => throw s!"unknown kind {kind}"

def check (line : String) : Except String Unit := do
  let words (s : String) := (s.splitOn " ").filter (· ≠ "")
  let (got, want) ← match line.splitOn " | " with
    | [i, o] => match words i with
      | k :: input => do
        let got ← match k with
          | "spartan" => spartan input
          | "hide" => hide input
          | "claim_weights" => claimWeights input
          | "pad" => pad input
          | _ => terms k input
        pure (got, o)
      | [] => throw "empty line"
    | [i, w, o] => match words i with
      | "record" :: input => do pure (← record input (words w), o)
      | _ => throw "three sections but not a record"
    | _ => throw "malformed line"
  unless words got = words want do throw "the extracted function's output differs from the Rust's"

end AeneasDiff

def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: Diff.lean <dir>"; return 2
  let mut bad := 0
  for f in ["record", "spartan", "zk", "pads", "terms"] do
    let lines := (← IO.FS.lines s!"{dir}/{f}.txt").filter (· ≠ "")
    let mut n := 0
    for (line, i) in lines.toList.zipIdx do
      match AeneasDiff.check line with
      | .ok () => n := n + 1
      | .error err => bad := bad + 1; IO.eprintln s!"{f}.txt:{i + 1}: {(line.splitOn " ").head!}: {err}"
    IO.println s!"{f}: {n}/{lines.size} vectors agree"
  return if bad = 0 then 0 else 1
