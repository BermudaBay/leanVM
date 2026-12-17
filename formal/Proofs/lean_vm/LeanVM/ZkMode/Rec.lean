module

public import Spec.Field
public import LeanVM.ZkMode.MaskRank

/-!
# Lemma Rec, the prover's side: the record's shape is the walk's

`crates/verifier/src/zk/record.rs` (review branch `zk-mode-114ddac`): the zk walk runs the verifier's
generic code over `Sym`, a public constant (`Sym::Const`) or a node of the record (`Sym::Node`, an
index). Generic code sees a value only through `Value`'s operations, so a walk is a straight-line
program over the values it made (`Instr`); its branches are on public values only, which fix the
program. The recorder (`Recorder`) follows `record.rs` operation by operation: a hidden read is
`Node::Var` with the sent value as its constant, an affine step `Node::Lin`, a product or an inverse
of nodes an auxiliary value and a row, an equality with a node side a row `d · 1 = 0`, a check on two
constants compared unless `dry`. A prover's recorder (`keys`) evaluates every node, as `push` does.

* `run_shape`: an accepted walk's `Shape` (nodes without their constants, rows, auxiliary values
  and their kinds, hidden reads) is `srun` of the program, which reads no sent value, no key, no
  node value and no `dry`. So the dry walk, the prover's and the verifier's records of one program
  have one shape (`shape_eq`), and the dry walk always accepts (`run_dry_isSome`).
* `srun_counts`: the counts and rows depend on the program's Const/Node tags alone (`Instr.erase`
  drops every value of `E`), not on its challenges or public constants: the Rust's `dry_shape` counts
  over a proof of zeros, whose challenges are not the proof's, and must agree
  (`assert_eq!(KeyShape::of(&recorder), shape)` in the prover).
* `pull_keys`: `Recorder::pull_back`'s weights on the keys read only the shape (`spull`), never a
  constant; so the key claim's weights are the shape's and the challenges' (`keys_eq`).
* `keyPlace_eq`: the key vector's layout and mask place (`KeyShape::entries`, `key_stack`) are the
  counts'.

The verifier's side, that the replayed checks accept when the recorded rows hold, is nubia's
`formal/Step2/Spec/Rec.lean`.
-/

@[expose] public section

namespace ZkMode.Rec

open LeanVM.Parameters

/-! ## The record (`record.rs`) -/

/-- A value of a recording walk (`Sym`): public, or the index of a node. -/
inductive Sym where
  | const (value : E)
  | node (index : Nat)
  deriving DecidableEq, Inhabited

/-- A variable of the record, a key of the key commitment (`Var`). -/
inductive Var where
  | hidden (i : Nat)
  | aux (j : Nat)
  deriving DecidableEq

/-- A node (`Node`): `constant + key(var)`, or `constant + a.2 · node(a.1) + b.2 · node(b.1)`. -/
inductive Node where
  | var (var : Var) (constant : E)
  | lin (constant : E) (a : Nat × E) (b : Option (Nat × E))

/-- What an auxiliary value is (`Aux`). -/
inductive AuxKind where
  | product
  | inverse
  deriving DecidableEq

/-- A prover's keys (`Keys`). -/
structure Keys where
  hidden : Nat → E
  aux : Nat → E

def Keys.of (k : Keys) : Var → E
  | .hidden i => k.hidden i
  | .aux j => k.aux j

/-- One walk's record (`Recorder`). -/
structure Recorder where
  nodes : List Node
  rows : List (Sym × Sym × Sym)
  aux : List (Nat × AuxKind)
  hidden : Nat
  dry : Bool
  keys : Option Keys
  values : List E

namespace Recorder

variable (r : Recorder)

def valueOf : Sym → E
  | .const v => v
  | .node i => r.values.getD i 0

def nodeValue (k : Keys) : Node → E
  | .var v c => c + k.of v
  | .lin c a b => c + r.values.getD a.1 0 * a.2 + (b.map fun b ↦ r.values.getD b.1 0 * b.2).getD 0

/-- `push`: a new node, evaluated for a prover. -/
def push (n : Node) : Sym × Recorder :=
  let values := match r.keys with
    | some k => r.values ++ [r.nodeValue k n]
    | none => r.values
  (.node r.nodes.length, { r with nodes := r.nodes ++ [n], values := values })

/-- `aux`: the `j`-th auxiliary value, whose constant a prover knows (its value plus its key). -/
def newAux (kind : AuxKind) (value : E) : Sym × Recorder :=
  let c := (match r.keys with | some k => value + k.aux r.aux.length | none => 0)
  let x := r.push (.var (.aux r.aux.length) c)
  (x.1, { x.2 with aux := r.aux ++ [(r.nodes.length, kind)] })

/-- `hidden`: the next hidden scalar, sent as `sent`. -/
def read (sent : E) : Sym × Recorder :=
  let x := r.push (.var (.hidden r.hidden) sent)
  (x.1, { x.2 with hidden := r.hidden + 1 })

/-- `Sym + Sym`. -/
def add : Sym → Sym → Sym × Recorder
  | .const a, .const b => (.const (a + b), r)
  | .const c, .node n => r.push (.lin c (n, 1) none)
  | .node n, .const c => r.push (.lin c (n, 1) none)
  | .node a, .node b => r.push (.lin 0 (a, 1) (some (b, 1)))

/-- `Sym * E`. -/
def smul : Sym → E → Sym × Recorder
  | .const a, e => (.const (a * e), r)
  | .node n, e => r.push (.lin 0 (n, e) none)

/-- `Sym * Sym`: a constant scales; two nodes make a product and its row. -/
def mul : Sym → Sym → Sym × Recorder
  | .const a, b => r.smul b a
  | .node n, .const b => r.smul (.node n) b
  | .node a, .node b =>
    let z := r.newAux .product (r.valueOf (.node a) * r.valueOf (.node b))
    (z.1, { z.2 with rows := z.2.rows ++ [(.node a, .node b, z.1)] })

/-- A check on public values: compared, unless the walk is dry. -/
def check (ok : Bool) : Option Recorder := if r.dry || ok then some r else none

/-- `require_eq`. -/
def requireEq : Sym → Sym → Option Recorder
  | .const a, .const b => r.check (a == b)
  | a, b => let d := r.add a b; some { d.2 with rows := d.2.rows ++ [(d.1, .const 1, .const 0)] }

/-- `require_nonzero`. -/
def requireNonzero : Sym → Option Recorder
  | .const a => r.check (a != 0)
  | .node n =>
    let v := r.newAux .inverse (r.valueOf (.node n))⁻¹
    some { v.2 with rows := v.2.rows ++ [(.node n, v.1, .const 1)] }

end Recorder

/-! ## The walk -/

/-- An operand: a public constant, or the `i`-th value the walk made. -/
inductive Operand where
  | const (value : E)
  | ref (i : Nat)
  deriving DecidableEq

def Operand.res (env : List Sym) : Operand → Sym
  | .const v => .const v
  | .ref i => env.getD i (.const 0)

/-- A step of the walk: `Value`'s operations and `Transcript::next_value` while hiding. -/
inductive Instr where
  | read
  | add (a b : Operand)
  | smul (a : Operand) (e : E)
  | mul (a b : Operand)
  | requireEq (a b : Operand)
  | requireNonzero (a : Operand)
  deriving DecidableEq

/-- One step, the `i`-th hidden scalar sent as `sent i`. -/
def step (sent : Nat → E) (env : List Sym) (r : Recorder) : Instr → Option (List Sym × Recorder)
  | .read => let x := r.read (sent r.hidden); some (env ++ [x.1], x.2)
  | .add a b => let x := r.add (a.res env) (b.res env); some (env ++ [x.1], x.2)
  | .smul a e => let x := r.smul (a.res env) e; some (env ++ [x.1], x.2)
  | .mul a b => let x := r.mul (a.res env) (b.res env); some (env ++ [x.1], x.2)
  | .requireEq a b => (r.requireEq (a.res env) (b.res env)).map (env, ·)
  | .requireNonzero a => (r.requireNonzero (a.res env)).map (env, ·)

/-- A walk (`record`): `none` when a public check fails. -/
def run (sent : Nat → E) : List Sym → Recorder → List Instr → Option (List Sym × Recorder)
  | env, r, [] => some (env, r)
  | env, r, i :: is => (step sent env r i).bind fun x ↦ run sent x.1 x.2 is

/-! ## The shape -/

/-- A node without its constant. -/
inductive SNode where
  | var (var : Var)
  | lin (a : Nat × E) (b : Option (Nat × E))

def Node.skel : Node → SNode
  | .var v _ => .var v
  | .lin _ a b => .lin a b

/-- **The record's shape**: what no sent value, key or node value enters. -/
structure Shape where
  nodes : List SNode
  rows : List (Sym × Sym × Sym)
  aux : List (Nat × AuxKind)
  hidden : Nat

def Recorder.shape (r : Recorder) : Shape := ⟨r.nodes.map Node.skel, r.rows, r.aux, r.hidden⟩

namespace Shape

variable (s : Shape)

def push (n : SNode) : Sym × Shape := (.node s.nodes.length, { s with nodes := s.nodes ++ [n] })

def add : Sym → Sym → Sym × Shape
  | .const a, .const b => (.const (a + b), s)
  | .const _, .node n => s.push (.lin (n, 1) none)
  | .node n, .const _ => s.push (.lin (n, 1) none)
  | .node a, .node b => s.push (.lin (a, 1) (some (b, 1)))

def smul : Sym → E → Sym × Shape
  | .const a, e => (.const (a * e), s)
  | .node n, e => s.push (.lin (n, e) none)

def newAux (kind : AuxKind) : Sym × Shape :=
  let x := s.push (.var (.aux s.aux.length))
  (x.1, { x.2 with aux := s.aux ++ [(s.nodes.length, kind)] })

def mul : Sym → Sym → Sym × Shape
  | .const a, b => s.smul b a
  | .node n, .const b => s.smul (.node n) b
  | .node a, .node b =>
    let z := s.newAux .product
    (z.1, { z.2 with rows := z.2.rows ++ [(.node a, .node b, z.1)] })

def requireEq : Sym → Sym → Shape
  | .const _, .const _ => s
  | a, b => let d := s.add a b; { d.2 with rows := d.2.rows ++ [(d.1, .const 1, .const 0)] }

def requireNonzero : Sym → Shape
  | .const _ => s
  | .node n => let v := s.newAux .inverse; { v.2 with rows := v.2.rows ++ [(.node n, v.1, .const 1)] }

end Shape

/-- The step on shapes: no sent value, no key, no check. -/
def sstep (env : List Sym) (s : Shape) : Instr → List Sym × Shape
  | .read => let x := s.push (.var (.hidden s.hidden)); (env ++ [x.1], { x.2 with hidden := s.hidden + 1 })
  | .add a b => let x := s.add (a.res env) (b.res env); (env ++ [x.1], x.2)
  | .smul a e => let x := s.smul (a.res env) e; (env ++ [x.1], x.2)
  | .mul a b => let x := s.mul (a.res env) (b.res env); (env ++ [x.1], x.2)
  | .requireEq a b => (env, s.requireEq (a.res env) (b.res env))
  | .requireNonzero a => (env, s.requireNonzero (a.res env))

/-- **The shape of a walk**, from its program alone. -/
def srun : List Sym → Shape → List Instr → List Sym × Shape
  | env, s, [] => (env, s)
  | env, s, i :: is => let x := sstep env s i; srun x.1 x.2 is

theorem push_shape (r : Recorder) (n : Node) :
    (r.push n).1 = (r.shape.push n.skel).1 ∧ (r.push n).2.shape = (r.shape.push n.skel).2 := by
  simp [Recorder.push, Shape.push, Recorder.shape]

theorem step_shape (sent : Nat → E) (env : List Sym) (r : Recorder) (i : Instr) {x : List Sym × Recorder}
    (h : step sent env r i = some x) : (x.1, x.2.shape) = sstep env r.shape i := by
  cases i with
  | read =>
    simp only [step, Option.some.injEq] at h; subst h
    simp [sstep, Recorder.read, Recorder.push, Shape.push, Recorder.shape, Node.skel]
  | add a b =>
    simp only [step, Option.some.injEq] at h; subst h
    simp only [sstep]
    generalize a.res env = u; generalize b.res env = v
    cases u <;> cases v <;> simp [Recorder.add, Shape.add, Recorder.push, Shape.push, Recorder.shape, Node.skel]
  | smul a e =>
    simp only [step, Option.some.injEq] at h; subst h
    simp only [sstep]
    generalize a.res env = u
    cases u <;> simp [Recorder.smul, Shape.smul, Recorder.push, Shape.push, Recorder.shape, Node.skel]
  | mul a b =>
    simp only [step, Option.some.injEq] at h; subst h
    simp only [sstep]
    generalize a.res env = u; generalize b.res env = v
    cases u <;> cases v <;>
      simp [Recorder.mul, Shape.mul, Recorder.smul, Shape.smul, Recorder.newAux, Shape.newAux,
        Recorder.push, Shape.push, Recorder.shape, Node.skel]
  | requireEq a b =>
    simp only [step, Option.map_eq_some_iff] at h
    obtain ⟨r', h', rfl⟩ := h
    simp only [sstep]
    generalize a.res env = u at h' ⊢; generalize b.res env = v at h' ⊢
    cases u <;> cases v <;>
      simp only [Recorder.requireEq, Recorder.check, Option.ite_none_right_eq_some, Option.some.injEq] at h'
    · obtain ⟨-, rfl⟩ := h'; rfl
    all_goals subst h'; simp [Shape.requireEq, Recorder.add, Shape.add, Recorder.push, Shape.push,
      Recorder.shape, Node.skel]
  | requireNonzero a =>
    simp only [step, Option.map_eq_some_iff] at h
    obtain ⟨r', h', rfl⟩ := h
    simp only [sstep]
    generalize a.res env = u at h' ⊢
    cases u <;>
      simp only [Recorder.requireNonzero, Recorder.check, Option.ite_none_right_eq_some, Option.some.injEq] at h'
    · obtain ⟨-, rfl⟩ := h'; rfl
    · subst h'; simp [Shape.requireNonzero, Recorder.newAux, Shape.newAux, Recorder.push, Shape.push,
        Recorder.shape, Node.skel]

/-- **Lemma Rec, the prover's side**: an accepted walk's shape and values made are `srun` of its
program, whatever the sent values, the keys and `dry`. -/
theorem run_shape (sent : Nat → E) (p : List Instr) :
    ∀ (env : List Sym) (r : Recorder) {x : List Sym × Recorder}, run sent env r p = some x →
      (x.1, x.2.shape) = srun env r.shape p := by
  induction p with
  | nil => intro env r x h; simp only [run, Option.some.injEq] at h; subst h; rfl
  | cons i is ih =>
    intro env r x h
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, hx⟩ := h
    have := step_shape sent env r i hy
    simp only [srun, ← this]
    exact ih y.1 y.2 hx

/-- Two accepted walks of one program from one shape (the dry count, the prover's record and the
verifier's) have one shape. -/
theorem shape_eq (p : List Instr) (env : List Sym) {sent₁ sent₂ : Nat → E} {r₁ r₂ : Recorder}
    (h : r₁.shape = r₂.shape) {x₁ x₂ : List Sym × Recorder} (h₁ : run sent₁ env r₁ p = some x₁)
    (h₂ : run sent₂ env r₂ p = some x₂) : x₁.1 = x₂.1 ∧ x₁.2.shape = x₂.2.shape := by
  have e₁ := run_shape sent₁ p env r₁ h₁
  have e₂ := run_shape sent₂ p env r₂ h₂
  rw [h, ← e₂] at e₁
  exact Prod.mk.inj e₁

/-- The dry walk accepts: its public checks never fail. -/
theorem run_dry_isSome (sent : Nat → E) (p : List Instr) :
    ∀ (env : List Sym) (r : Recorder), r.dry = true → (run sent env r p).isSome := by
  induction p with
  | nil => intro env r _; rfl
  | cons i is ih =>
    intro env r hd
    have hs : ∃ y, step sent env r i = some y ∧ y.2.dry = true := by
      cases i with
      | read => simp [step, Recorder.read, Recorder.push, hd]
      | add a b =>
        simp only [step]; generalize a.res env = u; generalize b.res env = v
        cases u <;> cases v <;> simp [Recorder.add, Recorder.push, hd]
      | smul a e =>
        simp only [step]; generalize a.res env = u
        cases u <;> simp [Recorder.smul, Recorder.push, hd]
      | mul a b =>
        simp only [step]; generalize a.res env = u; generalize b.res env = v
        cases u <;> cases v <;> simp [Recorder.mul, Recorder.smul, Recorder.newAux, Recorder.push, hd]
      | requireEq a b =>
        simp only [step]; generalize a.res env = u; generalize b.res env = v
        cases u <;> cases v <;> simp [Recorder.requireEq, Recorder.check, hd, Recorder.add, Recorder.push]
      | requireNonzero a =>
        simp only [step]; generalize a.res env = u
        cases u <;> simp [Recorder.requireNonzero, Recorder.check, hd, Recorder.newAux, Recorder.push]
    obtain ⟨y, hy, hyd⟩ := hs
    simp only [run, hy, Option.bind_some]
    exact ih y.1 y.2 hyd

/-! ## The counts are the tags' -/

/-- A program's Const/Node tags: every value of `E` erased. -/
def Operand.erase : Operand → Operand
  | .const _ => .const 0
  | .ref i => .ref i

def Instr.erase : Instr → Instr
  | .read => .read
  | .add a b => .add a.erase b.erase
  | .smul a _ => .smul a.erase 0
  | .mul a b => .mul a.erase b.erase
  | .requireEq a b => .requireEq a.erase b.erase
  | .requireNonzero a => .requireNonzero a.erase

/-- A value's tag: a constant, or its node. -/
def Sym.tag : Sym → Option Nat
  | .const _ => none
  | .node i => some i

/-- A row's tags. -/
def rowTags (row : Sym × Sym × Sym) : Option Nat × Option Nat × Option Nat :=
  (row.1.tag, row.2.1.tag, row.2.2.tag)

/-- Two shapes alike but for their coefficients and constants. -/
def Alike (s t : Shape) : Prop :=
  s.nodes.length = t.nodes.length ∧ s.rows.map rowTags = t.rows.map rowTags ∧ s.aux = t.aux ∧
    s.hidden = t.hidden

theorem getD_tag (env : List Sym) (i : Nat) : (env.getD i (.const 0)).tag = (env.map Sym.tag).getD i none := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases env[i]? <;> rfl

theorem res_tag {env₁ env₂ : List Sym} (he : env₁.map Sym.tag = env₂.map Sym.tag) {a b : Operand}
    (h : a.erase = b.erase) : (a.res env₁).tag = (b.res env₂).tag := by
  cases a <;> cases b <;> simp only [Operand.erase, reduceCtorEq, Operand.ref.injEq] at h
  · rfl
  · subst h; simp only [Operand.res, getD_tag, he]

section Alike

variable {s t : Shape} (hs : Alike s t) {u v u' v' : Sym} (hu : u.tag = u'.tag) (hv : v.tag = v'.tag)
include hs hu

theorem smul_alike (e e' : E) : (s.smul u e).1.tag = (t.smul u' e').1.tag ∧ Alike (s.smul u e).2 (t.smul u' e').2 := by
  cases u <;> cases u' <;> simp_all [Alike, Shape.smul, Shape.push, Sym.tag]

include hv

theorem add_alike : (s.add u v).1.tag = (t.add u' v').1.tag ∧ Alike (s.add u v).2 (t.add u' v').2 := by
  cases u <;> cases v <;> cases u' <;> cases v' <;> simp_all [Alike, Shape.add, Shape.push, Sym.tag]

theorem mul_alike : (s.mul u v).1.tag = (t.mul u' v').1.tag ∧ Alike (s.mul u v).2 (t.mul u' v').2 := by
  cases u <;> cases v <;> cases u' <;> cases v' <;>
    simp_all [Alike, Shape.mul, Shape.smul, Shape.newAux, Shape.push, Sym.tag, rowTags]

theorem requireEq_alike : Alike (s.requireEq u v) (t.requireEq u' v') := by
  cases u <;> cases v <;> cases u' <;> cases v' <;>
    simp_all [Alike, Shape.requireEq, Shape.add, Shape.push, Sym.tag, rowTags]

omit hv in
theorem requireNonzero_alike : Alike (s.requireNonzero u) (t.requireNonzero u') := by
  cases u <;> cases u' <;> simp_all [Alike, Shape.requireNonzero, Shape.newAux, Shape.push, Sym.tag, rowTags]

end Alike

theorem sstep_alike {env₁ env₂ : List Sym} {s t : Shape} (he : env₁.map Sym.tag = env₂.map Sym.tag)
    (hs : Alike s t) {i j : Instr} (hij : i.erase = j.erase) :
    (sstep env₁ s i).1.map Sym.tag = (sstep env₂ t j).1.map Sym.tag ∧
      Alike (sstep env₁ s i).2 (sstep env₂ t j).2 := by
  cases i <;> cases j <;> simp only [Instr.erase, reduceCtorEq, Instr.add.injEq, Instr.smul.injEq,
    Instr.mul.injEq, Instr.requireEq.injEq, Instr.requireNonzero.injEq] at hij
  case read.read => simp_all [Alike, sstep, Shape.push, Sym.tag]
  case add.add =>
    have := add_alike hs (res_tag he hij.1) (res_tag he hij.2)
    simp_all [sstep]
  case smul.smul e _ e' =>
    have := smul_alike hs (res_tag he hij.1) e e'
    simp_all [sstep]
  case mul.mul =>
    have := mul_alike hs (res_tag he hij.1) (res_tag he hij.2)
    simp_all [sstep]
  case requireEq.requireEq => exact ⟨he, requireEq_alike hs (res_tag he hij.1) (res_tag he hij.2)⟩
  case requireNonzero.requireNonzero => exact ⟨he, requireNonzero_alike hs (res_tag he hij)⟩

/-- **The counts are the tags'**: two programs with one Const/Node pattern (`Instr.erase`), whatever
their challenges and public constants, make records with as many nodes, the same rows' tags, the
same auxiliary values and as many hidden reads. -/
theorem srun_alike {p q : List Instr} (hpq : p.map Instr.erase = q.map Instr.erase) :
    ∀ {env₁ env₂ : List Sym} {s t : Shape}, env₁.map Sym.tag = env₂.map Sym.tag → Alike s t →
      (srun env₁ s p).1.map Sym.tag = (srun env₂ t q).1.map Sym.tag ∧ Alike (srun env₁ s p).2 (srun env₂ t q).2 := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact fun he hs ↦ ⟨he, hs⟩
    | cons => simp at hpq
  | cons i is ih =>
    cases q with
    | nil => simp at hpq
    | cons j js =>
      simp only [List.map_cons, List.cons.injEq] at hpq
      intro env₁ env₂ s t he hs
      have := sstep_alike he hs hpq.1
      exact ih hpq.2 this.1 this.2

/-- The record's counts (`KeyShape`): hidden scalars, auxiliary values, rows. -/
def Shape.counts (s : Shape) : Nat × Nat × Nat := (s.hidden, s.aux.length, s.rows.length)

theorem Alike.counts {s t : Shape} (h : Alike s t) : s.counts = t.counts := by
  obtain ⟨-, hr, ha, hh⟩ := h
  simp only [Shape.counts, hh, ha, Prod.mk.injEq, true_and]
  simpa using congrArg List.length hr

/-- **The dry count is the proof's**: an accepted walk of a program `p` (the prover's record, keys
and sent values whatever they are) has the counts of `srun` of any program `q` with `p`'s tags (the
dry walk over zeros, its own challenges and constants). -/
theorem srun_counts {p q : List Instr} (hpq : p.map Instr.erase = q.map Instr.erase) (sent : Nat → E)
    (env : List Sym) (r : Recorder) (s : Shape) (hs : Alike r.shape s) {x : List Sym × Recorder}
    (h : run sent env r p = some x) : x.2.shape.counts = (srun env s q).2.counts := by
  have e := run_shape sent p env r h
  have := (srun_alike hpq (env₁ := env) rfl hs).2
  rw [← congrArg Prod.snd e] at this
  exact this.counts

/-! ## The pull-back -/

/-- Add `x · a.2` to weight `a.1`. -/
def bump (w : Nat → E) (x : E) (a : Nat × E) : Nat → E := Function.update w a.1 (w a.1 + x * a.2)

/-- `Recorder::pull_back`, from the last node down: a node's weight goes to its key and constant
(`Node::Var`) or to its operands and constant (`Node::Lin`). Returns the node weights, the keys'
and the constant. -/
def pull (nodes : List Node) : Nat → (Nat → E) × (Var → E) × E → (Nat → E) × (Var → E) × E
  | 0, st => st
  | i + 1, (w, k, c) =>
    pull nodes i <| match nodes[i]? with
      | some (.var v c') => (w, Function.update k v (k v + w i), c + w i * c')
      | some (.lin c' a b) => (((b.map (bump (bump w (w i) a) (w i))).getD (bump w (w i) a)), k, c + w i * c')
      | none => (w, k, c)

/-- The pull-back on a shape: the weights only. -/
def spull (nodes : List SNode) : Nat → (Nat → E) × (Var → E) → (Nat → E) × (Var → E)
  | 0, st => st
  | i + 1, (w, k) =>
    spull nodes i <| match nodes[i]? with
      | some (.var v) => (w, Function.update k v (k v + w i))
      | some (.lin a b) => ((b.map (bump (bump w (w i) a) (w i))).getD (bump w (w i) a), k)
      | none => (w, k)

/-- **The keys' weights are the shape's**: no constant enters them. -/
theorem pull_keys (nodes : List Node) :
    ∀ (n : Nat) (w : Nat → E) (k : Var → E) (c : E),
      ((pull nodes n (w, k, c)).1, (pull nodes n (w, k, c)).2.1) = spull (nodes.map Node.skel) n (w, k) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ i ih =>
    intro w k c
    simp only [pull, spull, List.getElem?_map]
    cases nodes[i]? with
    | none => exact ih w k c
    | some node => cases node <;> exact ih _ _ _

/-- Two accepted walks of one program weigh the keys alike, for any weights on the nodes. -/
theorem keys_eq (p : List Instr) (env : List Sym) {sent₁ sent₂ : Nat → E} {r₁ r₂ : Recorder}
    (h : r₁.shape = r₂.shape) {x₁ x₂ : List Sym × Recorder} (h₁ : run sent₁ env r₁ p = some x₁)
    (h₂ : run sent₂ env r₂ p = some x₂) (n : Nat) (w : Nat → E) (k : Var → E) (c₁ c₂ : E) :
    (pull x₁.2.nodes n (w, k, c₁)).2.1 = (pull x₂.2.nodes n (w, k, c₂)).2.1 := by
  have hs := congrArg Shape.nodes (shape_eq p env h h₁ h₂).2
  simp only [Recorder.shape] at hs
  have e₁ := congrArg Prod.snd (pull_keys x₁.2.nodes n w k c₁)
  have e₂ := congrArg Prod.snd (pull_keys x₂.2.nodes n w k c₂)
  simp only at e₁ e₂
  rw [e₁, e₂, hs]

/-! ## The key vector's layout -/

/-- `log_rows`: the outer system's variables, at least one. -/
def logRows (n : Nat) : Nat := max 1 (Nat.clog 2 n)

/-- `KeyShape::entries`: the dummy rows' six entries, Libra's `2l + 1` coefficients over the record's
rows and the two dummy rows, then the keys. -/
def entries (c : Nat × Nat × Nat) : Nat := 6 + (1 + 2 * logRows (c.2.2 + 2)) + c.1 + c.2.1

/-- **The key vector's layout and mask place are the counts'** (`key_stack`). -/
theorem keyPlace_eq {s t : Shape} (h : Alike s t) : keyPlace (entries s.counts) = keyPlace (entries t.counts) := by
  rw [h.counts]

/-! ## The plain walk: its acceptance makes the rows hold -/

/-- An operand's value in the plain walk. -/
def Operand.val (env : List E) : Operand → E
  | .const v => v
  | .ref i => env.getD i 0

/-- **One step of the plain walk**, the verifier's generic code over the values themselves, `x h`
the `h`-th hidden scalar: a check fails on the values. -/
def pstep (x : Nat → E) (env : List E) (h : Nat) : Instr → Option (List E × Nat)
  | .read => some (env ++ [x h], h + 1)
  | .add a b => some (env ++ [a.val env + b.val env], h)
  | .smul a e => some (env ++ [a.val env * e], h)
  | .mul a b => some (env ++ [a.val env * b.val env], h)
  | .requireEq a b => if a.val env = b.val env then some (env, h) else none
  | .requireNonzero a => if a.val env ≠ 0 then some (env, h) else none

/-- **The plain walk**: `none` when a check fails. A witness is valid when it accepts. -/
def prun (x : Nat → E) : List E → Nat → List Instr → Option (List E × Nat)
  | env, h, [] => some (env, h)
  | env, h, i :: is => (pstep x env h i).bind fun y ↦ prun x y.1 y.2 is

/-- A symbol names a node below `n`. -/
def Sym.Below (n : Nat) : Sym → Prop
  | .const _ => True
  | .node i => i < n

namespace Recorder

/-- A prover's record whose rows hold at its node values. -/
structure Good (k : Keys) (r : Recorder) : Prop where
  keys : r.keys = some k
  dry : r.dry = false
  len : r.values.length = r.nodes.length
  rows : ∀ t ∈ r.rows, t.1.Below r.values.length ∧ t.2.1.Below r.values.length ∧
    t.2.2.Below r.values.length ∧ r.valueOf t.1 * r.valueOf t.2.1 = r.valueOf t.2.2

/-- `r'` extends `r`'s values, at the same hidden count. -/
def Ext (r r' : Recorder) : Prop := (∃ l, r'.values = r.values ++ l) ∧ r'.hidden = r.hidden

theorem Ext.refl (r : Recorder) : Ext r r := ⟨⟨[], by simp⟩, rfl⟩

theorem Ext.trans {a b c : Recorder} (h₁ : Ext a b) (h₂ : Ext b c) : Ext a c := by
  obtain ⟨⟨l₁, e₁⟩, h₁⟩ := h₁; obtain ⟨⟨l₂, e₂⟩, h₂⟩ := h₂
  exact ⟨⟨l₁ ++ l₂, by rw [e₂, e₁, List.append_assoc]⟩, h₂.trans h₁⟩

theorem below_app {r r' : Recorder} (h : ∃ l, r'.values = r.values ++ l) {s : Sym}
    (hs : s.Below r.values.length) : s.Below r'.values.length := by
  obtain ⟨l, e⟩ := h
  cases s with
  | const _ => trivial
  | node i => simp only [Sym.Below, e, List.length_append] at hs ⊢; omega

theorem valueOf_app {r r' : Recorder} (h : ∃ l, r'.values = r.values ++ l) {s : Sym}
    (hs : s.Below r.values.length) : r'.valueOf s = r.valueOf s := by
  obtain ⟨l, e⟩ := h
  cases s with
  | const _ => rfl
  | node i =>
    simp only [Sym.Below] at hs
    simp only [Recorder.valueOf, e, List.getD_eq_getElem?_getD, List.getElem?_append_left hs]

theorem Ext.below {r r' : Recorder} (h : Ext r r') {s : Sym} (hs : s.Below r.values.length) :
    s.Below r'.values.length := below_app h.1 hs

theorem Ext.valueOf {r r' : Recorder} (h : Ext r r') {s : Sym} (hs : s.Below r.values.length) :
    r'.valueOf s = r.valueOf s := valueOf_app h.1 hs

theorem Good.of_ext {k : Keys} {r r' : Recorder} (hr : Good k r) (h : Ext r r') (hk : r'.keys = some k)
    (hd : r'.dry = false) (hl : r'.values.length = r'.nodes.length) (hrows : r'.rows = r.rows) : Good k r' :=
  ⟨hk, hd, hl, fun t ht ↦ by
    rw [hrows] at ht
    obtain ⟨h1, h2, h3, h4⟩ := hr.rows t ht
    exact ⟨h.below h1, h.below h2, h.below h3, by rw [h.valueOf h1, h.valueOf h2, h.valueOf h3, h4]⟩⟩

/-- An operation's result: a good record extending `r`, and a symbol of value `v` below it. -/
def Res (k : Keys) (r : Recorder) (x : Sym × Recorder) (v : E) : Prop :=
  Good k x.2 ∧ Ext r x.2 ∧ x.1.Below x.2.values.length ∧ x.2.valueOf x.1 = v

theorem res_const {k : Keys} {r : Recorder} (hr : Good k r) (v : E) : Res k r (.const v, r) v :=
  ⟨hr, Ext.refl r, trivial, rfl⟩

theorem push_res {k : Keys} {r : Recorder} (hr : Good k r) (n : Node) :
    Res k r (r.push n) (r.nodeValue k n) := by
  have e : (r.push n).2.values = r.values ++ [r.nodeValue k n] := by simp [push, hr.keys]
  have hx : Ext r (r.push n).2 := ⟨⟨_, e⟩, rfl⟩
  refine ⟨hr.of_ext hx (by simp [push, hr.keys]) (by simp [push, hr.dry]) ?_ (by simp [push]), hx, ?_, ?_⟩
  · simp [push, hr.keys, hr.len]
  · change r.nodes.length < (r.push n).2.values.length
    rw [e]; simp [hr.len]
  · change ((r.push n).2.values).getD r.nodes.length 0 = _
    rw [e, ← hr.len]; simp

theorem add_res {k : Keys} {r : Recorder} (hr : Good k r) {a b : Sym} (ha : a.Below r.values.length)
    (hb : b.Below r.values.length) : Res k r (r.add a b) (r.valueOf a + r.valueOf b) := by
  cases a <;> cases b
  · exact res_const hr _
  all_goals
    simp only [Recorder.add]
    refine (push_res hr _).imp_right fun h ↦ h.imp_right fun h ↦ h.imp_right fun h ↦ h.trans ?_
    simp [nodeValue, Recorder.valueOf]
  ring

theorem smul_res {k : Keys} {r : Recorder} (hr : Good k r) {a : Sym} (ha : a.Below r.values.length) (e : E) :
    Res k r (r.smul a e) (r.valueOf a * e) := by
  cases a
  · exact res_const hr _
  · simp only [Recorder.smul]
    refine (push_res hr _).imp_right fun h ↦ h.imp_right fun h ↦ h.imp_right fun h ↦ h.trans ?_
    simp [nodeValue, Recorder.valueOf]

theorem newAux_eq {r : Recorder} {k : Keys} (hr : Good k r) (kind : AuxKind) (v : E) :
    r.newAux kind v = ((r.push (.var (.aux r.aux.length) (v + k.aux r.aux.length))).1,
      { (r.push (.var (.aux r.aux.length) (v + k.aux r.aux.length))).2 with
        aux := r.aux ++ [(r.nodes.length, kind)] }) := by
  simp [newAux, hr.keys]

theorem newAux_res {k : Keys} {r : Recorder} (hr : Good k r) (kind : AuxKind) (v : E) :
    Res k r (r.newAux kind v) v := by
  obtain ⟨h1, h2, h3, h4⟩ := push_res hr (.var (.aux r.aux.length) (v + k.aux r.aux.length))
  have := instCharPE
  rw [newAux_eq hr]
  refine ⟨⟨h1.keys, h1.dry, h1.len, h1.rows⟩, h2, h3, h4.trans ?_⟩
  simp only [nodeValue, Keys.of]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem Good.addRow {k : Keys} {r : Recorder} (hr : Good k r) {t : Sym × Sym × Sym}
    (h1 : t.1.Below r.values.length) (h2 : t.2.1.Below r.values.length) (h3 : t.2.2.Below r.values.length)
    (hv : r.valueOf t.1 * r.valueOf t.2.1 = r.valueOf t.2.2) : Good k { r with rows := r.rows ++ [t] } :=
  ⟨hr.keys, hr.dry, hr.len, fun t' ht ↦ by
    rcases List.mem_append.mp ht with ht | ht
    · exact hr.rows t' ht
    · rw [List.mem_singleton.mp ht]; exact ⟨h1, h2, h3, hv⟩⟩

theorem mul_res {k : Keys} {r : Recorder} (hr : Good k r) {a b : Sym} (ha : a.Below r.values.length)
    (hb : b.Below r.values.length) : Res k r (r.mul a b) (r.valueOf a * r.valueOf b) := by
  cases a with
  | const u =>
    simp only [Recorder.mul]
    exact (smul_res hr hb u).imp_right fun h ↦ h.imp_right fun h ↦ h.imp_right fun h ↦ h.trans (mul_comm _ _)
  | node i =>
    cases b with
    | const u => exact smul_res hr ha u
    | node j =>
      obtain ⟨g, hx, hz, hv⟩ := newAux_res hr .product (r.valueOf (.node i) * r.valueOf (.node j))
      refine ⟨g.addRow (hx.below ha) (hx.below hb) hz ?_, hx, hz, hv⟩
      simp only
      rw [hx.valueOf ha, hx.valueOf hb, hv]

end Recorder

/-- **The recorder's symbols against the plain walk's values**: a good record, the walk's symbols
below it, worth the plain walk's values. -/
structure Inv (k : Keys) (r : Recorder) (env : List Sym) (penv : List E) : Prop where
  good : r.Good k
  below : ∀ s ∈ env, s.Below r.values.length
  vals : env.map r.valueOf = penv

namespace Inv

variable {k : Keys} {r : Recorder} {env : List Sym} {penv : List E}

theorem res_below (hI : Inv k r env penv) (a : Operand) : (a.res env).Below r.values.length := by
  cases a with
  | const _ => trivial
  | ref i =>
    simp only [Operand.res, List.getD_eq_getElem?_getD]
    cases hs : env[i]? with
    | none => trivial
    | some s => exact hI.below s (List.mem_of_getElem? hs)

theorem res_val (hI : Inv k r env penv) (a : Operand) : r.valueOf (a.res env) = a.val penv := by
  cases a with
  | const _ => rfl
  | ref i =>
    simp only [Operand.res, Operand.val, ← hI.vals, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases env[i]? <;> rfl

theorem ext (hI : Inv k r env penv) {r' : Recorder} (hg : r'.Good k) (he : ∃ l, r'.values = r.values ++ l) :
    Inv k r' env penv :=
  ⟨hg, fun s hs ↦ Recorder.below_app he (hI.below s hs), by
    rw [← hI.vals]; exact List.map_congr_left fun s hs ↦ Recorder.valueOf_app he (hI.below s hs)⟩

theorem push (hI : Inv k r env penv) {r' : Recorder} {s : Sym} {v : E} (hg : r'.Good k)
    (he : ∃ l, r'.values = r.values ++ l)
    (hs : s.Below r'.values.length) (hv : r'.valueOf s = v) : Inv k r' (env ++ [s]) (penv ++ [v]) := by
  have h' := hI.ext hg he
  refine ⟨hg, fun s' hs' ↦ ?_, by rw [List.map_append, h'.vals, List.map_singleton, hv]⟩
  rcases List.mem_append.mp hs' with hs' | hs'
  · exact h'.below s' hs'
  · rw [List.mem_singleton.mp hs']; exact hs

end Inv

/-- **One step keeps the recorder against the plain walk**, the `j`-th hidden scalar sent as
`x j + k_j`, when the plain walk's step accepts. -/
theorem step_inv (x : Nat → E) {k : Keys} {r : Recorder} {env : List Sym} {penv : List E} {h : Nat}
    (hI : Inv k r env penv) (hh : r.hidden = h) (i : Instr) {y : List Sym × Recorder} {py : List E × Nat}
    (hy : step (fun j ↦ x j + k.hidden j) env r i = some y) (hp : pstep x penv h i = some py) :
    Inv k y.2 y.1 py.1 ∧ y.2.hidden = py.2 := by
  have := instCharPE
  cases i with
  | read =>
    simp only [step, Option.some.injEq] at hy; simp only [pstep, Option.some.injEq] at hp
    subst hy hp
    obtain ⟨g, hx, hz, hv⟩ := Recorder.push_res hI.good (.var (.hidden r.hidden) (x r.hidden + k.hidden r.hidden))
    refine ⟨hI.push ⟨g.keys, g.dry, g.len, g.rows⟩ hx.1 hz (hv.trans ?_), by simp [Recorder.read, hh]⟩
    simp only [Recorder.nodeValue, Keys.of, hh]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  | add a b =>
    simp only [step, Option.some.injEq] at hy; simp only [pstep, Option.some.injEq] at hp
    subst hy hp
    obtain ⟨g, hx, hz, hv⟩ := Recorder.add_res hI.good (hI.res_below a) (hI.res_below b)
    exact ⟨hI.push g hx.1 hz (by rw [hv, hI.res_val, hI.res_val]), hx.2.trans hh⟩
  | smul a e =>
    simp only [step, Option.some.injEq] at hy; simp only [pstep, Option.some.injEq] at hp
    subst hy hp
    obtain ⟨g, hx, hz, hv⟩ := Recorder.smul_res hI.good (hI.res_below a) e
    exact ⟨hI.push g hx.1 hz (by rw [hv, hI.res_val]), hx.2.trans hh⟩
  | mul a b =>
    simp only [step, Option.some.injEq] at hy; simp only [pstep, Option.some.injEq] at hp
    subst hy hp
    obtain ⟨g, hx, hz, hv⟩ := Recorder.mul_res hI.good (hI.res_below a) (hI.res_below b)
    exact ⟨hI.push g hx.1 hz (by rw [hv, hI.res_val, hI.res_val]), hx.2.trans hh⟩
  | requireEq a b =>
    simp only [pstep] at hp
    split_ifs at hp with heq
    simp only [Option.some.injEq] at hp
    subst hp
    simp only [step, Option.map_eq_some_iff] at hy
    obtain ⟨r', hr', rfl⟩ := hy
    have hu := hI.res_below a
    have hv := hI.res_below b
    have he : r.valueOf (a.res env) = r.valueOf (b.res env) := by rw [hI.res_val, hI.res_val, heq]
    revert hr' hu hv he
    generalize a.res env = u; generalize b.res env = v
    intro hr' hu hv he
    cases u <;> cases v
    · simp only [Recorder.requireEq, Recorder.check, hI.good.dry, Bool.false_or, Option.ite_none_right_eq_some,
        Option.some.injEq] at hr'
      obtain ⟨-, rfl⟩ := hr'
      exact ⟨hI, hh⟩
    all_goals
      simp only [Recorder.requireEq, Option.some.injEq] at hr'
      subst hr'
      obtain ⟨g, hx, hz, hd⟩ := Recorder.add_res hI.good hu hv
      refine ⟨hI.ext (g.addRow hz trivial trivial ?_) hx.1, hx.2.trans hh⟩
      simp only [Recorder.valueOf] at hd ⊢
      rw [hd, mul_one]
      simp only [Recorder.valueOf] at he
      rw [he, CharTwo.add_self_eq_zero]
  | requireNonzero a =>
    simp only [pstep] at hp
    split_ifs at hp with hne
    simp only [Option.some.injEq] at hp
    subst hp
    simp only [step, Option.map_eq_some_iff] at hy
    obtain ⟨r', hr', rfl⟩ := hy
    have hu := hI.res_below a
    have hn : r.valueOf (a.res env) ≠ 0 := by rw [hI.res_val]; exact hne
    revert hr' hu hn
    generalize a.res env = u
    intro hr' hu hn
    cases u with
    | const c =>
      simp only [Recorder.requireNonzero, Recorder.check, hI.good.dry, Bool.false_or,
        Option.ite_none_right_eq_some, Option.some.injEq] at hr'
      obtain ⟨-, rfl⟩ := hr'
      exact ⟨hI, hh⟩
    | node i =>
      simp only [Recorder.requireNonzero, Option.some.injEq] at hr'
      subst hr'
      obtain ⟨g, hx, hz, hd⟩ := Recorder.newAux_res hI.good .inverse (r.valueOf (.node i))⁻¹
      refine ⟨hI.ext (g.addRow (hx.below hu) hz trivial ?_) hx.1, hx.2.trans hh⟩
      simp only
      rw [hx.valueOf hu, hd]
      exact mul_inv_cancel₀ hn

/-- **An accepted walk keeps the recorder against the plain walk.** -/
theorem run_inv (x : Nat → E) (k : Keys) :
    ∀ (p : List Instr) {env : List Sym} {r : Recorder} {penv : List E} {h : Nat} {y : List Sym × Recorder}
      {py : List E × Nat}, Inv k r env penv → r.hidden = h → run (fun j ↦ x j + k.hidden j) env r p = some y →
      prun x penv h p = some py → Inv k y.2 y.1 py.1
  | [], _, _, _, _, _, _, hI, _, hy, hp => by
    simp only [run, Option.some.injEq] at hy; simp only [prun, Option.some.injEq] at hp
    subst hy hp; exact hI
  | i :: is, _, _, _, _, _, _, hI, hh, hy, hp => by
    simp only [run, Option.bind_eq_some_iff] at hy; simp only [prun, Option.bind_eq_some_iff] at hp
    obtain ⟨y₁, hy₁, hy⟩ := hy
    obtain ⟨p₁, hp₁, hp⟩ := hp
    obtain ⟨hI', hh'⟩ := step_inv x hI hh i hy₁ hp₁
    exact run_inv x k is hI' hh' hy hp

/-- A prover's empty record. -/
def Recorder.start (k : Keys) : Recorder := ⟨[], [], [], 0, false, some k, []⟩

/-- **Lemma Rec, validity**: if the plain walk of a program accepts the hidden scalars `x`, the
prover's record of the same program, each hidden scalar sent as `x_j + k_j`, has every row holding
at its node values, the `x`'s and what the walk computes from them. -/
theorem rows_hold (x : Nat → E) (k : Keys) (p : List Instr) {y : List Sym × Recorder} {py : List E × Nat}
    (hy : run (fun j ↦ x j + k.hidden j) [] (Recorder.start k) p = some y) (hp : prun x [] 0 p = some py) :
    ∀ t ∈ y.2.rows, y.2.valueOf t.1 * y.2.valueOf t.2.1 = y.2.valueOf t.2.2 := fun t ht ↦
  ((run_inv x k p ⟨⟨rfl, rfl, rfl, fun _ h ↦ by simp [Recorder.start] at h⟩, by simp, rfl⟩ rfl hy hp).good.rows
    t ht).2.2.2

end ZkMode.Rec
