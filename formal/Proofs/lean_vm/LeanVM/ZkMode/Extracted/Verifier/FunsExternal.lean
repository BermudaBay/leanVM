module

public import Aeneas
public import LeanVM.ZkMode.Extracted.Verifier.Types
public import LeanVM.ZkMode.Spartan

/-!
# The extracted verifier's external functions

`verifier::field`'s arithmetic is opaque to the extraction: each operation is the statement's
(`Spec/Field.lean`), and none fails. That the Rust field computes the statement's is not extracted
(`clmul_low`'s integer-multiplication carries); the field's vectors cross-check it.

`verifier::transcript` is modelled (`transcript.Transcript`): `next_scalar` reads the next sent
scalar, `ProofExhausted` past the last; `sample` draws the next challenge, `samples n` the next `n`.
The sponge (absorbing, Keccak) is not extracted: the challenges are any stream. `grinding_bits` is
`0` on every `u64`, as the Rust's `(log2_ceil(d) + 128).saturating_sub(192)` is; a grind of zero
bits reads and checks nothing (`grind_check`).

`verifier::multilinear::eq_kernel` is `eq(p, x)`'s table (`ZkMode.eqk`) over `x < 2^|p|`: its
products go through `Scaled`, the field's table multiplication, inside the field as `E`'s are.
-/

@[expose] public section

open Aeneas Aeneas.Std Result LeanVM.Parameters

namespace verifier

def field.E.Insts.CoreCloneClone.clone (a : field.E) : Result field.E := ok a
def field.E.Insts.CoreCmpPartialEqE.eq (a b : field.E) : Result Bool := ok (a == b)
def field.E.ZERO : Result field.E := ok 0
def field.E.ONE : Result field.E := ok 1
def field.E.inv (a : field.E) : Result field.E := ok a⁻¹
def field.E.Insts.CoreOpsArithAddEE.add (a b : field.E) : Result field.E := ok (a + b)
def field.E.Insts.CoreOpsArithAddAssignE.add_assign (a b : field.E) : Result field.E := ok (a + b)
def field.E.Insts.CoreOpsArithMulEE.mul (a b : field.E) : Result field.E := ok (a * b)
def field.E.Insts.CoreOpsArithMulAssignE.mul_assign (a b : field.E) : Result field.E := ok (a * b)
def field.E.square (a : field.E) : Result field.E := ok (a * a)

def transcript.grinding_bits (_degree : U64) : Result U32 := ok 0#u32

def transcript.Transcript.grind_check (t : transcript.Transcript) (bits : U32) :
    Result ((core.result.Result Unit VerifierError) × transcript.Transcript) :=
  if bits = 0#u32 then ok (.Ok (), t)
  else match t.sent with
    | [] => ok (.Err .ProofExhausted, t)
    | _ :: rest => ok (.Ok (), { t with sent := rest })

def transcript.Transcript.next_scalar (t : transcript.Transcript) :
    Result ((core.result.Result field.E VerifierError) × transcript.Transcript) :=
  match t.sent with
  | [] => ok (.Err .ProofExhausted, t)
  | x :: rest => ok (.Ok x, { t with sent := rest })

def transcript.Transcript.sample (t : transcript.Transcript) : Result (field.E × transcript.Transcript) :=
  ok (t.coins 0, { t with coins := fun i ↦ t.coins (i + 1) })

def transcript.Transcript.samples (t : transcript.Transcript) (n : Usize) :
    Result ((alloc.vec.Vec field.E) × transcript.Transcript) :=
  ok (.from (List.ofFn fun i : Fin n.val ↦ t.coins i) (by simp; scalar_tac),
    { t with coins := fun i ↦ t.coins (i + n.val) })

def multilinear.eq_kernel (p : Slice field.E) : Result (alloc.vec.Vec field.E) :=
  if h : 2 ^ p.length ≤ Usize.max then
    ok (.from (List.ofFn fun x : Fin (2 ^ p.length) ↦ ZkMode.eqk p.val x) (by simpa using h))
  else fail .panic

end verifier
