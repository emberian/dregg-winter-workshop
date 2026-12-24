-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Ir

/-!
# The surface language

A program is a statement (`S`) over 64-bit variables and the machine's memory, with checked arithmetic, 128-bit
quotients, loops, a match on a word, and the runtime's functions. `S.eval` is its meaning.

`+`, `-` and `*` refuse where the result is no word; `wadd`, `wsub` and `wmul` wrap. A load or a store of an address
that the program may not touch refuses, as a division by zero does. The runtime discards what a refused instruction
wrote, so the memory of a refusal is not part of its meaning.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf

set_option autoImplicit false

inductive Bin where
  | add | sub | mul | wadd | wsub | wmul | div | mod | and | or | xor | shl | shr | sar
  deriving Repr, DecidableEq, Inhabited

def Bin.eval : Bin → UInt64 → UInt64 → Option UInt64
  | .add, a, b => if a.toNat + b.toNat < 2 ^ 64 then some (a + b) else none
  | .sub, a, b => if b.toNat ≤ a.toNat then some (a - b) else none
  | .mul, a, b => if a.toNat * b.toNat < 2 ^ 64 then some (a * b) else none
  | .wadd, a, b => some (a + b)
  | .wsub, a, b => some (a - b)
  | .wmul, a, b => some (a * b)
  | .div, a, b => if b = 0 then none else some (a / b)
  | .mod, a, b => if b = 0 then none else some (a % b)
  | .and, a, b => some (a &&& b)
  | .or, a, b => some (a ||| b)
  | .xor, a, b => some (a ^^^ b)
  | .shl, a, b => some (a <<< (b &&& 63))
  | .shr, a, b => some (a >>> (b &&& 63))
  | .sar, a, b => some (arsh64 a b)

inductive E where
  | lit (c : UInt64)
  | var (x : Var)
  /-- `w` bytes at the address in `b` and `o`, zero-extended. -/
  | ld (w : MemWidth) (b : Var) (o : Nat)
  | bin (op : Bin) (a b : E)
  | md (r : Round) (a b d : E)
  | min (a b : E)
  | max (a b : E)
  deriving Repr, DecidableEq, Inhabited

def E.eval (e : Env) (m : GuestMem) : E → Option UInt64
  | .lit c => some c
  | .var x => some (e x)
  | .ld w b o => m.load w (addr e b o)
  | .bin op a b => (a.eval e m).bind fun a => (b.eval e m).bind fun b => op.eval a b
  | .md r a b d => (a.eval e m).bind fun a => (b.eval e m).bind fun b => (d.eval e m).bind fun d => mulDiv r a b d
  | .min a b => (a.eval e m).bind fun a => (b.eval e m).bind fun b => some (if a ≤ b then a else b)
  | .max a b => (a.eval e m).bind fun a => (b.eval e m).bind fun b => some (if a ≥ b then a else b)

inductive C where
  | cmp (op : JmpCond) (a b : E)
  | and (a b : C)
  | or (a b : C)
  deriving Repr, DecidableEq, Inhabited

/-- The second condition is looked at only when the first leaves the outcome open. -/
def C.eval (e : Env) (m : GuestMem) : C → Option Bool
  | .cmp op a b => (a.eval e m).bind fun a => (b.eval e m).bind fun b => some (evalJcc64 op a b)
  | .and a b => (a.eval e m).bind fun p => if p then b.eval e m else some false
  | .or a b => (a.eval e m).bind fun p => if p then some true else b.eval e m

inductive S where
  | skip
  | set (x : Var) (a : E)
  | st (w : MemWidth) (b : Var) (o : Nat) (a : E)
  /-- Refuse with the code unless the condition holds. -/
  | req (c : C) (code : Nat)
  | seq (a b : S)
  | ite (c : C) (t e : S)
  | while (c : C) (b : S)
  /-- `b`, and again as long as the condition holds after it. -/
  | repeat (b : S) (c : C)
  /-- A function of the runtime, of at most five words, and its result. -/
  | sys (x : Var) (name : UInt32) (args : List E)
  | accept
  | reject (code : Nat)
  deriving Repr, Inhabited

/-- How a statement ends: it goes on, or it ends the program. -/
inductive End where
  | next (e : Env) (m : GuestMem)
  | done (r : Res)

def evals (e : Env) (m : GuestMem) : List E → Option (List UInt64)
  | [] => some []
  | a :: as => (a.eval e m).bind fun v => (evals e m as).map (v :: ·)

/-- Up to `n` rounds: `f` is one of them. -/
def turns (f : (Env → GuestMem → End) → Env → GuestMem → End) : Nat → Env → GuestMem → End
  | 0 => fun _ _ => .done .more
  | n + 1 => f (turns f n)

def S.eval (R : Runtime) (N : Nat) : S → Env → GuestMem → End
  | .skip, e, m => .next e m
  | .set x a, e, m => match a.eval e m with
    | some v => .next (e.set x v) m
    | none => .done .fail
  | .st w b o a, e, m => match (a.eval e m).bind fun v => m.store w (addr e b o) v with
    | some m => .next e m
    | none => .done .fail
  | .req c _, e, m => match c.eval e m with
    | some true => .next e m
    | _ => .done .fail
  | .seq a b, e, m => match a.eval R N e m with
    | .next e m => b.eval R N e m
    | r => r
  | .ite c t f, e, m => match c.eval e m with
    | some true => t.eval R N e m
    | some false => f.eval R N e m
    | none => .done .fail
  | .while c b, e, m => turns (fun again e m => match c.eval e m with
      | some true => (match b.eval R N e m with
        | .next e m => again e m
        | r => r)
      | some false => .next e m
      | none => .done .fail) N e m
  | .repeat b c, e, m => turns (fun again e m => match b.eval R N e m with
      | .next e m => (match c.eval e m with
        | some true => again e m
        | some false => .next e m
        | none => .done .fail)
      | r => r) N e m
  | .sys x f as, e, m => match (evals e m as).bind fun vs => R f vs m with
    | some (v, m) => .next (e.set x v) m
    | none => .done .fail
  | .accept, _, m => .done (.ok m)
  | .reject _, _, _ => .done .fail

instance : Append S := ⟨.seq⟩

def S.all : List S → S
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (.all ss)

/-! ## Variables -/

def E.under (N : Nat) : E → Bool
  | .lit _ => true
  | .var x => decide (x < N)
  | .ld _ b _ => decide (b < N)
  | .bin _ a b | .min a b | .max a b => a.under N && b.under N
  | .md _ a b d => a.under N && b.under N && d.under N

def C.under (N : Nat) : C → Bool
  | .cmp _ a b => a.under N && b.under N
  | .and a b | .or a b => a.under N && b.under N

/-- The variables are below `N`, and those that are set are not the fixed ones. -/
def S.under (N : Nat) : S → Bool
  | .skip | .accept | .reject _ => true
  | .set x a => decide (x < N) && a.under N
  | .st _ b _ a => decide (b < N) && a.under N
  | .req c _ => c.under N
  | .seq a b => a.under N && b.under N
  | .ite c t e => c.under N && t.under N && e.under N
  | .while c b | .repeat b c => c.under N && b.under N
  | .sys x _ as => decide (x < N) && as.all (E.under N)

end SolanaLift.Surface
