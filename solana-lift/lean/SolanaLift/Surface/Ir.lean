-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.SbpfSem

/-!
# The intermediate language of the surface compiler

A `T` is code over any number of 64-bit variables, with join points: `join b k` runs `k`, in which `jmp 0` goes to `b`
(labels are counted from the innermost), and `loop b` runs `b`, in which `jmp 0` starts it again. Every path ends in
`acc`, `fail` or a jump, so what follows a piece of code is always in the term, and an optimization is a function on terms.

The meaning (`T.run`) is a function from the variables and the machine's memory to a result: the memory with which the
program accepts, that it refuses, or that `N` rounds of some loop were not enough.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf

set_option autoImplicit false

abbrev Var := Nat
abbrev Env := Var → UInt64

def Env.set (e : Env) (x : Var) (v : UInt64) : Env := fun y => if y = x then v else e y

@[simp] theorem Env.set_self (e : Env) (x : Var) (v : UInt64) : e.set x v x = v := by simp [Env.set]
theorem Env.set_ne (e : Env) {x y : Var} (v : UInt64) (h : y ≠ x) : e.set x v y = e y := by simp [Env.set, h]

/-- An operand: a variable or a constant. -/
inductive Opd where
  | v (x : Var)
  | k (c : UInt64)
  deriving Repr, DecidableEq, Inhabited

def Opd.val (e : Env) : Opd → UInt64
  | .v x => e x
  | .k c => c

inductive Op where
  | add | sub | mul | div | mod | and | or | xor | lsh | rsh | arsh
  /-- The low 32 bits of the first operand; the second is not read. -/
  | lo32
  deriving Repr, DecidableEq, Inhabited

/-- What an operation gives; nothing for a division by zero. -/
def Op.eval : Op → UInt64 → UInt64 → Option UInt64
  | .add, a, b => some (a + b)
  | .sub, a, b => some (a - b)
  | .mul, a, b => some (a * b)
  | .div, a, b => if b = 0 then none else some (a / b)
  | .mod, a, b => if b = 0 then none else some (a % b)
  | .and, a, b => some (a &&& b)
  | .or, a, b => some (a ||| b)
  | .xor, a, b => some (a ^^^ b)
  | .lsh, a, b => some (a <<< (b &&& 63))
  | .rsh, a, b => some (a >>> (b &&& 63))
  | .arsh, a, b => some (arsh64 a b)
  | .lo32, a, _ => some (a &&& 0xffffffff)

structure Cond where
  op : JmpCond
  a : Opd
  b : Opd
  deriving Repr, DecidableEq, Inhabited

def Cond.val (e : Env) (c : Cond) : Bool := evalJcc64 c.op (c.a.val e) (c.b.val e)

/-- How a quotient of a 128-bit product is rounded. -/
inductive Round where
  | down
  | up
  deriving Repr, DecidableEq, Inhabited

/-- `a * b / d` over the integers, when `d` is not zero and the result is a word. -/
def mulDiv (r : Round) (a b d : UInt64) : Option UInt64 :=
  if d.toNat = 0 then none
  else
    let q := match r with
      | .down => a.toNat * b.toNat / d.toNat
      | .up => (a.toNat * b.toNat + (d.toNat - 1)) / d.toNat
    if q < 2 ^ 64 then some (.ofNat q) else none

/-- The runtime's functions: the result and the memory after it, or that they end the program. -/
abbrev Runtime := UInt32 → List UInt64 → GuestMem → Option (UInt64 × GuestMem)

inductive Ins where
  | mov (x : Var) (a : Opd)
  | bin (x : Var) (op : Op) (a b : Opd)
  /-- `w` bytes at `b + o`, zero-extended. -/
  | ld (x : Var) (w : MemWidth) (b : Var) (o : Nat)
  | st (w : MemWidth) (b : Var) (o : Nat) (a : Opd)
  /-- The sum, the difference and the product, when they are words. -/
  | addc (x : Var) (a b : Opd)
  | subc (x : Var) (a b : Opd)
  | mulc (x : Var) (a b : Opd)
  | md (r : Round) (x : Var) (a b d : Opd)
  | sys (x : Var) (name : UInt32) (args : List Opd)
  deriving Repr, DecidableEq, Inhabited

def addr (e : Env) (b : Var) (o : Nat) : UInt64 := e b + UInt64.ofNat o

def Ins.step (S : Runtime) (e : Env) (m : GuestMem) : Ins → Option (Env × GuestMem)
  | .mov x a => some (e.set x (a.val e), m)
  | .bin x op a b => (op.eval (a.val e) (b.val e)).map fun v => (e.set x v, m)
  | .ld x w b o => (m.load w (addr e b o)).map fun v => (e.set x v, m)
  | .st w b o a => (m.store w (addr e b o) (a.val e)).map fun m' => (e, m')
  | .addc x a b => if (a.val e).toNat + (b.val e).toNat < 2 ^ 64 then some (e.set x (a.val e + b.val e), m) else none
  | .subc x a b => if (b.val e).toNat ≤ (a.val e).toNat then some (e.set x (a.val e - b.val e), m) else none
  | .mulc x a b => if (a.val e).toNat * (b.val e).toNat < 2 ^ 64 then some (e.set x (a.val e * b.val e), m) else none
  | .md r x a b d => (mulDiv r (a.val e) (b.val e) (d.val e)).map fun v => (e.set x v, m)
  | .sys x name args => (S name (args.map (Opd.val e)) m).map fun (v, m') => (e.set x v, m')

inductive T where
  | ins (i : Ins) (k : T)
  | ite (c : Cond) (t e : T)
  | jmp (j : Nat)
  | join (b k : T)
  | loop (b : T)
  /-- The author of the code has shown that the condition holds here. Where it does not, the meaning is `stuck`, which no
  statement's is: so what a pass learns from it is true, and `T.strip` may leave it out. -/
  | sure (c : Cond) (k : T)
  /-- Accept. `z` says that the machine's `r0` still has the zero it started with. -/
  | acc (z : Bool)
  /-- Refuse with this code. -/
  | fail (c : Nat)
  deriving Repr, DecidableEq, Inhabited

def T.seq (is : List Ins) (k : T) : T := is.foldr .ins k

inductive Res where
  | ok (m : GuestMem)
  | fail
  | more
  | stuck

abbrev Den := Env → GuestMem → Res

/-- Up to `n` rounds of a loop. -/
def rounds {α : Type} (f : (α → GuestMem → Res) → α → GuestMem → Res) : Nat → α → GuestMem → Res
  | 0 => fun _ _ => .more
  | n + 1 => f (rounds f n)

def T.run (S : Runtime) (N : Nat) : T → List Den → Den
  | .ins i k, D => fun e m => match i.step S e m with
    | some (e', m') => k.run S N D e' m'
    | none => .fail
  | .ite c t f, D => fun e m => if c.val e then t.run S N D e m else f.run S N D e m
  | .jmp j, D => D.getD j fun _ _ => .fail
  | .join b k, D => k.run S N (b.run S N D :: D)
  | .loop b, D => rounds (fun x => b.run S N (x :: D)) N
  | .sure c k, D => fun e m => if c.val e then k.run S N D e m else .stuck
  | .acc _, _ => fun _ m => .ok m
  | .fail _, _ => fun _ _ => .fail

/-! ## Variables -/

def Opd.vars : Opd → List Var
  | .v x => [x]
  | .k _ => []

def Ins.uses : Ins → List Var
  | .mov _ a => a.vars
  | .bin _ .lo32 a _ => a.vars
  | .bin _ _ a b | .addc _ a b | .subc _ a b | .mulc _ a b => a.vars ++ b.vars
  | .ld _ _ b _ => [b]
  | .st _ b _ a => b :: a.vars
  | .md _ _ a b d => a.vars ++ b.vars ++ d.vars
  | .sys _ _ as => as.flatMap Opd.vars

def Ins.dest : Ins → Option Var
  | .mov x _ | .bin x _ _ _ | .ld x _ _ _ | .addc x _ _ | .subc x _ _ | .mulc x _ _ | .md _ x _ _ _ | .sys x _ _ => some x
  | .st .. => none

def Cond.uses (c : Cond) : List Var := c.a.vars ++ c.b.vars

/-- The variables of the term are below `N`. -/
def T.under (N : Nat) : T → Bool
  | .ins i k => i.uses.all (· < N) && i.dest.all (· < N) && k.under N
  | .ite c t e => c.uses.all (· < N) && t.under N && e.under N
  | .join b k => b.under N && k.under N
  | .loop b => b.under N
  | .sure c k => c.uses.all (· < N) && k.under N
  | _ => true

/-- The labels of `t` from `c` on, one further out: `t` under one more binder. -/
def T.lift : T → Nat → T
  | .ins i k, c => .ins i (k.lift c)
  | .ite q t e, c => .ite q (t.lift c) (e.lift c)
  | .jmp j, c => .jmp (if j < c then j else j + 1)
  | .join b k, c => .join (b.lift c) (k.lift (c + 1))
  | .loop b, c => .loop (b.lift (c + 1))
  | .sure q k, c => .sure q (k.lift c)
  | .acc z, _ => .acc z
  | .fail n, _ => .fail n

/-- `t` with `k` in the place of its jumps to label `c`, which is no more. `k` is a term outside of `t`. -/
def T.graft : T → T → Nat → T
  | .ins i t, k, c => .ins i (t.graft k c)
  | .ite q t e, k, c => .ite q (t.graft k c) (e.graft k c)
  | .jmp j, k, c => if j < c then .jmp j else if j = c then k else .jmp (j - 1)
  | .join b t, k, c => .join (b.graft k c) (t.graft (k.lift 0) (c + 1))
  | .loop b, k, c => .loop (b.graft (k.lift 0) (c + 1))
  | .sure q t, k, c => .sure q (t.graft k c)
  | .acc z, _, _ => .acc z
  | .fail n, _, _ => .fail n

/-- Without the conditions that are known to hold. -/
def T.strip : T → T
  | .ins i k => .ins i k.strip
  | .ite c t e => .ite c t.strip e.strip
  | .join b k => .join b.strip k.strip
  | .loop b => .loop b.strip
  | .sure _ k => k.strip
  | t => t

def T.size : T → Nat
  | .ins _ k => k.size + 1
  | .ite _ t e => t.size + e.size + 1
  | .join b k => b.size + k.size
  | .loop b => b.size
  | .sure _ k => k.size
  | _ => 1

/-- The fixed variables: the address of the input, the zero that `r0` starts with, and the end of the stack frame. -/
abbrev vIn : Var := 0
abbrev vZ : Var := 1
abbrev vFp : Var := 2

def JmpCond.neg : JmpCond → Option JmpCond
  | .eq => some .ne | .ne => some .eq | .lt => some .ge | .ge => some .lt | .le => some .gt | .gt => some .le
  | .slt => some .sge | .sge => some .slt | .sle => some .sgt | .sgt => some .sle | .set => none

/-- The same comparison with its sides exchanged. -/
def JmpCond.swap : JmpCond → JmpCond
  | .lt => .gt | .gt => .lt | .le => .ge | .ge => .le
  | .slt => .sgt | .sgt => .slt | .sle => .sge | .sge => .sle | c => c

end SolanaLift.Surface
