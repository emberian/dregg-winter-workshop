-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Syntax

/-!
# From statements to terms

`S.lower s k n` is `s` and then `k`, with new variables from `n` on. Each value gets a variable of its own, so that the
optimizer finds what is computed twice. What follows an `ite` is copied into both sides when it is short, and is a label
that both jump to when it is not.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf

set_option autoImplicit false

/-- `f` makes code that goes on with the term it is given: `k`, or a jump to `k`. -/
def share (k : T) (f : T → T × Nat) : T × Nat :=
  if k.size ≤ 6 then f k else let (t, n) := f (.jmp 0); (.join k t, n)

def Bin.ins (x : Var) (a b : Opd) : Bin → Ins
  | .add => .addc x a b | .sub => .subc x a b | .mul => .mulc x a b
  | .wadd => .bin x .add a b | .wsub => .bin x .sub a b | .wmul => .bin x .mul a b
  | .div => .bin x .div a b | .mod => .bin x .mod a b | .and => .bin x .and a b | .or => .bin x .or a b
  | .xor => .bin x .xor a b | .shl => .bin x .lsh a b | .shr => .bin x .rsh a b | .sar => .bin x .arsh a b

/-- The operand that holds the value of the expression once `E.prep` has run with `x`. -/
def E.atom (x : Var) : E → Opd
  | .lit c => .k c
  | .var y => .v y
  | _ => .v x

def E.isAtom : E → Bool
  | .lit _ | .var _ => true
  | _ => false

/-- The value of the expression into `x`, and then `k`. -/
def E.lower : E → Var → T → Nat → T × Nat
  | .lit c, x, k, n => (.ins (.mov x (.k c)) k, n)
  | .var y, x, k, n => (.ins (.mov x (.v y)) k, n)
  | .ld w b o, x, k, n => (.ins (.ld x w b o) k, n)
  | .bin op a b, x, k, n =>
    let t := T.ins (op.ins x (a.atom n) (b.atom (n + 1))) k
    let (t, n') := if b.isAtom then (t, n + 2) else b.lower (n + 1) t (n + 2)
    if a.isAtom then (t, n') else a.lower n t n'
  | .md r a b d, x, k, n =>
    let t := T.ins (.md r x (a.atom n) (b.atom (n + 1)) (d.atom (n + 2))) k
    let (t, n') := if d.isAtom then (t, n + 3) else d.lower (n + 2) t (n + 3)
    let (t, n') := if b.isAtom then (t, n') else b.lower (n + 1) t n'
    if a.isAtom then (t, n') else a.lower n t n'
  | .min a b, x, k, n => share k fun k =>
    let t := T.ite ⟨.le, a.atom n, b.atom (n + 1)⟩ (.ins (.mov x (a.atom n)) k) (.ins (.mov x (b.atom (n + 1))) k)
    let (t, n') := if b.isAtom then (t, n + 2) else b.lower (n + 1) t (n + 2)
    if a.isAtom then (t, n') else a.lower n t n'
  | .max a b, x, k, n => share k fun k =>
    let t := T.ite ⟨.ge, a.atom n, b.atom (n + 1)⟩ (.ins (.mov x (a.atom n)) k) (.ins (.mov x (b.atom (n + 1))) k)
    let (t, n') := if b.isAtom then (t, n + 2) else b.lower (n + 1) t (n + 2)
    if a.isAtom then (t, n') else a.lower n t n'

/-- `t` where the condition holds, `f` where it does not. A condition of several parts copies them. -/
def C.lower : C → T → T → Nat → T × Nat
  | .cmp op a b, t, f, n =>
    let u := T.ite ⟨op, a.atom n, b.atom (n + 1)⟩ t f
    let (u, n') := if b.isAtom then (u, n + 2) else b.lower (n + 1) u (n + 2)
    if a.isAtom then (u, n') else a.lower n u n'
  | .and a b, t, f, n => let (u, n) := b.lower t f n; a.lower u f n
  | .or a b, t, f, n => let (u, n) := b.lower t f n; a.lower t u n

def C.single : C → Bool
  | .cmp .. => true
  | _ => false

def argVars (n k : Nat) : List Opd := (List.range k).map fun i => .v (n + i)

/-- The values of `as` into the variables from `i` on. -/
def argLower : List E → Var → T → Nat → T × Nat
  | [], _, k, n => (k, n)
  | a :: as, i, k, n => let (t, n) := argLower as (i + 1) k n; a.lower i t n

def S.lower : S → T → Nat → T × Nat
  | .skip, k, n => (k, n)
  | .set x a, k, n => a.lower x k n
  | .st w b o a, k, n =>
    let t := T.ins (.st w b o (a.atom n)) k
    if a.isAtom then (t, n + 1) else a.lower n t (n + 1)
  | .req c code, k, n =>
    if c.single then c.lower k (.fail code) n
    else let (t, n) := c.lower (.jmp 0) (.fail code) n; (.join k t, n)
  | .seq a b, k, n => let (t, n) := b.lower k n; a.lower t n
  | .ite c t e, k, n => share k fun k =>
    let (t', n) := t.lower k n
    let (e', n) := e.lower k n
    if c.single then c.lower t' e' n
    else
      let (u, n) := c.lower (.jmp 0) (.jmp 1) n
      (.join e' (.join (t'.lift 0) u), n)
  | .while c b, k, n =>
    let (b', n) := b.lower (.jmp 0) n
    let (u, n) := c.lower (.jmp 0) (.jmp 2) n
    (.join k (.loop (.join b' u)), n)
  | .repeat b c, k, n =>
    -- the condition goes into the paths of a short end of the body
    let (u, n) := c.lower (.jmp 0) (.jmp 1) n
    let (b', n) := b.lower u n
    (.join k (.loop b'), n)
  | .sys x f as, k, n => argLower as n (.ins (.sys x f (argVars n as.length)) k) (n + as.length)
  | .accept, _, n => (.acc false, n)
  | .reject c, _, n => (.fail c, n)

/-! ## Chains of tests on one variable -/

/-- The arms of a chain of tests `x = n`, and what comes where none holds. -/
def T.chain (x : Var) : T → List (UInt64 × T) × T
  | .ite ⟨.eq, .v y, .k c⟩ a r => if y = x then let (l, d) := r.chain x; ((c, a) :: l, d) else ([], .ite ⟨.eq, .v y, .k c⟩ a r)
  | t => ([], t)

/-- A tree of comparisons over arms in the order of their numbers. -/
def tree (x : Var) (d : T) : Nat → List (UInt64 × T) → T
  | _, [] => d
  | _, [(c, a)] => .ite ⟨.eq, .v x, .k c⟩ a d
  | 0, (c, a) :: l => .ite ⟨.eq, .v x, .k c⟩ a (tree x d 0 l)
  | f + 1, p :: q :: l =>
    let all := p :: q :: l
    let i := (all.length) / 2
    match all.drop i with
    | [] => d
    | (c, a) :: r => .ite ⟨.lt, .v x, .k c⟩ (tree x d f (all.take i)) (tree x d f ((c, a) :: r))

def rising : List (UInt64 × T) → Bool
  | (a, _) :: (b, t) :: l => decide (a < b) && rising ((b, t) :: l)
  | _ => true

/-- One chain of at least four tests, as a tree. -/
def T.branchy (t : T) : T :=
  match t with
  | .ite ⟨.eq, .v x, .k _⟩ _ _ =>
    let (l, d) := t.chain x
    let l := l.mergeSort fun p q => decide (p.1 ≤ q.1)
    if 4 ≤ l.length ∧ d.size ≤ 6 ∧ rising l then tree x d l.length l else t
  | t => t

/-- The variable that a term tests first, against a constant. -/
def T.tests : T → Option Var
  | .ite ⟨.eq, .v x, .k _⟩ _ _ => some x
  | _ => none

/-- Every chain in the term. `w` is the variable of the chain that the term is the rest of. -/
def T.trees : T → Option Var → T
  | .ins i k, _ => .ins i (k.trees none)
  | .ite c t e, w =>
    let x := (T.ite c t e).tests
    let r := T.ite c (t.trees none) (e.trees x)
    if x.isSome && x == w then r else r.branchy
  | .join b k, _ => .join (b.trees none) (k.trees none)
  | .loop b, _ => .loop (b.trees none)
  | .sure c k, _ => .sure c (k.trees none)
  | t, _ => t

end SolanaLift.Surface
