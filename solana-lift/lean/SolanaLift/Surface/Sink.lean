-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Ir

/-!
# Stores as late as they can be

`T.sink` carries the 8-byte stores it has met and not yet made. A store to the same place replaces the one before it,
a refusal forgets them all (the runtime discards what a failed instruction wrote), and what is left is made at `acc`,
or before something that may read or write the same bytes. So a word that is first cleared and then set on some paths is
written once on each.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf

set_option autoImplicit false

/-- The word `a` is to be stored at `b + o`. -/
structure Pend where
  b : Var
  o : Nat
  a : Opd
  deriving Repr, DecidableEq, Inhabited

abbrev Pends := List Pend

/-- `w` bytes at `b + o` and the word of `p` have no byte in common. -/
def Pend.apart (p : Pend) (w : MemWidth) (b : Var) (o : Nat) : Bool :=
  decide (p.b = b ∧ (p.o + 8 ≤ o ∨ o + w.bytes.toNat ≤ p.o) ∧ p.o < 32768 ∧ o < 32768)

/-- The same place. -/
def Pend.same (p : Pend) (b : Var) (o : Nat) : Bool := decide (p.b = b ∧ p.o = o)

def Pend.uses (p : Pend) : List Var := p.b :: p.a.vars

def flush (P : Pends) (k : T) : T := .seq (P.map fun p => .st .b8 p.b p.o p.a) k

/-- The stores that must be made before `i`, and those still to be made after it with what is left of `i`. -/
def Ins.sink (P : Pends) (i : Ins) : Pends × Pends × Option Ins :=
  match i with
  | .st w b o a =>
    if w = .b8 then
      (P.filter fun p => !(p.same b o || p.apart .b8 b o), ⟨b, o, a⟩ :: (P.filter fun p => p.same b o || p.apart .b8 b o).filter fun p => !p.same b o, none)
    else (P, [], some i)
  | .ld x w b o =>
    (P.filter fun p => !(p.apart w b o && !p.uses.contains x), P.filter fun p => p.apart w b o && !p.uses.contains x, some i)
  | .sys .. => (P, [], some i)
  | i => match i.dest with
    | some x => (P.filter fun p => p.uses.contains x, P.filter fun p => !p.uses.contains x, some i)
    | none => (P, [], some i)

/-- The stores all of the lists have. -/
def Pends.meet : List Pends → Pends
  | [] => []
  | P :: Ps => P.filter fun p => Ps.all fun Q => Q.contains p

/-- No two of the stores have a byte in common. -/
def Pends.ok : Pends → Bool
  | [] => true
  | p :: P => (P.all fun q => p.apart .b8 q.b q.o) && Pends.ok P

/-- What is pending at each jump. -/
def T.pend : T → Pends → List (Nat × Pends)
  | .ins i k, P => k.pend (i.sink P).2.1
  | .ite _ t e, P => t.pend P ++ e.pend P
  | .jmp j, P => [(j, P)]
  | .join b k, P =>
    let J := k.pend P
    b.pend (Pends.meet ((J.filter fun p => decide (p.1 = 0)).map (·.2))) ++ J.filterMap fun (j, Q) => if j = 0 then none else some (j - 1, Q)
  | .sure _ k, P => k.pend P
  | .loop b, _ => (b.pend []).filterMap fun (j, Q) => if j = 0 then none else some (j - 1, Q)
  | _, _ => []

/-- `L` has what is pending where each label starts. -/
def T.sink : T → List Pends → Pends → Option T
  | .ins i k, L, P => match i.sink P with
    | (early, late, i') => (k.sink L late).map fun k => flush early (match i' with | some i => .ins i k | none => k)
  | .ite c t e, L, P => (t.sink L P).bind fun t => (e.sink L P).map fun e => .ite c t e
  | .jmp j, L, P =>
    let Q := L.getD j []
    if P.filter Q.contains = Q then some (flush (P.filter fun p => !Q.contains p) (.jmp j)) else none
  | .join b k, L, P =>
    let Q := Pends.meet (((k.pend P).filter fun p => decide (p.1 = 0)).map (·.2))
    if Pends.ok Q then (b.sink L Q).bind fun b => (k.sink (Q :: L) P).map fun k => .join b k else none
  | .loop b, L, P => (b.sink ([] :: L) []).map fun b => flush P (.loop b)
  | .acc z, _, P => some (flush P (.acc z))
  | .fail c, _, _ => some (.fail c)
  | .sure .., _, _ => none

end SolanaLift.Surface
