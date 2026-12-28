-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgile
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramWords
import Dsig.Tactics.StdAxioms

/-!
# Inputs to the Agile interpreter

The shape predicates relate independent, typed verifier syntax to the fields the
interpreter actually reads. Authentication of the syntax is a separate check.
A packed counter shares its low two bits with the mode of region 16.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean.AgileVerifier

set_option autoImplicit false

/-- The eight headers of the interpreter. Each cell of a tape occupies two heap pairs. -/
def evalTape (mem : Heap) (tb : Word) : Nat → Nat → Nat := fun t i =>
  if t < 8 then
    if i < (mem (tb + BitVec.ofNat 64 t)).2.toNat then
      (recAt mem ((mem (tb + BitVec.ofNat 64 t)).1 + (BitVec.ofNat 64 i <<< 1))).nat
    else 0
  else 0

def TmAt (mem : Heap) : Word → Tm → Prop
  | p, .lit b => (mem p).1 = 0#64 ∧ (recAt mem (p + 2#64)).nat = bitsVal b
  | p, .reg i => (mem p).1 = 1#64 ∧ (mem p).2.toNat = i ∧ i < 2 ^ 62
  | p, .rd a b => (mem p).1 = 2#64 ∧ TmAt mem (mem (p + 1#64)).1 a ∧ TmAt mem (mem (p + 1#64)).2 b
  | p, .hash a b => (mem p).1 = 3#64 ∧ TmAt mem (mem (p + 1#64)).1 a ∧ TmAt mem (mem (p + 1#64)).2 b
  | p, .add a b => (mem p).1 = 4#64 ∧ TmAt mem (mem (p + 1#64)).1 a ∧ TmAt mem (mem (p + 1#64)).2 b
  | p, .mul a b => (mem p).1 = 5#64 ∧ TmAt mem (mem (p + 1#64)).1 a ∧ TmAt mem (mem (p + 1#64)).2 b
  | p, .op o a b => (mem p).1 = 6#64 ∧ ((mem p).2 &&& 255#64).toNat = bitsVal o ∧
      TmAt mem (mem (p + 1#64)).1 a ∧ TmAt mem (mem (p + 1#64)).2 b
  | p, .sig k m r s => (mem p).1 = 7#64 ∧
      TmAt mem (mem (p + 1#64)).1 k ∧ TmAt mem (mem (p + 1#64)).2 m ∧
      TmAt mem (mem (p + 2#64)).1 r ∧ TmAt mem (mem (p + 2#64)).2 s
  | p, .ext k => (mem p).1 = 8#64 ∧ (mem p).2.toNat = k

def FmAt (mem : Heap) : Word → Fm → Prop
  | p, .tt => (mem p).1 = 9#64
  | p, .eq a b => (mem p).1 = 10#64 ∧ TmAt mem (mem (p + 1#64)).1 a ∧ TmAt mem (mem (p + 1#64)).2 b
  | p, .and f g => (mem p).1 = 11#64 ∧ FmAt mem (mem (p + 1#64)).1 f ∧ FmAt mem (mem (p + 1#64)).2 g
  | p, .or f g => (mem p).1 = 12#64 ∧ FmAt mem (mem (p + 1#64)).1 f ∧ FmAt mem (mem (p + 1#64)).2 g

def CodeAt (mem : Heap) : Word → Code → Prop
  | p, .set t => (mem p).1 = 13#64 ∧ TmAt mem (mem (p + 1#64)).1 t
  | p, .assert f => (mem p).1 = 14#64 ∧ FmAt mem (mem (p + 1#64)).1 f
  | p, .seq c d => (mem p).1 = 15#64 ∧ CodeAt mem (mem (p + 1#64)).1 c ∧ CodeAt mem (mem (p + 1#64)).2 d
  | p, .loop n c => (mem p).1 = 16#64 ∧ (mem p).2.toNat = bitsVal n ∧ bitsVal n ≤ 256 ∧
      CodeAt mem (mem (p + 1#64)).1 c

/-- Mode 1 returns the null pointer when there is no register. The contents of
heap cell zero are unconstrained. -/
def regValue (mem : Heap) (vp : Word) : Nat :=
  if vp = 0#64 then 0 else (recAt mem vp).nat

def evalRegs (mem : Heap) (rp : Word) : Nat → Nat
  | 0 => if rp = 0#64 then 0 else regValue mem (mem rp).1
  | i + 1 => if rp = 0#64 then 0 else evalRegs mem (mem rp).2 i

theorem evalRegs_zero (mem : Heap) : evalRegs mem 0#64 = zerosC := by
  funext i
  cases i <;> simp [evalRegs, zerosC]

theorem evalRegs_set {mem : Heap} {nr vp rp : Word} (h : mem nr = (vp, rp))
    (head : vp ≠ 0#64) (link : nr ≠ 0#64) :
    evalRegs mem nr = pushC (recAt mem vp).nat (evalRegs mem rp) := by
  funext i
  cases i <;> simp [evalRegs, h, head, link, regValue, pushC]

/-- An enabled call and its actual return word, including a successful status. -/
def EvalCall (mem : Heap) (sponge : SpongeRel) (id p sp ret : Word) : Prop :=
  ∃ r, BookSem agileBook mem sponge r ∧ r.status = 0#64 ∧ r.region = id ∧
    r.arg0 = p ∧ r.arg1 = sp ∧ r.ret = ret

/-- A child call with its state record and first returned word. The cursor is
threaded by the program. Its value does not enter the mathematical result. -/
def ChildEval (mem : Heap) (sponge : SpongeRel) (id p tb rp out : Word) : Prop :=
  ∃ sp ret, EvalCall mem sponge id p sp ret ∧ (recAt mem sp).a = tb ∧
    (recAt mem sp).b = rp ∧ (mem ret).1 = out

#assert_std_axioms evalRegs_zero evalRegs_set

end PanZk.Zkvm.SolanaSquared.Agile
