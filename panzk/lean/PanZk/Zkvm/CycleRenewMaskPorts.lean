-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.MachineMask
import PanZk.Zkvm.CycleRenewMask
import PanZk.Zkvm.CycleRenewScalar

/-! # Mask ports of the installed Machine receiver

The port test reads only registration words. The two trace checks apply
the installed pieces to the same segment. No check of the public message,
the repeated claims or the carry is supplied by the caller.
-/

namespace PanZk.Zkvm.CycleRenewMaskPorts

open Lean.Grind Dsig.Sheetpan
open CyclePieces (reading reading_lawful E)
open CycleRenewLeaf (slot message)
open CycleRenewMask (argWord wireHead valueSlot)
open CycleRenewScalar (atP order eqCall linked pinned copied)

set_option autoImplicit false

inductive Port where
  | direct (s : Nat)
  | tape (i : Nat)
  | lit (c : UInt64)

def Port.names (ps : List Nat) (s : Nat) : Port → Bool
  | .direct a => decide (s = a)
  | .tape i => copied ps i s
  | .lit c => pinned ps s c

def Port.read (w : Seg) : Port → E
  | .direct s => slot w s
  | .tape i => reading.gf (w i)
  | .lit c => reading.gf c

/-- Both operands must occur at the same limb of the same equality call. -/
def edge (ps : List Nat) (a b : Port) : Bool :=
  (order ps).any fun p => eqCall ps p && (List.range 3).any fun j =>
    a.names ps (atP ps (p+j)) && b.names ps (atP ps (p+3+j))

variable {ps ms : List Nat} {w : Seg}

theorem read {s : Nat} {z : Port} (h : CycleRenewScalar.check ps w = true)
    (e : z.names ps s = true) : slot w s = z.read w := by
  cases z with
  | direct t => rw [show s = t from of_decide_eq_true e]; rfl
  | tape i => exact CycleRenewScalar.copy h e
  | lit c => exact CycleRenewScalar.constant h e

theorem tied {a b : Port} (h : CycleRenewScalar.check ps w = true)
    (e : edge ps a b = true) : a.read w = b.read w := by
  simp only [edge, List.any_eq_true, List.mem_range, Bool.and_eq_true] at e
  obtain ⟨p,hp,eq,j,hj,ha,hb⟩ := e
  rw [← read h ha, ← read h hb]
  apply CycleRenewScalar.link h
  simp only [linked, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨p,hp,eq,j,hj,rfl,rfl⟩

def start (ms : List Nat) (i : Nat) := (atP ms 0+i)*256

def ports (ps ms : List Nat) : Bool :=
  let fixed := fun i c => edge ps (.tape (message i)) (.lit c)
  let repeatAt := fun i j => edge ps (.tape (message i)) (.tape (message j))
  decide (ms.length = 193 ∧ atP ms 0 + 37 ≤ 512) &&
  (fixed 102 0 && fixed 103 0 && fixed 425 1 && fixed 426 392 && fixed 602 2) &&
  ((List.range 12).all fun i => fixed (427+i) (UInt64.ofBitVec (wireHead.getD i 0))) &&
  ((List.range 37).all fun i =>
    edge ps (.direct (start ms i+13)) (.direct (1280+i)) &&
    edge ps (.tape (message (439+i))) (.direct (1280+i))) &&
  ((List.range 3).all fun j => repeatAt (413+j) (603+j) && repeatAt (599+j) (606+j)) &&
  ((List.range 171).all fun i => edge ps (.tape (argWord i)) (.direct (1344+i))) &&
  ((List.range 2).all fun i => edge ps (.direct (1515+i)) (.tape (8*(1515+i)))) &&
  edge ps (.tape (8*valueSlot+4)) (.lit 0)

def check (ps ms : List Nat) (w : Seg) : Bool :=
  CycleRenewScalar.check ps w && ports ps ms &&
  CycleRenewScalar.satisfied (MachineMask.template.piece ms) w

private theorem fixed {i : Nat} {c : UInt64} (h : CycleRenewScalar.check ps w = true)
    (e : edge ps (.tape (message i)) (.lit c) = true) :
    CycleRenewMask.streams w 0 i = c.toBitVec :=
  congrArg UInt64.toBitVec (CycleRenewScalar.inject (x := w (message i)) (y := c) (tied h e))

private theorem repeated {i j : Nat} (h : CycleRenewScalar.check ps w = true)
    (e : edge ps (.tape (message i)) (.tape (message j)) = true) :
    CycleRenewMask.streams w 0 j = CycleRenewMask.streams w 0 i :=
  congrArg UInt64.toBitVec (CycleRenewScalar.inject (x := w (message j)) (y := w (message i))
    (tied h e).symm)

theorem public_slot (h : check ps ms w = true) {i : Nat} (hi : i < 37) :
    slot w (start ms i+13) = slot w (1280+i) ∧
    slot w (1280+i) = reading.gf (w (message (439+i))) := by
  simp only [check, ports, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hs,⟨⟨⟨⟨⟨_,pub⟩,_⟩,_⟩,_⟩,_⟩⟩,_⟩ := h
  exact ⟨tied hs (pub i hi).1, (tied hs (pub i hi).2).symm⟩

theorem public_high (ps ms : List Nat) (w : Seg) (h : check ps ms w = true) :
    ∀ i < 37, ∀ j, 1 ≤ j → j < 5 → w (8*(1280+i)+j) = 0 :=
  fun _ hi => (CycleRenewScalar.scalar (public_slot h hi).2).2

theorem sound (ps ms : List Nat) (w : Seg) (h : check ps ms w = true) :
    CycleRenewMask.check w = true := by
  have pub := fun i (hi : i < 37) => (CycleRenewScalar.scalar (public_slot h hi).2).1.symm
  simp only [check, ports, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hs,⟨⟨⟨⟨⟨⟨⟨_,⟨⟨⟨⟨a,b⟩,c⟩,d⟩,n⟩⟩,head⟩,_⟩,batch⟩,args⟩,last⟩,norm⟩⟩,_⟩ := h
  have arg (i : Nat) (hi : i < 171) :
      slot w (1344+i) = reading.gf (w (argWord i)) := (tied hs (args i hi)).symm
  simp only [CycleRenewMask.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨fixed hs a, fixed hs b, fixed hs c, fixed hs d, fixed hs n,
    CycleRenewScalar.inject (tied hs norm)⟩, fun i hi => fixed hs (head i hi)⟩, pub⟩,
    fun j hj => ⟨repeated hs (batch j hj).1, repeated hs (batch j hj).2⟩⟩,
    fun i hi => (CycleRenewScalar.scalar (arg i hi)).1⟩, ?_⟩
  intro i hi j hj hj'
  by_cases small : i < 171
  · exact (CycleRenewScalar.scalar (arg i small)).2 j hj' hj
  have e : slot w (1515+(i-171)) = reading.gf (w (8*(1515+(i-171)))) :=
    tied hs (last (i-171) (by omega))
  rw [show 1344+i = 1515+(i-171) by omega]
  exact (CycleRenewScalar.scalar e).2 j hj' hj

#assert_std_axioms read tied public_slot public_high sound

end PanZk.Zkvm.CycleRenewMaskPorts
