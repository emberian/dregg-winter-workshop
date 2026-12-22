-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldDftRun
import Dreggference.Evm.PikkuFoldCoordMap
import Dreggference.Evm.PikkuFoldCoordRules

/-! Load the weighted bit-reversed lanes for a column of the fresh ring. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


abbrev ringSlot : Nat := 670
abbrev hSlot : Nat := 926

def GatherKeep (base F : Mem) :=
  ∀ j, j < 29 ∨ (48 ≤ j ∧ j < dftBase) ∨ powBase ≤ j → reg F j = reg base j

def Front (a : Vec) (F : Mem) := ∀ i, i < 256 → reg F (ringSlot+i) = get a i
def Back (a : Vec) (F : Mem) := ∀ i, i < 64 → reg F (hSlot+i) = half a (4*i)

def Gathered (d : Bool) (a : Vec) (r n : Nat) (F : Mem) :=
  ∀ q, q < n → reg F (dftBase+rev4 q) = dft d (ringColumn a r) 0 (rev4 q)

def FrontState (base : Mem) (a : Vec) (r n : Nat) (F : Mem) :=
  GatherKeep base F ∧ Gathered false a r n F

variable {F G base : Mem} {d : Bool} {a : Vec} {r n i : Nat}

theorem rev_lt (q : Nat) : rev4 q < 16 := Nat.mod_lt _ (by decide)

theorem GatherKeep.scratch (p : GatherKeep base F) (x : Nat) (h : 29 ≤ i ∧ i < 48) :
    GatherKeep base (put F i x) := by
  intro j hj
  exact (other _ _ (by unfold powBase at hj;omega)).trans (p j hj)

theorem GatherKeep.slot (p : GatherKeep base F) (x : Nat) (h : i < 16) :
    GatherKeep base (put F (dftBase+i) x) := by
  intro j hj
  exact (other _ _ (by unfold powBase dftBase at *;omega)).trans (p j hj)

theorem Gathered.scratch (p : Gathered d a r n F) (x : Nat) (h : i < 48) :
    Gathered d a r n (put F i x) := by
  intro j hj
  exact (other _ _ (by unfold dftBase;omega)).trans (p j hj)

theorem Gathered.next (p : Gathered d a r n F) (hn : n < 16) :
    Gathered d a r (n+1)
      (put F (dftBase+rev4 n) (ringColumn a r n * power d n % pkfQ49)) := by
  intro j hj
  by_cases h : j = n
  · subst j
    rw [same _ _ (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < pkfQ49)) (by decide)),dft_initial d _ hn]
  · have ne : rev4 j ≠ rev4 n := by
      intro he
      have hj' : rev4 (rev4 j) = j := rev_involutive ⟨j,by omega⟩
      rw [he,show rev4 (rev4 n) = n from rev_involutive ⟨_,hn⟩] at hj'
      exact h hj'.symm
    rw [other _ _ (by omega),p _ (by omega)]

theorem Gathered.all (p : Gathered d a r 16 F) : DftRows d (ringColumn a r) 0 F := by
  intro j hj
  have t := p _ (rev_lt j)
  rw [show rev4 (rev4 j) = j from rev_involutive ⟨_,hj⟩] at t
  exact t

def frontBody := seqList [
  setVar 30 (eAnd (eShr (pushNat pkfBitrev4Packed) (eShl (getVar 29) (pushNat 2))) (pushNat 15)),
  setVar 31 (eMload (eAdd (pushNat 0x53c0) (eShl (eAdd (eShl (getVar 29) (pushNat 4)) (getVar 28)) (pushNat 5)))),
  mstore (eAdd (pushNat 0x8bc0) (eShl (getVar 30) (pushNat 5)))
    (eMulModOp (getVar 31) (eMload (eAdd (pushNat 0x8dc0) (eShl (getVar 29) (pushNat 5)))) (pushNat pkfQ49)),
  setVar 29 (eAdd (getVar 29) (pushNat 1))]

theorem frontStep (e : Env) (src : Front a base) (pow : PowOK base)
    (hr : r < 16) (idx : reg base 28 = r) (hn : n < 16)
    (ptr : reg F 29 = n) (p : FrontState base a r n F) :
    From e F (fun g => reg g 29 = n+1 ∧ FrontState base a r (n+1) g) frontBody := by
  obtain ⟨keep,partialRows⟩ := p
  have rev := rev_lt n
  have sh : n * 2^2 = 4*n := by omega
  have m := timesPow (cd := e.ctx.calldata) (regPush ptr (by decide)) 2 (by decide) (by omega)
  rw [sh] at m
  unfold frontBody
  refine hoare_cons (assignP e 30 (by decide) (lowMask
    (shrPush (constPush pkfBitrev4Packed (by decide)) m) 4 (by decide))) ?_
  let A := put F 30 (rev4 n)
  have q : reg A 29 = n := (other _ _ (by decide : 29 ≠ 30)).trans ptr
  have k := keep.scratch (rev4 n) (by decide : 29 ≤ 30 ∧ 30 < 48)
  have l : reg A 28 = r := (k 28 (.inl (by decide))).trans idx
  have u : reg A (ringSlot+(16*n+r)) = ringColumn a r n :=
    (k _ (.inr (.inl (by unfold ringSlot dftBase;omega)))).trans (src _ (by omega))
  have atU := loadAt (cd := e.ctx.calldata) (plusPush (constPush 0x53c0 (by decide))
    (timesPow (plusPush (timesPow (regPush q (by decide)) 4 (by decide) (by omega))
      (regPush l (by decide)) (by omega)) 5 (by decide) (by omega)) (by omega))
    (i := ringSlot+(16*n+r)) (by unfold ringSlot;omega)
  rw [u] at atU
  refine hoare_cons (assignP e 31 (by decide) atU) ?_
  let B := put A 31 (ringColumn a r n)
  have b := k.scratch (ringColumn a r n) (by decide : 29 ≤ 31 ∧ 31 < 48)
  have qb : reg B 29 = n := (other _ _ (by decide : 29 ≠ 31)).trans q
  have rb : reg B 30 = rev4 n := (other _ _ (by decide : 30 ≠ 31)).trans (same _ _ (by omega))
  have ub : reg B 31 = ringColumn a r n := same _ _ (by rw [← u];exact reg_lt _ _)
  have wb : reg B (powBase+n) = power false n :=
    (b _ (.inr (.inr (by omega)))).trans (pow _ hn).1
  have atW := loadAt (cd := e.ctx.calldata) (plusPush (constPush 0x8dc0 (by decide))
    (timesPow (regPush qb (by decide)) 5 (by decide) (by omega)) (by omega))
    (i := powBase+n) (by unfold powBase;omega)
  rw [wb] at atW
  refine hoare_cons (storeAt e (plusPush (constPush 0x8bc0 (by decide))
    (timesPow (regPush rb (by decide)) 5 (by decide) (by omega)) (by omega))
    (i := dftBase+rev4 n) (by unfold dftBase;omega)
    (mulModPush (regPush ub (by decide)) atW)) ?_
  let C := put B (dftBase+rev4 n) (ringColumn a r n * power false n % pkfQ49)
  have qc : reg C 29 = n := (other _ _ (by unfold dftBase;omega)).trans qb
  refine doneWith (assignP e 29 (by decide) (plusPush (regPush qc (by decide))
    (constPush 1 (by decide)) (by omega))) ?_
  exact ⟨same _ _ (by omega),(b.slot _ rev).scratch _ (by decide),
    (((partialRows.scratch _ (by decide : 30 < 48)).scratch _ (by decide : 31 < 48)).next hn).scratch _ (by decide)⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.Gathered.all
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.frontStep
