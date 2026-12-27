-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldCoordGather

/-! The inverse gather reads the selected SWAR lane for each unrolled column input. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def backOne (q : Nat) :=
  let bits := eMload (eAdd (pushNat (0x73c0 + 128*q)) (getVar 30))
  let scalar := eAnd (eShr bits (getVar 31)) (pushNat pkfMask64)
  mstore (pushNat (0x8bc0 + 32*rev4 q))
    (eMulModOp scalar (eMload (pushNat (0x8fc0 + 32*q))) (pushNat pkfQ49))

def backSteps := seqList ((List.range 16).map backOne)
def gatherOps (d : Bool) := if d then [
    setVar 30 (eShl (eShr (getVar 28) (pushNat 2)) (pushNat 5)),
    setVar 31 (eShl (eAnd (getVar 28) (pushNat 3)) (pushNat 6)),
    backSteps]
  else [setVar 29 (pushNat 0),whileDo (eLt (getVar 29) (pushNat 16)) frontBody]

def BackState (base : Mem) (a : Vec) (r n : Nat) (F : Mem) :=
  GatherKeep base F ∧ Gathered true a r n F ∧ reg F 30 = r/4*32 ∧ reg F 31 = r%4*64

def GotColumn (base : Mem) (d : Bool) (a : Vec) (r : Nat) (F : Mem) :=
  GatherKeep base F ∧ DftRows d (ringColumn a r) 0 F

variable {F G base : Mem} {a : Vec} {r n : Nat}

theorem backStep (e : Env) (src : Back a base) (ha : Small a) (pow : PowOK base)
    (hr : r < 16) (hn : n < 16) :
    Exec e (BackState base a r n) (BackState base a r (n+1)) (backOne n) := by
  apply C80.start
  rintro F ⟨p,g,t,u⟩
  have hb : reg F (hSlot+(4*n+r/4)) = half a (4*(4*n+r/4)) :=
    (p _ (.inr (.inl (by unfold hSlot dftBase;omega)))).trans (src _ (by omega))
  have bits := loadAt (cd := e.ctx.calldata)
    (plusPush (constPush (0x73c0+128*n) (by omega)) (regPush t (by decide)) (by omega))
    (i := hSlot+(4*n+r/4)) (by unfold hSlot;omega)
  rw [hb] at bits
  have scalar := andPush (shrPush bits (regPush u (by decide))) (constPush pkfMask64 (by decide))
  rw [Nat.mul_comm (r%4),take_lane ha _ _ (by omega),
      show 4*(4*n+r/4)+r%4 = 16*n+r by omega] at scalar
  have atW := loadAt (cd := e.ctx.calldata) (F := F) (constPush (0x8fc0+32*n) (by omega))
    (i := powBase+16+n) (by unfold powBase;omega)
  rw [p _ (.inr (.inr (by omega))),(pow _ hn).2] at atW
  have l := rev_lt n
  refine doneWith (storeAt e (constPush (0x8bc0+32*rev4 n) (by omega))
    (i := dftBase+rev4 n) (by unfold dftBase;omega) (mulModPush scalar atW)) ?_
  exact ⟨p.slot _ l,g.next hn,(other _ _ (by unfold dftBase;omega)).trans t,
    (other _ _ (by unfold dftBase;omega)).trans u⟩

theorem backAll (e : Env) (src : Back a base) (ha : Small a) (pow : PowOK base) (hr : r < 16) :
    Exec e (BackState base a r 0) (BackState base a r 16) backSteps := by
  unfold backSteps
  refine hoare_cons (backStep e src ha pow hr (by decide : 0 < 16)) ?_
  refine hoare_cons (backStep e src ha pow hr (by decide : 1 < 16)) ?_
  refine hoare_cons (backStep e src ha pow hr (by decide : 2 < 16)) ?_
  refine hoare_cons (backStep e src ha pow hr (by decide : 3 < 16)) ?_
  refine hoare_cons (backStep e src ha pow hr (by decide : 4 < 16)) ?_
  refine hoare_cons (backStep e src ha pow hr (by decide : 5 < 16)) ?_
  refine hoare_cons (backStep e src ha pow hr (by decide : 6 < 16)) ?_
  refine hoare_cons (backStep e src ha pow hr (by decide : 7 < 16)) ?_
  refine hoare_cons (backStep e src ha pow hr (by decide : 8 < 16)) ?_
  refine hoare_cons (backStep e src ha pow hr (by decide : 9 < 16)) ?_
  refine hoare_cons (backStep e src ha pow hr (by decide : 10 < 16)) ?_
  refine hoare_cons (backStep e src ha pow hr (by decide : 11 < 16)) ?_
  refine hoare_cons (backStep e src ha pow hr (by decide : 12 < 16)) ?_
  refine hoare_cons (backStep e src ha pow hr (by decide : 13 < 16)) ?_
  refine hoare_cons (backStep e src ha pow hr (by decide : 14 < 16)) ?_
  exact backStep e src ha pow hr (by decide : 15 < 16)

theorem backRun (e : Env) (src : Back a F) (ha : Small a) (pow : PowOK F)
    (hr : r < 16) (idx : reg F 28 = r) :
    From e F (GotColumn F true a r) (seqList (gatherOps true)) := by
  have p := rightPush (cd := e.ctx.calldata) (regPush idx (by decide)) 2 (by decide)
  rw [Nat.shiftRight_eq_div_pow] at p
  refine hoare_cons (assignP e 30 (by decide) (timesPow p 5 (by decide) (by omega))) ?_
  let A := put F 30 (r/4*32)
  have l : reg A 28 = r := (other _ _ (by decide : 28 ≠ 30)).trans idx
  refine hoare_cons (assignP e 31 (by decide) (timesPow (lowMask (regPush l (by decide)) 2 (by decide))
    6 (by decide) (by omega))) ?_
  have k : GatherKeep F F := fun _ _ => rfl
  have b : BackState F a r 0 (put A 31 (r%4*64)) :=
    ⟨(k.scratch _ (by decide : 29 ≤ 30 ∧ 30 < 48)).scratch _ (by decide),fun j hj => by omega,
      (other _ _ (by decide : 30 ≠ 31)).trans (same _ _ (by omega)),same _ _ (by omega)⟩
  exact hoare_weaken (fun _ z => z) (imply fun _ z => ⟨z.1,z.2.1.all⟩)
    (fun _ z => z) (enter b (backAll e src ha pow hr))

theorem front_start (F : Mem) (a : Vec) (r : Nat) :
    reg (put F 29 0) 29 = 0 ∧ FrontState F a r 0 (put F 29 0) := by
  have k : GatherKeep F F := fun _ _ => rfl
  exact ⟨same _ _ (by decide),k.scratch _ (by decide),fun j hj => by omega⟩

theorem frontRun (e : Env) (src : Front a F) (pow : PowOK F)
    (hr : r < 16) (idx : reg F 28 = r) :
    From e F (GotColumn F false a r) (seqList (gatherOps false)) := by
  refine hoare_cons (assign e F (by decide : 29 < 48) 0 (expr := pushNat 0) rfl) ?_
  obtain ⟨ptr,init⟩ := front_start F a r
  exact hoare_weaken (fun _ z => z) (imply fun _ z => ⟨z.2.1,z.2.2.all⟩) (fun _ z => z)
    (counted (FrontState F a r) 29 16 (by decide) (by decide)
      (fun _ h _ => frontStep e src pow hr idx h) ptr init)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.backRun
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.frontRun
