-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldCoordPack
import Dreggference.Evm.PikkuFoldCoordRules

/-! Refine the two-branch coordinate store to insertion of a single lane in the packed output. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def insertCode (p k : Nat) :=
  ifThenElse (eLt (getVar k) (pushNat 4))
    (mstore (getVar p) (eOr (eMload (getVar p)) (eShl (getVar 31) (eShl (getVar k) (pushNat 6)))))
    (mstore (eAdd (getVar p) (pushNat 32))
      (eOr (eMload (eAdd (getVar p) (pushNat 32)))
        (eShl (getVar 31) (eShl (eSub (getVar k) (pushNat 4)) (pushNat 6)))))

def atSlot (p : Nat) (base : Nat) :=
  setVar p (eAdd (pushNat (32*base))
    (eShl (eAdd (eShl (getVar 29) (pushNat 1)) (eAnd (getVar 28) (pushNat 1))) (pushNat 6)))

def slotAddr (base j : Nat) := 32*(base+2*j)

variable {F G : Mem} {p k i y base j m r : Nat}

theorem insertStep (e : Env) (hp : p < 48) (hk : k < 48)
    (ptr : reg F p = slotAddr base j) (lim : base < 2048) (hj : j < 32)
    (t : reg F k = i) (hi : i < 8) (z : reg F 31 = y) :
    Step e F (insertLane F base (8*j+i) y) (insertCode p k) := by
  have l := regPush (cd := e.ctx.calldata) ptr hp
  have h := regPush (cd := e.ctx.calldata) t hk
  have v := regPush (cd := e.ctx.calldata) z (by decide)
  have c : prun e.ctx.calldata (eLt (getVar k) (pushNat 4)) (F,[]) = some (F,[wlt i 4]) := by
    simp only [eLt,binOp,seqList,prun,prun_pushNat,Option.bind_some,
      Nat.mod_eq_of_lt (show 4 < 2^256 by decide),h [4]]
    rfl
  apply stepIf c
  · intro b
    rw [wlt_eq,ite01_ne_zero] at b
    have s := timesPow h 6 (by decide) (by omega)
    rw [show i*2^6 = 64*i by omega] at s
    have a : slotAddr base j = 32*(base+2*j) := rfl
    unfold insertLane
    rw [show (8*j+i)%4 = i by omega, show (8*j+i)/4 = 2*j by omega]
    exact storeAt e l a (orPush (loadAt l a) (shiftPush v s))
  · intro b
    rw [wlt_eq,ite01_eq_zero] at b
    have s := timesPow (minusPush h (constPush 4 (by decide)) (by omega) (by omega))
      6 (by decide) (by omega)
    rw [show (i-4)*2^6 = 64*(i-4) by omega] at s
    have a : slotAddr base j + 32 = 32*(base+(8*j+i)/4) := by unfold slotAddr;omega
    have l' := plusPush l (constPush 32 (by decide)) (by unfold slotAddr;omega)
    unfold insertLane
    rw [show (8*j+i)%4 = i-4 by omega]
    exact storeAt e l' a (orPush (loadAt l' a) (shiftPush v s))

theorem writeSlotAddr (e : Env) (hp : p < 48) (lim : base < 2048)
    (hm : m < 16) (_hr : r < 16) (rm : reg F 29 = m) (rr : reg F 28 = r) :
    Step e F (put F p (slotAddr base (2*m+r%2))) (atSlot p base) := by
  have v := plusPush (cd := e.ctx.calldata)
    (timesPow (regPush rm (by decide)) 1 (by decide) (by omega))
    (lowMask (regPush rr (by decide)) 1 (by decide)) (by omega)
  have w := plusPush (constPush (32*base) (by omega)) (timesPow v 6 (by decide) (by omega)) (by omega)
  rw [show 32*base+(m*2^1+r%2^1)*2^6 = slotAddr base (2*m+r%2) by unfold slotAddr;omega] at w
  exact assignP e p hp w

def dualTurn :=
  ifThenElse (eIsZero (getVar 30))
    (setVar 33 (pushNat 0))
    (seqList [setVar 33 (eSub (pushNat 8) (getVar 30)),
      setVar 31 (eMulModOp (getVar 31) (pushNat pkfW32Inv) (pushNat pkfQ49))])

def turnMem (F : Mem) (i y : Nat) :=
  if i = 0 then put F 33 0 else put (put F 33 (8-i)) 31 (y*pkfW32Inv%pkfQ49)

theorem turnStep (e : Env) (hi : i < 8) (l : reg F 30 = i) (v : reg F 31 = y) :
    Step e F (turnMem F i y) dualTurn := by
  have c : prun e.ctx.calldata (eIsZero (getVar 30)) (F,[]) = some (F,[wz i]) := by
    rw [← l];rfl
  apply stepIf c
  · intro h
    rw [wz,ite01_ne_zero] at h
    rw [turnMem,ite_eq_left h]
    exact assignP e 33 (by decide) (constPush _ (by decide))
  · intro h
    rw [wz,ite01_eq_zero] at h
    rw [turnMem,ite_eq_right h]
    refine hoare_cons (assignP e 33 (by decide) (minusPush (constPush 8 (by decide))
      (regPush l (by decide)) (by omega) (by decide))) ?_
    exact assignP e 31 (by decide) (mulModPush
      (regPush ((other _ _ (by decide : 31 ≠ 33)).trans v) (by decide))
      (constPush pkfW32Inv (by decide)))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.insertStep
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.writeSlotAddr
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.turnStep
