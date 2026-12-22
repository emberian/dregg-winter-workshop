-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldCoordWrite
import Dreggference.Evm.PikkuFoldDftRun

/-! Read the correct direction of the CRT scale table and apply the extra inverse root on nonconstant dual lanes. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def scaleSlot (d : Bool) := if d then scaleBase else scaleBase+128
def scatterK (d : Bool) := if d then 33 else 30
def scatterPtr (d : Bool) := if d then 34 else 33
def scatterStart (d : Bool) := [
  setVar 30 (eAnd (eMul (eAdd (eShl (getVar 29) (pushNat 1)) (pushNat 1))
    (eShr (getVar 28) (pushNat 1))) (pushNat 7)),
  setVar 31 (eMulModOp
    (eMload (eAdd (pushNat 0x8bc0) (eShl (getVar 29) (pushNat 5))))
    (eMload (eAdd (pushNat (32*scaleSlot d))
      (eShl (eAdd (eShl (getVar 29) (pushNat 3)) (getVar 30)) (pushNat 5))))
    (pushNat pkfQ49))]

def Unchanged (F G : Mem) := ∀ j, j < 30 ∨ 35 ≤ j → reg G j = reg F j
def Scaled (F : Mem) (d : Bool) (a : Vec) (m r : Nat) (G : Mem) :=
  Unchanged F G ∧ reg G 30 = coordK m r ∧ reg G 31 = coef d a m r
def Oriented (F : Mem) (d : Bool) (a : Vec) (m r : Nat) (G : Mem) :=
  Unchanged F G ∧ reg G (scatterK d) = turn d (coordK m r) ∧ reg G 31 = entry d a m r

variable {F G : Mem} {d : Bool} {a : Vec} {m r : Nat}

theorem coordK_lt (m r : Nat) : coordK m r < 8 := Nat.mod_lt _ (by decide)
theorem addrBound (d : Bool) : 990 ≤ coordBase d ∧ coordBase d ≤ 1054 := by cases d <;> decide

theorem coordK_push (cd : Bytes) (hm : m < 16) (hr : r < 16)
    (rm : reg F 29 = m) (rr : reg F 28 = r) :
    Pushes cd F (eAnd (eMul (eAdd (eShl (getVar 29) (pushNat 1)) (pushNat 1))
      (eShr (getVar 28) (pushNat 1))) (pushNat 7)) (coordK m r) := by
  have h := product (cd := cd)
    (plusPush (timesPow (regPush rm (by decide)) 1 (by decide) (by omega))
      (constPush 1 (by decide)) (by omega))
    (rightPush (regPush rr (by decide)) 1 (by decide))
  have l := Nat.mul_le_mul (by omega : 2*m+1 ≤ 31) (by omega : r/2 ≤ 7)
  rw [Nat.shiftRight_eq_div_pow,show m*2^1 = 2*m by omega,Nat.pow_one,wmul_small (by omega)] at h
  exact lowMask h 3 (by decide)

theorem scatterScale (e : Env) (hm : m < 16) (hr : r < 16)
    (rm : reg F 29 = m) (rr : reg F 28 = r) (sc : ScaleOK 16 F)
    (rows : DftRows d (ringColumn a r) 4 F) :
    From e F (Scaled F d a m r) (seqList (scatterStart d)) := by
  let k := coordK m r
  have hk : k < 8 := coordK_lt _ _
  have sl : 1230 ≤ scaleSlot d ∧ scaleSlot d ≤ 1358 := by cases d <;> decide
  let A := put F 30 k
  have ma : reg A 29 = m := (other _ _ (by decide : 29 ≠ 30)).trans rm
  have ka : reg A 30 = k := same _ _ (by omega)
  have da := loadAt (cd := e.ctx.calldata) (plusPush (constPush 0x8bc0 (by decide))
    (timesPow (regPush ma (by decide)) 5 (by decide) (by omega)) (by omega))
    (i := dftBase+m) (by unfold dftBase;omega)
  rw [show reg A (dftBase+m) = reg F (dftBase+m) from other _ _ (by unfold dftBase;omega),
    rows m hm] at da
  have sa := loadAt (cd := e.ctx.calldata) (plusPush (constPush (32*scaleSlot d) (by omega))
    (timesPow (plusPush (timesPow (regPush ma (by decide)) 3 (by decide) (by omega))
      (regPush ka (by decide)) (by omega)) 5 (by decide) (by omega)) (by omega))
    (i := scaleSlot d+8*m+k) (by omega)
  have sk : reg F (scaleSlot d+8*m+k) = scaleFactor (!d) m k := by
    cases d
    · exact (sc m hm k hk).2
    · exact (sc m hm k hk).1
  rw [show reg A (scaleSlot d+8*m+k) = reg F (scaleSlot d+8*m+k) from other _ _ (by omega),sk] at sa
  unfold scatterStart
  refine hoare_cons (assignP e 30 (by decide) (coordK_push _ hm hr rm rr)) ?_
  refine doneWith (assignP e 31 (by decide) (mulModPush da sa)) ?_
  exact ⟨fun j h => (other _ _ (by omega)).trans (other _ _ (by omega)),
    (other _ _ (by decide : 30 ≠ 31)).trans ka,same _ _ (Nat.lt_trans (coef_lt d a m r) (by decide))⟩

theorem orientDual (e : Env) :
    Exec e (Scaled F true a m r) (Oriented F true a m r) dualTurn := by
  apply C80.start
  rintro G ⟨h,l,v⟩
  have b := coordK_lt m r
  refine doneWith (turnStep e b l v) ?_
  unfold Oriented turnMem
  by_cases z : coordK m r = 0
  · rw [ite_eq_left z]
    refine ⟨fun j hj => (other _ _ (by omega)).trans (h j hj),?_,?_⟩
    · rw [z];exact same _ _ (by decide : 0 < 2^256)
    · rw [other _ _ (by decide : 31 ≠ 33),v]
      simp [entry,z]
  · rw [ite_eq_right z]
    refine ⟨fun j hj => (other _ _ (by omega)).trans ((other _ _ (by omega)).trans (h j hj)),?_,?_⟩
    · change reg _ 33 = (8-coordK m r)%8
      rw [other _ _ (by decide : 33 ≠ 31),same _ _ (by omega),Nat.mod_eq_of_lt (by omega)]
    · rw [entry,ite_eq_left (by simp [z])]
      exact same _ _ (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < pkfQ49)) (by decide))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scatterScale
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.orientDual
