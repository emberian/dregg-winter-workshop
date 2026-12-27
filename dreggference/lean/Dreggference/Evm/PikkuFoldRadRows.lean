-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldRadAcc
import Dreggference.Evm.PikkuFoldCoordRun

/-! Zero the signed-sum buffer and accumulate all 32 Rademacher rows for one trace. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def negateOp := ifThenElse (eIsZero (getVar 24)) (setVar 25 (pushNat 0))
  (setVar 25 (eSub (pushNat pkfQ49) (getVar 24)))
def loadMuOp := setVar 24 (eMload (eAdd (pushNat 0x2340)
  (eShl (eAdd (eShl (getVar 22) (pushNat 5)) (getVar 23)) (pushNat 5))))
def bump23 := setVar 23 (eAdd (getVar 23) (pushNat 1))
def radBody := seqList [loadMuOp,negateOp,radCode,bump23]
def radRows := [pkfClear 0x73c0 6,setVar 23 (pushNat 0),
    whileDo (eLt (getVar 23) (pushNat 32)) radBody]
def RadInputs (w : Vec) (t seed : Nat) (F : Mem) :=
  reg F 22 = t ∧ Digests true seed 32 F ∧
    ∀ j, j < 32 → reg F (282+32*t+j) = rowWeight w t j
def RowState (base : Mem) (w : Vec) (t seed j : Nat) (F : Mem) :=
  RadKeep base F ∧ RadSums w t seed j 0 F

variable {base F G : Mem} {w : Vec} {t seed j x : Nat}

theorem negate_run (e : Env) (s : reg F 24 = x) (h : x < pkfQ49) :
    Step e F (put F 25 (negWeight x)) negateOp := by
  have c : prun e.ctx.calldata (eIsZero (getVar 24)) (F,[]) = some (F,[wz x]) := by rw [← s];rfl
  apply stepIf c
  · intro l
    rw [wz,ite01_ne_zero] at l
    rw [negWeight,ite_eq_left l]
    exact assignP e 25 (by decide) (constPush _ (by decide))
  · intro l
    rw [wz,ite01_eq_zero] at l
    rw [negWeight,ite_eq_right l]
    exact assignP e 25 (by decide) (minusPush (constPush pkfQ49 (by decide))
      (regPush s (by decide)) (Nat.le_of_lt h) (by decide))

theorem RadInputs.move (ht : t < 6) (p : RadInputs w t seed base) (k : RadKeep base G) :
    RadInputs w t seed G := by
  refine ⟨(k _ (by decide) (by decide) (by decide)).trans p.1,?_,?_⟩
  · intro i hi
    change reg G (622+i) = _
    exact (k _ (.inr (by omega)) (.inl (by unfold lutSlot;omega))
      (.inl (by unfold hSlot;omega))).trans (p.2.1 _ hi)
  · intro i hi
    have e : reg base (282+32*t+i) = rowWeight w t i := p.2.2 i hi
    exact (k _ (.inr (by omega)) (.inl (by unfold lutSlot;omega))
      (.inl (by unfold hSlot;omega))).trans e

theorem rad_row (e : Env) (ht : t < 6) (hw : Small w)
    (p : RadInputs w t seed base) (hj : j < 32) (q : reg F 23 = j) (s : RowState base w t seed j F) :
    From e F (fun g => reg g 23 = j+1 ∧ RowState base w t seed (j+1) g) radBody := by
  have h := p.move ht s.1
  have m := loadAt (cd := e.ctx.calldata) (plusPush (constPush 0x2340 (by decide))
    (timesPow (plusPush (timesPow (regPush h.1 (by decide)) 5 (by decide) (by omega))
      (regPush q (by decide)) (by omega)) 5 (by decide) (by omega)) (by omega))
    (i := 282+32*t+j) (by omega)
  rw [h.2.2 j hj] at m
  let x := rowWeight w t j
  let A := put F 24 x
  let B := put A 25 (negWeight x)
  have hx : x < pkfQ49 := hw _
  have a : reg A 24 = x := same _ _ (Nat.lt_trans hx (by decide))
  have b : reg B 24 = x := (other _ _ (by decide : 24 ≠ 25)).trans a
  have c : reg B 25 = negWeight x := same _ _ (Nat.lt_trans (neg_small hx) (by decide))
  have z : reg B 23 = j :=
    (other _ _ (by decide : 23 ≠ 25)).trans ((other _ _ (by decide : 23 ≠ 24)).trans q)
  have k : RadKeep base B := (s.1.scratch _ (by decide : 23 ≤ 24 ∧ 24 < 28)).scratch _ (by decide)
  have init : RadSums w t seed j 0 B := s.2.move fun _ l _ =>
    (other _ _ (by unfold hSlot at l;omega)).trans (other _ _ (by unfold hSlot at l;omega))
  unfold radBody
  refine hoare_cons (assignP e 24 (by decide) m) ?_
  refine hoare_cons (negate_run e a hx) ?_
  refine hoare_cons (rad_code e hw hj z b c (p.move ht k).2.1 init) ?_
  apply C80.start
  intro G u
  refine doneWith (assignP e 23 (by decide) (plusPush
    (regPush u.pos (by decide)) (constPush 1 (by decide)) (by omega))) ?_
  refine ⟨same _ _ (by omega),(k.trans u.keep).scratch _ (by decide),?_⟩
  intro i hi
  rw [other _ _ (by unfold hSlot;omega),u.rows i hi,ite_eq_left hi,ite_eq_right (by omega)]

theorem rows_start (w : Vec) (t seed : Nat) (p : Cleared F hSlot G) :
    RowState F w t seed 0 (put G 23 0) := by
  have k : RadKeep F G := fun i _ _ l => p.1 i l
  refine ⟨k.scratch _ (by decide),?_⟩
  intro i hi
  rw [other _ _ (by unfold hSlot;omega),p.2 _ (by omega) (by omega),ite_eq_right (by omega)]
  change 0 = swarPack4 0 0 0 0
  decide +kernel

theorem rad_rows (e : Env) (ht : t < 6) (hw : Small w) (p : RadInputs w t seed F) :
    From e F (fun g => reg g 23 = 32 ∧ RowState F w t seed 32 g) (seqList radRows) := by
  unfold radRows
  refine hoare_cons (clear64 e F hSlot (by decide)) ?_
  apply C80.start
  intro G cleared
  refine hoare_cons (assignP e 23 (by decide) (F := G) (constPush 0 (by decide))) ?_
  have init := rows_start w t seed cleared
  exact counted (RowState F w t seed) 23 32 (by decide) (by decide)
    (fun _ l _ q a => rad_row e ht hw p l q a) (same _ _ (by decide)) init

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.negate_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rad_rows
