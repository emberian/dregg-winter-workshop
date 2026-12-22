-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldDftLinear
import Dreggference.Evm.PikkuFoldWordSteps

/-! One emitted in-place butterfly, with disjoint memory writes and a dynamic twiddle base. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


abbrev dftBase : Nat := 1118
def twStart (d : Bool) := if d then twBase+32 else twBase
def dftPair (s i : Nat) :=
  let j := i%2^s
  let a := pushNat (0x8bc0 + firstLane s i * 32)
  let b := pushNat (0x8bc0 + secondLane s i * 32)
  let tw := eMload (eAdd (getVar 32) (pushNat ((8*s+j)*32)))
  seqList [
    setVar 40 (eMload a),
    setVar 42 (if j == 0 then eMload b else eMulModOp (eMload b) tw (pushNat pkfQ49)),
    mstore a (eAddModOp (getVar 40) (getVar 42) (pushNat pkfQ49)),
    mstore b (subQCode (getVar 40) (getVar 42))]

def DftKeep (F G : Mem) :=
  ∀ j, j ≠ 40 → j ≠ 42 → (j < dftBase ∨ powBase ≤ j) → reg G j = reg F j

def DftChange (F : Mem) (a b x y : Nat) (G : Mem) :=
  reg G (dftBase+a) = x ∧ reg G (dftBase+b) = y ∧
  ∀ j, j ≠ 40 → j ≠ 42 → j ≠ dftBase+a → j ≠ dftBase+b → reg G j = reg F j

variable {F : Mem} {s i j a b x y : Nat} {d : Bool}

theorem dftRead {cd : Bytes} (h : reg F (dftBase+i) = x) (hi : i < 16) :
    Pushes cd F (eMload (pushNat (0x8bc0+i*32))) x := by
  rw [← h]
  exact loadAt (constPush _ (by omega)) (by unfold dftBase; omega)

theorem twRead {cd : Bytes} (h : TwOK F) (t : reg F 32 = 32*twStart d)
    (hs : s < 4) (hj : j < 2^s) :
    Pushes cd F (eMload (eAdd (getVar 32) (pushNat ((8*s+j)*32)))) (twiddle d s j) := by
  have h8 : 2^s ≤ 8 := Nat.pow_le_pow_right (by decide) (by omega : s ≤ 3)
  have ht : twStart d ≤ 1198 := by cases d <;> decide
  have l : reg F (twStart d+8*s+j) = twiddle d s j := by
    cases d
    · exact (h _ hs _ hj).1
    · exact (h _ hs _ hj).2
  rw [← l]
  exact loadAt (plusPush (regPush t (by decide)) (constPush _ (by omega)) (by omega)) (by omega)

theorem dft_second {cd : Bytes} (h : TwOK F) (t : reg F 32 = 32*twStart d)
    (hs : s < 4) (hj : j < 2^s) (hb : b < 16) (hy : y < pkfQ49)
    (py : reg F (dftBase+b) = y) :
    let v := eMload (pushNat (0x8bc0+b*32))
    let tw := eMload (eAdd (getVar 32) (pushNat ((8*s+j)*32)))
    Pushes cd F (if j == 0 then v else eMulModOp v tw (pushNat pkfQ49))
      (y*twiddle d s j%pkfQ49) := by
  dsimp only
  split
  · rename_i l
    have : j = 0 := by simpa using l
    subst j
    rw [show twiddle d s 0 = 1 by simp only [twiddle,Nat.mul_zero]; cases d <;> decide,
      Nat.mul_one,Nat.mod_eq_of_lt hy]
    exact dftRead py hb
  · exact mulModPush (dftRead py hb) (twRead h t hs hj)

theorem dft_step (e : Env) (h : TwOK F) (t : reg F 32 = 32*twStart d)
    (hs : s < 4) (hi : i < 8) (hx : x < pkfQ49) (hy : y < pkfQ49)
    (px : reg F (dftBase+firstLane s i) = x)
    (py : reg F (dftBase+secondLane s i) = y) :
    let z := y*twiddle d s (i%2^s)%pkfQ49
    From e F (DftChange F (firstLane s i) (secondLane s i)
      ((x+z)%pkfQ49) ((x+pkfQ49-z)%pkfQ49)) (dftPair s i) := by
  let a := firstLane s i
  let b := secondLane s i
  obtain ⟨ha,hb,ne,_⟩ : Route s i := routes ⟨s,hs⟩ ⟨i,hi⟩
  have qa : 0x8bc0+a*32 = 32*(dftBase+a) := by unfold dftBase;omega
  have qb : 0x8bc0+b*32 = 32*(dftBase+b) := by unfold dftBase;omega
  let z := y*twiddle d s (i%2^s)%pkfQ49
  have hz : z < pkfQ49 := Nat.mod_lt _ (by decide)
  have := q_lt
  let G := put F 40 x
  have tg : TwOK G := h.move fun j l _ => other _ _ (by unfold twBase at l; omega)
  have rg : reg G 32 = 32*twStart d := (other _ _ (by decide : 32 ≠ 40)).trans t
  have yg : reg G (dftBase+b) = y := (other _ _ (by unfold dftBase;omega)).trans py
  unfold dftPair
  refine hoare_cons (assign e _ (by decide : 40 < 48) x (dftRead px ha [])) ?_
  refine hoare_cons (assign e _ (by decide : 42 < 48) z
    (dft_second tg rg hs (Nat.mod_lt i (Nat.two_pow_pos _)) hb hy yg [])) ?_
  let H := put G 42 z
  have xh : reg H 40 = x := (other _ _ (by decide : 40 ≠ 42)).trans (same _ _ (by omega))
  have zh : reg H 42 = z := same _ _ (by omega)
  refine hoare_cons (storeAt e (constPush _ (by dsimp [a]; omega)) qa
    (addQPush (regPush xh (by decide)) (regPush zh (by decide)))) ?_
  let K := put H (dftBase+a) ((x+z)%pkfQ49)
  have xk : reg K 40 = x := (other _ _ (by unfold dftBase;omega)).trans xh
  have zk : reg K 42 = z := (other _ _ (by unfold dftBase;omega)).trans zh
  refine doneWith (storeAt e (constPush _ (by dsimp [b]; omega)) qb
    (subQPush (regPush xk (by decide)) (regPush zk (by decide)) hx hz)) ?_
  refine ⟨(other _ _ (by dsimp [a,b];omega)).trans (same _ _ ?_),same _ _ ?_,?_⟩
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < pkfQ49)) (by decide)
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < pkfQ49)) (by decide)
  · intro j n1 n2 n3 n4
    exact (other _ _ n4).trans ((other _ _ n3).trans ((other _ _ n2).trans (other _ _ n1)))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.dft_step
