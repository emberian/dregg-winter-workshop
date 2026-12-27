-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldCoordScale

/-! Advance the scatter cursor and maintain the partially filled output without disturbing the transform or tables. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def ScatterFrame (base : Mem) (d : Bool) (F : Mem) :=
  ∀ j, j < 29 ∨ 48 ≤ j ∧ (j < coordBase d ∨ coordBase d+64 ≤ j) → reg F j = reg base j

def Scattering (base : Mem) (d : Bool) (a : Vec) (r m : Nat) (F : Mem) :=
  ScatterFrame base d F ∧ CoordFill d a r m F

def scatterEnd (d : Bool) := [
  atSlot (scatterPtr d) (coordBase d),
  insertCode (scatterPtr d) (scatterK d),
  setVar 29 (eAdd (getVar 29) (pushNat 1))]

def scatterOps (d : Bool) :=
  scatterStart d ++ (if d then [dualTurn] else []) ++ scatterEnd d

variable {base F G : Mem} {d : Bool} {a : Vec} {m r : Nat}

theorem CoordFill.move (p : CoordFill d a r m F)
    (keep : ∀ j, coordBase d ≤ j → j < coordBase d+64 → reg G j = reg F j) :
    CoordFill d a r m G := by
  intro u hu v hv
  have l := dst_lt d hu v
  unfold cell
  rw [keep _ (by omega) (by omega)]
  exact p u hu v hv

theorem ScaleOK.move (p : ScaleOK 16 F)
    (keep : ∀ j, scaleBase ≤ j → j < scaleBase+256 → reg G j = reg F j) : ScaleOK 16 G := by
  intro u hu v hv
  rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
  exact p u hu v hv

theorem scatter_end (e : Env) (hm : m < 16) (hr : r < 16)
    (rm : reg F 29 = m) (rr : reg F 28 = r) (p : Scattering base d a r m F) :
    Exec e (Oriented F d a m r)
      (fun g => reg g 29 = m+1 ∧ Scattering base d a r (m+1) g) (seqList (scatterEnd d)) := by
  apply C80.start
  rintro G ⟨h,t,z⟩
  have lim := addrBound d
  have hp : 33 ≤ scatterPtr d ∧ scatterPtr d < 35 := by cases d <;> decide
  have hk : scatterK d < 48 ∧ scatterK d ≠ scatterPtr d := by cases d <;> decide
  have mg := (h 29 (.inl (by decide))).trans rm
  have rg := (h 28 (.inl (by decide))).trans rr
  let j := 2*m+r%2
  have hj : j < 32 := by dsimp [j];omega
  let A := put G (scatterPtr d) (slotAddr (coordBase d) j)
  have l : reg A (scatterPtr d) = slotAddr (coordBase d) j := same _ _ (by unfold slotAddr;omega)
  have ta : reg A (scatterK d) = turn d (coordK m r) := (other _ _ hk.2).trans t
  have za : reg A 31 = entry d a m r := (other _ _ (by omega)).trans z
  have eq : Unchanged F A := fun i hi => (other _ _ (by omega)).trans (h i hi)
  unfold scatterEnd
  refine hoare_cons (writeSlotAddr e (by omega) (by omega) hm hr mg rg) ?_
  refine hoare_cons (insertStep e (by omega) hk.1 l (by omega) hj ta
    (turn_lt d (coordK_lt _ _)) za) ?_
  let B := insertLane A (coordBase d) (dst d m r) (entry d a m r)
  have bl : reg B 29 = m :=
    (other _ _ (by omega)).trans ((eq 29 (.inl (by decide))).trans rm)
  refine doneWith (assignP e 29 (by decide)
    (plusPush (regPush bl (by decide)) (constPush 1 (by decide)) (by omega))) ?_
  have bd : 8*j+turn d (coordK m r) < 256 := dst_lt d hm r
  have fill : CoordFill d a r m A := p.2.move fun i h _ => eq i (.inr (by omega))
  refine ⟨same _ _ (by omega),?_,(fill.next hm hr).move ?_⟩
  · intro i hi
    exact (other _ _ (by omega)).trans ((other _ _ (by omega)).trans
      ((eq i (by omega)).trans (p.1 i hi)))
  · intro i hi _
    exact other _ _ (by omega)

theorem scatter_step (e : Env) (sc : ScaleOK 16 base)
    (rows : DftRows d (ringColumn a r) 4 base) (hr : r < 16) (idx : reg base 28 = r)
    (hm : m < 16) (rm : reg F 29 = m) (p : Scattering base d a r m F) :
    From e F (fun g => reg g 29 = m+1 ∧ Scattering base d a r (m+1) g) (seqList (scatterOps d)) := by
  have lim := addrBound d
  have rr := (p.1 _ (.inl (by decide : 28 < 29))).trans idx
  have l : ScaleOK 16 F := sc.move fun i h _ => p.1 i (by unfold scaleBase at h;omega)
  have u : DftRows d (ringColumn a r) 4 F := fun i hi =>
    (p.1 _ (by unfold dftBase;omega)).trans (rows _ hi)
  have first := scatterScale e hm hr rm rr l u
  have last := scatter_end e hm hr rm rr p
  cases d
  · have v : From e F (Oriented F false a m r) (seqList (scatterStart false)) := first
    exact chain (xs := scatterStart false) (y := atSlot (scatterPtr false) (coordBase false))
      (ys := (scatterEnd false).tail) v last
  · exact chain (xs := scatterStart true) (y := dualTurn) (ys := scatterEnd true)
      first (hoare_seq (orientDual e) last)

def scatterLoop (d : Bool) :=
  whileDo (eLt (getVar 29) (pushNat 16)) (seqList (scatterOps d))

theorem scatter_start (p : CoordFill d a r 0 F) :
    reg (put F 29 0) 29 = 0 ∧ Scattering F d a r 0 (put F 29 0) :=
  ⟨same _ _ (by decide),fun _ l => other _ _ (by omega),
    p.move (fun _ l _ => other _ _ (by have := addrBound d;omega))⟩

theorem scatter_run (e : Env) (sc : ScaleOK 16 F)
    (rows : DftRows d (ringColumn a r) 4 F) (hr : r < 16) (idx : reg F 28 = r)
    (p : CoordFill d a r 0 F) :
    From e F (fun g => ScatterFrame F d g ∧ CoordFill d a (r+1) 0 g)
      (seqList [setVar 29 (pushNat 0),scatterLoop d]) := by
  refine hoare_cons (assign e F (by decide) 0 (expr := pushNat 0) rfl) ?_
  obtain ⟨ptr,init⟩ := scatter_start p
  refine hoare_weaken (fun _ z => z) (imply ?_) (fun _ z => z)
    (counted (Scattering F d a r) 29 16 (by decide) (by decide)
      (fun _ hm _ => scatter_step e sc rows hr idx hm) ptr init)
  rintro G ⟨_,q,t⟩
  refine ⟨q,?_⟩
  intro u hu v hv
  rw [t _ hu _ hv]
  split <;> split <;> first | rfl | omega

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scatter_end
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scatter_step
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scatter_run
