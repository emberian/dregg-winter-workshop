-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldCoordBack
import Dreggference.Evm.PikkuFoldCoordScatter

/-! Compose the forward or inverse loader, in-place DFT and scatter for one outer-loop iteration. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def CoordSource (d : Bool) (a : Vec) (F : Mem) :=
  if d then Back a F ∧ Small a else Front a F
structure CoordTables (F : Mem) : Prop where
  pow : PowOK F
  tw : TwOK F
  sc : ScaleOK 16 F

def CoordFrame (base : Mem) (d : Bool) (F : Mem) :=
  ∀ j, j < 28 ∨ 48 ≤ j ∧ j < coordBase d ∨ coordBase d+64 ≤ j ∧ j < dftBase ∨
    powBase ≤ j → reg F j = reg base j

def CoordInv (base : Mem) (d : Bool) (a : Vec) (r : Nat) (F : Mem) :=
  CoordFrame base d F ∧ CoordFill d a r 0 F

def columnOps (d : Bool) :=
  gatherOps d ++ [setVar 32 (pushNat (32*twStart d)),.callFn 12,
    setVar 29 (pushNat 0),scatterLoop d,setVar 28 (eAdd (getVar 28) (pushNat 1))]

variable {F G base : Mem} {d : Bool} {a : Vec} {r : Nat}

theorem CoordFrame.source (p : CoordFrame base d F) (s : CoordSource d a base) :
    CoordSource d a F := by
  cases d
  · change Front a F
    change Front a base at s
    exact fun i hi => (p _ (.inr (.inl (by change 48 ≤ 670+i ∧ 670+i < 990;omega)))).trans (s i hi)
  · change Back a F ∧ Small a
    change Back a base ∧ Small a at s
    exact ⟨fun i hi => (p _ (.inr (.inl (by change 48 ≤ 926+i ∧ 926+i < 1054;omega)))).trans
      (s.1 i hi),s.2⟩

theorem CoordFrame.tables (p : CoordFrame base d F) (s : CoordTables base) :
    CoordTables F :=
  ⟨s.pow.move (fun i hi _ => p i (.inr (.inr (.inr hi)))),
    s.tw.move (fun i hi _ => p i (.inr (.inr (.inr (by unfold powBase twBase at *;omega))))),
    s.sc.move (fun i hi _ => p i (.inr (.inr (.inr (by unfold powBase scaleBase at *;omega)))))⟩

theorem GatherKeep.filled (p : GatherKeep F G) (s : CoordFill d a r 0 F) :
    CoordFill d a r 0 G := by
  have lim := addrBound d
  exact s.move fun i l h => p i (.inr (.inl (by unfold dftBase;omega)))

theorem gatherColumn (e : Env) (s : CoordSource d a F) (pow : PowOK F)
    (hr : r < 16) (idx : reg F 28 = r) :
    From e F (GotColumn F d a r) (seqList (gatherOps d)) := by
  cases d
  · exact frontRun e s pow hr idx
  · change Back a F ∧ Small a at s
    exact backRun e s.1 s.2 pow hr idx

theorem columnFT (e : Env) (hrank : 12 < e.rank) (tw : TwOK F) :
    Exec e (GotColumn F d a r)
      (fun H => GatherKeep F H ∧ DftRows d (ringColumn a r) 4 H)
      (seqList [setVar 32 (pushNat (32*twStart d)),.callFn 12]) := by
  apply C80.start
  rintro G ⟨k,u⟩
  have lim : 32*twStart d < 2^256 := by cases d <;> decide
  refine hoare_cons (assignP e 32 (by decide) (F := G) (constPush _ lim)) ?_
  let B := put G 32 (32*twStart d)
  have f : GatherKeep F B := k.scratch _ (by decide)
  have t : TwOK B := tw.move fun i l _ => f i (.inr (.inr (by unfold twBase at l;unfold powBase;omega)))
  have l : DftRows d (ringColumn a r) 0 B := fun j h =>
    (other _ _ (by unfold dftBase;omega)).trans (u j h)
  refine hoare_weaken (fun _ h => h) (imply ?_) (fun _ h => h)
    (dft_call e hrank t (same _ _ lim) l)
  intro H p
  refine ⟨?_,p.rows⟩
  intro i h
  have hi := h
  unfold dftBase powBase at hi
  exact (p.kept i (by omega) (by omega) (by unfold dftBase powBase;omega)).trans (f _ h)

theorem columnStep (e : Env) (hrank : 12 < e.rank)
    (s : CoordSource d a base) (tables : CoordTables base)
    (hr : r < 16) (idx : reg F 28 = r) (p : CoordInv base d a r F) :
    From e F (fun g => reg g 28 = r+1 ∧ CoordInv base d a (r+1) g) (seqList (columnOps d)) := by
  have lim := addrBound d
  have ts := p.1.tables tables
  refine chain (xs := gatherOps d) (y := setVar 32 (pushNat (32*twStart d)))
    (ys := [.callFn 12,setVar 29 (pushNat 0),scatterLoop d,setVar 28 (eAdd (getVar 28) (pushNat 1))])
    (gatherColumn e (p.1.source s) ts.pow hr idx) ?_
  refine chain (xs := [setVar 32 (pushNat (32*twStart d)),.callFn 12])
    (y := setVar 29 (pushNat 0)) (ys := [scatterLoop d,setVar 28 (eAdd (getVar 28) (pushNat 1))])
    (columnFT e hrank ts.tw) ?_
  apply C80.start
  rintro G ⟨k,l⟩
  have ix := (k 28 (.inl (by decide))).trans idx
  have sc : ScaleOK 16 G := ts.sc.move fun i hi _ => k i (.inr (.inr
    (by unfold scaleBase at hi;unfold powBase;omega)))
  refine chain (xs := [setVar 29 (pushNat 0),scatterLoop d]) (y := setVar 28 (eAdd (getVar 28) (pushNat 1)))
    (ys := []) (scatter_run e sc l hr ix (k.filled p.2)) ?_
  apply C80.start
  rintro H ⟨g,f⟩
  have ix' := (g 28 (.inl (by decide))).trans ix
  refine doneWith (assignP e 28 (by decide)
    (plusPush (regPush ix' (by decide)) (constPush 1 (by decide)) (by omega))) ?_
  refine ⟨same _ _ (by omega),?_,f.move (fun i h _ => other _ _ (by omega))⟩
  intro i h
  have hi := h
  unfold dftBase powBase at hi
  exact (other _ _ (by omega)).trans ((g _ (by omega)).trans
    ((k _ (by unfold dftBase powBase;omega)).trans (p.1 i h)))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.gatherColumn
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.columnFT
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.columnStep
