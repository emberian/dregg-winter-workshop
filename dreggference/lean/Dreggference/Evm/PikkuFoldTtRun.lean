-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTtLoop
import Dreggference.Evm.PikkuFoldCoordBridge
import Dreggference.Evm.PikkuFoldRadDual

/-! Compose both mask initializers with the TT core evaluation, preserving the inputs still needed by all six trace products. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def TtSaved (i : Nat) := i < 22 ∨ 178 ≤ i ∧ i < 474 ∨ 486 ≤ i ∧ i < 538 ∨
  990 ≤ i ∧ i < 1054 ∨ 1134 ≤ i ∧ i < 2300

def TtResult (F : Mem) (ps : Array Vec) (seed : Nat) (G : Mem) :=
  (∀ i, TtSaved i → reg G i = reg F i) ∧ PiWords (piValue seed ps) G ∧ Digests true seed 32 G

def ttOps := maskOps false ++ (coreOps ++ maskOps true)
def traceEnd := skipN 7 ttTail

theorem tt_split : ttTail = seqList (ttOps ++ [traceEnd]) := by rfl

variable {F G : Mem} {ps : Array Vec} {seed : Nat}

theorem mask_first_frame (k : MaskFrame F false G) :
    ∀ i, TtSaved i → reg G i = reg F i := by
  intro i h
  unfold TtSaved at h
  exact k _ (by omega) (by omega)
    (by change i < 604 ∨ 604+17 ≤ i;omega) (.inr (by unfold piBase;omega))

theorem after_masks {H J : Mem} (first : MaskFrame F false G)
    (h : TtKeep G H) (p : PiWords (piValue seed ps) H) (r : MaskState H true seed 32 J) :
    TtResult F ps seed J := by
  have k := mask_first_frame first
  refine ⟨?_,?_,r.rows⟩
  · intro i hi
    have a := hi
    unfold TtSaved at a
    exact (r.kept i (by omega) (by omega)
      (by change i < 622 ∨ 622+32 ≤ i;omega) (.inl rfl)).trans
      ((h i (by unfold TtKey;omega)).trans (k _ hi))
  · intro i hi
    have keep (j : Nat) (l : 538 ≤ j ∧ j < 572) : reg J j = reg H j :=
      r.kept j (by omega) (by omega) (.inl (by change j < 622;omega)) (.inl rfl)
    exact ⟨(p _ hi).1,(p _ hi).2.move (keep _ (by unfold piBase;omega)) (keep _ (by unfold piBase;omega))⟩

theorem tt_run (e : Env) (hr : 5 < e.rank) (sz : ps.size ≤ 20) (pts : PointWords ps F)
    (cnt : reg F 6 = ps.size) (s : reg F 16 = seed) :
    From e F (TtResult F ps seed) (seqList ttOps) := by
  refine chain (xs := maskOps false) (y := setVar 22 (pushNat 0)) (ys := coreOps.tail ++ maskOps true)
    (mask_loop e false s) ?_
  apply C80.start
  rintro G ⟨_,g⟩
  have k := mask_first_frame g.kept
  have gp : PointWords ps G := by
    intro i h
    exact ⟨(pts i h).1,(pts i h).2.move (k _ (by unfold TtSaved;omega)) (k _ (by unfold TtSaved;omega))⟩
  have c := (k 6 (.inl (by decide))).trans cnt
  have gs := (k 16 (.inl (by decide))).trans s
  refine chain (xs := coreOps) (y := setVar 22 (pushNat 0)) (ys := (maskOps true).tail)
    (core_run e hr sz gp g.rows c (g.ones rfl)) ?_
  apply C80.start
  rintro H ⟨h,p⟩
  have hs := (h 16 (.inl (by decide))).trans gs
  refine hoare_weaken (fun _ z => z) (imply ?_) (fun _ z => z) (mask_loop e true hs)
  rintro J ⟨_,r⟩
  exact after_masks g.kept h p r

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.tt_split
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.tt_run
