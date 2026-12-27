-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTtPoints

/-! Initialize the equality table, compute the bounded final core length, and load every point of this core. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def coreSize (ps : Array Vec) (s : Nat) := min 4 (ps.size-4*s)
def clampOp := whenDo (eGt (getVar 25) (getVar 6)) (setVar 25 (getVar 6))
def initPointOps := [
  setVar 24 (eShl (getVar 22) (pushNat 2)),setVar 25 (eAdd (getVar 24) (pushNat 4)),clampOp,
  setVar 572 (pushNat 1),setVar 573 (pushNat 0),setVar 26 (pushNat 1),setVar 27 (getVar 24)]
def pointOps := initPointOps ++ [eqLevels]

def CoreKey (i : Nat) := i < 24 ∨ 178 ≤ i ∧ i < 474 ∨ 486 ≤ i ∧ i < 572 ∨ 604 ≤ i ∧ i < 2300
def CoreKeep (F G : Mem) := ∀ i, CoreKey i → reg G i = reg F i

variable {F G : Mem} {s n : Nat} {ps : Array Vec}

theorem clamp_run (e : Env) (p : reg F 6 = n) (q : reg F 25 = 4*s+4) :
    From e F (fun G => reg G 25 = min (4*s+4) n ∧ ∀ i, i ≠ 25 → reg G i = reg F i) clampOp := by
  have c : prun e.ctx.calldata (eGt (getVar 25) (getVar 6)) (F,[]) =
      some (F,[wgt (4*s+4) n]) := by rw [← p,← q];rfl
  by_cases h : n < 4*s+4
  · have l : n < 2^256 := by rw [← p];exact reg_lt _ _
    refine doneWith (stepIf (G := put F 25 n) c (fun _ =>
      assignP e 25 (by decide) (regPush p (by decide))) ?_) ?_
    · intro t; rw [wgt_eq,ite01_eq_zero] at t;exact False.elim (t h)
    exact ⟨(same _ _ l).trans (Nat.min_eq_right (by omega)).symm,fun _ ne => other _ _ ne⟩
  · refine doneWith (stepIf (G := F) c ?_ (fun _ => hoare_skip (fun _ z => z))) ?_
    · intro t;rw [wgt_eq,ite01_ne_zero] at t;contradiction
    exact ⟨q.trans (Nat.min_eq_left (by omega)).symm,fun _ _ => rfl⟩

/-- The clamped end and the four stores after it establish the one-entry equality table. -/
theorem point_seed (sz : ps.size ≤ 20) (hs : s < (ps.size+3)/4)
    (l : reg G 25 = min (4*s+4) ps.size)
    (k : ∀ i, i ≠ 25 → reg G i = reg (put (put F 24 (4*s)) 25 (4*s+4)) i) :
    let D := put (put (put (put G 572 1) 573 0) 26 1) 27 (4*s)
    CoreKeep F D ∧ reg D 25 = 4*s+coreSize ps s ∧ PointState D ps s 0 D := by
  let D := put (put (put (put G 572 1) 573 0) 26 1) 27 (4*s)
  have keep (i : Nat) (a : i ≠ 27) (d : i ≠ 26) (u : i ≠ 573) (v : i ≠ 572) : reg D i = reg G i :=
    (other _ _ a).trans ((other _ _ d).trans ((other _ _ u).trans (other _ _ v)))
  have one : AtK D 572 Reference.one := by
    have lo : reg D 572 = 1 := (other _ _ (by decide : 572 ≠ 27)).trans
      ((other _ _ (by decide : 572 ≠ 26)).trans ((other _ _ (by decide : 572 ≠ 573)).trans (same _ _ (by decide))))
    have hi : reg D 573 = 0 := (other _ _ (by decide : 573 ≠ 27)).trans
      ((other _ _ (by decide : 573 ≠ 26)).trans (same _ _ (by decide)))
    rw [AtK,show 572+1=573 by decide,lo,hi];decide +kernel
  refine ⟨?_,(keep 25 (by decide) (by decide) (by decide) (by decide)).trans
    (l.trans (by unfold coreSize;omega)),fun _ _ => rfl,
    (other _ _ (by decide : 26 ≠ 27)).trans (same _ _ (by decide : 1 < 2^256)),same _ _ (by omega),?_⟩
  · intro i h
    unfold CoreKey at h
    exact (keep i (by omega) (by omega) (by omega) (by omega)).trans
      ((k _ (by omega)).trans ((other _ _ (by omega)).trans (other _ _ (by omega))))
  · intro i hi
    have : i = 0 := by omega
    subst i;exact one

theorem init_points (e : Env) (sz : ps.size ≤ 20) (hs : s < (ps.size+3)/4)
    (pos : reg F 22 = s) (cnt : reg F 6 = ps.size) :
    From e F (fun H => CoreKeep F H ∧ reg H 25 = 4*s+coreSize ps s ∧ PointState H ps s 0 H)
      (seqList initPointOps) := by
  have w := timesPow (cd := e.ctx.calldata) (regPush pos (by decide)) 2 (by decide) (by omega)
  rw [show s*2^2 = 4*s by omega] at w
  let A := put F 24 (4*s)
  let B := put A 25 (4*s+4)
  have t : reg A 24 = 4*s := same _ _ (by omega)
  have b : reg B 6 = ps.size := (other _ _ (by decide : 6 ≠ 25)).trans
    ((other _ _ (by decide : 6 ≠ 24)).trans cnt)
  unfold initPointOps
  refine hoare_cons (assignP e 24 (by decide) w) ?_
  refine hoare_cons (assignP e 25 (by decide)
    (plusPush (regPush t (by decide)) (constPush 4 (by decide)) (by omega))) ?_
  refine hoare_cons (clamp_run e (s := s) b (same _ _ (by omega))) ?_
  apply C80.start
  rintro G ⟨l,k⟩
  let C := put (put (put G 572 1) 573 0) 26 1
  have c : reg C 24 = 4*s := (other _ _ (by decide : 24 ≠ 26)).trans
    ((other _ _ (by decide : 24 ≠ 573)).trans ((other _ _ (by decide : 24 ≠ 572)).trans
      ((k _ (by decide)).trans ((other _ _ (by decide : 24 ≠ 25)).trans t))))
  refine hoare_cons (putWord e (F := G) (by decide : 572 < 2300) (constPush 1 (by decide))) ?_
  refine hoare_cons (putWord e (by decide : 573 < 2300) (constPush 0 (by decide))) ?_
  refine hoare_cons (assignP e 26 (by decide) (constPush 1 (by decide))) ?_
  refine doneWith (assignP e 27 (by decide) (regPush c (by decide))) ?_
  exact point_seed sz hs l k

theorem point_run (e : Env) (hr : 5 < e.rank) (sz : ps.size ≤ 20)
    (hs : s < (ps.size+3)/4) (pos : reg F 22 = s) (cnt : reg F 6 = ps.size)
    (pts : PointWords ps F) :
    From e F (fun G => CoreKeep F G ∧ reg G 26 = 2^coreSize ps s ∧ EqTable ps s (coreSize ps s) G)
      (seqList pointOps) := by
  refine chain (xs := initPointOps) (y := eqLevels) (ys := []) (init_points e sz hs pos cnt) ?_
  apply C80.start
  rintro B ⟨k,stop,p⟩
  have pb : PointWords ps B := by
    intro j h
    exact ⟨(pts j h).1,(pts j h).2.move (k _ (by unfold CoreKey;omega)) (k _ (by unfold CoreKey;omega))⟩
  refine hoare_weaken (fun _ z => z) (imply ?_) (fun _ z => z)
    (eq_levels e hr pb sz (by unfold coreSize;omega) (by unfold coreSize;omega) stop p)
  rintro H ⟨l,t,_,w⟩
  exact ⟨fun i h => (l i (by unfold PointKey;unfold CoreKey at h;omega)).trans (k _ h),t,w⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.init_points
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.point_run
