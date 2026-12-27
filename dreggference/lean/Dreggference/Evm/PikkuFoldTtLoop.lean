-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTtGroups

/-! All TT cores including the short final one. The loop count comes from the stored number of points. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def coreBody := seqList (pointOps ++ (groupOps ++ [bump22]))
def coreLoop := whileDo (eLt (getVar 22) (getVar 23)) coreBody
def coreOps := [setVar 22 (pushNat 0),setVar 23
  (eDiv (eAdd (getVar 6) (pushNat 3)) (pushNat 4)),coreLoop]

def TtKey (i : Nat) := i < 22 ∨ 178 ≤ i ∧ i < 474 ∨ 486 ≤ i ∧ i < 538 ∨ 604 ≤ i ∧ i < 2300
def TtKeep (F G : Mem) := ∀ i, TtKey i → reg G i = reg F i
def TtState (base : Mem) (ps : Array Vec) (seed s : Nat) (F : Mem) :=
  TtKeep base F ∧ reg F 23 = (ps.size+3)/4 ∧ PiWords (groupPi ps seed s) F

variable {base F G : Mem} {ps : Array Vec} {s seed : Nat}

theorem TtKeep.points (k : TtKeep base F) (pts : PointWords ps base) (sz : ps.size ≤ 20) :
    PointWords ps F := by
  intro j h
  exact ⟨(pts _ h).1,(pts _ h).2.move
    (k _ (.inr (.inr (.inl (by omega))))) (k _ (.inr (.inr (.inl (by omega)))))⟩

theorem TtKeep.digests (k : TtKeep base F) (h : Digests false seed 17 base) :
    Digests false seed 17 F := by
  intro j hj
  change reg F (604+j) = _
  exact (k _ (.inr (.inr (.inr (by omega))))).trans (h j hj)

theorem CoreKeep.tt (h : CoreKeep F G) : TtKeep F G :=
  fun _ l => h _ (by unfold TtKey at l;unfold CoreKey;omega)
theorem GroupKeep.tt (h : GroupKeep F G) : TtKeep F G :=
  fun _ l => h _ (by unfold TtKey at l;unfold GroupKey;omega)
theorem TtKeep.trans (a : TtKeep base F) (b : TtKeep F G) : TtKeep base G :=
  fun i hi => (b i hi).trans (a i hi)

theorem core_step (e : Env) (hr : 5 < e.rank) (sz : ps.size ≤ 20)
    (pts : PointWords ps base) (dig : Digests false seed 17 base) (cnt : reg base 6 = ps.size)
    (hs : s < (ps.size+3)/4) (q : reg F 22 = s) (p : TtState base ps seed s F) :
    From e F (fun g => reg g 22 = s+1 ∧ TtState base ps seed (s+1) g) coreBody := by
  obtain ⟨a,b,c⟩ := p
  have n := (a 6 (.inl (by decide))).trans cnt
  refine chain (xs := pointOps) (y := setVar 27 (pushNat 0))
    (ys := groupOps.tail ++ [bump22]) (point_run e hr sz hs q n (a.points pts sz)) ?_
  apply C80.start
  rintro G ⟨f,t,eq⟩
  have v : PiWords (groupPi ps seed s) G := by
    intro i hi
    exact ⟨(c _ hi).1,(c _ hi).2.move (f _ (by unfold CoreKey piBase;omega))
      (f _ (by unfold CoreKey piBase;omega))⟩
  have pos := (f 22 (.inl (by decide))).trans q
  have dg := (a.trans f.tt).digests dig
  refine chain (xs := groupOps) (y := bump22) (ys := [])
    (group_run e hr (by omega) dg pos t eq v) ?_
  apply C80.start
  rintro H ⟨g,w⟩
  have ix := (g 22 (.inl (by decide))).trans pos
  have ix2 := (g 23 (.inl (by decide))).trans ((f 23 (.inl (by decide))).trans b)
  refine doneWith (assignP e 22 (by decide)
    (plusPush (regPush ix (by decide)) (constPush 1 (by decide)) (by omega))) ?_
  refine ⟨same _ _ (by omega),fun i h => (other _ _ (by unfold TtKey at h;omega)).trans
    (((a.trans f.tt).trans g.tt) i h),(other _ _ (by decide)).trans ix2,?_⟩
  intro i hi
  exact ⟨(w _ hi).1,(w _ hi).2.move (other _ _ (by unfold piBase;omega))
    (other _ _ (by unfold piBase;omega))⟩

theorem core_count (cd : Bytes) (F : Mem) :
    prun cd (eDiv (eAdd (getVar 6) (pushNat 3)) (pushNat 4)) (F,[]) =
      some (F,[wadd (reg F 6) 3 / 4]) := by rfl

theorem core_start (sz : ps.size ≤ 20) (ones : PiOnes 17 F) :
    let B := put (put F 22 0) 23 ((ps.size+3)/4)
    reg B 22 = 0 ∧ TtState F ps seed 0 B := by
  let N := (ps.size+3)/4
  have small : N ≤ 5 := by unfold N;omega
  let B := put (put F 22 0) 23 N
  have keep (i : Nat) (h : i ≠ 22) (l : i ≠ 23) : reg B i = reg F i :=
    (other _ _ l).trans (other _ _ h)
  refine ⟨(other _ _ (by decide : 22 ≠ 23)).trans (same _ _ (by decide)),
    fun i h => keep _ (by unfold TtKey at h;omega) (by unfold TtKey at h;omega),
    same _ _ (by omega),?_⟩
  intro j hj
  have z : AtK F (piBase+2*j) Reference.one := by
    rw [AtK,(ones _ hj).1,(ones _ hj).2]
    decide +kernel
  exact ⟨groupPi_small _ _ _ _,z.move
    (keep _ (by unfold piBase;omega) (by unfold piBase;omega))
    (keep _ (by unfold piBase;omega) (by unfold piBase;omega))⟩

theorem core_run (e : Env) (hr : 5 < e.rank) (sz : ps.size ≤ 20)
    (pts : PointWords ps F) (dig : Digests false seed 17 F) (cnt : reg F 6 = ps.size)
    (ones : PiOnes 17 F) :
    From e F (fun G => TtKeep F G ∧ PiWords (piValue seed ps) G) (seqList coreOps) := by
  let N := (ps.size+3)/4
  let A := put F 22 0
  let B := put A 23 N
  have r := core_count e.ctx.calldata A
  have p : reg A 6 = ps.size := (other _ _ (by decide : 6 ≠ 22)).trans cnt
  rw [p,wadd_small (by omega)] at r
  unfold coreOps
  refine hoare_cons (assignP e 22 (by decide) (F := F) (constPush 0 (by decide))) ?_
  refine hoare_cons (assign e A (by decide) N r) ?_
  obtain ⟨idx,t⟩ := core_start (seed := seed) sz ones
  have init : Counter (TtState F ps seed) 22 N B := ⟨0,Nat.zero_le _,idx,t⟩
  refine enter init (loop (fun G => wlt (reg G 22) (reg G 23)) (fun _ _ => rfl) ?_ ?_)
  · apply C80.start
    rintro G ⟨⟨s,_,q,t⟩,h⟩
    rw [wlt_eq,ite01_ne_zero,q,t.2.1] at h
    exact hoare_weaken (fun _ x => x) (imply fun _ x => ⟨s+1,h,x⟩)
      (fun _ x => x) (core_step e hr sz pts dig cnt h q t)
  · rintro G ⟨s,l,q,k,r,w⟩ h
    rw [wlt_eq,ite01_eq_zero,q,r] at h
    have eq : s = (ps.size+3)/4 := by unfold N at l;omega
    rw [eq] at w
    refine ⟨k,?_⟩
    intro j hj
    rw [← groupPi_eq]
    exact w j hj

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.core_step
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.core_run
