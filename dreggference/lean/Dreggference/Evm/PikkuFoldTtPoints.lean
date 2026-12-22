-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTtEqLoop

/-! Load the next split point and run the full sequence of equality-table expansions for one short or full core. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def eqPoint (p : Nat) :=
  eMload (eAdd (pushNat (32*p)) (eShl (getVar 27) (pushNat 6)))
def eqCopy := [setVar 474 (eqPoint 498),setVar 475 (eqPoint 499)]
def eqLevel := seqList (eqCopy ++ [setVar 135 (pushNat 0),eqLoop,
  setVar 26 (eShl (getVar 26) (pushNat 1)),setVar 27 (eAdd (getVar 27) (pushNat 1))])
def eqLevels := whileDo (eLt (getVar 27) (getVar 25)) eqLevel
def PointWords (ps : Array Vec) (F : Mem) :=
  ∀ j, (h : j < ps.size) → Small ps[j] ∧ AtK F (498+2*j) ps[j]

def PointKey (i : Nat) :=
  i < 26 ∨ 178 ≤ i ∧ i < 474 ∨ 486 ≤ i ∧ i < 572 ∨ 604 ≤ i ∧ i < 2300
def PointKeep (F G : Mem) := ∀ i, PointKey i → reg G i = reg F i

def PointState (base : Mem) (ps : Array Vec) (s n : Nat) (F : Mem) :=
  PointKeep base F ∧ reg F 26 = 2^n ∧ reg F 27 = 4*s+n ∧ EqTable ps s n F
def PointRun (base : Mem) (ps : Array Vec) (s len : Nat) (F : Mem) :=
  ∃ n, n ≤ len ∧ PointState base ps s n F

variable {base F : Mem} {ps : Array Vec} {s n len j : Nat}

theorem Points.words (p : Points ps F) : PointWords ps F := by
  intro j h
  obtain ⟨l,r⟩ := p j h
  refine ⟨l,?_⟩
  rw [AtK,reg,reg,show 32*(498+2*j) = pointAddr j by unfold pointAddr rBase;omega,
    show 32*(498+2*j+1) = pointAddr j+32 by unfold pointAddr rBase;omega]
  exact r

theorem eq_point_read {p x : Nat} (cd : Bytes) (q : reg F 27 = j) (hj : j < 20)
    (hp : p ≤ 500) (a : reg F (p+2*j) = x) : Pushes cd F (eqPoint p) x := by
  rw [← a]
  exact loadAt (plusPush (constPush _ (by omega)) (timesPow (regPush q (by decide))
    6 (by decide) (by omega)) (by omega)) (by omega)

theorem eq_point_step (e : Env) (hr : 5 < e.rank) (pts : PointWords ps base) (sz : ps.size ≤ 20)
    (hn : n < 4) (hj : 4*s+n < ps.size) (p : PointState base ps s n F) :
    From e F (PointState base ps s (n+1)) eqLevel := by
  obtain ⟨k,t,q,a⟩ := p
  let j := 4*s+n
  have jl : j < 20 := Nat.lt_of_lt_of_le hj sz
  let r := ps[4*s+n]'hj
  obtain ⟨small,row⟩ := pts _ hj
  have u : reg F (498+2*j) = half r 0 :=
    (k _ (by unfold PointKey;omega)).trans row.lo
  have v : reg F (499+2*j) = half r 4 := by
    rw [show 499+2*j = 498+2*j+1 by omega]
    exact (k _ (by unfold PointKey;omega)).trans row.hi
  let A := put F 474 (half r 0)
  let B := put A 475 (half r 4)
  have qa : reg A 27 = j := (other _ _ (by decide : 27 ≠ 474)).trans q
  have va : reg A (499+2*j) = half r 4 := (other _ _ (by omega)).trans v
  have bk (i : Nat) (l : i < 474 ∨ 476 ≤ i) : reg B i = reg F i :=
    (other _ _ (by omega)).trans (other _ _ (by omega))
  have pb : AtK B 474 r := AtK.ofHalves
    ((other _ _ (by decide : 474 ≠ 475)).trans (same _ _ (pack_lt small 0))) (same _ _ (pack_lt small 4))
  have tb : EqTable ps s n B := fun i l =>
    (a _ l).move (bk _ (by unfold eqSlot;omega)) (bk _ (by unfold eqSlot;omega))
  have eq : ps[4*s+n]?.getD Reference.zero = r := by simp [hj,r]
  unfold eqLevel eqCopy
  refine hoare_cons (putWord e (by decide : 474 < 2300) (eq_point_read _ q jl (by decide) u)) ?_
  refine hoare_cons (putWord e (by decide : 475 < 2300) (eq_point_read _ qa jl (by decide) va)) ?_
  refine chain (xs := [setVar 135 (pushNat 0),eqLoop]) (y := setVar 26 (eShl (getVar 26) (pushNat 1)))
    (ys := [setVar 27 (eAdd (getVar 27) (pushNat 1))])
    (eq_loop e hr hn eq small ((bk _ (by decide)).trans t) pb tb) ?_
  apply C80.start
  rintro G ⟨g,b⟩
  have tg := (g 26 (by decide) (by decide) (by decide) (by decide)).trans ((bk _ (by decide)).trans t)
  have qg := (g 27 (by decide) (by decide) (by decide) (by decide)).trans ((bk _ (by decide)).trans q)
  have lt : 2^n ≤ 8 := Nat.pow_le_pow_right (by decide) (by omega : n ≤ 3)
  have z := timesPow (cd := e.ctx.calldata) (regPush tg (by decide)) 1 (by decide) (by omega)
  rw [← Nat.pow_add] at z
  refine hoare_cons (assignP e 26 (by decide) z) ?_
  let H := put G 26 (2^(n+1))
  have qh : reg H 27 = 4*s+n := (other _ _ (by decide : 27 ≠ 26)).trans qg
  refine doneWith (assignP e 27 (by decide)
    (plusPush (regPush qh (by decide)) (constPush 1 (by decide)) (by omega))) ?_
  refine ⟨?_,(other _ _ (by decide : 26 ≠ 27)).trans (same _ _ (by rw [Nat.pow_succ];omega)),
    same _ _ (by omega),?_⟩
  · intro i hi
    have l := hi
    unfold PointKey at l
    exact (other _ _ (by omega)).trans ((other _ _ (by omega)).trans
      ((g _ (by unfold TerminalSlot;omega) (by omega) (by omega) (by unfold eqSlot;omega)).trans
        ((bk _ (by omega)).trans (k i hi))))
  · have keep (i : Nat) (l : eqSlot ≤ i) :
        reg (put H 27 (4*s+n+1)) i = reg G i :=
      (other _ _ (by unfold eqSlot at l;omega)).trans (other _ _ (by unfold eqSlot at l;omega))
    intro i hi
    exact (b _ hi).move (keep _ (by omega)) (keep _ (by omega))

theorem eq_levels (e : Env) (hr : 5 < e.rank) (pts : PointWords ps base) (sz : ps.size ≤ 20)
    (hl : len ≤ 4) (hs : 4*s+len ≤ ps.size) (stop : reg base 25 = 4*s+len)
    (p : PointState base ps s 0 F) :
    From e F (PointState base ps s len) eqLevels := by
  have h : PointRun base ps s len F := ⟨0,Nat.zero_le _,p⟩
  refine enter h (loop (fun f => wlt (reg f 27) (reg f 25)) (fun _ _ => rfl) ?_ ?_)
  · apply C80.start
    rintro G ⟨⟨n,le,a⟩,c⟩
    rw [wlt_eq,ite01_ne_zero,a.2.2.1,a.1 25 (.inl (by decide)),stop] at c
    refine hoare_weaken (fun _ z => z) (imply fun _ z => ⟨n+1,by omega,z⟩) (fun _ z => z)
      (eq_point_step e hr pts sz (by omega) (by omega) a)
  · rintro G ⟨n,le,a⟩ c
    rw [wlt_eq,ite01_eq_zero,a.2.2.1,a.1 25 (.inl (by decide)),stop] at c
    rwa [show n = len by omega] at a

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.Points.words
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.eq_point_step
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.eq_levels
