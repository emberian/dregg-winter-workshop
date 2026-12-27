-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTermWords
import Dreggference.Evm.PikkuFoldCoordPack

/-! The 32-term dot product of the two packed transforms, including its scratch accumulator and final return registers. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def dotTerm (a b : Vec) (i : Nat) := Reference.mul (coords false a i) (coords true b i)
def dotSrc (p : Nat) := eMload (eAdd (pushNat (32*p)) (getVar 31))
def dotMul := mulArgs (dotSrc 990) (dotSrc 991) (dotSrc 1054) (dotSrc 1055)
def dotBody := seqList ([setVar 31 (eShl (getVar 135) (pushNat 6)),dotMul] ++
  (addCodePair 136 136 ++ [setVar 135 (eAdd (getVar 135) (pushNat 1))]))
def dotLoop := whileDo (eLt (getVar 135) (pushNat 32)) dotBody
def dotFinish := seqList [setVar 46 (getVar 136),setVar 47 (getVar 137)]
def DotKeep (base F : Mem) := ∀ i, i < 31 ∨ 178 ≤ i ∧ i < 2300 → reg F i = reg base i
def DotState (base : Mem) (a b : Vec) (n : Nat) (F : Mem) :=
  DotKeep base F ∧ AtK F 136 (sumK n (dotTerm a b))

variable {F G base : Mem} {a b : Vec} {p x n : Nat} {d : Bool}

theorem dot_arg (e : Env) (hp : 990 ≤ p ∧ p ≤ 1055) (hn : n < 32)
    (t : reg F 31 = n*64) (v : reg F (p+2*n) = x) :
    CallArg e F (dotSrc p) x := by
  intro G k
  rw [← v,← k.low (p+2*n) (.inr (by omega))]
  exact loadAt (plusPush (constPush _ (by omega))
    (regPush ((k.low 31 (.inl (by decide))).trans t) (by decide)) (by omega)) (by omega) []

theorem Coordinates.dot (u : Coordinates d a base) (k : DotKeep base F) (hn : n < 32) :
    AtK F (coordBase d+2*n) (coords d a n) := by
  have l : 990 ≤ coordBase d ∧ coordBase d ≤ 1054 := by cases d <;> decide
  exact AtK.move (F := base) (u n hn) (k _ (by omega)) (k _ (by omega))

theorem dot_mul (e : Env) (hr : 5 < e.rank) (hn : n < 32) (t : reg F 31 = n*64)
    (u : AtK F (990+2*n) (coords false a n)) (v : AtK F (1054+2*n) (coords true b n)) :
    From e F (Output F (dotTerm a b n)) dotMul := by
  have r : reg F (991+2*n) = half (coords false a n) 4 := by
    rw [show 991+2*n = 990+2*n+1 by omega];exact u.hi
  have w : reg F (1055+2*n) = half (coords true b n) 4 := by
    rw [show 1055+2*n = 1054+2*n+1 by omega];exact v.hi
  exact mul_args e hr (coords_small false a n) (coords_small true b n)
    (dot_arg e (by decide) hn t u.lo) (dot_arg e (by decide) hn t r)
    (dot_arg e (by decide) hn t v.lo) (dot_arg e (by decide) hn t w)

theorem dot_step (e : Env) (hr : 5 < e.rank) (u : Coordinates false a base)
    (v : Coordinates true b base) (hn : n < 32) (idx : reg F 135 = n)
    (p : DotState base a b n F) :
    From e F (fun g => reg g 135 = n+1 ∧ DotState base a b (n+1) g) dotBody := by
  let A := put F 31 (n*64)
  have k : DotKeep base A := fun i h => (other _ _ (by omega)).trans (p.1 i h)
  have q : reg A 31 = n*64 := same _ _ (by omega)
  have t : Pushes e.ctx.calldata F (getVar 135) n := by rw [← idx];exact readWord (by decide)
  refine hoare_cons (assignP e 31 (by decide) (timesPow t 6 (by decide) (by omega))) ?_
  refine hoare_cons (dot_mul e hr hn q (u.dot k hn) (v.dot k hn)) ?_
  apply C80.start
  rintro G ⟨m,y⟩
  have m' (i : Nat) (hi : TerminalSlot i) (ne : i ≠ 31) : reg G i = reg F i :=
    (m.term hi).trans (other _ _ ne)
  have w := p.2.move (m' _ (by decide) (by decide)) (m' _ (by decide) (by decide))
  refine chain (xs := addCodePair 136 136) (y := setVar 135 (eAdd (getVar 135) (pushNat 1)))
    (ys := []) (plusK e (by omega) (sum_small _ _) (b := dotTerm a b n)
      (mul_small _ _) (by decide) (by decide) w y) ?_
  apply C80.start
  rintro H ⟨l,z⟩
  have c : reg H 135 = n :=
    (l _ (by decide) (by decide) (by decide)).trans ((m' _ (by decide) (by decide)).trans idx)
  have h : Pushes e.ctx.calldata H (getVar 135) n := by rw [← c];exact readWord (by decide)
  refine doneWith (putWord e (by decide : 135 < 2300)
    (plusPush h (constPush 1 (by decide)) (by omega))) ?_
  refine ⟨same _ _ (by omega),?_,?_⟩
  · intro i hi
    have s : TerminalSlot i := by unfold TerminalSlot;omega
    exact (other _ _ (by omega)).trans ((l i s (by omega) (by omega)).trans
      ((m' i s (by omega)).trans (p.1 i hi)))
  · rw [sum_step]
    exact z.move (other _ _ (by decide)) (other _ _ (by decide))

theorem zero_pair {i : Nat} (l : reg F i = 0) (h : reg F (i+1) = 0) :
    AtK F i Reference.zero := by
  rw [AtK,l,h];decide +kernel

theorem dot_start (F : Mem) (a b : Vec) :
    let A := put (put (put F 135 0) 136 0) 137 0
    reg A 135 = 0 ∧ DotState F a b 0 A := by
  let A := put (put (put F 135 0) 136 0) 137 0
  have q : reg A 135 = 0 := (other _ _ (by decide : 135 ≠ 137)).trans
    ((other _ _ (by decide : 135 ≠ 136)).trans (same _ _ (by decide)))
  have p : DotState F a b 0 A :=
    ⟨fun i h => (other _ _ (by omega)).trans ((other _ _ (by omega)).trans (other _ _ (by omega))),
      zero_pair (F := A) (i := 136) ((other _ _ (by decide : 136 ≠ 137)).trans (same _ _ (by decide)))
        (same _ _ (by decide))⟩
  exact ⟨q,p⟩

theorem dot_body (e : Env) (hr : 5 < e.rank) (u : Coordinates false a F)
    (v : Coordinates true b F) :
    From e F (fun g => DotKeep F g ∧ AtK g 46 (sumK 32 (dotTerm a b))) pkfFnDotK8_32.body := by
  change From e F _ (seqList [setVar 135 (pushNat 0),setVar 136 (pushNat 0),
    setVar 137 (pushNat 0),dotLoop,setVar 46 (getVar 136),setVar 47 (getVar 137)])
  refine hoare_cons (putWord e (F := F) (by decide : 135 < 2300) (constPush 0 (by decide))) ?_
  refine hoare_cons (putWord e (by decide : 136 < 2300) (constPush 0 (by decide))) ?_
  refine hoare_cons (putWord e (by decide : 137 < 2300) (constPush 0 (by decide))) ?_
  let A := put (put (put F 135 0) 136 0) 137 0
  obtain ⟨q,p⟩ := dot_start F a b
  have h : Counter (DotState F a b) 135 32 A := ⟨0,by decide,q,p⟩
  have run : From e A (DotState F a b 32) dotLoop := by
    refine enter h (loop (fun g => wlt (reg g 135) 32) (fun _ _ => rfl) ?_ ?_)
    · apply C80.start
      rintro G ⟨⟨j,_,t,z⟩,c⟩
      rw [wlt_eq,ite01_ne_zero,t] at c
      exact hoare_weaken (fun _ x => x) (imply fun _ x => ⟨j+1,c,x⟩)
        (fun _ x => x) (dot_step e hr u v c t z)
    · rintro G ⟨j,l,t,z⟩ c
      rw [wlt_eq,ite01_eq_zero,t] at c
      rwa [show j = 32 by omega] at z
  refine hoare_cons run ?_
  apply C80.start
  rintro G ⟨k,l⟩
  let t := sumK 32 (dotTerm a b)
  let B := put G 46 (half t 0)
  have s := sum_small 32 (dotTerm a b)
  have m : reg B 137 = half t 4 := (other _ _ (by decide : 137 ≠ 46)).trans l.hi
  refine hoare_cons (assign e G (by decide) (half t 0) (by rw [← l.lo];rfl)) ?_
  refine doneWith (assign e B (by decide) (half t 4) (by rw [← m];rfl)) ?_
  exact ⟨fun i hi => (other _ _ (by omega)).trans ((other _ _ (by omega)).trans (k i hi)),
    AtK.ofHalves ((other _ _ (by decide : 46 ≠ 47)).trans (same _ _ (pack_lt s 0)))
      (same _ _ (pack_lt s 4))⟩

theorem dot_call (e : Env) (hr : 16 < e.rank) (u : Coordinates false a F)
    (v : Coordinates true b F) :
    From e F (fun g => DotKeep F g ∧ AtK g 46 (sumK 32 (dotTerm a b))) (.callFn 16) :=
  invoke e (fn := pkfFnDotK8_32) hr rfl fun _ => dot_body _ (by decide : 5 < 16) u v

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.dot_step
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.dot_call
