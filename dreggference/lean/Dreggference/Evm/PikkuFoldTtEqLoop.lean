-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTtEqStep

/-! Loop invariant for a complete in-place expansion from 2^n to 2^(n+1) equality weights. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def eqLoop := whileDo (eLt (getVar 135) (getVar 26)) eqOne

variable {B F : Mem} {ps : Array Vec} {n s : Nat} {r : Vec}

theorem split_done (p : Splitting B ps s n (2^n) F) : EqTable ps s (n+1) F := by
  intro i hi
  rw [Nat.pow_succ] at hi
  have v (j : Nat) (hj : j < 2^n) := p.2 j hj
  by_cases h : i < 2^n
  · have w := v i h
    rw [ite_eq_left h] at w
    exact w.1
  · have l : i-2^n < 2^n := by omega
    have w := v _ l
    rw [ite_eq_left l,Nat.sub_add_cancel (by omega)] at w
    exact w.2

theorem split_start (initial : EqTable ps s n B) :
    Splitting B ps s n 0 (put B 135 0) := by
  refine ⟨fun i _ h _ _ => other _ _ (by omega),?_⟩
  intro j hj
  rw [ite_eq_right (by omega)]
  exact (initial j hj).move (other _ _ (by unfold eqSlot;omega)) (other _ _ (by unfold eqSlot;omega))

theorem eq_loop (e : Env) (hr : 5 < e.rank) (hn : n < 4)
    (l : ps[4*s+n]?.getD Reference.zero = r) (hs : Small r)
    (len : reg B 26 = 2^n) (pt : AtK B 474 r) (initial : EqTable ps s n B) :
    From e B (fun g => EqKeep B g ∧ EqTable ps s (n+1) g)
      (seqList [setVar 135 (pushNat 0),eqLoop]) := by
  refine hoare_cons (putWord e (F := B) (by decide : 135 < 2300) (constPush 0 (by decide))) ?_
  let A := put B 135 0
  have init : Counter (Splitting B ps s n) 135 (2^n) A :=
    ⟨0,Nat.zero_le _,same _ _ (by decide),split_start initial⟩
  refine enter init (loop (fun g => wlt (reg g 135) (reg g 26)) (fun _ _ => rfl) ?_ ?_)
  · apply C80.start
    rintro G ⟨⟨j,_,t,z⟩,c⟩
    have size := (z.1 26 (by decide) (by decide) (by decide) (by decide)).trans len
    rw [wlt_eq,ite01_ne_zero,t,size] at c
    exact hoare_weaken (fun _ x => x) (imply fun _ x => ⟨j+1,c,x⟩)
      (fun _ x => x) (eq_next e hr ps s l hs hn len pt c t z)
  · rintro G ⟨j,b,t,z⟩ c
    have size := (z.1 26 (by decide) (by decide) (by decide) (by decide)).trans len
    rw [wlt_eq,ite01_eq_zero,t,size] at c
    rw [show j = 2^n by omega] at z
    exact ⟨z.1,split_done z⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.split_done
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.eq_loop
