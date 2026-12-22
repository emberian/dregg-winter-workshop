-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTtSum
import Dreggference.Evm.PikkuFoldTtSub

/-! Selected half-words implement one minus twice the sum of negative equality weights, including short final cores. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def signedHalf (l : Nat) := seqList [
  reduceOp (eShl (selectSum l) (pushNat 1)),
  call4 true (pushNat (if l = 0 then 1 else 0)) (getVar 43),
  setVar (traceSlot+l) (getVar 43)]

def HalfKeep (F G : Mem) (l : Nat) :=
  ∀ i, TerminalSlot i → i ≠ traceSlot+l → reg G i = reg F i

variable {ps : Array Vec} {F G : Mem} {x s n l : Nat}

theorem signed_half (e : Env) (hr : 3 < e.rank) (p : Interpolants ps s n F)
    (m : reg F 24 = maskClip x s n) (hn : n ≤ 4) (hl : l < 2) :
    From e F (fun H => HalfKeep F H l ∧ reg H (traceSlot+l) = half (ttFactor ps x s n) (4*l))
      (signedHalf l) := by
  let v := ttNeg ps x s n
  have k := raw_doubled_call e hr (by decide : 16 ≤ 16)
    (v := selected ps x s n) (fun j _ => selected_small _ _ _ _ _)
    (i := 4*l) (by omega) (select_sum_push p m hl)
  rw [selected_sum ps x s n hn] at k
  unfold signedHalf
  refine hoare_cons k ?_
  apply C80.start
  rintro G ⟨g,res⟩
  refine hoare_cons (sub_result e (by omega) one_small (add_small v v)
    (by omega : 4*l+4 ≤ 8) ?_ res) ?_
  · rcases (show l=0 ∨ l=1 by omega) with rfl|rfl <;> rfl
  apply C80.start
  rintro H ⟨u,z⟩
  refine doneWith (putWord e (by unfold traceSlot;omega) (regPush z (by decide))) ?_
  exact ⟨fun i hi ne => (other _ _ ne).trans ((u.term hi).trans (g.term hi)),
    same _ _ (pack_lt (sub_small Reference.one (Reference.add v v)) _)⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.signed_half
