-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldScChallenge

/-! Transfer the exact register view through a round. Old trace slots are dead. All earlier points and active tables survive. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000


variable {F G : Mem} {cd : Bytes} {v : Slots} {k n : Nat} {w g r : Vec} {st : RoundState}

def evaluation (cd : Bytes) (k n : Nat) (F : Mem) := values cd k n (reg F)
def challenged (cd : Bytes) (k n : Nat) (st : RoundState) (F : Mem) (r : Vec) :=
  withPoint (evaluation cd k n F) (absorbRound cd k n st.1) n r
def evaluated (cd : Bytes) (k n : Nat) (st : RoundState) (F : Mem) (r : Vec) :=
  result (challenged cd k n st F r) st.2.1 (y0 cd k n) (y2 cd k n) r

theorem eval_slots (h : Sc cd k w g n st F) (q : View (evaluation cd k n F) G) :
    StateWords st.1 G ∧ evaluation cd k n F 22 = n ∧ evaluation cd k n F 23 = roundOffset cd k n := by
  have lo : val G memFsSt0 = evaluation cd k n F 128 := q 128 (by decide)
  have hi : val G memFsSt1 = evaluation cd k n F 129 := q 129 (by decide)
  refine ⟨⟨lo.trans ?_,hi.trans ?_⟩,?_,?_⟩
  · exact h.duplex.1
  · exact h.duplex.2
  · exact h.index
  · rfl

private theorem challenge_low (cd : Bytes) (k n : Nat) (st : RoundState) (F : Mem) (r : Vec)
    (j : Nat) (h : j < 128) :
    challenged cd k n st F r j = evaluation cd k n F j := by
  unfold challenged withPoint withState setPair
  repeat rw [setv_ne _ _ (by unfold pointIdx pointSlot; omega)]
  all_goals rw [setv_ne _ _ (by omega),setv_ne _ _ (by omega)]

theorem reduction_ready (e : Env) (hr : 5 < e.rank) (hn : n < 20)
    (h : Sc e.ctx.calldata k w g n st F)
    (a : Small (y0 e.ctx.calldata k n)) (b : Small (y2 e.ctx.calldata k n)) (sr : Small r) :
    Exec e (View (challenged e.ctx.calldata k n st F r))
      (View (evaluated e.ctx.calldata k n st F r)) (seqList reduceCode) := by
  have low (j : Nat) (hj : j < 128) := challenge_low e.ctx.calldata k n st F r j hj
  let cd := e.ctx.calldata
  let x := atOffset cd k n (reg F)
  let a0 := y0 cd k n
  let b2 := y2 cd k n
  have y : ScPair (evaluation cd k n F) 24 a0 :=
    pair_keep (j := 26) (pair_set x 24 a0) b2 (by decide)
  have z : ScPair (evaluation cd k n F) 26 b2 :=
    pair_set (setPair x 24 a0) 26 b2
  have pt : ScPair (challenged cd k n st F r) (pointIdx n) r :=
    pair_set (withState (evaluation cd k n F) (absorbRound cd k n st.1)) (pointIdx n) r
  refine reduce_run e hr hn ?_ h.small a b sr ?_ ?_ ?_ pt
  · rw [low _ (by decide)]; exact h.index
  · unfold ScPair
    rw [low _ (by decide),low _ (by decide)]
    exact h.acc
  · unfold ScPair
    rw [low _ (by decide),low _ (by decide)]
    exact y
  · unfold ScPair
    rw [low _ (by decide),low _ (by decide)]
    exact z

theorem after_data (cd : Bytes) (k n : Nat) (st : RoundState) (F : Mem) (r : Vec)
    (j : Nat) (cond : j ≤ 16 ∨ j = 22 ∨
      (lam ≤ 32*j ∧ 32*j < pointAddr n ∧ (32*j < trace ∨ gammaBase ≤ 32*j))) :
    evaluated cd k n st F r j = reg F j := by
  unfold lam pointAddr rBase trace gammaBase at cond
  rw [evaluated,result_eq _ _ _ _ _ _ (by omega)]
  unfold challenged withPoint withState evaluation values atOffset setPair pointIdx pointSlot
  repeat rw [setv_ne _ _ (by omega)]

theorem after_round (h : Sc cd k w g n st F) (hn : n < 20)
    (sr : Small r) (drawn : draws (absorbRound cd k n st.1) 8 = some r)
    (p : View (evaluated cd k n st F r) G) :
    Sc cd k w g (n+1) (updateRound cd k n st r) (put G 22 (n+1)) := by
  let v := evaluated cd k n st F r
  let H := put G 22 (n+1)
  have p' : View (setv v 22 (n+1)) H := p.set 22 (by omega)
  have stay : Held n F H := by
    refine Held.ofView n (by omega) p' ?_
    intro j cond
    have ne : j ≠ 22 := by unfold lam at cond;omega
    rw [setv_ne _ _ ne]
    exact after_data _ _ _ _ _ _ _ (by rcases cond with l|l;exact .inl l;exact .inr (.inr l))
  have pt : pairAt H (pointAddr n) = packK r := by
    have vis := point_visible hn
    have bound : 498 ≤ pointIdx n := by unfold pointIdx pointSlot;omega
    have first : pointAddr n = 32*(pointIdx n) := by unfold pointAddr pointIdx rBase pointSlot;omega
    have second : pointAddr n+32 = 32*(pointIdx n+1) := by omega
    rw [pairAt,second,first]
    change (reg H (pointIdx n),reg H (pointIdx n+1)) = _
    rw [p' _ vis.1,p' _ vis.2,setv_ne _ _ (by omega),setv_ne _ _ (by omega)]
    unfold v evaluated
    rw [result_eq _ _ _ _ _ _ (by omega),result_eq _ _ _ _ _ _ (by omega)]
    exact pair_set (withState (evaluation cd k n F) (absorbRound cd k n st.1)) (pointIdx n) r
  have q : Tables cd k w g (st.2.2.push r) H := h.data.append h.size stay sr pt
  refine ⟨q, by change (st.2.2.push r).size = _;rw [Array.size_push,h.size],
    states_step h.path drawn, ?_,interp_small _ _ _ _,?_,same _ _ (by omega)⟩
  · change claim H = packK (reduce2 st.2.1 (y0 cd k n) (y2 cd k n) r)
    rw [claim,p' _ (by decide),p' _ (by decide),setv_ne _ _ (by decide),setv_ne _ _ (by decide)]
    exact pair_set (afterInner (challenged cd k n st F r) st.2.1 (y0 cd k n) (y2 cd k n) r)
      17 (reduce2 st.2.1 (y0 cd k n) (y2 cd k n) r)
  · have bound : 498 ≤ pointIdx n := by unfold pointIdx pointSlot;omega
    change reg H 128 = (absorbRound cd k n st.1).lo ∧ reg H 129 = (absorbRound cd k n st.1).hi
    rw [p' _ (by decide),p' _ (by decide),setv_ne _ _ (by decide),setv_ne _ _ (by decide)]
    unfold v evaluated
    rw [result_eq _ _ _ _ _ _ (by decide),result_eq _ _ _ _ _ _ (by decide)]
    unfold challenged withPoint setPair
    repeat rw [setv_ne _ _ (by omega)]
    exact ⟨rfl,rfl⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.after_round
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.reduction_ready
