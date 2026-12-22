-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldScStep

/-! Run all degree-two rounds, appending a point and replacing the claim after each 98-byte absorb. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {cd : Bytes} {k n : Nat} {F G : Mem} {w g : Vec} {st : RoundState}

def InRound (cd : Bytes) (k : Nat) (F : Mem) :=
  ∃ w g n st, n ≤ pkfVr cd k ∧ Sc cd k w g n st F
def FinalClaim (cd : Bytes) (k : Nat) (F : Mem) :=
  ∃ w g st, Sc cd k w g (pkfVr cd k) st F

def scBody := evaluations ++ (drawCode ++ (reduceCode ++ [nextTrace]))
def scLoop := whileDo (eLt (getVar 22) (getVar 6)) (seqList scBody)
def scCode := [setVar 22 (pushNat 0),scLoop]

theorem sc_step (e : Env) (hr : 11 < e.rank) (hh : HeaderOk e.ctx.calldata k)
    (h : Sc e.ctx.calldata k w g n st F) (lt : n < pkfVr e.ctx.calldata k) :
    From e F (InRound e.ctx.calldata k) (seqList scBody) := by
  have hn : n < 20 := Nat.lt_of_lt_of_le lt hh.1.2.2.1.2.2.2.2.2.1
  have v : View (reg F) F := fun _ _ => rfl
  unfold scBody
  refine chain (xs := evaluations) (y := scAbsorb) (ys := drawCode.tail ++ (reduceCode ++ [nextTrace]))
    (eval_run e hr hh hn v h.index h.data.pins.offSc) ?_
  apply C80.start
  intro f ⟨a,b,z⟩
  obtain ⟨state,idx,off⟩ := eval_slots h z
  refine chain (xs := drawCode) (y := reduceCode.head (by exact List.cons_ne_nil _ _))
    (ys := reduceCode.tail ++ [nextTrace])
    (draw_run e (by omega) hn idx z off state) ?_
  apply C80.start
  intro u ⟨r,drawn,small,p⟩
  refine chain (xs := reduceCode) (y := nextTrace) (ys := [])
    (enter p (reduction_ready e (by omega) hn h a b small)) ?_
  apply C80.start
  intro m q
  have index : reg m 22 = n :=
    (q 22 (by decide)).trans ((after_data _ _ _ _ _ _ _ (.inr (.inl rfl))).trans h.index)
  refine doneWith (assign e m (by decide) (n+1) ?_) ?_
  · have eq : n+1 = wadd (reg m 22) 1 := by rw [index,wadd_small (by omega)]
    rw [eq]; rfl
  · exact ⟨w,g,n+1,updateRound e.ctx.calldata k n st r,lt,after_round h hn small drawn q⟩

theorem sc_loop (e : Env) (hr : 11 < e.rank) (hh : HeaderOk e.ctx.calldata k) :
    Exec e (InRound e.ctx.calldata k) (FinalClaim e.ctx.calldata k) scLoop := by
  refine loop (fun f => wlt (reg f 22) (reg f 6)) (fun _ _ => rfl) ?_ ?_
  · apply C80.start
    intro f ⟨⟨w,g,n,st,_,p⟩,c⟩
    rw [wlt_eq,ite01_ne_zero,p.index,p.data.pins.rings] at c
    exact sc_step e hr hh p c
  · intro f h c
    obtain ⟨w,g,n,st,lt,p⟩ := h
    rw [wlt_eq,ite01_eq_zero,p.index,p.data.pins.rings] at c
    have eq := Nat.le_antisymm lt (Nat.le_of_not_lt c)
    rw [eq] at p
    exact ⟨w,g,st,p⟩

theorem sc_start (p : BeforeSc cd k F) : InRound cd k (put F 22 0) := by
  obtain ⟨g,ar,size,small,gammas,words,cl⟩ := p
  have ar' := ar.put 22 0 (by decide)
  obtain ⟨w,weights,sw,vw,cache⟩ := ar'.weights
  let st := startRound cd k g
  have q : Tables cd k w g st.2.2 (put F 22 0) :=
    ⟨ar'.pins,weights,gammas,sw,size,vw,small,cache,ar'.stored,
      fun j hj => by change j < 0 at hj;omega⟩
  refine ⟨w,g,0,st,Nat.zero_le _,q,rfl,rfl,?_,sum_small 6 _,?_,same _ _ (by decide)⟩
  · rw [claim,other _ _ (by decide),other _ _ (by decide)]
    exact cl
  · have m := sameState_put F 22 0 (by decide)
    exact ⟨(m.read _ (by decide)).trans words.1,(m.read _ (by decide)).trans words.2⟩

theorem sc_run (e : Env) (hr : 11 < e.rank) (hh : HeaderOk e.ctx.calldata k) :
    Exec e (BeforeSc e.ctx.calldata k) (FinalClaim e.ctx.calldata k) (seqList scCode) := by
  apply C80.start
  intro f h
  exact hoare_seq (assign e f (by decide) 0 rfl) (enter (sc_start h) (sc_loop e hr hh))

def afterSc := skipN scCode.length scTail
theorem after_sc_split : scTail = seqList (scCode ++ [afterSc]) := by rfl

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.sc_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.after_sc_split
