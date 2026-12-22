-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldRingLoad

/-! Read the entire fresh polynomial before initializing the transform tables. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {cd : Bytes} {k n : Nat} {F G : Mem}

def ringStep := [
  setVar 32 (getVar 23),.callFn 11,whenDo (eIsZero (getVar 45)) pkfReturnFalse,
  laneStores,setVar 22 (eAdd (getVar 22) (pushNat 256)),setVar 23 (eAdd (getVar 23) (pushNat 49))]

def ringLoop := whileDo (eLt (getVar 22) (pushNat (ringBase+256*32))) (seqList ringStep)
def ringCode := [setVar 22 (pushNat ringBase),setVar 23 (getVar 15),ringLoop]
def Precompute (cd : Bytes) (k : Nat) (F : Mem) := ReadyTerminal cd k F ∧ Ring cd k 256 F

private theorem ready_put (h : ReadyTerminal cd k F) (i x : Nat) (hi : 22 ≤ i ∧ i < 48) :
    ReadyTerminal cd k (put F i x) := by
  obtain ⟨w,g,st,q⟩ := h
  exact ⟨w,g,st,q.put _ hi⟩

private theorem progress (e : Env) (hh : HeaderOk e.ctx.calldata k) (hn : n < 32)
    (h : RingState e.ctx.calldata k n 8 F) :
    From e F (RingInv e.ctx.calldata k) (seqList [setVar 22 (eAdd (getVar 22) (pushNat 256)),
      setVar 23 (eAdd (getVar 23) (pushNat 49))]) := by
  let d := ringAddr (8*(n+1))
  let p := freshOffset e.ctx.calldata k + 49*(n+1)
  let A := put F 22 d
  have l : d < 2^256 := by unfold d ringAddr ringBase;omega
  have h' := fresh_small hh
  have s : p < 2^256 := by unfold p;omega
  have eq : d = wadd (reg F 22) 256 := by rw [h.dest];unfold d ringAddr ringBase wadd;omega
  have a23 : reg A 23 = freshOffset e.ctx.calldata k + 49*n :=
    (other _ _ (by decide)).trans h.src
  have eq' : p = wadd (reg A 23) 49 := by rw [a23];unfold p wadd;omega
  refine hoare_seq (assign e F (by decide) d (by rw [eq];rfl)) ?_
  refine doneWith (assign e A (by decide) p (by rw [eq'];rfl)) ?_
  refine ⟨n+1,hn,ready_put (ready_put h.ready 22 d (by decide)) 23 p (by decide),
    (other _ _ (by decide)).trans (same _ _ l),same _ _ s,?_⟩
  rw [show 8*(n+1)+0 = 8*n+8 by omega]
  exact (h.data.put 22 d (by decide)).put 23 p (by decide)

theorem ring_step (e : Env) (hr : 11 < e.rank) (hh : HeaderOk e.ctx.calldata k)
    (hn : n < 32) (h : RingState e.ctx.calldata k n 0 F) :
    From e F (RingInv e.ctx.calldata k) (seqList ringStep) := by
  let A := put F 32 (reg F 23)
  let p := freshOffset e.ctx.calldata k + 49*n
  have hp : p+24 < 2^256 := by have := fresh_small hh;unfold p;omega
  have eq : reg A 32 = p := (same _ _ (reg_lt _ _)).trans h.src
  unfold ringStep
  refine hoare_cons (assign e F (by decide) (reg F 23) rfl) ?_
  refine chain (xs := [.callFn 11,whenDo (eIsZero (getVar 45)) pkfReturnFalse])
    (y := laneStores) (ys := [setVar 22 (eAdd (getVar 22) (pushNat 256)),
      setVar 23 (eAdd (getVar 23) (pushNat 49))]) (checked_unpack e hr hp eq) ?_
  apply C80.start
  intro g ⟨frame,words,small⟩
  obtain ⟨w,u,st,t⟩ := h.ready
  have init : Unrolling e.ctx.calldata k n 0 g :=
    ⟨⟨⟨w,u,st,(t.put (reg F 23) (by decide : 22 ≤ 32 ∧ 32 < 48)).clean frame⟩,
      (frame.low _ (by decide)).trans ((other _ _ (by decide)).trans h.dest),
      (frame.low _ (by decide)).trans ((other _ _ (by decide)).trans h.src),
      (h.data.put 32 _ (by decide)).clean frame⟩,small,words⟩
  refine hoare_cons (enter init (all_entries e hh hn)) ?_
  exact C80.start (fun _ q => progress e hh hn q.1)

theorem ring_run (e : Env) (hr : 11 < e.rank) (hh : HeaderOk e.ctx.calldata k) :
    Exec e (ReadyTerminal e.ctx.calldata k) (Precompute e.ctx.calldata k) (seqList ringCode) := by
  apply C80.start
  intro f h
  let A := put f 22 ringBase
  refine hoare_cons (assign e f (by decide) ringBase rfl) ?_
  refine hoare_cons (assign e A (by decide) (reg A 15) rfl) ?_
  have p := ready_put (ready_put h 22 ringBase (by decide)) 23 (reg A 15) (by decide)
  obtain ⟨w,g,st,t⟩ := h
  have init : RingInv e.ctx.calldata k (put A 23 (reg A 15)) :=
    ⟨0,by decide,p,(other _ _ (by decide)).trans (same _ _ (by decide : ringBase < 2^256)),
      (same _ _ (reg_lt _ _)).trans ((other _ _ (by decide)).trans t.data.pins.offFresh),
      fun j hj => by omega⟩
  refine enter init (loop (fun g => wlt (reg g 22) (ringBase+256*32)) (fun _ _ => rfl) ?_ ?_)
  · apply C80.start
    intro g ⟨⟨j,_,q⟩,c⟩
    rw [wlt_eq,ite01_ne_zero,q.dest,ringAddr] at c
    exact ring_step e hr hh (by omega) q
  · intro g inv c
    obtain ⟨j,le,q⟩ := inv
    rw [wlt_eq,ite01_eq_zero,q.dest,ringAddr] at c
    have eq : j = 32 := by omega
    rw [eq] at q
    exact ⟨q.ready,q.data⟩

def crtTail := skipN (accCode.length+ringCode.length) terminalTail
theorem crt_split : terminalTail = seqList (accCode ++ (ringCode ++ [crtTail])) := by rfl

def TransformRefines (ctx : CallContext) (w : World) :=
  ∀ k, HeaderOk ctx.calldata k → RangeOk ctx.calldata k →
    Triple (top ctx w) (Holds (top ctx w) (Precompute ctx.calldata k))
      (RoundsOut ctx.calldata k (replay ctx.calldata k) w) (Accepts False) crtTail

theorem rounds_of_transform {ctx : CallContext} {w : World} (p : TransformRefines ctx w) :
    RoundsRefine replay ctx w := by
  apply rounds_of_terminal
  intro k hh hr
  rw [crt_split]
  refine chain (xs := accCode) (y := setVar 22 (pushNat ringBase))
    (ys := ringCode.tail ++ [crtTail]) (acc_run (top ctx w) hh) ?_
  exact chain (xs := ringCode) (y := crtTail) (ys := [])
    (hoare_weaken (imply fun _ q => q.1) (fun _ q => q) (fun _ q => q)
      (ring_run (top ctx w) (by decide : 11 < 18) hh)) (p k hh hr)

theorem accepts_of_transform {ctx : CallContext} {code : ByteArray}
    (hc : pikkuFoldVerifierProg.compile = .ok code) (hcode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (s : Frame.State) (empty : s.machine.stack = []) (h : TransformRefines ctx s.world) :
    Accepts (∃ k, (wire ctx.calldata k).accepted) (Frame.run ⟨0,ctx,s⟩) :=
  accepts_of_rounds hc hcode hsel s empty (rounds_of_transform h)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.ring_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.crt_split
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rounds_of_transform
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.accepts_of_transform
