-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldGammaLoop

/-! Two unused accumulator draws complete the 64-element replay stream. The suffix now begins at the first degree-two round. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {cd : Bytes} {k n : Nat} {F G : Mem}

def Finishing (cd : Bytes) (k n : Nat) (F : Mem) :=
  ∃ a j, Archive cd k a 6 F ∧ a.size = n ∧ Small a ∧
    collect (gammaState cd k) 0 n = some (a,j) ∧ At (gammaState cd k) j F ∧
    claim F = packK (gammaSum cd k a 6)

def BeforeSc (cd : Bytes) (k : Nat) (F : Mem) :=
  ∃ a, Archive cd k a 6 F ∧ a.size = 64 ∧ Small a ∧
    draws (gammaState cd k) 64 = some a ∧ StateWords (gammaState cd k) F ∧
    claim F = packK (gammaSum cd k a 6)

theorem finish_draw (e : Env) (hr : 9 < e.rank) (hn : 48 ≤ n) :
    Exec e (Finishing cd k n) (Finishing cd k (n+8)) (.callFn 9) := by
  apply C80.start
  intro f ⟨a,j,p,len,small,h,u,cl⟩
  refine hoare_weaken (fun _ h => h) (imply ?_) (fun _ h => h) (k8_call e hr u)
  intro g ⟨frame,b,l,eq,u',hb,sz,_⟩
  have v := p.fq frame
  refine ⟨a++b,l,⟨v.pins,v.weights,v.traces,?_⟩,by rw [Array.size_append,len,sz],
    join_small small hb,collect_join h eq,u',?_⟩
  · intro i hi
    rw [group_old (by omega)]
    exact v.stored i hi
  · rw [claim,frame.low _ (by decide),frame.low _ (by decide),sum_old (by omega)]
    exact cl

def gammaCode := beginGamma ++ [.callFn 9,.callFn 9]

theorem before_sc_of_draws {a : Vec} {j : Nat} (p : Archive cd k a 6 F)
    (len : a.size = 64) (small : Small a) (eq : collect (gammaState cd k) 0 64 = some (a,j))
    (u : At (gammaState cd k) j F) (cl : claim F = packK (gammaSum cd k a 6)) :
    BeforeSc cd k F := by
  refine ⟨a,p,len,small,?_,?_,cl⟩
  · rw [collect_draws,eq];rfl
  · obtain ⟨_,_,_,_,c⟩ := u
    rcases c with ⟨_,h⟩|h <;> exact h.1

theorem gamma_run (e : Env) (hr : 9 < e.rank) :
    Exec e (BeforeGamma cd k) (BeforeSc cd k) (seqList gammaCode) := by
  have main : Exec e (BeforeGamma cd k) (Finishing cd k 48) (seqList beginGamma) := by
    refine hoare_weaken (fun _ h => h) (imply ?_) (fun _ h => h) (begin_gamma e hr)
    intro f ⟨a,j,p⟩
    exact ⟨a,j,p.past,p.size,p.small,p.got,p.cursor,p.acc⟩
  refine chain (xs := beginGamma) (y := .callFn 9) (ys := [.callFn 9]) main ?_
  refine hoare_seq (finish_draw e hr (by decide : 48 ≤ 48)) ?_
  refine hoare_weaken (fun _ h => h) (imply ?_) (fun _ h => h)
    (finish_draw e hr (by decide : 48 ≤ 56))
  exact fun _ ⟨_,_,p,len,small,eq,u,cl⟩ => before_sc_of_draws p len small eq u cl

def scTail := skipN gammaCode.length gammaTail
theorem sc_split : gammaTail = seqList (gammaCode ++ [scTail]) := by rfl

def ScTailRefines (ctx : CallContext) (w : World) :=
  ∀ k, HeaderOk ctx.calldata k → RangeOk ctx.calldata k →
    Triple (top ctx w) (Holds (top ctx w) (BeforeSc ctx.calldata k))
      (RoundsOut ctx.calldata k (replay ctx.calldata k) w) (Accepts False) scTail

theorem rounds_of_sc {ctx : CallContext} {w : World} (h : ScTailRefines ctx w) :
    RoundsRefine replay ctx w := by
  apply rounds_of_gamma
  intro k hh hr
  rw [sc_split]
  exact chain (xs := gammaCode) (y := scTail) (ys := [])
    (gamma_run (top ctx w) (by decide : 9 < 18)) (h k hh hr)

theorem accepts_of_sc {ctx : CallContext} {code : ByteArray}
    (hc : pikkuFoldVerifierProg.compile = .ok code) (hcode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (s : Frame.State) (empty : s.machine.stack = []) (h : ScTailRefines ctx s.world) :
    Accepts (∃ k, (wire ctx.calldata k).accepted) (Frame.run ⟨0,ctx,s⟩) :=
  accepts_of_rounds hc hcode hsel s empty (rounds_of_sc h)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.gamma_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rounds_of_sc
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.accepts_of_sc
