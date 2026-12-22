-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSampleSigns

/-! Composition of the C80 sampler with the packed Q16 scan and both entry points. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


theorem after_signs (e : Env) (s t : Nat) :
    Exec e (Chosen s t) (Complete s t)
      (seqList (signsCode ++ [setVar 28 (pushNat 0),signLoop])) := by
  apply C80.start
  intro f ⟨a,n,r⟩
  refine chain (xs := signsCode) (y := setVar 28 (pushNat 0)) (ys := [signLoop])
    (signs_run e f r.seed r.nonce) ?_
  apply C80.start
  intro g h
  have l : Layout a 80 (put g 28 0) :=
    (r.layout.high h.high).high (high_put _ _ (by decide))
  refine hoare_seq (assign e g (by decide) 0 rfl) (enter ?_ (sign_loop e s t))
  refine ⟨a,n,0,r.paths,by decide, same _ _ (by decide),
    (other _ _ (by decide)).trans h.hash, fun j hj => l.bound j (by omega), l.roots,?_⟩
  intro j hj
  rw [l.items j hj,ite_eq_right (Nat.not_lt_zero _)]

/-- Function 17's entire sampling prefix, for any input memory. No
    hypothesis about a successful search, available gas, or initial
    contents of permutation or item memory is required. -/
theorem sample_run (e : Env) (F : Mem) (s t : Nat)
    (seed : reg F 32 = s) (nonce : reg F 33 = t) (table : Roots F) :
    From e F (Complete s t) pkfChalSample := by
  change From e F (Complete s t) (seqList (launchCode ++ permLoop ::
    (signsCode ++ [setVar 28 (pushNat 0),signLoop])))
  exact chain (xs := launchCode) (y := permLoop)
    (ys := signsCode ++ [setVar 28 (pushNat 0),signLoop]) (launch_run e seed nonce table)
    (hoare_seq (perm_run e s t) (after_signs e s t))

theorem items_refine (ctx : CallContext) (w : World) : ItemsRefine ctx w := by
  intro k _ _ F table seed nonce d
  have h := sample_run ⟨ctx,w,d,17⟩ F (replay ctx.calldata k).seed (nonceOf ctx.calldata k)
    seed nonce table
  exact hoare_weaken (fun _ p => p)
    (fun _ ⟨T,⟨xs,eq,ht⟩,l⟩ => ⟨T,xs,eq,ht,l⟩) (fun _ p => p) h

theorem sample_refine (ctx : CallContext) (w : World) : SampleRefine replay ctx w :=
  sampled_of_items (items_refine ctx w)

theorem accepts_of_rounds {ctx : CallContext} {code : ByteArray}
    (hc : pikkuFoldVerifierProg.compile = .ok code) (hcode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (s : Frame.State) (empty : s.machine.stack = [])
    (h : RoundsRefine replay ctx s.world) :
    Accepts (∃ k, (wire ctx.calldata k).accepted) (Frame.run ⟨0,ctx,s⟩) :=
  accepts_of_items hc hcode hsel s empty h (items_refine _ _)

end Dreggference.Evm.PikkuFoldSeam.Reference.C80

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.sample_run
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.items_refine
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.sample_refine
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.accepts_of_rounds
