-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TokenSteps
import Dreggference.Evm.UsdcPaths

/-!
# A transfer of USDC on Base, from the deployed bytes

`usdcImpl_runs`: `FiatTokenV2_2.transfer`, run in the storage of the account that calls it.
-/

namespace Dreggference.Evm.TokenRun
open Jaune Dreggference.Evm.Sym Dreggference.Evm.TokenCode Dreggference.Evm.TokenPath
set_option autoImplicit false

/-- The mapping of balances is at slot 9. -/
def nine : U256 := Nat.toU256 9

/-- **`FiatTokenV2_2.transfer` succeeds** when it is not paused, neither party is frozen (the top bit
of the balance's word), neither is the zero address, the sender has the amount and the recipient's
balance stays below `2 ^ 255`. -/
theorem usdcImpl_runs {ctx : CallContext} (hu : Modern ctx.block.rules) (hcode : ctx.code = usdcImplCode)
    {src dst amt : U256} (hcd : ctx.calldata = transferData dst amt) (hv : ctx.value = 0) (hs : ctx.isStatic = false)
    (hc : ctx.caller.toU256 = src) (hsrc : src.toNat < 2 ^ 160) (hdst : dst.toNat < 2 ^ 160) (hsrc0 : src ≠ 0) (hdst0 : dst ≠ 0)
    {st : State} {P SA SB : U256} (h1 : (st.get ctx.recipient).storage.get (Nat.toU256 1) = P)
    (hp : U256.and (Nat.toU256 255) (P / Nat.toU256 0x10000000000000000000000000000000000000000) = 0)
    (hA : (st.get ctx.recipient).storage.get (mapSlot nine src) = SA)
    (hB : (st.get ctx.recipient).storage.get (mapSlot nine dst) = SB) (hSA : SA.toNat < 2 ^ 255) (hSB : SB.toNat < 2 ^ 255)
    (hle : amt.toNat ≤ SA.toNat)
    (hsum : amt.toNat + (if mapSlot nine dst = mapSlot nine src then SA - amt else SB).toNat < 2 ^ 255) :
    Runs ctx st 90000 90000 (Nat.toU256 1).toBytes (moved st ctx.recipient (mapSlot nine src) (mapSlot nine dst) amt) := by
  have harg := data_dst dst amt
  have hamt := data_amt dst amt
  rw [← hcd] at harg hamt
  generalize hT : (if mapSlot nine dst = mapSlot nine src then SA - amt else SB) = T at hsum
  have hsub : (SA - amt).toNat = SA.toNat - amt.toNat := U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.2 hle)
  have hlow : (SA - amt).toNat ≤ low.toNat := by rw [hsub, low_toNat]; omega
  have hTl : T.toNat < 2 ^ 255 := by omega
  have hadd : (amt + T).toNat = amt.toNat + T.toNat := by
    rw [U256.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hTsum : T.toNat ≤ (amt + T).toNat := by rw [hadd]; omega
  have hlow2 : (amt + T).toNat ≤ low.toNat := by rw [hadd, low_toNat]; omega
  have hmoved : moved st ctx.recipient (mapSlot nine src) (mapSlot nine dst) amt =
      (st.setStorageValue ctx.recipient (mapSlot nine src) (SA - amt)).setStorageValue ctx.recipient (mapSlot nine dst) (amt + T) := by
    unfold moved; rw [hA, hB, hT]
  rw [hmoved]
  refine runs_of_path usdcImpl_traced usdcImpl_ordered (hcode.trans usdcImplCode_eq ▸ reads_code usdcImpl_length)
    (by have := holds_code hu (hcode.trans usdcImplCode_eq) usdcImpl_length [0xa9, 0x05, 0x9c, 0xbb] (dst.toBytes ++ amt.toBytes) rfl (.inr (by simp [U256.length_toBytes])) hcd
        rwa [List.length_append, U256.length_toBytes, U256.length_toBytes] at this) hu.toUsual (fun _ => []) fun g hg => ?_
  unfold usdcImplPath startEnv
  paid
  refine ok_cond rfl (by evl [hv]; rfl) ?_
  paid; paid
  refine ok_def P (by evl [h1]) (by decide) ?_
  paid
  refine ok_def 0 (by evl []; exact hp) (by decide) ?_
  paid
  refine ok_cond rfl (by evl []; rfl) ?_
  paid
  refine ok_def (mapSlot nine src) (by evl []; rw [show Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff = mask from rfl, hc, and_mask hsrc]; rfl) (by decide) ?_
  paid
  refine ok_def SA (by evl [hA]) (by decide) ?_
  paid
  refine ok_def 0 (by evl []; rw [top_zero hSA]; decide +kernel) (by decide) ?_
  paid
  refine ok_cond rfl (by evl []; rfl) ?_
  paid
  refine ok_def dst (by evl [harg]; rw [show Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff = mask from rfl, mask_and hdst, and_mask hdst]) (by decide) ?_
  paid
  refine ok_def (mapSlot nine dst) (by evl []; rfl) (by decide) ?_
  paid
  refine ok_def SB (by evl [hB]) (by decide) ?_
  paid
  refine ok_def 0 (by evl []; rw [top_zero hSB]; decide +kernel) (by decide) ?_
  paid
  refine ok_cond rfl (by evl []; rfl) ?_
  paid
  refine ok_cond rfl (by evl [hc]; rw [show Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff = mask from rfl, mask_and hsrc]; exact decide_eq_true hsrc0) ?_
  paid
  refine ok_def dst (by evl [harg]; rw [show Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff = mask from rfl, mask_and hdst, mask_and hdst]) (by decide) ?_
  paid
  refine ok_cond rfl (by evl []; exact decide_eq_true hdst0) ?_
  paid
  refine ok_def (mapSlot nine src) (by evl []; rw [show Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff = mask from rfl, hc, and_mask hsrc]; rfl) (by decide) ?_
  paid
  refine ok_def SA (by evl [hA]) (by decide) ?_
  paid
  refine ok_def 0 (by evl [hamt]; rw [show Nat.toU256 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = low from rfl, and_low hSA]; exact gt_zero hle) (by decide) ?_
  paid
  refine ok_cond rfl (by evl []; rfl) ?_
  paid
  refine ok_def (mapSlot nine src) (by evl []; rw [show Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff = mask from rfl, hc, and_mask hsrc]; rfl) (by decide) ?_
  paid
  refine ok_def SA (by evl [hA]) (by decide) ?_
  paid
  refine ok_def 0 (by evl [hamt]; rw [show Nat.toU256 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = low from rfl, and_low hSA]; exact gt_zero hle) (by decide) ?_
  paid
  refine ok_cond rfl (by evl []; rfl) ?_
  paid
  refine ok_def (SA - amt) (by evl [hamt]; rw [show Nat.toU256 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = low from rfl, and_low hSA]) (by decide) ?_
  paid
  refine ok_def 1 (by evl []; rw [gt_zero (y := Nat.toU256 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) hlow]; decide +kernel) (by decide) ?_
  paid
  refine ok_cond rfl (by evl []; rfl) ?_
  paid
  refine ok_def (mapSlot nine src) (by evl []; rw [show Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff = mask from rfl, hc, and_mask hsrc]; rfl) (by decide) ?_
  paid
  refine ok_def SA (by evl [hA]) (by decide) ?_
  paid
  refine ok_def 0 (by evl []; rw [top_zero hSA]; decide +kernel) (by decide) ?_
  paid
  refine ok_cond rfl (by evl []; rfl) ?_
  paid
  refine ok_def (mapSlot nine src) (by evl [hc]; rw [show Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff = mask from rfl, mask_and hsrc]; rfl) (by decide) ?_
  refine ⟨hs, by omega, ?_⟩
  paid
  refine ok_def dst (by evl [harg]; rw [show Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff = mask from rfl, mask_and hdst, and_mask hdst]) (by decide) ?_
  paid
  refine ok_def (mapSlot nine dst) (by evl []; rfl) (by decide) ?_
  paid
  refine ok_def T (by evl [hB, hT]) (by decide) ?_
  paid
  refine ok_def (amt + T) (by evl [hamt]; rw [show Nat.toU256 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = low from rfl, and_low hTl]) (by decide) ?_
  paid
  refine ok_def 0 (by evl []; rw [show Nat.toU256 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = low from rfl, and_low hTl]; exact lt_zero hTsum) (by decide) ?_
  paid
  refine ok_cond rfl (by evl []; rfl) ?_
  paid
  refine ok_def 1 (by evl []; rw [gt_zero (y := Nat.toU256 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) hlow2]; decide +kernel) (by decide) ?_
  paid
  refine ok_cond rfl (by evl []; rfl) ?_
  paid
  refine ok_def dst (by evl [harg]; rw [show Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff = mask from rfl, mask_and hdst, and_mask hdst]) (by decide) ?_
  paid
  refine ok_def (mapSlot nine dst) (by evl []; rfl) (by decide) ?_
  paid
  refine ok_def T (by evl [hB, hT]) (by decide) ?_
  paid
  refine ok_def 0 (by evl []; rw [top_zero hTl]; decide +kernel) (by decide) ?_
  paid
  refine ok_cond rfl (by evl []; rfl) ?_
  paid
  refine ok_def dst (by evl [harg]; rw [show Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff = mask from rfl, mask_and hdst, mask_and hdst]) (by decide) ?_
  paid
  refine ok_def (mapSlot nine dst) (by evl []; rfl) (by decide) ?_
  refine ⟨hs, by omega, ?_⟩
  paid
  refine ok_def dst (by evl [harg]; rw [show Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff = mask from rfl, mask_and hdst, and_mask hdst]) (by decide) ?_
  paid
  refine ⟨hs, ?_⟩
  paid
  refine ⟨?_, ?_, by omega⟩
  · evl []
  · evl []; exact word_take _

#assert_std_axioms usdcImpl_runs

end Dreggference.Evm.TokenRun
