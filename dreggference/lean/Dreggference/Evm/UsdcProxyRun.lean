-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.UsdcRun

/-!
# A transfer of USDC on Base, through the proxy

`usdc_runs`: the proxy at `0x8335…2913`, which every transfer of USDC on Base goes through.
-/

namespace Dreggference.Evm.TokenRun
open Jaune Dreggference.Evm.Sym Dreggference.Evm.TokenCode Dreggference.Evm.TokenPath
set_option autoImplicit false

theorem usdcImpl_plain : getDelegatedCodeAddress usdcImplCode = none := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- **USDC's `transfer`, through the proxy**, when the sender is not the proxy's administrator, the
proxy's implementation is an account with `FiatTokenV2_2`'s bytes, and that code's own conditions hold
on the token's storage (`usdcImpl_runs`). -/
theorem usdc_runs {ctx : CallContext} (hu : Modern ctx.block.rules) (hcode : ctx.code = usdcProxyCode)
    {src dst amt : U256} (hcd : ctx.calldata = transferData dst amt) (hv : ctx.value = 0) (hs : ctx.isStatic = false)
    (hd : ctx.depthLeft ≠ 0) (hc : ctx.caller.toU256 = src) (hsrc : src.toNat < 2 ^ 160) (hdst : dst.toNat < 2 ^ 160)
    (hsrc0 : src ≠ 0) (hdst0 : dst ≠ 0) {st : State} {AD impl P SA SB : U256}
    (hAD : (st.get ctx.recipient).storage.get usdcAdminAt = AD) (hadm : U256.and mask AD ≠ src)
    (hI : (st.get ctx.recipient).storage.get usdcImplAt = impl) (hIc : (st.get impl.toAddress).code = usdcImplCode)
    (hI256 : 256 < impl.toAddress.toNat)
    (h1 : (st.get ctx.recipient).storage.get (Nat.toU256 1) = P)
    (hp : U256.and (Nat.toU256 255) (P / Nat.toU256 0x10000000000000000000000000000000000000000) = 0)
    (hA : (st.get ctx.recipient).storage.get (mapSlot nine src) = SA)
    (hB : (st.get ctx.recipient).storage.get (mapSlot nine dst) = SB) (hSA : SA.toNat < 2 ^ 255) (hSB : SB.toNat < 2 ^ 255)
    (hle : amt.toNat ≤ SA.toNat)
    (hsum : amt.toNat + (if mapSlot nine dst = mapSlot nine src then SA - amt else SB).toNat < 2 ^ 255) :
    Runs ctx st 110000 110000 (Nat.toU256 1).toBytes (moved st ctx.recipient (mapSlot nine src) (mapSlot nine dst) amt) := by
  have hnadm : U256.eqCheck (U256.and mask src) (U256.and mask AD) = 0 := by
    rw [and_mask hsrc]; exact ite_eq_right (Ne.symm hadm)
  have hpre : ¬ ctx.block.rules.isPrecompile impl.toAddress := hu.not_precompile hI256
  have hall : ctx.calldata.sliceD ((Nat.toU256 0).toNat + 0) 68 0 = ctx.calldata := by
    rw [hcd]; exact transferData_all dst amt
  have hchild : Runs (childCtx ctx .delegatecall impl.toAddress (st.get impl.toAddress).code ctx.calldata) st 90000 90000
      (Nat.toU256 1).toBytes (moved st ctx.recipient (mapSlot nine src) (mapSlot nine dst) amt) :=
    usdcImpl_runs (ctx := childCtx ctx .delegatecall impl.toAddress (st.get impl.toAddress).code ctx.calldata) hu hIc hcd hv hs hc
      hsrc hdst hsrc0 hdst0 h1 hp hA hB hSA hSB hle hsum
  refine runs_of_path usdcProxy_traced usdcProxy_ordered (hcode.trans usdcProxyCode_eq ▸ reads_code usdcProxy_length)
    (by have := holds_code hu (hcode.trans usdcProxyCode_eq) usdcProxy_length [0xa9, 0x05, 0x9c, 0xbb] (dst.toBytes ++ amt.toBytes) rfl (.inr (by simp [U256.length_toBytes])) hcd
        rwa [List.length_append, U256.length_toBytes, U256.length_toBytes] at this) hu.toUsual (fun _ => (Nat.toU256 1).toBytes) fun g hg => ?_
  unfold usdcProxyPath startEnv
  change Tree.ok _ _ _ _ _ _ (g - 0)
  refine ok_charge 199 (by decide) (by omega) ?_
  refine ok_read 2299 (by decide) (by omega) ?_
  refine ok_def AD (by evl []; exact hAD) (by decide) ?_
  refine ok_charge 2328 (by decide) (by omega) ?_
  refine ok_def 0 (by evl [hc]; exact hnadm) (by decide) ?_
  refine ok_charge 2334 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl []; decide +kernel) ?_
  refine ok_charge 2399 (by decide) (by omega) ?_
  refine ok_read 4499 (by decide) (by omega) ?_
  refine ok_def impl (by evl []; exact hI) (by decide) ?_
  refine ok_forget (fun ob => ob 76 = impl) rfl (by evl []) fun ob hob => ?_
  have o76 := hob
  refine ok_charge 4557 (by decide) (by omega) ?_
  refine ok_gas 4559 (by decide) (by omega) fun v92 hv92 => ?_
  refine ok_call (.inr rfl) impl 0 0 68 0 (by evl [o76]) (by evl [o76]; decide +kernel) (by evl [o76]; decide +kernel)
    (by evl [o76]; decide +kernel) (by evl [o76]; decide +kernel) (by evl [o76]; exact hall) hd (by rw [hIc]; exact usdcImpl_plain) hpre
    (by rw [hcd]; exact transferData_length dst amt) (by decide) (by exact Nat.lt_of_le_of_lt (Nat.le_of_eq (U256.length_toBytes _)) (by decide +kernel)) (by exact Nat.zero_min _) hchild
    (by evl [o76]; omega) (by decide +kernel) 97159 (by decide) (by omega) (forwards (by omega)) ?_
  refine ok_size 97161 (by decide) (by omega) ?_
  refine ok_charge 97167 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o76]; decide +kernel) ?_
  refine ⟨fun _ => ?_, fun h => absurd (by evl [o76]; decide +kernel) h⟩
  refine ok_charge 97185 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o76]; decide +kernel) ?_
  refine ok_charge 97195 (by decide) (by omega) ?_
  refine ok_forget (fun ob => True) rfl (trivial) fun ob hob => ?_
  refine ok_size 97197 (by decide) (by omega) ?_
  refine ok_charge 97200 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl []; decide +kernel) ?_
  refine ⟨rfl, ?_, by omega⟩
  evl []; decide +kernel

#assert_std_axioms usdc_runs

end Dreggference.Evm.TokenRun
