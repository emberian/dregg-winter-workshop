-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.EquityImplRun

/-!
# A transfer of a stock token on Robinhood Chain, from the deployed bytes

`equity_runs`: the 283 bytes every stock token there has ask the beacon for the implementation and
delegate to it.
-/

namespace Dreggference.Evm.TokenRun
open Jaune Dreggference.Evm.Sym Dreggference.Evm.TokenCode Dreggference.Evm.TokenPath
set_option autoImplicit false


theorem equityImpl_plain : getDelegatedCodeAddress equityImplCode = none := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- **A stock token's `transfer`, through its proxy**: the beacon names an account with the bytes of
`equityImpl_runs`, whose conditions hold on the token's storage. -/
theorem equity_runs {ctx : CallContext} (hu : Modern ctx.block.rules) (hcode : ctx.code = equityProxyCode)
    {src dst amt : U256} (hcd : ctx.calldata = transferData dst amt) (hv : ctx.value = 0) (hs : ctx.isStatic = false)
    (hd : 2 ≤ ctx.depthLeft) (hc : ctx.caller.toU256 = src) (hsrc : src.toNat < 2 ^ 160) (hdst : dst.toNat < 2 ^ 160)
    (hsrc0 : src ≠ 0) (hdst0 : dst ≠ 0) {st : State} (hb : BeaconOpen st src dst) {impl P SA SB : U256}
    (hI : (st.get beaconWord.toAddress).storage.get (Nat.toU256 1) = impl) (hIc : (st.get impl.toAddress).code = equityImplCode)
    (hI256 : 256 < impl.toAddress.toNat)
    (hP : (st.get ctx.recipient).storage.get pausedAt = P) (hP0 : U256.and (Nat.toU256 255) P = 0)
    (h00 : (st.get ctx.recipient).storage.get multiplierAt = 0) (h01 : (st.get ctx.recipient).storage.get nextMultiplierAt = 0)
    (h02 : (st.get ctx.recipient).storage.get multiplierTimeAt = 0)
    (hA : (st.get ctx.recipient).storage.get (mapSlot balancesAt src) = SA)
    (hB : (st.get ctx.recipient).storage.get (mapSlot balancesAt dst) = SB)
    (hA0 : multiplierAt ≠ mapSlot balancesAt src) (hA1 : nextMultiplierAt ≠ mapSlot balancesAt src)
    (hA2 : multiplierTimeAt ≠ mapSlot balancesAt src) (hB0 : multiplierAt ≠ mapSlot balancesAt dst)
    (hB1 : nextMultiplierAt ≠ mapSlot balancesAt dst) (hB2 : multiplierTimeAt ≠ mapSlot balancesAt dst)
    (hle : amt.toNat ≤ SA.toNat) (hbig : amt.toNat * 10 ^ 18 < 2 ^ 256 - 1) :
    Runs ctx st 140000 140000 (Nat.toU256 1).toBytes
      (moved st ctx.recipient (mapSlot balancesAt src) (mapSlot balancesAt dst) amt) := by
  have himpl : impl.toNat < 2 ^ 160 := by rw [← hI]; exact hb.impl
  have hd0 : ctx.depthLeft ≠ 0 := by omega
  have hpre0 : ¬ ctx.block.rules.isPrecompile beaconWord.toAddress := hu.not_precompile (by decide +kernel)
  have hpre : ¬ ctx.block.rules.isPrecompile impl.toAddress := hu.not_precompile hI256
  have hall : ctx.calldata.sliceD ((Nat.toU256 0).toNat + 0) 68 0 = ctx.calldata := by
    rw [hcd]; exact transferData_all dst amt
  have hasked : Runs (childCtx ctx .staticcall beaconWord.toAddress (st.get beaconWord.toAddress).code [0x5c, 0x60, 0xda, 0x1b]) st
      3000 3000 impl.toBytes st :=
    beaconImplementation_runs (ctx := childCtx ctx .staticcall beaconWord.toAddress (st.get beaconWord.toAddress).code _) hu hb.code rfl rfl himpl hI
  have hchild : Runs (childCtx ctx .delegatecall impl.toAddress (st.get impl.toAddress).code ctx.calldata) st 120000 120000
      (Nat.toU256 1).toBytes (moved st ctx.recipient (mapSlot balancesAt src) (mapSlot balancesAt dst) amt) :=
    equityImpl_runs (ctx := childCtx ctx .delegatecall impl.toAddress (st.get impl.toAddress).code ctx.calldata) hu hIc hcd hv hs
      (by show ctx.depthLeft - 1 ≠ 0; omega) hc hsrc hdst hsrc0 hdst0 hb hP hP0 h00 h01 h02 hA hB hA0 hA1 hA2 hB0 hB1 hB2 hle hbig
  refine runs_of_path equityProxy_traced equityProxy_ordered (hcode.trans equityProxyCode_eq ▸ reads_code equityProxy_length)
    (by have := holds_code hu (hcode.trans equityProxyCode_eq) equityProxy_length [0xa9, 0x05, 0x9c, 0xbb] (dst.toBytes ++ amt.toBytes) rfl (.inr (by simp [U256.length_toBytes])) hcd
        rwa [List.length_append, U256.length_toBytes, U256.length_toBytes] at this) hu.toUsual (fun i => if i = 41 then impl.toBytes else (Nat.toU256 1).toBytes)
    fun g hg => ?_
  unfold equityProxyPath startEnv
  change Tree.ok _ _ _ _ _ _ (g - 0)
  refine ok_charge 71 (by decide) (by omega) ?_
  refine ok_def mask (by evl []; decide +kernel) (by decide) ?_
  refine ok_charge 140 (by decide) (by omega) ?_
  refine ok_gas 142 (by decide) (by omega) fun v40 hv40 => ?_
  refine ok_call (.inl rfl) beaconWord 128 128 4 32 (by evl []; decide +kernel) (by evl []; decide +kernel) (by evl []; decide +kernel)
    (by evl []; decide +kernel) (by evl []; decide +kernel) (by evl []; decide +kernel) hd0 (by rw [hb.code]; exact beacon_plain) hpre0
    (by decide) (by decide) (by exact Nat.lt_of_le_of_lt (Nat.le_of_eq (U256.length_toBytes _)) (by decide +kernel)) (by exact congrArg (min 32) (U256.length_toBytes _)) hasked (by evl []; omega)
    (by decide +kernel) 5742 (by decide) (by omega) (forwards (by omega)) ?_
  refine ok_charge 5751 (by decide) (by omega) ?_
  refine ok_def 1 (by evl []; decide +kernel) (by decide) ?_
  refine ok_charge 5754 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl []; decide +kernel) ?_
  refine ok_charge 5779 (by decide) (by omega) ?_
  refine ok_forget (fun ob => True) rfl (trivial) fun ob hob => ?_
  refine ok_size 5781 (by decide) (by omega) ?_
  refine ok_charge 5799 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 32) (by evl []; decide +kernel) (by decide) ?_
  refine ok_charge 5860 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 32) (by evl []; decide +kernel) (by decide) ?_
  refine ok_charge 5866 (by decide) (by omega) ?_
  refine ok_def 1 (by evl []; decide +kernel) (by decide) ?_
  refine ok_charge 5869 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl []; decide +kernel) ?_
  refine ok_charge 5886 (by decide) (by omega) ?_
  refine ok_forget (fun ob => True) rfl (trivial) fun ob hob => ?_
  refine ok_def impl (by evl []; rw [show (impl.toBytes.sliceD 0 32 0) = impl.toBytes from slice_all impl]; exact U256.toU256_toBytes impl) (by decide) ?_
  refine ok_charge 5901 (by decide) (by omega) ?_
  refine ok_def mask (by evl []; decide +kernel) (by decide) ?_
  refine ok_charge 5913 (by decide) (by omega) ?_
  refine ok_def 1 (by evl []; rw [mask_and himpl]; exact ite_eq_left rfl) (by decide) ?_
  refine ok_charge 5916 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl []; decide +kernel) ?_
  refine ok_charge 6006 (by decide) (by omega) ?_
  refine ok_gas 6008 (by decide) (by omega) fun v124 hv124 => ?_
  refine ok_call (.inr rfl) impl 0 0 68 0 (by evl []) (by evl []; decide +kernel) (by evl []; decide +kernel)
    (by evl []; decide +kernel) (by evl []; decide +kernel) (by evl []; exact hall) hd0 (by rw [hIc]; exact equityImpl_plain) hpre
    (by rw [hcd]; exact transferData_length dst amt) (by decide) (by exact Nat.lt_of_le_of_lt (Nat.le_of_eq (U256.length_toBytes _)) (by decide +kernel)) (by exact Nat.zero_min _) hchild
    (by evl []; omega) (by decide +kernel) 128608 (by decide) (by omega) (forwards (by omega)) ?_
  refine ok_forget (fun ob => ob 125 = 1) rfl (by evl []) fun ob hob => ?_
  have o125 := hob
  refine ok_size 128610 (by decide) (by omega) ?_
  refine ok_charge 128614 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o125]; decide +kernel) ?_
  refine ⟨fun _ => ?_, fun h => absurd (by evl [o125]; decide +kernel) h⟩
  refine ok_charge 128632 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o125]; decide +kernel) ?_
  refine ok_charge 128642 (by decide) (by omega) ?_
  refine ok_size 128644 (by decide) (by omega) ?_
  refine ok_charge 128646 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o125]; decide +kernel) ?_
  refine ⟨rfl, ?_, by omega⟩
  evl []; decide +kernel

#assert_std_axioms equity_runs

end Dreggference.Evm.TokenRun
