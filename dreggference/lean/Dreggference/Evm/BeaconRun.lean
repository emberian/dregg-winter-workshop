-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TokenSteps
import Dreggference.Evm.EquityPaths

/-!
# What the beacon of the stock tokens answers

`implementation()`, `paused()` and `isBlocked(address)` of the beacon that every stock token on
Robinhood Chain asks, from the deployed bytes: what each returns, with the accounts as they were.
-/

namespace Dreggference.Evm.TokenRun
open Jaune Dreggference.Evm.Sym Dreggference.Evm.TokenCode Dreggference.Evm.TokenPath
set_option autoImplicit false


theorem written_twice {st : State} {t : Address} {a b x v v' : U256} (hb : x ≠ b) (ha : x ≠ a) :
    (((st.setStorageValue t a v).setStorageValue t b v').get t).storage.get x = (st.get t).storage.get x := by
  rw [get_written, ite_eq_right hb, get_written, ite_eq_right ha]

/-- `implementation()` returns the word at slot 1 where it is an address. -/
theorem beaconImplementation_runs {ctx : CallContext} (hu : Modern ctx.block.rules) (hcode : ctx.code = equityBeaconCode)
    (hcd : ctx.calldata = [0x5c, 0x60, 0xda, 0x1b]) (hv : ctx.value = 0) {st : State} {x : U256} (hx : x.toNat < 2 ^ 160)
    (h1 : (st.get ctx.recipient).storage.get (Nat.toU256 1) = x) : Runs ctx st 3000 3000 x.toBytes st := by
  refine runs_of_path beaconImplementation_traced beaconImplementation_ordered (hcode.trans equityBeaconCode_eq ▸ reads_code equityBeacon_length)
    (holds_code hu (hcode.trans equityBeaconCode_eq) equityBeacon_length [0x5c, 0x60, 0xda, 0x1b] [] rfl (.inl rfl) hcd) hu.toUsual (fun _ => []) fun g hg => ?_
  unfold beaconImplementationPath startEnv
  paid
  refine ok_cond rfl (by evl [hv]; rfl) ?_
  paid; paid
  refine ok_def x (by evl [h1]) (by decide) ?_
  paid
  refine ok_def mask (by evl []; exact mask_eq) (by decide) ?_
  paid
  refine ok_def mask (by evl []; exact mask_eq) (by decide) ?_
  paid
  refine ok_def x (by evl []; rw [and_mask hx, mask_and hx]) (by decide) ?_
  paid
  refine ⟨rfl, ?_, by omega⟩
  evl []
  exact word_take x

/-- `paused()` returns 0 where the word at slot 1 is an address and no more. -/
theorem beaconPaused_runs {ctx : CallContext} (hu : Modern ctx.block.rules) (hcode : ctx.code = equityBeaconCode)
    (hcd : ctx.calldata = [0x5c, 0x97, 0x5a, 0xbb]) (hv : ctx.value = 0) {st : State} {x : U256} (hx : x.toNat < 2 ^ 160)
    (h1 : (st.get ctx.recipient).storage.get (Nat.toU256 1) = x) : Runs ctx st 3000 3000 (0 : U256).toBytes st := by
  have hdiv : x / (Nat.toU256 1 <<< (Nat.toU256 160).toNat) = 0 := by
    have h2 : (Nat.toU256 1 <<< (Nat.toU256 160).toNat).toNat = 2 ^ 160 := by decide +kernel
    apply U256.toNat_inj
    rw [U256.toNat_div (fun h => by rw [h] at h2; cases h2), h2, Nat.div_eq_of_lt hx]; rfl
  refine runs_of_path beaconPaused_traced beaconPaused_ordered (hcode.trans equityBeaconCode_eq ▸ reads_code equityBeacon_length)
    (holds_code hu (hcode.trans equityBeaconCode_eq) equityBeacon_length [0x5c, 0x97, 0x5a, 0xbb] [] rfl (.inl rfl) hcd) hu.toUsual (fun _ => []) fun g hg => ?_
  unfold beaconPausedPath startEnv
  paid
  refine ok_cond rfl (by evl [hv]; rfl) ?_
  paid; paid
  refine ok_def x (by evl [h1]) (by decide) ?_
  paid
  refine ok_def 0 (by evl []; exact hdiv) (by decide) ?_
  paid
  refine ok_def 1 (by evl []; decide +kernel) (by decide) ?_
  paid
  refine ⟨rfl, ?_, by omega⟩
  evl []
  rw [iszero_one]
  exact word_take 0

/-- `isBlocked(a)` returns 0 where the word of `a` in the mapping at slot 2 is 0. -/
theorem beaconBlocked_runs {ctx : CallContext} (hu : Modern ctx.block.rules) (hcode : ctx.code = equityBeaconCode)
    {a : U256} (ha : a.toNat < 2 ^ 160) (hcd : ctx.calldata = [0xfb, 0xac, 0x39, 0x51] ++ a.toBytes) (hv : ctx.value = 0) {st : State}
    (h1 : (st.get ctx.recipient).storage.get (mapSlot (Nat.toU256 2) a) = 0) : Runs ctx st 3000 3000 (0 : U256).toBytes st := by
  have harg : Bytes.toU256 (ctx.calldata.sliceD ((Nat.toU256 0).toNat + 4) 32 0) = a := by
    rw [hcd, toU256_zero_toNat]
    simpa using arg_slice [0xfb, 0xac, 0x39, 0x51] [] a rfl
  refine runs_of_path beaconBlocked_traced beaconBlocked_ordered (hcode.trans equityBeaconCode_eq ▸ reads_code equityBeacon_length)
    (by have := holds_code hu (hcode.trans equityBeaconCode_eq) equityBeacon_length [0xfb, 0xac, 0x39, 0x51] a.toBytes rfl (.inr (by rw [U256.length_toBytes]; decide)) hcd
        rwa [U256.length_toBytes] at this) hu.toUsual (fun _ => []) fun g hg => ?_
  unfold beaconBlockedPath startEnv
  paid
  refine ok_cond rfl (by evl [hv]; rfl) ?_
  paid
  refine ok_def 1 (by evl []; decide +kernel) (by decide) ?_
  paid
  refine ok_cond rfl (by evl []; rfl) ?_
  paid
  refine ok_def mask (by evl []; exact mask_eq) (by decide) ?_
  paid
  refine ok_def 1 (by evl [harg]; rw [mask_and ha]; exact ite_eq_left rfl) (by decide) ?_
  paid
  refine ok_cond rfl (by evl []; rfl) ?_
  paid
  refine ok_def (mapSlot (Nat.toU256 2) a) (by evl [harg]; rfl) (by decide) ?_
  paid
  refine ok_def 0 (by evl [h1]) (by decide) ?_
  paid
  refine ok_def 1 (by evl []; decide +kernel) (by decide) ?_
  paid
  refine ⟨rfl, ?_, by omega⟩
  evl []
  rw [iszero_one]
  exact word_take 0

end Dreggference.Evm.TokenRun
