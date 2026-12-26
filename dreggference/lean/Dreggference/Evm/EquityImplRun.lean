-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BeaconRun
import Dreggference.Evm.EquityImplPath

/-!
# A transfer of a stock token on Robinhood Chain, in the implementation

`equityImpl_runs`: `transfer` of the implementation all stock tokens share, run in the storage of the
token that calls it. It asks the token's beacon whether the tokens are paused and whether either party
is blocked (`BeaconRun`), moves the balances, and logs the shares the amount is by the token's multiplier.
-/

namespace Dreggference.Evm.TokenRun
open Jaune Dreggference.Evm.Sym Dreggference.Evm.TokenCode Dreggference.Evm.TokenPath
set_option autoImplicit false

theorem beacon_plain : getDelegatedCodeAddress equityBeaconCode = none := by decide +kernel

/-- What the beacon has to say for a transfer between `src` and `dst` to go through. -/
structure BeaconOpen (st : State) (src dst : U256) : Prop where
  code : (st.get beaconWord.toAddress).code = equityBeaconCode
  /-- The implementation's address alone at slot 1: the pause bit above it is clear. -/
  impl : ((st.get beaconWord.toAddress).storage.get (Nat.toU256 1)).toNat < 2 ^ 160
  src : (st.get beaconWord.toAddress).storage.get (mapSlot (Nat.toU256 2) src) = 0
  dst : (st.get beaconWord.toAddress).storage.get (mapSlot (Nat.toU256 2) dst) = 0

set_option maxHeartbeats 8000000 in
/-- **A stock token's `transfer` succeeds** when neither the token nor the beacon is paused, neither
party is blocked or the zero address, the sender has the amount, no multiplier was ever set, and the
amount times `10 ^ 18` is below `2 ^ 256 - 1`. -/
theorem equityImpl_runs {ctx : CallContext} (hu : Modern ctx.block.rules) (hcode : ctx.code = equityImplCode)
    {src dst amt : U256} (hcd : ctx.calldata = transferData dst amt) (hv : ctx.value = 0) (hs : ctx.isStatic = false)
    (hd : ctx.depthLeft ≠ 0) (hc : ctx.caller.toU256 = src) (hsrc : src.toNat < 2 ^ 160) (hdst : dst.toNat < 2 ^ 160)
    (hsrc0 : src ≠ 0) (hdst0 : dst ≠ 0) {st : State} (hb : BeaconOpen st src dst) {P SA SB : U256}
    (hP : (st.get ctx.recipient).storage.get pausedAt = P) (hP0 : U256.and (Nat.toU256 255) P = 0)
    (h00 : (st.get ctx.recipient).storage.get multiplierAt = 0) (h01 : (st.get ctx.recipient).storage.get nextMultiplierAt = 0)
    (h02 : (st.get ctx.recipient).storage.get multiplierTimeAt = 0)
    (hA : (st.get ctx.recipient).storage.get (mapSlot balancesAt src) = SA)
    (hB : (st.get ctx.recipient).storage.get (mapSlot balancesAt dst) = SB)
    (hA0 : multiplierAt ≠ mapSlot balancesAt src) (hA1 : nextMultiplierAt ≠ mapSlot balancesAt src)
    (hA2 : multiplierTimeAt ≠ mapSlot balancesAt src) (hB0 : multiplierAt ≠ mapSlot balancesAt dst)
    (hB1 : nextMultiplierAt ≠ mapSlot balancesAt dst) (hB2 : multiplierTimeAt ≠ mapSlot balancesAt dst)
    (hle : amt.toNat ≤ SA.toNat) (hbig : amt.toNat * 10 ^ 18 < 2 ^ 256 - 1) :
    Runs ctx st 120000 120000 (Nat.toU256 1).toBytes
      (moved st ctx.recipient (mapSlot balancesAt src) (mapSlot balancesAt dst) amt) := by
  have harg := data_dst dst amt
  have hamt := data_amt dst amt
  rw [← hcd] at harg hamt
  obtain ⟨hbc, hb1, hbs, hbd⟩ := hb
  generalize hT : (if mapSlot balancesAt dst = mapSlot balancesAt src then SA - amt else SB) = T
  have hmoved : moved st ctx.recipient (mapSlot balancesAt src) (mapSlot balancesAt dst) amt =
      (st.setStorageValue ctx.recipient (mapSlot balancesAt src) (SA - amt)).setStorageValue ctx.recipient
        (mapSlot balancesAt dst) (amt + T) := by
    unfold moved; rw [hA, hB, hT]
  rw [hmoved]
  have hmod : U256.mulmod amt (Nat.toU256 0xde0b6b3a7640000)
      (Nat.toU256 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) = Nat.toU256 0xde0b6b3a7640000 * amt := by
    have hk : (Nat.toU256 0xde0b6b3a7640000).toNat = 10 ^ 18 := by decide +kernel
    have hm : (Nat.toU256 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff).toNat = 2 ^ 256 - 1 := by decide +kernel
    apply U256.toNat_inj
    rw [U256.toNat_mulmod (fun h => by rw [h] at hm; cases hm), U256.toNat_mul, hk, hm, Nat.mod_eq_of_lt hbig,
      Nat.mul_comm, Nat.lowBits, Nat.mod_eq_of_lt (by omega)]
  have hpre : ¬ ctx.block.rules.isPrecompile beaconWord.toAddress := hu.not_precompile (by decide +kernel)
  have hchild : ∀ input : Bytes, ∀ out : Bytes,
      (∀ c : CallContext, Modern c.block.rules → c.code = equityBeaconCode → c.calldata = input → c.value = 0 →
        c.recipient = beaconWord.toAddress → Runs c st 3000 3000 out st) →
      Runs (childCtx ctx .staticcall beaconWord.toAddress (st.get beaconWord.toAddress).code input) st 3000 3000 out st :=
    fun input out h => h _ hu hbc rfl rfl rfl
  have hpaused := hchild [0x5c, 0x97, 0x5a, 0xbb] _ fun c h1 h2 h3 h4 h5 => beaconPaused_runs h1 h2 h3 h4 hb1 (by rw [h5])
  have hblockedDst := hchild ([0xfb, 0xac, 0x39, 0x51] ++ dst.toBytes) _ fun c h1 h2 h3 h4 h5 =>
    beaconBlocked_runs h1 h2 hdst h3 h4 (by rw [h5]; exact hbd)
  have hblockedSrc := hchild ([0xfb, 0xac, 0x39, 0x51] ++ src.toBytes) _ fun c h1 h2 h3 h4 h5 =>
    beaconBlocked_runs h1 h2 hsrc h3 h4 (by rw [h5]; exact hbs)
  refine runs_of_path equityImpl_traced equityImpl_ordered (hcode.trans equityImplCode_eq ▸ reads_code equityImpl_length)
    (by have := holds_code hu (hcode.trans equityImplCode_eq) equityImpl_length [0xa9, 0x05, 0x9c, 0xbb] (dst.toBytes ++ amt.toBytes) rfl
          (.inr (by simp [U256.length_toBytes])) hcd
        rwa [List.length_append, U256.length_toBytes, U256.length_toBytes] at this) hu.toUsual (fun _ => (0 : U256).toBytes) fun g hg => ?_
  unfold equityImplPath startEnv
  change Tree.ok _ _ _ _ _ _ (g - 0)
  refine ok_charge 29 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [hv]; rfl) ?_
  refine ok_charge 253 (by decide) (by omega) ?_
  refine ok_def 1 (by evl []; decide +kernel) (by decide) ?_
  refine ok_charge 256 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl []; decide +kernel) ?_
  refine ok_charge 306 (by decide) (by omega) ?_
  refine ok_def mask (by evl []; decide +kernel) (by decide) ?_
  refine ok_charge 318 (by decide) (by omega) ?_
  refine ok_def 1 (by evl [harg]; rw [mask_and hdst]; exact ite_eq_left rfl) (by decide) ?_
  refine ok_forget (fun ob => ob 84 = 1) rfl (by evl []) fun ob hob => ?_
  have o84 := hob
  refine ok_charge 321 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o84]; decide +kernel) ?_
  refine ok_charge 449 (by decide) (by omega) ?_
  refine ok_read 2549 (by decide) (by omega) ?_
  refine ok_def P (by evl [o84]; exact hP) (by decide) ?_
  refine ok_charge 2601 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o84]; rw [hP0]; rfl) ?_
  refine ok_charge 2631 (by decide) (by omega) ?_
  refine ok_def mask (by evl [o84]; decide +kernel) (by decide) ?_
  refine ok_charge 2700 (by decide) (by omega) ?_
  refine ok_forget (fun ob => ob 151 = mask) rfl (by evl [o84]) fun ob hob => ?_
  have o151 := hob
  refine ok_gas 2702 (by decide) (by omega) fun v173 hv173 => ?_
  refine ok_call (.inl rfl) beaconWord 128 128 4 32 (by evl [o151]; decide +kernel) (by evl [o151]; decide +kernel) (by evl [o151]; decide +kernel)
    (by evl [o151]; decide +kernel) (by evl [o151]; decide +kernel) (by evl [o151]; decide +kernel) hd (by rw [hbc]; exact beacon_plain) hpre
    (by decide) (by decide) (by exact Nat.lt_of_le_of_lt (Nat.le_of_eq (U256.length_toBytes _)) (by decide +kernel)) (by exact congrArg (min 32) (U256.length_toBytes _)) hpaused (by evl [o151]; omega)
    (by decide +kernel) 8302 (by decide) (by omega) (forwards (by omega)) ?_
  refine ok_charge 8311 (by decide) (by omega) ?_
  refine ok_def 1 (by evl [o151]; decide +kernel) (by decide) ?_
  refine ok_charge 8314 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o151]; decide +kernel) ?_
  refine ok_charge 8339 (by decide) (by omega) ?_
  refine ok_size 8341 (by decide) (by omega) ?_
  refine ok_charge 8359 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 32) (by evl [o151]; decide +kernel) (by decide) ?_
  refine ok_forget (fun ob => ob 187 = (Nat.toU256 32) ∧ ob 193 = (Nat.toU256 32)) rfl (⟨by evl [o151], by evl [o151]⟩) fun ob hob => ?_
  obtain ⟨o187, o193⟩ := hob
  refine ok_charge 8420 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 32) (by evl [o187, o193]; decide +kernel) (by decide) ?_
  refine ok_charge 8426 (by decide) (by omega) ?_
  refine ok_def 1 (by evl [o187, o193]; decide +kernel) (by decide) ?_
  refine ok_charge 8429 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o187, o193]; decide +kernel) ?_
  refine ok_charge 8446 (by decide) (by omega) ?_
  refine ok_def 0 (by evl [o187, o193]; decide +kernel) (by decide) ?_
  refine ok_charge 8455 (by decide) (by omega) ?_
  refine ok_def 0 (by evl [o187, o193]; decide +kernel) (by decide) ?_
  refine ok_forget (fun ob => ob 193 = (Nat.toU256 32) ∧ ob 220 = 0 ∧ ob 223 = 0) rfl (⟨by evl [o187, o193], by evl [o187, o193], by evl [o187, o193]⟩) fun ob hob => ?_
  obtain ⟨o193, o220, o223⟩ := hob
  refine ok_charge 8464 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o193, o220, o223]; decide +kernel) ?_
  refine ok_charge 8521 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o193, o220, o223]; decide +kernel) ?_
  refine ok_charge 8550 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o193, o220, o223]; decide +kernel) ?_
  refine ok_charge 8571 (by decide) (by omega) ?_
  refine ok_def mask (by evl [o193, o220, o223]; decide +kernel) (by decide) ?_
  refine ok_charge 8589 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 164) (by evl [o193, o220, o223]; decide +kernel) (by decide) ?_
  refine ok_forget (fun ob => ob 193 = (Nat.toU256 32) ∧ ob 257 = mask ∧ ob 263 = (Nat.toU256 164)) rfl (⟨by evl [o193, o220, o223], by evl [o193, o220, o223], by evl [o193, o220, o223]⟩) fun ob hob => ?_
  obtain ⟨o193, o257, o263⟩ := hob
  refine ok_cond rfl (by evl [o193, o257, o263]; decide +kernel) ?_
  refine ok_charge 8628 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 196) (by evl [o193, o257, o263]; decide +kernel) (by decide) ?_
  refine ok_charge 8646 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 36) (by evl [o193, o257, o263]; decide +kernel) (by decide) ?_
  refine ok_charge 8652 (by decide) (by omega) ?_
  refine ok_gas 8654 (by decide) (by omega) fun v284 hv284 => ?_
  refine ok_cond rfl (by evl [o193, o257, o263]; decide +kernel) ?_
  refine ok_cond rfl (by evl [o193, o257, o263]; decide +kernel) ?_
  refine ok_cond rfl (by evl [o193, o257, o263]; decide +kernel) ?_
  refine ok_forget (fun ob => ob 193 = (Nat.toU256 32) ∧ ob 257 = mask ∧ ob 284 = v284) rfl (⟨by evl [o193, o257, o263], by evl [o193, o257, o263], by evl [o193, o257, o263]⟩) fun ob hob => ?_
  obtain ⟨o193, o257, o284⟩ := hob
  refine ok_call (.inl rfl) beaconWord 160 160 36 32 (by evl [o193, o257, o284]; decide +kernel) (by evl [o193, o257, o284]; decide +kernel) (by evl [o193, o257, o284]; decide +kernel)
    (by evl [o193, o257, o284]; decide +kernel) (by evl [o193, o257, o284]; decide +kernel) (by evl [o193, o257, o284, harg]; rw [mask_and hdst]; exact congrArg (· ++ dst.toBytes) (show _ = [0xfb, 0xac, 0x39, 0x51] by decide +kernel)) hd (by rw [hbc]; exact beacon_plain) hpre
    (by simp [U256.length_toBytes]) (by decide) (by exact Nat.lt_of_le_of_lt (Nat.le_of_eq (U256.length_toBytes _)) (by decide +kernel)) (by exact congrArg (min 32) (U256.length_toBytes _)) hblockedDst (by evl [o193, o257, o284]; omega)
    (by decide +kernel) 14254 (by decide) (by omega) (forwards (by omega)) ?_
  refine ok_charge 14263 (by decide) (by omega) ?_
  refine ok_def 1 (by evl [o193, o257, o284]; decide +kernel) (by decide) ?_
  refine ok_charge 14266 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o193, o257, o284]; decide +kernel) ?_
  refine ok_charge 14291 (by decide) (by omega) ?_
  refine ok_size 14293 (by decide) (by omega) ?_
  refine ok_charge 14311 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 32) (by evl [o193, o257, o284]; decide +kernel) (by decide) ?_
  refine ok_charge 14317 (by decide) (by omega) ?_
  refine ok_forget (fun ob => ob 193 = (Nat.toU256 32) ∧ ob 298 = (Nat.toU256 32) ∧ ob 304 = (Nat.toU256 32)) rfl (⟨by evl [o193, o257, o284], by evl [o193, o257, o284], by evl [o193, o257, o284]⟩) fun ob hob => ?_
  obtain ⟨o193, o298, o304⟩ := hob
  refine ok_def (Nat.toU256 192) (by evl [o193, o298, o304]; decide +kernel) (by decide) ?_
  refine ok_charge 14334 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 192) (by evl [o193, o298, o304]; decide +kernel) (by decide) ?_
  refine ok_charge 14372 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 32) (by evl [o193, o298, o304]; decide +kernel) (by decide) ?_
  refine ok_charge 14378 (by decide) (by omega) ?_
  refine ok_def 1 (by evl [o193, o298, o304]; decide +kernel) (by decide) ?_
  refine ok_charge 14381 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o193, o298, o304]; decide +kernel) ?_
  refine ok_charge 14395 (by decide) (by omega) ?_
  refine ok_forget (fun ob => ob 193 = (Nat.toU256 32) ∧ ob 306 = (Nat.toU256 192)) rfl (⟨by evl [o193, o298, o304], by evl [o193, o298, o304]⟩) fun ob hob => ?_
  obtain ⟨o193, o306⟩ := hob
  refine ok_cond rfl (by evl [o193, o306]; decide +kernel) ?_
  refine ok_charge 14398 (by decide) (by omega) ?_
  refine ok_def 0 (by evl [o193, o306]; decide +kernel) (by decide) ?_
  refine ok_charge 14407 (by decide) (by omega) ?_
  refine ok_def 0 (by evl [o193, o306]; decide +kernel) (by decide) ?_
  refine ok_charge 14416 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o193, o306]; decide +kernel) ?_
  refine ok_charge 14454 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o193, o306]; decide +kernel) ?_
  refine ok_charge 14485 (by decide) (by omega) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192)) rfl (by evl [o193, o306]) fun ob hob => ?_
  have o306 := hob
  refine ok_cond rfl (by evl [o306]; decide +kernel) ?_
  refine ok_charge 14503 (by decide) (by omega) ?_
  refine ok_def mask (by evl [o306]; decide +kernel) (by decide) ?_
  refine ok_charge 14521 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306]; decide +kernel) ?_
  refine ok_charge 14566 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 36) (by evl [o306]; decide +kernel) (by decide) ?_
  refine ok_charge 14572 (by decide) (by omega) ?_
  refine ok_gas 14574 (by decide) (by omega) fun v386 hv386 => ?_
  refine ok_cond rfl (by evl [o306]; decide +kernel) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192) ∧ ob 363 = mask ∧ ob 383 = (Nat.toU256 36) ∧ ob 386 = v386) rfl (⟨by evl [o306], by evl [o306], by evl [o306], by evl [o306]⟩) fun ob hob => ?_
  obtain ⟨o306, o363, o383, o386⟩ := hob
  refine ok_cond rfl (by evl [o306, o363, o383, o386]; decide +kernel) ?_
  refine ok_cond rfl (by evl [o306, o363, o383, o386]; decide +kernel) ?_
  refine ok_call (.inl rfl) beaconWord 192 192 36 32 (by evl [o306, o363, o383, o386]; decide +kernel) (by evl [o306, o363, o383, o386]; decide +kernel) (by evl [o306, o363, o383, o386]; decide +kernel)
    (by evl [o306, o363, o383, o386]; decide +kernel) (by evl [o306, o363, o383, o386]; decide +kernel) (by evl [o306, o363, o383, o386, hc]; rw [and_mask hsrc]; exact congrArg (· ++ src.toBytes) (show _ = [0xfb, 0xac, 0x39, 0x51] by decide +kernel)) hd (by rw [hbc]; exact beacon_plain) hpre
    (by simp [U256.length_toBytes]) (by decide) (by exact Nat.lt_of_le_of_lt (Nat.le_of_eq (U256.length_toBytes _)) (by decide +kernel)) (by exact congrArg (min 32) (U256.length_toBytes _)) hblockedSrc (by evl [o306, o363, o383, o386]; omega)
    (by decide +kernel) 20174 (by decide) (by omega) (forwards (by omega)) ?_
  refine ok_charge 20183 (by decide) (by omega) ?_
  refine ok_def 1 (by evl [o306, o363, o383, o386]; decide +kernel) (by decide) ?_
  refine ok_charge 20186 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o363, o383, o386]; decide +kernel) ?_
  refine ok_charge 20211 (by decide) (by omega) ?_
  refine ok_size 20213 (by decide) (by omega) ?_
  refine ok_charge 20231 (by decide) (by omega) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192) ∧ ob 400 = (Nat.toU256 32)) rfl (⟨by evl [o306, o363, o383, o386], by evl [o306, o363, o383, o386]⟩) fun ob hob => ?_
  obtain ⟨o306, o400⟩ := hob
  refine ok_def (Nat.toU256 32) (by evl [o306, o400]; decide +kernel) (by decide) ?_
  refine ok_charge 20292 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 32) (by evl [o306, o400]; decide +kernel) (by decide) ?_
  refine ok_charge 20298 (by decide) (by omega) ?_
  refine ok_def 1 (by evl [o306, o400]; decide +kernel) (by decide) ?_
  refine ok_charge 20301 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o400]; decide +kernel) ?_
  refine ok_charge 20315 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o400]; decide +kernel) ?_
  refine ok_charge 20318 (by decide) (by omega) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192) ∧ ob 406 = (Nat.toU256 32)) rfl (⟨by evl [o306, o400], by evl [o306, o400]⟩) fun ob hob => ?_
  obtain ⟨o306, o406⟩ := hob
  refine ok_def 0 (by evl [o306, o406]; decide +kernel) (by decide) ?_
  refine ok_charge 20327 (by decide) (by omega) ?_
  refine ok_def 0 (by evl [o306, o406]; decide +kernel) (by decide) ?_
  refine ok_charge 20336 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406]; decide +kernel) ?_
  refine ok_charge 20374 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406]; decide +kernel) ?_
  refine ok_charge 20449 (by decide) (by omega) ?_
  refine ok_def mask (by evl [o306, o406]; decide +kernel) (by decide) ?_
  refine ok_charge 20458 (by decide) (by omega) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192) ∧ ob 406 = (Nat.toU256 32) ∧ ob 472 = mask) rfl (⟨by evl [o306, o406], by evl [o306, o406], by evl [o306, o406]⟩) fun ob hob => ?_
  obtain ⟨o306, o406, o472⟩ := hob
  refine ok_cond rfl (by evl [o306, o406, o472, hc]; rw [mask_and hsrc]; exact decide_eq_true hsrc0) ?_
  refine ok_charge 20484 (by decide) (by omega) ?_
  refine ok_def mask (by evl [o306, o406, o472]; decide +kernel) (by decide) ?_
  refine ok_charge 20493 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406, o472, harg]; rw [mask_and hdst]; exact decide_eq_true hdst0) ?_
  refine ok_charge 20599 (by decide) (by omega) ?_
  refine ok_def mask (by evl [o306, o406, o472]; decide +kernel) (by decide) ?_
  refine ok_charge 20608 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406, o472, hc]; rw [mask_and hsrc]; exact decide_eq_true hsrc0) ?_
  refine ok_charge 20634 (by decide) (by omega) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192) ∧ ob 406 = (Nat.toU256 32)) rfl (⟨by evl [o306, o406, o472], by evl [o306, o406, o472]⟩) fun ob hob => ?_
  obtain ⟨o306, o406⟩ := hob
  refine ok_def mask (by evl [o306, o406]; decide +kernel) (by decide) ?_
  refine ok_charge 20711 (by decide) (by omega) ?_
  refine ok_def (mapSlot balancesAt src) (by evl [o306, o406, hc]; rw [mask_and hsrc]; rfl) (by decide) ?_
  refine ok_sload SA (by evl [o306, o406]; exact hA) 22811 (by decide) (by omega) ?_
  refine ok_charge 22823 (by decide) (by omega) ?_
  refine ok_def 1 (by evl [o306, o406, hamt]; rw [lt_zero hle]; decide +kernel) (by decide) ?_
  refine ok_charge 22826 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406]; decide +kernel) ?_
  refine ok_charge 22852 (by decide) (by omega) ?_
  refine ok_def mask (by evl [o306, o406]; decide +kernel) (by decide) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192) ∧ ob 406 = (Nat.toU256 32) ∧ ob 541 = SA ∧ ob 553 = mask) rfl (⟨by evl [o306, o406], by evl [o306, o406], by evl [o306, o406], by evl [o306, o406]⟩) fun ob hob => ?_
  obtain ⟨o306, o406, o541, o553⟩ := hob
  refine ok_charge 22929 (by decide) (by omega) ?_
  refine ok_def (mapSlot balancesAt src) (by evl [o306, o406, o541, o553, hc]; rw [mask_and hsrc]; rfl) (by decide) ?_
  refine ok_charge 22944 (by decide) (by omega) ?_
  refine ok_write (mapSlot balancesAt src) (SA - amt) (by evl [o306, o406, o541, o553]) (by evl [o306, o406, o541, o553, hamt]) 45044 (by decide) (by omega) hs ?_
  refine ok_charge 45060 (by decide) (by omega) ?_
  refine ok_def mask (by evl [o306, o406, o541, o553]; decide +kernel) (by decide) ?_
  refine ok_charge 45069 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406, o541, o553, harg]; rw [mask_and hdst]; exact decide_eq_true hdst0) ?_
  refine ok_charge 45095 (by decide) (by omega) ?_
  refine ok_def mask (by evl [o306, o406, o541, o553]; decide +kernel) (by decide) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192) ∧ ob 406 = (Nat.toU256 32) ∧ ob 588 = mask) rfl (⟨by evl [o306, o406, o541, o553], by evl [o306, o406, o541, o553], by evl [o306, o406, o541, o553]⟩) fun ob hob => ?_
  obtain ⟨o306, o406, o588⟩ := hob
  refine ok_charge 45172 (by decide) (by omega) ?_
  refine ok_def (mapSlot balancesAt dst) (by evl [o306, o406, o588, harg]; rw [mask_and hdst]; rfl) (by decide) ?_
  refine ok_charge 45175 (by decide) (by omega) ?_
  refine ok_sload T (by evl [o306, o406, o588, hamt]; rw [get_written, hB]; exact hT) 47275 (by decide) (by omega) ?_
  refine ok_charge 47284 (by decide) (by omega) ?_
  refine ok_write (mapSlot balancesAt dst) (amt + T) (by evl [o306, o406, o588]) (by evl [o306, o406, o588, hamt]) 69384 (by decide) (by omega) hs ?_
  refine ok_charge 69403 (by decide) (by omega) ?_
  refine ok_def mask (by evl [o306, o406, o588]; decide +kernel) (by decide) ?_
  refine ok_charge 69424 (by decide) (by omega) ?_
  refine ok_def mask (by evl [o306, o406, o588]; decide +kernel) (by decide) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192) ∧ ob 406 = (Nat.toU256 32) ∧ ob 614 = mask ∧ ob 621 = mask) rfl (⟨by evl [o306, o406, o588], by evl [o306, o406, o588], by evl [o306, o406, o588], by evl [o306, o406, o588]⟩) fun ob hob => ?_
  obtain ⟨o306, o406, o614, o621⟩ := hob
  refine ok_charge 69448 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406, o614, o621]; decide +kernel) ?_
  refine ok_charge 69457 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 256) (by evl [o306, o406, o614, o621]; decide +kernel) (by decide) ?_
  refine ok_charge 69484 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 32) (by evl [o306, o406, o614, o621]; decide +kernel) (by decide) ?_
  refine ok_charge 69487 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406, o614, o621]; decide +kernel) ?_
  refine ok_cond rfl (by evl [o306, o406, o614, o621]; decide +kernel) ?_
  refine ok_charge 71243 (by decide) (by omega) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192) ∧ ob 406 = (Nat.toU256 32) ∧ ob 614 = mask ∧ ob 621 = mask) rfl (⟨by evl [o306, o406, o614, o621], by evl [o306, o406, o614, o621], by evl [o306, o406, o614, o621], by evl [o306, o406, o614, o621]⟩) fun ob hob => ?_
  obtain ⟨o306, o406, o614, o621⟩ := hob
  refine ⟨hs, ?_⟩
  refine ok_charge 71278 (by decide) (by omega) ?_
  refine ok_def mask (by evl [o306, o406, o614, o621]; decide +kernel) (by decide) ?_
  refine ok_charge 71299 (by decide) (by omega) ?_
  refine ok_def mask (by evl [o306, o406, o614, o621]; decide +kernel) (by decide) ?_
  refine ok_charge 71332 (by decide) (by omega) ?_
  refine ok_sload 0 (by evl [o306, o406, o614, o621, hamt]; exact (written_twice hB2 hA2).trans h02) 73432 (by decide) (by omega) ?_
  refine ok_charge 73483 (by decide) (by omega) ?_
  refine ok_def 1 (by evl [o306, o406, o614, o621]; rw [lt_zero (y := 0) (Nat.zero_le _)]; decide +kernel) (by decide) ?_
  refine ok_charge 73489 (by decide) (by omega) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192) ∧ ob 406 = (Nat.toU256 32) ∧ ob 654 = mask ∧ ob 661 = mask ∧ ob 672 = 0) rfl (⟨by evl [o306, o406, o614, o621], by evl [o306, o406, o614, o621], by evl [o306, o406, o614, o621], by evl [o306, o406, o614, o621], by evl [o306, o406, o614, o621]⟩) fun ob hob => ?_
  obtain ⟨o306, o406, o654, o661, o672⟩ := hob
  refine ok_cond rfl (by evl [o306, o406, o654, o661, o672]; rw [lt_zero (y := 0) (Nat.zero_le _)]; rfl) ?_
  refine ok_charge 73510 (by decide) (by omega) ?_
  refine ok_sload 0 (by evl [o306, o406, o654, o661, o672, hamt]; exact (written_twice hB1 hA1).trans h01) 75610 (by decide) (by omega) ?_
  refine ok_charge 75616 (by decide) (by omega) ?_
  refine ok_def 0 (by evl [o306, o406, o654, o661, o672]; decide +kernel) (by decide) ?_
  refine ok_charge 75623 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406, o654, o661, o672]; decide +kernel) ?_
  refine ok_charge 75637 (by decide) (by omega) ?_
  refine ok_sload 0 (by evl [o306, o406, o654, o661, o672, hamt]; exact (written_twice hB0 hA0).trans h00) 77737 (by decide) (by omega) ?_
  refine ok_charge 77751 (by decide) (by omega) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192) ∧ ob 406 = (Nat.toU256 32) ∧ ob 654 = mask ∧ ob 661 = mask ∧ ob 707 = 0) rfl (⟨by evl [o306, o406, o654, o661, o672], by evl [o306, o406, o654, o661, o672], by evl [o306, o406, o654, o661, o672], by evl [o306, o406, o654, o661, o672], by evl [o306, o406, o654, o661, o672]⟩) fun ob hob => ?_
  obtain ⟨o306, o406, o654, o661, o707⟩ := hob
  refine ok_cond rfl (by evl [o306, o406, o654, o661, o707]; decide +kernel) ?_
  refine ok_charge 77874 (by decide) (by omega) ?_
  refine ok_def 0 (by evl [o306, o406, o654, o661, o707, hamt]; rw [hmod]; exact lt_zero (Nat.le_refl _)) (by decide) ?_
  refine ok_charge 77886 (by decide) (by omega) ?_
  refine ok_def 0 (by evl [o306, o406, o654, o661, o707, hamt]; rw [hmod]; exact U256.sub_self _) (by decide) ?_
  refine ok_charge 77935 (by decide) (by omega) ?_
  refine ok_def 0 (by evl [o306, o406, o654, o661, o707]; decide +kernel) (by decide) ?_
  refine ok_charge 77938 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406, o654, o661, o707]; decide +kernel) ?_
  refine ok_charge 77976 (by decide) (by omega) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192) ∧ ob 406 = (Nat.toU256 32) ∧ ob 654 = mask ∧ ob 661 = mask) rfl (⟨by evl [o306, o406, o654, o661, o707], by evl [o306, o406, o654, o661, o707], by evl [o306, o406, o654, o661, o707], by evl [o306, o406, o654, o661, o707]⟩) fun ob hob => ?_
  obtain ⟨o306, o406, o654, o661⟩ := hob
  refine ok_def _ (by rfl) (by decide) ?_
  refine ok_charge 78033 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406, o654, o661]; decide +kernel) ?_
  refine ok_charge 78045 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 256) (by evl [o306, o406, o654, o661]; decide +kernel) (by decide) ?_
  refine ok_charge 78054 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406, o654, o661]; decide +kernel) ?_
  refine ok_charge 78063 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 288) (by evl [o306, o406, o654, o661]; decide +kernel) (by decide) ?_
  refine ok_charge 78078 (by decide) (by omega) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192) ∧ ob 406 = (Nat.toU256 32) ∧ ob 654 = mask ∧ ob 661 = mask ∧ ob 806 = (Nat.toU256 288)) rfl (⟨by evl [o306, o406, o654, o661], by evl [o306, o406, o654, o661], by evl [o306, o406, o654, o661], by evl [o306, o406, o654, o661], by evl [o306, o406, o654, o661]⟩) fun ob hob => ?_
  obtain ⟨o306, o406, o654, o661, o806⟩ := hob
  refine ok_def (Nat.toU256 64) (by evl [o306, o406, o654, o661, o806]; decide +kernel) (by decide) ?_
  refine ok_charge 78081 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406, o654, o661, o806]; decide +kernel) ?_
  refine ok_cond rfl (by evl [o306, o406, o654, o661, o806]; decide +kernel) ?_
  refine ok_charge 80093 (by decide) (by omega) ?_
  refine ⟨hs, ?_⟩
  refine ok_charge 80192 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406, o654, o661, o806]; decide +kernel) ?_
  refine ok_charge 80201 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 256) (by evl [o306, o406, o654, o661, o806]; decide +kernel) (by decide) ?_
  refine ok_forget (fun ob => ob 306 = (Nat.toU256 192) ∧ ob 406 = (Nat.toU256 32) ∧ ob 850 = (Nat.toU256 256)) rfl (⟨by evl [o306, o406, o654, o661, o806], by evl [o306, o406, o654, o661, o806], by evl [o306, o406, o654, o661, o806]⟩) fun ob hob => ?_
  obtain ⟨o306, o406, o850⟩ := hob
  refine ok_charge 80217 (by decide) (by omega) ?_
  refine ok_def (Nat.toU256 32) (by evl [o306, o406, o850]; decide +kernel) (by decide) ?_
  refine ok_charge 80220 (by decide) (by omega) ?_
  refine ok_cond rfl (by evl [o306, o406, o850]; decide +kernel) ?_
  refine ok_cond rfl (by evl [o306, o406, o850]; decide +kernel) ?_
  refine ⟨?_, ?_, by omega⟩
  · rfl
  · evl []; exact word_take _

#assert_std_axioms equityImpl_runs

end Dreggference.Evm.TokenRun
