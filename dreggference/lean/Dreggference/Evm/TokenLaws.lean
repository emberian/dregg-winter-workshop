-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TokenRules
import Dreggference.Evm.UsdcProxyRun
import Dreggference.Evm.EquityRun

/-!
# The laws of USDC on Base and of the stock tokens on Robinhood Chain

`usdc_law`, `equity_law`: what each rule of `TokenRules` asks of its accounts is enough
for the bytes those chains have to run a transfer to success.
-/

namespace Dreggference.Evm.TokenRule
open Jaune Dreggference.Evm.Sym Dreggference.Evm.Weth9 Dreggference.Evm.TokenCode Dreggference.Evm.TokenRun
set_option autoImplicit false

theorem word_ne {a : Address} (h : a ≠ 0) : a.toU256 ≠ 0 := fun e => h (by
  have := congrArg U256.toAddress e
  rwa [toAddress_toU256] at this)

theorem usdc_law (admin pauser : Address) : (usdc admin pauser).Law := by
  intro tok st t hr ht hle hz ctx hc
  simp only [usdc, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  have hf := hr.fixed
  simp only [usdc, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
  obtain ⟨f1, f2, f3⟩ := hf
  have ho := (hr.others _ (List.mem_singleton_self _)).1
  have hback : usdcImplAddr.toU256.toAddress = usdcImplAddr := toAddress_toU256 _
  have hB := hr.frozen rfl
  have hz' := hz rfl
  rw [after_self, ite_eq_left rfl, U256.toNat_add] at hz'
  obtain ⟨hrule, hcode, hrec, hcall, hval, hdyn, hdep, hdat⟩ := hc
  subst hrec
  have hA := hB t.src (by simp)
  have hD := hB t.dst (by simp)
  refine usdc_runs hrule hcode hdat hval hdyn (by omega) (by rw [hcall]) (address_lt _) (address_lt _) (word_ne h1) (word_ne h2)
    f1 (by rw [and_mask (address_lt _)]; exact fun e => h3 (by
      have := congrArg U256.toAddress e
      rw [toAddress_toU256, toAddress_toU256] at this; exact this.symm))
    f2 (by rw [hback]; exact ho) (by rw [hback]; decide +kernel) f3 ?_ rfl rfl hA hD hle ?_
  · have hdiv : pauser.toU256 / Nat.toU256 0x10000000000000000000000000000000000000000 = 0 := by
      have h2 : (Nat.toU256 0x10000000000000000000000000000000000000000).toNat = 2 ^ 160 := by decide +kernel
      apply U256.toNat_inj
      rw [U256.toNat_div (fun h => by rw [h] at h2; cases h2), h2, Nat.div_eq_of_lt (address_lt _)]; rfl
    rw [hdiv]; decide +kernel
  · have hT : (if mapSlot nine t.dst.toU256 = mapSlot nine t.src.toU256 then
        (st.get ctx.recipient).storage.get (mapSlot nine t.src.toU256) - t.amt
        else (st.get ctx.recipient).storage.get (mapSlot nine t.dst.toU256)).toNat < 2 ^ 255 := by
      split
      · exact Nat.lt_of_le_of_lt (Nat.le_of_eq (U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.2 hle)))
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hA)
      · exact hD
    have hamt : t.amt.toNat < 2 ^ 255 := Nat.lt_of_le_of_lt hle hA
    have hz2 : (t.amt.toNat + (if mapSlot nine t.dst.toU256 = mapSlot nine t.src.toU256 then
        (st.get ctx.recipient).storage.get (mapSlot nine t.src.toU256) - t.amt
        else (st.get ctx.recipient).storage.get (mapSlot nine t.dst.toU256)).toNat) % 2 ^ 256 < 2 ^ 255 := hz'
    rwa [Nat.mod_eq_of_lt (by omega)] at hz2

theorem equity_law : equity.Law := by
  intro tok st t hr ht hle _ ctx hc
  simp only [equity, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  have hf := hr.fixed
  have hap := hr.apart
  simp only [equity, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf hap
  obtain ⟨f1, f2, f3, f4⟩ := hf
  obtain ⟨_, ⟨a1, a1'⟩, ⟨a2, a2'⟩, a3, a3'⟩ := hap
  obtain ⟨b1, b2, b3⟩ := hr.others ⟨beaconAddr, equityBeaconCode, [(Nat.toU256 1, equityImplAddr.toU256)], some 2⟩ (by simp [equity])
  have hi := (hr.others ⟨equityImplAddr, equityImplCode, [], none⟩ (by simp [equity])).1
  have hback : equityImplAddr.toU256.toAddress = equityImplAddr := toAddress_toU256 _
  have hbeacon : beaconWord.toAddress = beaconAddr := by decide +kernel
  obtain ⟨hrule, hcode, hrec, hcall, hval, hdyn, hdep, hdat⟩ := hc
  subst hrec
  have hone := b2 _ (List.mem_singleton_self _)
  refine equity_runs (impl := equityImplAddr.toU256) hrule hcode hdat hval hdyn hdep (by rw [hcall]) (address_lt _) (address_lt _) (word_ne h1) (word_ne h2)
    ⟨by rw [hbeacon]; exact b1, by rw [hbeacon]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg U256.toNat hone)) (address_lt _),
      by rw [hbeacon]; exact b3 2 rfl t.src (by simp), by rw [hbeacon]; exact b3 2 rfl t.dst (by simp)⟩
    (by rw [hbeacon]; exact hone) (by rw [hback]; exact hi) (by rw [hback]; decide +kernel) f1 (by decide +kernel) f2 f3 f4 rfl rfl
    a1 a2 a3 a1' a2' a3' hle h3

#assert_std_axioms usdc_law equity_law

end Dreggference.Evm.TokenRule
