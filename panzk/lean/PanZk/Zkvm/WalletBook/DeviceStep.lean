-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Step
import PanZk.Zkvm.WalletBook.SlotMeaning

/-! # The five transitions that a quorum of the current devices may make -/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Bushel.PqSmartWallet (Keyset Approval quorum clearSlots)
open PanZk.Bushel.GuardedWallet (Policy State Move makes makes_some next signedOk KeysetFits SlotFits)
open PanZk.Bushel.PqQuorumWallet

set_option autoImplicit false

private theorem epoch_succ_fits {k : Nat} (fit : k < 256 ^ 8)
    (ok : (w64 k).toNat ≤ (w64 k + 1#64).toNat) : k + 1 < 256 ^ 8 := by
  rw [BitVec.toNat_add, w64_toNat fit] at ok
  change k ≤ (k + 1) % (256 ^ 8) at ok
  by_cases h : k + 1 = 256 ^ 8
  · rw [h, Nat.mod_self] at ok
    omega
  · omega

private theorem epoch_succ (k : Nat) : w64 (k + 1) = w64 k + 1#64 := MlDsaBook.w64_add k 1

/-- A device step checks a tag and counters. Only a freeze uses the freeze threshold.
A rotation changes the keyset and, like a cancellation, clears the slots. -/
theorem devices_step {H : Comp} {Q : Asked} {P : Policy} {s : State}
    {d : Dg} {funds : Bool} {slot kind : Word} {keys' slots' rest' : Dg} {ap : Approval}
    (st : Stands H Q P s (commit H P s))
    (asked : ChainIn H Q Dg.zero [chain H (policyBlocks H P), keys', slots', rest', walletTag])
    (known : kind.toNat ≤ 4)
    (spends : funds = true → kind = 0#64)
    (live : kind = 0#64 → (restOf s).c = 0#64)
    (frozen : kind = 2#64 → (restOf s).c = 1#64)
    (ke : (restOf s).a.toNat ≤ ((restOf s).a + (if kind = 3#64 then 1#64 else 0#64)).toNat)
    (fe : (restOf s).b.toNat ≤ ((restOf s).b + (if kind = 1#64 then 1#64 else 0#64)).toNat)
    (rest : rest' = ⟨(restOf s).a + (if kind = 3#64 then 1#64 else 0#64),
      (restOf s).b + (if kind = 1#64 then 1#64 else 0#64),
      if kind = 1#64 then 1#64 else if kind = 2#64 then 0#64 else (restOf s).c, (restOf s).d⟩)
    (stay : kind ≠ 3#64 → keys' = chain H (keysetBlocks s.keyset))
    (rotate : kind = 3#64 → ∃ ks : Keyset, ks.wellFormed = true ∧ KeysetFits ks 32 ∧
      KeysetIn H Q ks ∧ keys' = chain H (keysetBlocks ks))
    (same : ¬ (kind = 3#64 ∨ kind = 4#64) → slots' = chain H (s.slots.flatMap (slotBlocks H)))
    (clear : (kind = 3#64 ∨ kind = 4#64) →
      ChainIn H Q Dg.zero ((clearSlots s.slots).flatMap (slotBlocks H)) ∧
      slots' = chain H ((clearSlots s.slots).flatMap (slotBlocks H)))
    (signed : quorum pq.sv s.keyset (signedBytes d)
      (if kind = 1#64 then s.keyset.freezeK else s.keyset.k) ap = true) :
    ∃ (t : State) (m : Move) (ap : Approval),
      makes pq P slot.toNat (signedBytes d) funds s m ap = some t ∧
      Stands H Q P t (chain H [chain H (policyBlocks H P), keys', slots', rest', walletTag]) := by
  have still (h : kind ≠ 0#64) : funds = false := Bool.eq_false_iff.2 fun f => h (spends f)
  have clen : (clearSlots s.slots).length = s.slots.length := by simp [clearSlots]
  have cfit : (clearSlots s.slots).length < 256 ^ 8 := by rw [clen]; exact st.state.2.2.2.1
  have clearFit := clearSlots_fits st.state.2.2.2.2
  have clearAsk := clearSlots_asked H Q s.slots
  have choices : kind = 0#64 ∨ kind = 1#64 ∨ kind = 2#64 ∨ kind = 3#64 ∨ kind = 4#64 := by
    simp only [← BitVec.toNat_inj]
    change kind.toNat = 0 ∨ kind.toNat = 1 ∨ kind.toNat = 2 ∨ kind.toNat = 3 ∨ kind.toNat = 4
    omega
  rcases choices with rfl | rfl | rfl | rfl | rfl
  · have lt : s.frozen = false := by simpa [restOf] using live rfl
    refine ⟨s, .spend, ap, makes_some.2 ⟨.inl rfl, ?_, by simp [next, lt]⟩, ?_⟩
    · simpa [signedOk] using signed
    · exact stands_after st asked st.state rfl st.asked.keyset st.asked.requests st.asked.slots
        (stay (by decide)) (same (by decide)) (by simpa [restOf] using rest)
  · let t := { s with freezeEpoch := s.freezeEpoch + 1, frozen := true }
    have fits : t.Fits 32 := ⟨st.state.1, st.state.2.1,
      epoch_succ_fits st.state.2.2.1 (by simpa [restOf] using fe), st.state.2.2.2⟩
    refine ⟨t, .freeze, ap, makes_some.2 ⟨.inr (still (by decide)), ?_, rfl⟩, ?_⟩
    · simpa [signedOk] using signed
    · exact stands_after st asked fits rfl st.asked.keyset st.asked.requests st.asked.slots
        (stay (by decide)) (same (by decide)) (by simpa [t, restOf, epoch_succ] using rest)
  · have ft : s.frozen = true := by simpa [restOf] using frozen rfl
    let t := { s with frozen := false }
    have fits : t.Fits 32 := st.state
    refine ⟨t, .unfreeze, ap, makes_some.2 ⟨.inr (still (by decide)), ?_, by simp [next, ft, t]⟩, ?_⟩
    · simpa [signedOk] using signed
    · exact stands_after st asked fits rfl st.asked.keyset st.asked.requests st.asked.slots
        (stay (by decide)) (same (by decide)) (by simpa [t, restOf] using rest)
  · obtain ⟨ks, wf, kfit, kin, ek⟩ := rotate rfl
    obtain ⟨sin, es⟩ := clear (.inl rfl)
    let t := { s with keyset := ks, keysetEpoch := s.keysetEpoch + 1, slots := clearSlots s.slots }
    have fits : t.Fits 32 := ⟨kfit, epoch_succ_fits st.state.2.1 (by simpa [restOf] using ke),
      st.state.2.2.1, cfit, clearFit⟩
    refine ⟨t, .rotate ks, ap, makes_some.2 ⟨.inr (still (by decide)), ?_, by simp [next, wf, t]⟩, ?_⟩
    · simpa [signedOk] using signed
    · exact stands_after st asked fits clen kin clearAsk sin ek es
        (by simpa [t, restOf, epoch_succ, clen] using rest)
  · obtain ⟨sin, es⟩ := clear (.inr rfl)
    let t := { s with slots := clearSlots s.slots }
    have fits : t.Fits 32 := ⟨st.state.1, st.state.2.1, st.state.2.2.1, cfit, clearFit⟩
    refine ⟨t, .cancel, ap, makes_some.2 ⟨.inr (still (by decide)), ?_, rfl⟩, ?_⟩
    · simpa [signedOk] using signed
    · exact stands_after st asked fits clen st.asked.keyset clearAsk sin
        (stay (by decide)) es (by simpa [t, restOf, clen] using rest)

#assert_std_axioms devices_step

end PanZk.Zkvm.WalletBook
