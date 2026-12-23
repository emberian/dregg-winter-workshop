import Dsig.Verifier.SlbcLength
import Dsig.Category.BlindedPortSlabEmit
import Dsig.Spine.SheetpanReceiptSlabEmit

/-! # The compiled witness check on the circuits sent as their witness

`check_encode_iff_sat` holds of a circuit within the format: every count and index fits a `u32`
(`FitsU32`), every witness-slice table lies inside the witness, and its bytes are fewer than
`2^64 - 1`. Here those hypotheses are discharged by the kernel (`decide +kernel`) for circuits whose
emitted bytes `dsig_slab::witness_proof` checks as a public statement's witness, none of which has a
lookup table (`no_tables`): the blinded-port buyer and seller legs (`blinded_port_buyer_leg.slbc`,
`blinded_port_seller_leg.slbc`) and the receipt slot (`sheetpan_receipt_slot.slbc`). For each,
`check` on its emitted bytes with their length and the public word count accepts exactly when the
circuit is satisfied. The naming circuit's are in `Dreggference.ObliviousNamingCheck`.

The bound on the bytes is decided on `slbcSize`, the encoding's length as a sum over the circuit's
rows, tables, reads and blocks (`Dsig.Verifier.SlbcLength`); the kernel builds no byte list.
-/

namespace Dsig.Verifier.SlbcCheckCUses

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCircuit.Slbc Dsig.Verifier.SlbcCheckC
  Dsig.Verifier.SlbcCheckCSound Dsig.Verifier.SlbcLength

set_option autoImplicit false

/-- A circuit without lookup tables has every table inside its witness. -/
theorem no_tables (c : SlabCircuit) (h : c.shoutTables.length = 0) : ∀ t ∈ c.shoutTables, t.WF c.numWords := by
  intro t ht; rw [List.eq_nil_of_length_eq_zero h] at ht; cases ht

theorem buyerLeg_fits : Dsig.Category.BlindedPortSlab.buyerLeg.FitsU32 := by decide +kernel
theorem buyerLeg_size : slbcSize Dsig.Category.BlindedPortSlab.buyerLeg < 2 ^ 64 - 1 := by decide +kernel

/-- **The buyer leg's emitted bytes**: the compiled check decides `buyerLeg.Sat`. -/
theorem buyerLeg_check_iff (pub : List (BitVec 64)) (w : Nat → BitVec 64) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨toL (encodeSlabCircuitSlbc Dsig.Category.BlindedPortSlab.buyerLeg), w, pub⟩)
        (UInt64.ofNat (toL (encodeSlabCircuitSlbc Dsig.Category.BlindedPortSlab.buyerLeg)).length)
        (UInt64.ofNat pub.length) = true
      ↔ Dsig.Category.BlindedPortSlab.buyerLeg.Sat pub w :=
  check_encode_iff_sat_of_size _ pub w buyerLeg_fits (no_tables _ (by decide +kernel)) buyerLeg_size hpub

theorem sellerLeg_fits : Dsig.Category.BlindedPortSlab.sellerLeg.FitsU32 := by decide +kernel
theorem sellerLeg_size : slbcSize Dsig.Category.BlindedPortSlab.sellerLeg < 2 ^ 64 - 1 := by decide +kernel

/-- **The seller leg's emitted bytes**: the compiled check decides `sellerLeg.Sat`. -/
theorem sellerLeg_check_iff (pub : List (BitVec 64)) (w : Nat → BitVec 64) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨toL (encodeSlabCircuitSlbc Dsig.Category.BlindedPortSlab.sellerLeg), w, pub⟩)
        (UInt64.ofNat (toL (encodeSlabCircuitSlbc Dsig.Category.BlindedPortSlab.sellerLeg)).length)
        (UInt64.ofNat pub.length) = true
      ↔ Dsig.Category.BlindedPortSlab.sellerLeg.Sat pub w :=
  check_encode_iff_sat_of_size _ pub w sellerLeg_fits (no_tables _ (by decide +kernel)) sellerLeg_size hpub

theorem receiptSlot_fits : Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit.FitsU32 := by decide +kernel
theorem receiptSlot_size : slbcSize Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit < 2 ^ 64 - 1 := by decide +kernel

/-- **The receipt slot's emitted bytes**: the compiled check decides `sheetpanReceiptSlotCircuit.Sat`. -/
theorem receiptSlot_check_iff (pub : List (BitVec 64)) (w : Nat → BitVec 64) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨toL (encodeSlabCircuitSlbc Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit), w, pub⟩)
        (UInt64.ofNat (toL (encodeSlabCircuitSlbc Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit)).length)
        (UInt64.ofNat pub.length) = true
      ↔ Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit.Sat pub w :=
  check_encode_iff_sat_of_size _ pub w receiptSlot_fits (no_tables _ (by decide +kernel)) receiptSlot_size hpub

#assert_std_axioms buyerLeg_check_iff sellerLeg_check_iff receiptSlot_check_iff

end Dsig.Verifier.SlbcCheckCUses
