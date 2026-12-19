import Dsig.Verifier.SlbcCheckCSound
import Dsig.Category.BlindedPortSlabEmit
import Dsig.Spine.SheetpanReceiptSlabEmit

/-! # The compiled witness check on the circuits sent as their witness

`check_encode_iff_sat` holds of a circuit within the format: every count and index fits a `u32`
(`FitsU32`), every witness-slice table lies inside the witness, and its bytes are fewer than
`2^64 - 1`. Here those hypotheses are discharged by the kernel (`decide +kernel`) for the receipt
slot (`sheetpan_receipt_slot.slbc`, no lookup table, `no_tables`): `check` on its emitted bytes
with their length and the public word count accepts exactly when the circuit is satisfied.

The same by `decide` for the blinded-port legs and the naming circuit is out of the module budget:
`FitsU32` is cheap (under 3 s for a leg), but deciding the byte length builds the bytes in the
kernel (a leg's 73 KB: 24 s and 7.2 GB on the Mac; the naming circuit's 385 KB: 694 s and 32 GB on
hbox). The right fix is a general lemma giving `(specBytes c).length` as a sum of the sizes of the
circuit's rows, tables, reads and blocks, so the bound is decided on counts without building any
bytes and no circuit needs kernel evaluation of its encoding.
-/

namespace Dsig.Verifier.SlbcCheckCUses

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCircuit.Slbc Dsig.Verifier.SlbcCheckC
  Dsig.Verifier.SlbcCheckCSound

set_option autoImplicit false

/-- A circuit without lookup tables has every table inside its witness. -/
theorem no_tables (c : SlabCircuit) (h : c.shoutTables.length = 0) : ∀ t ∈ c.shoutTables, t.WF c.numWords := by
  intro t ht; rw [List.eq_nil_of_length_eq_zero h] at ht; cases ht

theorem receiptSlot_fits : Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit.FitsU32 := by decide +kernel
theorem receiptSlot_len :
    (specBytes Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit).length < 2 ^ 64 - 1 := by decide +kernel

/-- **The receipt slot's emitted bytes**: the compiled check decides `sheetpanReceiptSlotCircuit.Sat`. -/
theorem receiptSlot_check_iff (pub : List (BitVec 64)) (w : Nat → BitVec 64) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨toL (encodeSlabCircuitSlbc Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit), w, pub⟩)
        (UInt64.ofNat (toL (encodeSlabCircuitSlbc Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit)).length)
        (UInt64.ofNat pub.length) = true
      ↔ Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit.Sat pub w :=
  check_encode_iff_sat _ pub w receiptSlot_fits (no_tables _ (by decide +kernel)) (by rw [toL_encode]; exact receiptSlot_len) hpub

#assert_std_axioms receiptSlot_check_iff

end Dsig.Verifier.SlbcCheckCUses
