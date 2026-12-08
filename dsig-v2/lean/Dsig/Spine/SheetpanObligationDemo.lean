import Dsig.Compiler.SlabCircuit

/-!
# `Dsig.Spine.SheetpanObligationDemo` — an object circuit for Spine block tests

A Spine block (`dsig_sheetpan::block`) discharges each object receipt by a proof of the circuit
its `vk_digest` names, whose first `obligationWords` public words are the receipt:
`bushel_id, instance_id, prev_commit (7), post_commit (7), nullifier (7), asset_id, amt_in,
amt_out, era`.

`depositDemoCircuit` is the smallest such circuit used by the Rust tests: the receipt words and
one further word are public, the receipt pays nothing out, and one private row is present.
-/

namespace Dsig.Spine.SheetpanObligationDemo

open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-- Leading public words of every object circuit (`dsig_sheetpan::block::OBLIGATION_WORDS`). -/
def obligationWords : Nat := 27

/-- Index of the receipt's `amt_out` among them. -/
def amtOutWord : Nat := 25

/-- `amt_out = 0`, and `w 28 &&& w 29 = w 30`. Public words: the receipt and word `27`. -/
def depositDemoCircuit : SlabCircuit where
  numWords := 64
  pubIoWords := List.range (obligationWords + 1)
  andRows :=
    [⟨.word amtOutWord, .const (BitVec.allOnes 64), .zero⟩, ⟨.word 28, .word 29, .word 30⟩]

/-- A satisfying trace pays nothing out. -/
theorem depositDemo_amt_out_zero (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : depositDemoCircuit.Sat pubIo w) : w amtOutWord = 0#64 := by
  have hrow := h.2.2.1 ⟨.word amtOutWord, .const (BitVec.allOnes 64), .zero⟩
    (by simp [SlabCircuit.allAndRows, depositDemoCircuit])
  have hand : w amtOutWord &&& 18446744073709551615#64 = 0#64 := by
    simpa [SlabAndRow.Sat, SlabLin.eval, SlabLin.word, SlabLin.const, SlabLin.zero,
      SlabShiftOp.eval] using hrow
  have hones : (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 := by decide
  rw [hones, BitVec.and_allOnes] at hand
  exact hand

/-- The public statement of a satisfying trace is its first `obligationWords + 1` words. -/
theorem depositDemo_pub_words (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : depositDemoCircuit.Sat pubIo w) : pubIo.length = obligationWords + 1 := by
  simpa [depositDemoCircuit] using h.1

/-- The test circuit, by file name, for `crates/dsig-sheetpan/tests/descriptors`. -/
def slbcTestArtifacts : List (String × ByteArray) :=
  [("sheetpan_obligation_deposit_demo.slbc", encodeSlabCircuitSlbc depositDemoCircuit)]

end Dsig.Spine.SheetpanObligationDemo
