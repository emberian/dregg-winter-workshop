-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabDsl
import Dsig.Compiler.StructuredKernels
import PanZk.Zkvm.ObliviousDirectoryAccount

/-! The directory's final action after all forced uploads have drained.
Both commitments hash the same 397-byte state, with just the batch and
slot fields replaced. The first two rate blocks are shared. -/

namespace PanZk.Zkvm.ObliviousDirectoryAccount.Seal

open Dsig.Compiler Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl

/-- Inputs are the old and new slot, old and new sequence, the 50 words of
the preimage (zero in both fields and in the last three bytes), and one. -/
def inputs : Nat := 55

private def pin (i : Nat) (mask value : BitVec 64) : SlabAndRow :=
  ⟨.word (4 + i), .const mask, .const value⟩

-- Tag at byte 0, empty forcedQueueHead at 165, batchSeq at 273,
-- currentSlot at 381, unused high bytes at 397.
def shape : List SlabAndRow :=
  [pin 0 0xffffffffffffffff#64 0x532f524944475244#64,
   pin 1 0x00ffffffffffffff#64 0x0033762f45544154#64,
   pin 20 0xffffff0000000000#64 0#64,
   pin 26 0x00ffffffffffffff#64 0#64,
   pin 34 0xffffffffffffff00#64 0#64,
   pin 35 0xff#64 0#64,
   pin 47 0xffffff0000000000#64 0#64,
   pin 48 0x000000ffffffffff#64 0#64,
   pin 49 0xffffff0000000000#64 0#64] ++
  (List.range 5).map fun i => pin (21 + i) 0xffffffffffffffff#64 0#64

def counters : List SlabAndRow :=
  [SlabAndRow.eqLin (.word 54) (.const 1#64), addCarryRow 2 54 3,
   carryRow (.word 1) (SlabLin.word 0).not (.const 1#64) 55, topBitRow .always 55 1#64]

private def rate (j change : Nat) : SlabLin :=
  let data := if j < 50 then SlabLin.word (4+j) else SlabLin.const 0#64
  let padding := if j == 49 then 0x1f0000000000#64 else if j == 50 then 0x8000000000000000#64 else 0#64
  data.xor ⟨padding, SlabKeccak.wordTerms j 273 (2+change) ++ SlabKeccak.wordTerms j 381 change⟩

private def block (base start change : Nat) (prev : Option Nat) : List SlabAndRow :=
  let initial := (List.range 25).map fun i =>
    let old := match prev with
      | none => SlabLin.const 0#64
      | some p => SlabLin.word (p + 300 + i)
    let input := if i < 17 then old.xor (rate (start+i) change) else old
    SlabAndRow.eqLin (.word (base+i)) input
  initial ++ SlabKeccak.emitTurboShake12OneBlock base

/-- The two 32-byte projections are exactly what the four-word step book uses. -/
def circuit : SlabCircuit where
  numWords := 1356
  pubIoWords := [1, 1006, 1007, 1008, 1009, 1331, 1332, 1333, 1334]
  andRows := counters ++ (shape ++ block 56 0 0 none ++ block 381 17 0 (some 56) ++
    block 706 34 0 (some 381) ++ block 1031 34 1 (some 381))

/-- The counters of a satisfying row trace give the exact seal step on an
opened state with an empty queue. The sequence is a wrapping word. -/
theorem counters_step (v : Verifier) (st : DirState) (w : Nat → BitVec 64)
    (empty : st.forcedQueue = []) (slot : st.currentSlot = w 0) (seq : st.batchSeq = w 2)
    (rows : ∀ r ∈ counters, r.Sat w) :
    directoryStep v st (.sealBatch (w 1).toNat) =
      some { st with currentSlot := w 1, batchSeq := w 3 } := by
  simp only [counters, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at rows
  obtain ⟨one, add, le, top⟩ := rows
  have h1 : w 54 = 1#64 := by simpa [eqLin_sat_iff, eval_word, eval_const] using one
  have sum := carryEq_sum ((addCarryRow_sat_iff w 2 54 3).1 add)
  have cmp := Atom.compile_sound .always 55 (.le (.word 0) (.word 1)) [] w
    (by simp [Atom.compile, Op.lin, le, top]) (by simp [Atom.compile]) trivial
  have h : (w 0).toNat ≤ (w 1).toNat := by simpa [Atom.Holds, Op.val, Op.lin, eval_word] using cmp
  simp [directoryStep, empty, slot, seq, sum, h1, h, (w 1).isLt]

/-- In the public I/O of a satisfying circuit the named slot is exactly
the one used by the directory step. -/
theorem circuit_step (v : Verifier) (st : DirState) (w : Nat → BitVec 64)
    (empty : st.forcedQueue = []) (slot : st.currentSlot = w 0) (seq : st.batchSeq = w 2)
    (io : List (BitVec 64)) (sat : circuit.Sat io w) :
    io.head? = some (w 1) ∧ directoryStep v st (.sealBatch (w 1).toNat) =
      some { st with currentSlot := w 1, batchSeq := w 3 } := by
  obtain ⟨rfl, rows, _, _⟩ := (sat_iff_pubIo circuit io w).1 sat
  have counterRows : ∀ r ∈ counters, r.Sat w := by
    intro r hr
    have mem : r ∈ circuit.andRows := List.mem_append_left _ hr
    exact rows r (List.mem_append_right _ mem)
  exact ⟨rfl, counters_step v st w empty slot seq counterRows⟩

/-- The very first seal has both clock and sequence advancing. -/
def firstTrace (i : Nat) : BitVec 64 :=
  if i == 55 then 0xffffffffffffffff#64 else if [1, 3, 54].contains i then 1#64 else 0#64

theorem first_counters : ∀ r ∈ counters, r.Sat firstTrace := by
  simp only [counters, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  simp only [SlabAndRow.Sat]
  decide

theorem genesis_seals (v : Verifier) (top : Dsig.Digest50) :
    let st := DirState.genesis top
    directoryStep v st (.sealBatch 1) = some { st with currentSlot := 1#64, batchSeq := 1#64 } := by
  exact counters_step v (DirState.genesis top) firstTrace rfl rfl rfl first_counters

#assert_std_axioms counters_step circuit_step first_counters genesis_seals
end PanZk.Zkvm.ObliviousDirectoryAccount.Seal
