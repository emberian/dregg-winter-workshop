-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralInput

/-! # From touched cells and unchanged cells to physical account bytes

A changed cell must have an address witness. On a miss the original
serialized bytes survive. On a hit every matching dictionary word gives
the same two columns, so the implementation's first match suffices.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm SolanaLift.SbpfZkExec
open PanZk.Zkvm.SolanaSquared.Book (Word)
open SolanaLift.SolanaSquared.SbpfEvidence (byteOfWord loadLE_eight_word)

set_option autoImplicit false

theorem Call.output_size (c : Call) (buf : ByteArray) :
    (c.output buf).size = c.inputLen.toNat := by
  rw [← ByteArray.size_data]
  simp [Call.output, ofByteList]

theorem Call.cell {c : Call} {buf : ByteArray} {pos : Nat} {cell : Word × Word}
    (size : buf.size = c.inputLen.toNat) (small : c.inputLen.toNat < 2^32)
    (inside : 8 * pos + 8 ≤ buf.size) (old : Encodes buf pos cell.1)
    (check : (∀ t ∈ c.dict, t.addr.toNat = 4 * 2^32 + 8 * pos → cell = (t.before, t.after)) ∧
      ((∀ t ∈ c.dict, t.addr.toNat ≠ 4 * 2^32 + 8 * pos) → cell.2 = cell.1)) :
    (∀ k < 8, (c.output buf).get! (8 * pos + k) = byteOfWord cell.2 k) ∧
      loadLE (c.output buf) (8 * pos) 8 = cell.2.toNat := by
  suffices bytes : ∀ k < 8, (c.output buf).get! (8 * pos + k) = byteOfWord cell.2 k from
    ⟨bytes, loadLE_eight_word _ _ _ bytes⟩
  intro k hk
  let j := 8 * pos + k
  have lt : j < c.inputLen.toNat := by unfold j; omega
  let addr := SbpfWordSem.alignW (SbpfWordSem.inputBase + BitVec.ofNat 64 j)
  have atPos : addr.toNat = 4 * 2^32 + 8 * pos := by
    unfold addr
    rw [SbpfWordSem.alignW_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
      show SbpfWordSem.inputBase.toNat = 4 * 2^32 from rfl]
    unfold j at lt ⊢
    omega
  show (c.output buf).data[j]! = _
  rw [getElem!_pos _ _ (by rw [ByteArray.size_data, Call.output_size]; exact lt)]
  simp only [Call.output, ofByteList, List.getElem_toArray, List.getElem_map, List.getElem_range]
  split
  · rename_i miss
    have same := check.2 fun t ht eq => by
      have e : t.addr = addr := BitVec.eq_of_toNat_eq (eq.trans atPos.symm)
      exact (List.find?_eq_none.mp miss t ht) (beq_iff_eq.mpr e)
    rw [same, byteOfWord, ← old k hk (by omega)]
  · rename_i t hit
    have e : t.addr = addr := by simpa using List.find?_some hit
    rw [check.1 t (List.mem_of_find?_eq_some hit) ((congrArg BitVec.toNat e).trans atPos),
      show j % 8 = k by unfold j; omega]
    rfl

#assert_std_axioms Call.output_size Call.cell

end SolanaLift.SolanaSquared.SbpfGeneral
