-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputPacked
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputTailSpec

/-! The message keys start at byte 12. The same calculation applies to
the recent blockhash immediately after the key array. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

theorem wordAtSpec_cell (mem : Heap) (p i : Word) :
    wordAtSpec mem p i =
      let cell := mem (p + w64 (i.toNat / 2))
      if i.toNat % 2 = 1 then cell.2 else cell.1 := by
  have idx : i >>> 1 = w64 (i.toNat / 2) := by
    have := i.isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, w64_toNat (by omega)]
  simp only [wordAtSpec, idx, BitVec.getLsbD, Nat.testBit, Nat.shiftRight_zero]
  rw [Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one i.toNat with h | h <;> simp [h]

theorem wordAtSpec_heapWords (mem : Heap) (p i : Word) (n : Nat) (lt : i.toNat < 2*n) :
    wordAtSpec mem p i = (heapWords mem p n).getD i.toNat 0#64 := by
  rw [wordAtSpec_cell]
  obtain ⟨a,b⟩ := heapWords_getD mem p n (i.toNat/2) (by omega)
  dsimp only
  split
  · rw [show 2*(i.toNat/2)+1 = i.toNat by omega] at b; exact b.symm
  · rw [show 2*(i.toNat/2) = i.toNat by omega] at a; exact a.symm

private theorem keyWord (mem : Heap) (msg i : Word) (small : i.toNat < 128)
    (j : Nat) (hj : j < 4) :
    keyPart (keyAtSpec mem msg i) (w64 j) =
      eightAtSpec mem msg (w64 (12+32*i.toNat+8*j)) := by
  let start := w64 (12+32*i.toNat+8*j)
  have len : start.toNat = 12+32*i.toNat+8*j := w64_toNat (by omega)
  have r : start.toNat % 8 = 4 := by omega
  have h : (start >>> 3).toNat = 4*i.toNat+1+j := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, len]; omega
  have h' : ((start >>> 3)+1#64).toNat = 4*i.toNat+2+j := by
    rw [BitVec.toNat_add, h, BitVec.toNat_ofNat]; omega
  have pointer (q : Nat) : msg + w64 (2*i.toNat+q) = msg + (i <<< 1) + w64 q := by
    have shift : w64 (2*i.toNat) = i <<< 1 := by
      apply BitVec.eq_of_toNat_eq
      rw [w64, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
    rw [MlDsaBook.w64_add, shift, BitVec.add_assoc]
  have parts (q : Nat) : (4*i.toNat+q)/2 = 2*i.toNat+q/2 ∧
      (4*i.toNat+q)%2 = q%2 := by omega
  change _ = eightAtSpec mem msg start
  simp only [eightAtSpec, byteShrSpec, byteShlSpec, inputByte_complement, r,
    ← BitVec.shiftLeft_add, wordAtSpec_cell, h, h', Nat.add_assoc (4*i.toNat),
    (parts _).1, (parts _).2, pointer]
  have last : msg + (i <<< 1) + 2#64 = msg + (i <<< 1) + 1#64 + 1#64 := by
    rw [BitVec.add_assoc (msg + (i <<< 1))]; rfl
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [keyPart, keyAtSpec, w64, last]

theorem keyAtSpec_byte (mem : Heap) (msg i : Word) (small : i.toNat < 128)
    (k : Nat) (hk : k < 32) :
    inputByte (keyPart (keyAtSpec mem msg i) (w64 (k/8))) (k%8) =
      (byteAtSpec mem msg (w64 (12+32*i.toNat+k))).setWidth 8 := by
  have h : (w64 (12+32*i.toNat+8*(k/8))).toNat + k%8 < 2^64 := by
    rw [w64_toNat (by omega)]
    omega
  rw [keyWord mem msg i small _ (by omega), eightAtSpec_byte _ _ _ _ (by omega) h,
    ← MlDsaBook.w64_add, show 12+32*i.toNat+8*(k/8)+k%8 = 12+32*i.toNat+k by omega]

#assert_std_axioms wordAtSpec_cell wordAtSpec_heapWords keyAtSpec_byte

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
