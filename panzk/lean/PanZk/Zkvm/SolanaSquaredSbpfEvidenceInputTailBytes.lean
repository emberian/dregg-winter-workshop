-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputPacked
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputTailSpec

/-! Project one byte at the instruction/program boundary, including a key
straddling two words and the alignment case where its spill is empty. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

theorem inputByte_mask (x len : Word) (k : Nat) (hk : k < 8) :
    inputByte (x &&& (byteShlSpec 1#64 len - 1#64)) k =
      if k < len.toNat % 8 then inputByte x k else 0#8 := by
  have mask : (byteShlSpec 1#64 len - 1#64).toNat = 2^(len.toNat % 8 * 8) - 1 :=
    (by decide : ∀ q : Fin 8, ((1#64 <<< (q.val * 8)) - 1#64).toNat = 2^(q.val * 8)-1)
      ⟨len.toNat % 8, by omega⟩
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [inputByte_bit _ _ _ hb, BitVec.getLsbD_and,
    ← BitVec.testBit_toNat (x := byteShlSpec 1#64 len - 1#64), mask, Nat.testBit_two_pow_sub_one]
  split
  · rw [decide_eq_true (by omega), Bool.and_true, inputByte_bit _ _ _ hb]
  · rw [decide_eq_false (by omega), Bool.and_false, BitVec.getLsbD_zero]

private theorem part_zero (key : Dg) (n : Word) (hi : 4 ≤ n.toNat) : keyPart key n = 0#64 := by
  unfold keyPart
  split
  · rename_i h; rw [h, BitVec.toNat_ofNat] at hi; omega
  split
  · rename_i h; rw [h, BitVec.toNat_ofNat] at hi; omega
  split
  · rename_i h; rw [h, BitVec.toNat_ofNat] at hi; omega
  split
  · rename_i h; rw [h, BitVec.toNat_ofNat] at hi; omega
  · rfl

private theorem key_byte (key : Dg) (len : Word) (j k : Nat) (hk : k < 8)
    (small : len.toNat < 2^32) (hj : 8*j+k < len.toNat+32) :
    let nth := w64 j - (len >>> 3)
    inputByte (byteShlSpec (keyPart key nth) len ^^^
      byteShrSpec (keyPart key (nth - 1#64) >>> 8) (~~~len)) k =
      if 8*j+k < len.toNat then 0#8 else
        inputByte (keyPart key (w64 ((8*j+k-len.toNat)/8))) ((8*j+k-len.toNat)%8) := by
  let nth := w64 j - (len >>> 3)
  have nn : nth.toNat = (2^64 - len.toNat/8 + j) % 2^64 := by
    unfold nth
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, w64_toNat (by omega)]
  have np : (nth - 1#64).toNat = (2^64 - 1 + nth.toNat) % 2^64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  dsimp only
  rw [BitVec.xor_comm, byteShrSpec, byteShlSpec, inputByte_complement, ← BitVec.shiftRight_add,
    show 8+(7-len.toNat%8)*8 = 64-8*(len.toNat%8) by omega, Nat.mul_comm (len.toNat%8) 8,
    inputByte_join _ _ (len.toNat%8) k (by omega) hk]
  rw [show w64 j - (len >>> 3) = nth from rfl]
  split
  · split
    · rw [part_zero key _ (by omega), inputByte_zero]
    · rw [show nth - 1#64 = w64 ((8*j+k-len.toNat)/8) by
            apply BitVec.eq_of_toNat_eq; rw [w64_toNat (by omega)]; omega,
          show 8-len.toNat%8+k = (8*j+k-len.toNat)%8 by omega]
  · split
    · rw [part_zero key _ (by omega), inputByte_zero]
    · rw [show nth = w64 ((8*j+k-len.toNat)/8) by
            apply BitVec.eq_of_toNat_eq; rw [w64_toNat (by omega)]; omega,
          show k-len.toNat%8 = (8*j+k-len.toNat)%8 by omega]

theorem tailWord_inRange (mem : Heap) (msg dataAt len : Word) (key : Dg) (j k : Nat)
    (hk : k < 8) (hj : 8*j+k < len.toNat+32) (small : len.toNat < 2^32)
    (fit : dataAt.toNat + len.toNat < 2^64) :
    inputByte (tailWord mem msg dataAt len key (w64 j)) k =
      if 8*j+k < len.toNat then (byteAtSpec mem msg (dataAt + w64 (8*j+k))).setWidth 8
      else inputByte (keyPart key (w64 ((8*j+k-len.toNat)/8))) ((8*j+k-len.toNat)%8) := by
  have low : (w64 j <<< 3).toNat = 8*j := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w64_toNat (by omega)]
    omega
  have next : ((w64 j <<< 3) + 8#64).toNat = 8*j+8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, low]
    omega
  have offset : w64 j <<< 3 = w64 (8*j) := by
    apply BitVec.eq_of_toNat_eq
    rw [low, w64_toNat (by omega)]
  simp only [tailWord, low, next]
  rw [inputByte_xor, key_byte key len j k hk small hj]
  by_cases data : 8*j+k < len.toNat
  · have idx : (dataAt + (w64 j <<< 3)).toNat + k < 2^64 := by
      rw [BitVec.toNat_add, low]
      omega
    have read := eightAtSpec_byte mem msg (dataAt + (w64 j <<< 3)) k hk idx
    rw [BitVec.add_assoc, offset, ← MlDsaBook.w64_add] at read
    simp only [offset, data, show 8*j < len.toNat by omega, ↓reduceIte, BitVec.xor_zero]
    split
    · exact read
    · rw [inputByte_mask _ _ k hk, ite_eq_left (by omega)]
      exact read
  · simp only [data, ↓reduceIte]
    have zero : inputByte (if 8*j < len.toNat then
        if 8*j+8 ≤ len.toNat then eightAtSpec mem msg (dataAt + (w64 j <<< 3))
        else eightAtSpec mem msg (dataAt + (w64 j <<< 3)) &&& (byteShlSpec 1#64 len - 1#64)
        else 0#64) k = 0#8 := by
      split
      · split
        · omega
        rw [inputByte_mask _ _ k hk, ite_eq_right (by omega)]
      · exact inputByte_zero k
    rw [zero, BitVec.zero_xor]

#assert_std_axioms inputByte_mask tailWord_inRange

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
