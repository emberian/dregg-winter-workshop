-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputBytes

/-! Byte projections use the same little-endian convention as HasWord. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

def inputByte (x : Word) (k : Nat) : BitVec 8 := (x >>> (8*k)).setWidth 8

theorem inputByte_bit (x : Word) (k b : Nat) (hb : b < 8) :
    (inputByte x k).getLsbD b = x.getLsbD (8*k+b) := by
  rw [inputByte, BitVec.getLsbD_setWidth, decide_eq_true hb, Bool.true_and,
    BitVec.getLsbD_ushiftRight]

theorem inputByte_xor (x y : Word) (k : Nat) :
    inputByte (x ^^^ y) k = inputByte x k ^^^ inputByte y k := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [inputByte_bit _ _ _ hb, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    inputByte_bit _ _ _ hb, inputByte_bit _ _ _ hb]

theorem inputByte_zero (k : Nat) : inputByte 0#64 k = 0#8 := by simp [inputByte]

theorem inputByte_join (x y : Word) (r k : Nat) (hr : r ≤ 8) (hk : k < 8) :
    inputByte ((x >>> (64 - 8*r)) ^^^ (y <<< (8*r))) k =
      if k < r then inputByte x (8-r+k) else inputByte y (k-r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [inputByte_bit _ _ _ hb, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  split
  · simp only [show 8*k+b < 64 by omega, show 8*k+b < 8*r by omega, decide_true, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.xor_false, inputByte_bit _ _ _ hb,
      show 64-8*r+(8*k+b) = 8*(8-r+k)+b by omega]
  · simp only [show 8*k+b < 64 by omega, show ¬ 8*k+b < 8*r by omega,
      decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_xor,
      BitVec.getLsbD_of_ge x (64-8*r+(8*k+b)) (by omega),
      show 8*k+b-8*r = 8*(k-r)+b by omega, inputByte_bit _ _ _ hb]

theorem byteAtSpec_byte (mem : Heap) (p i : Word) :
    (byteAtSpec mem p i).setWidth 8 = inputByte (wordAtSpec mem p (i >>> 3)) (i.toNat % 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [byteAtSpec, byteShrSpec, BitVec.getLsbD_setWidth, decide_eq_true hb, Bool.true_and,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, inputByte_bit _ _ _ hb, Nat.mul_comm _ 8]
  have h : (255#64).getLsbD b = true := by
    rw [← BitVec.testBit_toNat, show (255#64).toNat = 2^8-1 by rfl,
      Nat.testBit_two_pow_sub_one, decide_eq_true hb]
  rw [h, Bool.and_true]

theorem byteAtSpec_small (mem : Heap) (p i : Word) : (byteAtSpec mem p i).toNat < 256 := by
  rw [byteAtSpec, BitVec.toNat_and]
  exact Nat.and_lt_two_pow _ (by decide : (255#64).toNat < 2^8)

theorem inputByte_complement (i : Word) : (~~~i).toNat % 8 = 7 - i.toNat % 8 := by
  have := i.isLt
  rw [BitVec.toNat_not]
  omega

theorem eightAtSpec_byte (mem : Heap) (p i : Word) (k : Nat) (hk : k < 8)
    (small : i.toNat + k < 2^64) :
    inputByte (eightAtSpec mem p i) k = (byteAtSpec mem p (i + w64 k)).setWidth 8 := by
  have sum : (i + w64 k).toNat = i.toNat + k := by
    rw [BitVec.toNat_add, w64_toNat (by omega), Nat.mod_eq_of_lt small]
  rw [byteAtSpec_byte, sum]
  simp only [eightAtSpec, byteShrSpec, byteShlSpec, inputByte_complement,
    ← BitVec.shiftLeft_add, show 8 + (7-i.toNat%8)*8 = 8*(8-i.toNat%8) by omega,
    show i.toNat%8*8 = 64-8*(8-i.toNat%8) by omega, inputByte_join _ _ (8-i.toNat%8) k (by omega) hk]
  split
  · have idx : (i + w64 k) >>> 3 = i >>> 3 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, sum]
      omega
    rw [idx, show 8-(8-i.toNat%8)+k = (i.toNat+k)%8 by omega]
  · have idx : (i + w64 k) >>> 3 = (i >>> 3) + 1#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, sum]
      omega
    rw [idx, show k-(8-i.toNat%8) = (i.toNat+k)%8 by omega]

#assert_std_axioms inputByte_join byteAtSpec_byte byteAtSpec_small eightAtSpec_byte

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
