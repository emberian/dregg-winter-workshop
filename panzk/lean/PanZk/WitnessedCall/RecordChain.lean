import PanZk.WitnessedCall.RecordStream
import PanZk.WitnessedCall.RecordKdf

/-! # `PanZk.WitnessedCall.RecordChain` — the record regions `rec_start`, `chunk`, `rec_end`

The words `rec_start` computes for a record's header, nonce and one-time key, stated against the
specification (`Statement.recordNonce`, `Primitives.chacha20Block`, `polyClamp`):

* `hdrWord_eq`: the header word the region builds from the ciphertext length `n < 2^16 - 16` is
  the five bytes `23 3 3 (n + 16)/256 (n + 16)%256`, little-endian;
* `recordNonce_split`: the record nonce of a 12-byte IV and a 64-bit sequence number is the IV's
  first four bytes, then its last eight xored with the sequence number's big-endian bytes. -/

namespace PanZk.WitnessedCall.RecordBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmRefine (maskOf SRec)
open PanZk.Zkvm.WordCompile (ShiftOp)
open PanZk.WitnessedCall.Text (streamByte streamBytes byteOf byteOf_lt)

set_option autoImplicit false

/-! ## 1. The header word -/

theorem xor_two_pow_mul (a b k : Nat) (hb : b < 2 ^ k) : (2 ^ k * a) ^^^ b = 2 ^ k * a + b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hb]
  have h0 : (2 ^ k * a).testBit j = if j < k then false else a.testBit (j - k) := by
    have := Nat.testBit_two_pow_mul_add a (Nat.two_pow_pos k) j
    simpa using this
  rw [h0]
  split
  · simp
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

/-- **The header word.** For a ciphertext length `c < 2^16 - 16`, the word `rec_start` compares
the header cell's first word against is the five header bytes `23 3 3` and `c + 16` big-endian. -/
theorem hdrWord_eq (c : BitVec 64) (hc : c.toNat < 2 ^ 16 - 16) :
    197399#64 ^^^ (ShiftOp.sll 24).eval ((ShiftOp.srl 8).eval (c + 16#64)) ^^^
        (ShiftOp.sll 32).eval ((c + 16#64) &&& 255#64) =
      BitVec.ofNat 64 (leNat [23, 3, 3, (c.toNat + 16) / 256, (c.toNat + 16) % 256]) := by
  have h16 : (c + 16#64).toNat = c.toNat + 16 := by rw [BitVec.toNat_add]; simp; omega
  apply BitVec.eq_of_toNat_eq
  simp only [ShiftOp.eval, show (24 : UInt8).toNat = 24 from rfl, show (32 : UInt8).toNat = 32 from rfl,
    show (8 : UInt8).toNat = 8 from rfl, show ¬ (24 ≥ 64) by decide, show ¬ (32 ≥ 64) by decide,
    show ¬ (8 ≥ 64) by decide, ↓reduceIte, BitVec.toNat_xor, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_and, h16, BitVec.toNat_ofNat]
  have ha : (c.toNat + 16) >>> 8 = (c.toNat + 16) / 256 := Nat.shiftRight_eq_div_pow _ _
  have hb : (c.toNat + 16) &&& 255 % 2 ^ 64 = (c.toNat + 16) % 256 := by
    rw [show 255 % 2 ^ 64 = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rw [ha, hb, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have la : (c.toNat + 16) / 256 < 256 := by omega
  have lb : (c.toNat + 16) % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (show (c.toNat + 16) / 256 * 2 ^ 24 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (c.toNat + 16) % 256 * 2 ^ 32 < 2 ^ 64 by omega),
    show 197399 % 2 ^ 64 = 197399 by decide]
  have e1 : 197399 ^^^ (c.toNat + 16) / 256 * 2 ^ 24 = 2 ^ 24 * ((c.toNat + 16) / 256) + 197399 := by
    rw [Nat.xor_comm, Nat.mul_comm]; exact xor_two_pow_mul _ _ _ (by decide)
  rw [e1, Nat.xor_comm, Nat.mul_comm _ (2 ^ 32), xor_two_pow_mul _ _ _ (by omega)]
  simp only [leNat, List.foldr]
  omega

/-! ## 2. The nonce -/

theorem leBytes_length' (k n : Nat) : (leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [leBytes, ih]

theorem leBytes_zero (k : Nat) : leBytes k 0 = List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [leBytes, ih, List.replicate_succ]

theorem leBytes_getD (k n i : Nat) (hi : i < k) : (leBytes k n).getD i 0 = n / 256 ^ i % 256 := by
  induction k generalizing n i with
  | zero => omega
  | succ k ih =>
    match i with
    | 0 => simp [leBytes]
    | i + 1 =>
      simp only [leBytes, List.getD_cons_succ]
      rw [ih _ _ (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (256 ^ i) 256]

/-- **The record nonce, split.** RFC 8446 §5.3's nonce of a 12-byte IV and a sequence number
below `2^64` is the IV's first four bytes, then its last eight xored with the sequence number's
eight big-endian bytes. -/
theorem recordNonce_split (iv : Bytes) (hiv : iv.length = 12) (seq : Nat) (hs : seq < 2 ^ 64) :
    recordNonce iv seq = iv.take 4 ++ ((iv.drop 4).zip (beBytes 8 seq)).map fun p => p.1 ^^^ p.2 := by
  have hb : beBytes 12 seq = List.replicate 4 0 ++ beBytes 8 seq := by
    rw [beBytes, beBytes, show 12 = 8 + 4 from rfl, leBytes_add,
      Nat.div_eq_of_lt (show seq < 256 ^ 8 by simpa using hs), leBytes_zero]
    simp
  rw [recordNonce, hb, ← List.take_append_drop 4 iv, List.zip_append (by simp [hiv]), List.map_append]
  congr 1
  · rw [List.take_append_drop]
    apply List.ext_getElem (by simp [hiv])
    intro i h1 h2
    rcases i with _ | _ | _ | _ | i
    any_goals simp_all
    simp [List.length_take] at h2; omega
  · rw [List.take_append_drop]

end PanZk.WitnessedCall.RecordBook
