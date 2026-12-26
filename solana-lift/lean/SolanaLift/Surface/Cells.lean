-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.MemLaws
import Dsig.Tactics.StdAxioms

/-!
# The input region as 64-bit words

`bytesOf f n` is the little-endian bytes of the words `f 0 .. f (n - 1)`. A load from them at any offset is a run of the
words' bits (`rd_bytesOf`), and a store changes such a run (`wr_bytesOf`), also where it crosses from one word into the
next.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (Flat get!_set! get!_write get!_writeW halves16 halves32 halves64)

set_option autoImplicit false

/-- Bit `i` of the words, the lowest bit of word 0 first. -/
def bitAt (f : Nat → BitVec 64) (i : Nat) : Bool := (f (i / 64)).getLsbD (i % 64)

def byteOf (f : Nat → BitVec 64) (i : Nat) : UInt8 := ⟨(f (i / 8)).extractLsb' (8 * (i % 8)) 8⟩

def bytesOf (f : Nat → BitVec 64) (n : Nat) : ByteArray := ⟨Array.ofFn (n := 8 * n) fun i => byteOf f i.val⟩

theorem bytesOf_size (f : Nat → BitVec 64) (n : Nat) : (bytesOf f n).size = 8 * n := by simp [bytesOf, ByteArray.size]

theorem bytesOf_get (f : Nat → BitVec 64) {n i : Nat} (h : i < 8 * n) : (bytesOf f n).get! i = byteOf f i := by
  simp [bytesOf, ByteArray.get!, getElem!_pos, h]

theorem byteOf_bit (f : Nat → BitVec 64) (i k : Nat) (hk : k < 8) : (byteOf f i).toBitVec.getLsbD k = bitAt f (8 * i + k) := by
  unfold byteOf bitAt
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hk, Bool.true_and, show (8 * i + k) / 64 = i / 8 by omega,
    show (8 * i + k) % 64 = 8 * (i % 8) + k by omega]

/-- Byte `i` of a word, in its place, at bit `t` of byte `j`. -/
theorem placed_bit (x : UInt8) (i j t : Nat) (hi : i < 8) (hj : j < 8) (ht : t < 8) :
    ((x.toUInt64 <<< (UInt64.ofNat (8 * i))).toBitVec).getLsbD (8 * j + t) = (decide (i = j) && x.toBitVec.getLsbD t) := by
  have e : ((UInt64.ofNat (8 * i)).toBitVec % 64).toNat = 8 * i := by
    rw [BitVec.toNat_umod, UInt64.toNat_toBitVec, UInt64.toNat_ofNat']
    simp; omega
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', e, UInt8.toBitVec_toUInt64, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases c : i = j
  · subst c
    simp [show 8 * i + t < 64 by omega, show 8 * i + t - 8 * i = t by omega, show t < 64 by omega]
  · by_cases l : i < j
    · rw [BitVec.getLsbD_of_ge _ (8 * j + t - 8 * i) (by omega)]
      simp [c]
    · simp [c, show 8 * j + t < 8 * i by omega]

/-- The bits of a load. -/
theorem rd_bit (b : ByteArray) (w : MemWidth) (o k : Nat) (hk : k < 64) :
    (rd b w o).toBitVec.getLsbD k = (decide (k < 8 * len w) && (b.get! (o + k / 8)).toBitVec.getLsbD (k % 8)) := by
  obtain ⟨j, t, ht, hj, rfl⟩ : ∃ j t, t < 8 ∧ j < 8 ∧ k = 8 * j + t := ⟨k / 8, k % 8, by omega, by omega, by omega⟩
  rw [show (8 * j + t) / 8 = j by omega, show (8 * j + t) % 8 = t by omega]
  have p0 : ∀ x : UInt8, x.toUInt64.toBitVec.getLsbD (8 * j + t) = (decide (0 = j) && x.toBitVec.getLsbD t) := fun x => by
    have := placed_bit x 0 j t (by decide) hj ht
    simpa using this
  have p1 : ∀ x : UInt8, (x.toUInt64 <<< 8).toBitVec.getLsbD (8 * j + t) = (decide (1 = j) && x.toBitVec.getLsbD t) := fun x => placed_bit x 1 j t (by decide) hj ht
  have p2 : ∀ x : UInt8, (x.toUInt64 <<< 16).toBitVec.getLsbD (8 * j + t) = (decide (2 = j) && x.toBitVec.getLsbD t) := fun x => placed_bit x 2 j t (by decide) hj ht
  have p3 : ∀ x : UInt8, (x.toUInt64 <<< 24).toBitVec.getLsbD (8 * j + t) = (decide (3 = j) && x.toBitVec.getLsbD t) := fun x => placed_bit x 3 j t (by decide) hj ht
  have p4 : ∀ x : UInt8, (x.toUInt64 <<< 32).toBitVec.getLsbD (8 * j + t) = (decide (4 = j) && x.toBitVec.getLsbD t) := fun x => placed_bit x 4 j t (by decide) hj ht
  have p5 : ∀ x : UInt8, (x.toUInt64 <<< 40).toBitVec.getLsbD (8 * j + t) = (decide (5 = j) && x.toBitVec.getLsbD t) := fun x => placed_bit x 5 j t (by decide) hj ht
  have p6 : ∀ x : UInt8, (x.toUInt64 <<< 48).toBitVec.getLsbD (8 * j + t) = (decide (6 = j) && x.toBitVec.getLsbD t) := fun x => placed_bit x 6 j t (by decide) hj ht
  have p7 : ∀ x : UInt8, (x.toUInt64 <<< 56).toBitVec.getLsbD (8 * j + t) = (decide (7 = j) && x.toBitVec.getLsbD t) := fun x => placed_bit x 7 j t (by decide) hj ht
  cases w
  · simp only [rd, readRegionBytes, len, MemWidth.bytes, UInt64.reduceToNat, p0]
    rcases (by omega : j = 0 ∨ 0 < j) with rfl | h
    · simp [show t < 8 by omega]
    · simp [show ¬ 0 = j by omega, show ¬ 8 * j + t < 8 by omega]
  · simp only [rd, readRegionBytes, readU16LE, halves16, len, MemWidth.bytes, UInt64.reduceToNat, UInt64.toBitVec_or, BitVec.getLsbD_or, p0, p1]
    rcases (by omega : j = 0 ∨ j = 1 ∨ 1 < j) with rfl | rfl | h
    · simp [show t < 16 by omega]
    · simp [show 8 + t < 16 by omega]
    · simp [show ¬ 0 = j by omega, show ¬ 1 = j by omega, show ¬ 8 * j + t < 16 by omega]
  · simp only [rd, readRegionBytes, readU32LE, halves32, len, MemWidth.bytes, UInt64.reduceToNat, UInt64.toBitVec_or, BitVec.getLsbD_or, p0, p1, p2, p3]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 3 < j) with rfl | rfl | rfl | rfl | h
    · simp [show t < 32 by omega]
    · simp [show 8 + t < 32 by omega]
    · simp [show 16 + t < 32 by omega]
    · simp [show 24 + t < 32 by omega]
    · simp [show ¬ 0 = j by omega, show ¬ 1 = j by omega, show ¬ 2 = j by omega, show ¬ 3 = j by omega, show ¬ 8 * j + t < 32 by omega]
  · simp only [rd, readRegionBytes, readU64LE, readU32LE, halves32, halves64, len, MemWidth.bytes, UInt64.reduceToNat, UInt64.toBitVec_or, BitVec.getLsbD_or,
      p0, p1, p2, p3, p4, p5, p6, p7, Nat.add_assoc, Nat.reduceAdd]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [show t < 64 by omega]
    · simp [show 8 + t < 64 by omega]
    · simp [show 16 + t < 64 by omega]
    · simp [show 24 + t < 64 by omega]
    · simp [show 32 + t < 64 by omega]
    · simp [show 40 + t < 64 by omega]
    · simp [show 48 + t < 64 by omega]
    · simp [show 56 + t < 64 by omega]

theorem rd_bytesOf (f : Nat → BitVec 64) {n o : Nat} (w : MemWidth) (h : o + len w ≤ 8 * n) (k : Nat) (hk : k < 64) :
    (rd (bytesOf f n) w o).toBitVec.getLsbD k = (decide (k < 8 * len w) && bitAt f (8 * o + k)) := by
  rw [rd_bit _ _ _ _ hk]
  by_cases c : k < 8 * len w
  · rw [bytesOf_get f (by omega), byteOf_bit _ _ _ (by omega), show 8 * (o + k / 8) + k % 8 = 8 * o + k by omega]
  · simp [c]

theorem and255 (x : UInt8) : x &&& 255 = x := UInt8.eq_of_toBitVec_eq (BitVec.and_allOnes (x := x.toBitVec))

/-- The bytes after a store of any width. -/
theorem wr_get (b : ByteArray) (w : MemWidth) (i j : Nat) (v : UInt64) (h : i + len w ≤ b.size) :
    (writeBytesLE b i w v).get! j = if i ≤ j ∧ j < i + len w then (v >>> (8 * UInt64.ofNat (j - i))).toUInt8 else b.get! j := by
  have sz : ∀ (b : ByteArray) k x, (b.set! k x).size = b.size := fun b k x => by
    rcases b with ⟨d⟩; simp [ByteArray.set!, ByteArray.size]
  cases w
  · have h : i + 1 ≤ b.size := h
    show (b.set! i (v &&& 0xFF).toUInt8).get! j = if i ≤ j ∧ j < i + 1 then (v >>> (8 * UInt64.ofNat (j - i))).toUInt8 else b.get! j
    simp only [get!_set!]
    by_cases c : i = j
    · subst c
      rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.sub_self]
      simp [and255]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · have h : i + 2 ≤ b.size := h
    show ((b.set! i (v &&& 0xFF).toUInt8).set! (i + 1) ((v >>> 8) &&& 0xFF).toUInt8).get! j =
      if i ≤ j ∧ j < i + 2 then (v >>> (8 * UInt64.ofNat (j - i))).toUInt8 else b.get! j
    simp only [get!_set!, sz]
    by_cases c : i = j
    · subst c
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), Nat.sub_self]
      simp [and255]
    · by_cases c' : i + 1 = j
      · subst c'
        rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
        simp [and255]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · exact get!_writeW (.inr rfl) b i j v h
  · exact get!_writeW (.inl rfl) b i j v h

theorem shr_byte_bit (v : UInt64) (m k : Nat) (hm : m < 8) (hk : k < 8) :
    ((v >>> (8 * UInt64.ofNat m)).toUInt8).toBitVec.getLsbD k = v.toBitVec.getLsbD (8 * m + k) := by
  have e : ((8 * UInt64.ofNat m).toBitVec % 64).toNat = 8 * m := by
    rw [BitVec.toNat_umod, UInt64.toNat_toBitVec, UInt64.toNat_mul, UInt64.toNat_ofNat']
    simp; omega
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', e, BitVec.getLsbD_ushiftRight,
    decide_eq_true hk, Bool.true_and]

/-- A store changes the run of bits it covers. -/
theorem wr_bytesOf {f g : Nat → BitVec 64} {n o : Nat} (w : MemWidth) (v : UInt64) (h : o + len w ≤ 8 * n)
    (hg : ∀ i, i < 64 * n → bitAt g i = if 8 * o ≤ i ∧ i < 8 * (o + len w) then v.toBitVec.getLsbD (i - 8 * o) else bitAt f i) :
    writeBytesLE (bytesOf f n) o w v = bytesOf g n := by
  have l8 := (len_pos w).2
  apply bytes_ext (by rw [writeBytesLE_size, bytesOf_size, bytesOf_size])
  intro i
  rw [wr_get _ _ _ _ _ (by rw [bytesOf_size]; exact h)]
  by_cases c : i < 8 * n
  · rw [bytesOf_get g c, bytesOf_get f c]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [byteOf_bit g i k hk, hg _ (by omega)]
    by_cases d : o ≤ i ∧ i < o + len w
    · rw [ite_eq_left d, ite_eq_left (by omega), shr_byte_bit _ _ _ (by omega) hk]
      congr 1; omega
    · rw [ite_eq_right d, ite_eq_right (by omega), byteOf_bit f i k hk]
  · rw [ite_eq_right (by omega)]
    have : ∀ f : Nat → BitVec 64, (bytesOf f n).get! i = default := fun f => by
      simp [bytesOf, ByteArray.get!, c]
    rw [this, this]

theorem bytesOf_congr {f g : Nat → BitVec 64} {n : Nat} (h : ∀ i, i < n → f i = g i) : bytesOf f n = bytesOf g n := by
  apply bytes_ext (by rw [bytesOf_size, bytesOf_size])
  intro i
  by_cases c : i < 8 * n
  · rw [bytesOf_get g c, bytesOf_get f c, byteOf, byteOf, h _ (by omega)]
  · simp [bytesOf, ByteArray.get!, c]

/-- The words are determined by their bytes. -/
theorem bytesOf_inj {f g : Nat → BitVec 64} {n : Nat} (h : bytesOf f n = bytesOf g n) : ∀ i, i < n → f i = g i := by
  intro i hi
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have e := congrArg (fun b : ByteArray => (b.get! (8 * i + k / 8)).toBitVec.getLsbD (k % 8)) h
  rw [bytesOf_get f (by omega), bytesOf_get g (by omega), byteOf_bit f _ _ (by omega), byteOf_bit g _ _ (by omega), bitAt, bitAt,
    show (8 * (8 * i + k / 8) + k % 8) / 64 = i by omega, show (8 * (8 * i + k / 8) + k % 8) % 64 = k by omega] at e
  exact e

#assert_std_axioms rd_bytesOf wr_bytesOf bytesOf_inj

end SolanaLift.Surface
