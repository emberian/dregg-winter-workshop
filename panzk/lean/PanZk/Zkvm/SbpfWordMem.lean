-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfWordSem

/-!
# Little-endian reads and writes of the sBPF word machine

`readLE` bit by bit and as a number, `writeLE` byte by byte, and the read of what was written.
-/

namespace PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

/-- Bit `i` of an `n`-byte read is bit `i % 8` of byte `i / 8`. -/
theorem getLsbD_readLE (m : Bytes) (n : Nat) : ∀ (va : Word) (i : Nat),
    (readLE m va n).getLsbD i =
      (decide (i < 64) && decide (i < 8 * n) &&
        (m (va + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)) := by
  induction n with
  | zero => intro va i; simp [readLE]
  | succ n ih =>
    intro va i
    simp only [readLE, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, ih]
    by_cases h64 : i < 64
    · by_cases h8 : i < 8
      · have e0 : i / 8 = 0 := by omega
        have e1 : i % 8 = i := by omega
        have e2 : i < 8 * (n + 1) := by omega
        simp [h64, h8, e0, e1, e2]
      · have e0 : va + 1#64 + BitVec.ofNat 64 ((i - 8) / 8) = va + BitVec.ofNat 64 (i / 8) := by
          have : i / 8 = 1 + (i - 8) / 8 := by omega
          rw [this, BitVec.ofNat_add, BitVec.add_assoc]
        have e1 : (i - 8) % 8 = i % 8 := by omega
        have e2 : (m va).getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
        have e3 : i - 8 < 64 := by omega
        have e4 : (i - 8 < 8 * n) = (i < 8 * (n + 1)) := by apply propext; omega
        simp [h64, h8, e0, e1, e2, e3, e4]
    · simp [h64]

/-- A load reads only bytes: two memories that agree on the accessed bytes load the same value. -/
theorem readLE_congr (m m' : Bytes) (va : Word) (n : Nat)
    (h : ∀ k, k < n → m (va + BitVec.ofNat 64 k) = m' (va + BitVec.ofNat 64 k)) :
    readLE m va n = readLE m' va n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [getLsbD_readLE, getLsbD_readLE]
  by_cases hi : i < 8 * n
  · rw [h (i / 8) (by omega)]
  · simp [hi]

/-- Byte `k` of an `n`-byte write. -/
theorem writeLE_at (m : Bytes) (va v : Word) (n k : Nat) (hk : k < n) (hk64 : k < 2 ^ 64) :
    writeLE m va n v (va + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8 := by
  have e : (va + BitVec.ofNat 64 k - va).toNat = k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  simp only [writeLE, e, hk, ↓reduceIte]

/-- A write leaves every byte outside `[va, va + n)`. -/
theorem writeLE_of_ge (m : Bytes) (va v : Word) (n : Nat) (a : Word) (h : n ≤ (a - va).toNat) :
    writeLE m va n v a = m a := by
  simp only [writeLE, Nat.not_lt.mpr h, ↓reduceIte]

/-- Reading back what was written: for `n ≤ 8`, the low `n` bytes of `v`. -/
theorem readLE_writeLE_self (m : Bytes) (va v : Word) (n : Nat) (hn : n ≤ 8) :
    readLE (writeLE m va n v) va n = v &&& (BitVec.allOnes 64 >>> (64 - 8 * n)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_readLE, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  by_cases h : i < 8 * n
  · rw [writeLE_at m va v n (i / 8) (by omega) (by omega)]
    have e : 8 * (i / 8) + i % 8 = i := by omega
    have e1 : i % 8 < 8 := by omega
    have e2 : 64 - 8 * n + i < 64 := by omega
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, e]
    simp only [hi, h, e1, e2, decide_true, Bool.true_and, Bool.and_true]
  · have e2 : ¬ 64 - 8 * n + i < 64 := by omega
    simp only [h, e2, decide_false, Bool.and_false, Bool.false_and]

theorem readLE_toNat_lt (m : Bytes) (va : Word) (n : Nat) :
    (readLE m va n).toNat < 2 ^ (8 * n) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [BitVec.testBit_toNat, getLsbD_readLE]
  simp [Nat.not_lt.mpr hi]

/-- A read as a number: the first byte plus 256 times the rest. -/
theorem readLE_toNat_succ (m : Bytes) (va : Word) (n : Nat) (hn : n < 8) :
    (readLE m va (n + 1)).toNat = (m va).toNat + 256 * (readLE m (va + 1#64) n).toNat := by
  have h0 := (m va).isLt
  have h1 : (readLE m (va + 1#64) n).toNat < 2 ^ 56 :=
    Nat.lt_of_lt_of_le (readLE_toNat_lt m _ n) (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [readLE, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft]
  rw [Nat.mod_eq_of_lt (a := (m va).toNat) (by omega),
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt h0, Nat.shiftLeft_eq]
  omega

end PanZk.Zkvm.SbpfWordSem
