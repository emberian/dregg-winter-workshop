import Trjitt.Decompile.Owner
import SolanaLift.Rows

/-!
# Bytes of the serialized input as 64-bit words

trjitt states its lifted relation over a `ByteArray` with `UInt64` reads. The
word programs of this workshop are stated over `BitVec 64`. These lemmas carry
facts between the two: a word read is determined bit for bit by its eight
bytes, and the two stores of the Transfer path leave every other read alone.
-/

namespace SolanaLift
open Trjitt Trjitt.Sbpf Trjitt.Decompile

/-- A circuit word as the machine integer trjitt reads. -/
def U (x : Word) : UInt64 := ⟨x⟩

@[simp] theorem U_toBitVec (x : Word) : (U x).toBitVec = x := rfl
@[simp] theorem U_toNat (x : Word) : (U x).toNat = x.toNat := rfl

theorem U_inj {x y : Word} (h : U x = U y) : x = y := congrArg UInt64.toBitVec h
theorem U_sub (x y : Word) : U x - U y = U (x - y) := rfl
theorem U_add (x y : Word) : U x + U y = U (x + y) := rfl

/-- Bit `8k + j` of a little-endian word read is bit `j` of its byte `k`. -/
theorem read_bit (b : ByteArray) (i k j : Nat) (hk : k < 8) (hj : j < 8) :
    (readU64LE b i).toBitVec.getLsbD (8 * k + j) = (b.get! (i + k)).toBitVec.getLsbD j := by
  unfold readU64LE readU32LE
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_or,
    BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have t8 : ((8 : UInt32).toBitVec % 32).toNat = 8 := by decide
  have t16 : ((16 : UInt32).toBitVec % 32).toNat = 16 := by decide
  have t24 : ((24 : UInt32).toBitVec % 32).toNat = 24 := by decide
  have t32 : ((32 : UInt64).toBitVec % 64).toNat = 32 := by decide
  simp only [t8, t16, t24, t32]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp (config := {decide := true})

/-- A masked, shifted word read fixes the byte the mask covers. The side
    condition is a closed statement about the mask and the two constants. -/
theorem byte_of_mask (b : ByteArray) (i k s : Nat) (m c : Word) (v : UInt8) (x : Word)
    (hk : k < 8) (read : readU64LE b i = U x) (h : (x >>> s) &&& m = c)
    (hm : ∀ j, j < 8 → s ≤ 8 * k ∧ m.getLsbD (8 * k - s + j) = true ∧
      c.getLsbD (8 * k - s + j) = v.toBitVec.getLsbD j) :
    b.get! (i + k) = v := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨le, mask, value⟩ := hm j hj
  have bit := congrArg (fun z : Word => z.getLsbD (8 * k - s + j)) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask, Bool.and_true] at bit
  rw [← read_bit b i k j hk hj, read, U_toBitVec, ← value, ← bit]
  congr 1
  omega

/-! ## The two balance stores

The token paths write two balance words: Transfer at 160 and 10664,
TransferChecked at 160 and 21088. -/

theorem read_after {i j : Nat} (b : ByteArray) (x y : UInt64) (p : Nat)
    (h₁ : p + 8 ≤ i ∨ i + 8 ≤ p) (h₂ : p + 8 ≤ j ∨ j + 8 ≤ p) :
    readU64LE (write64 (write64 b i x) j y) p = readU64LE b p := by
  unfold write64
  rw [Ir.readU64LE_writeBytesLE_disjoint _ _ _ _ _ (by change j + 8 ≤ p ∨ p + 8 ≤ j; omega),
    Ir.readU64LE_writeBytesLE_disjoint _ _ _ _ _ (by change i + 8 ≤ p ∨ p + 8 ≤ i; omega)]

theorem get_after {i j : Nat} (b : ByteArray) (x y : UInt64) (p : Nat)
    (h₁ : p < i ∨ i + 8 ≤ p) (h₂ : p < j ∨ j + 8 ≤ p) :
    (write64 (write64 b i x) j y).get! p = b.get! p := by
  rw [write64_outside _ _ (by unfold within64; omega), write64_outside _ _ (by unfold within64; omega)]

theorem read_debit {i j : Nat} (b : ByteArray) (x y : UInt64) (apart : i + 8 ≤ j ∨ j + 8 ≤ i)
    (size : i + 8 ≤ b.size) :
    readU64LE (write64 (write64 b i x) j y) i = x := by
  unfold write64
  rw [Ir.readU64LE_writeBytesLE_disjoint _ _ _ _ _ (by change j + 8 ≤ i ∨ i + 8 ≤ j; omega)]
  exact read64_write64 b i x size

theorem read_credit {i j : Nat} (b : ByteArray) (x y : UInt64) (size : j + 8 ≤ b.size) :
    readU64LE (write64 (write64 b i x) j y) j = y :=
  read64_write64 _ j y (by rw [write64_size]; exact size)

end SolanaLift
