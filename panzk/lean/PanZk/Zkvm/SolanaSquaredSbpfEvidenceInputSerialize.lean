-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputLegacy
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputTailBytes

/-! Serialize the projected account columns in physical instruction order.
The instruction bytes and the program id are appended separately, without
aligning their boundary or extending the final partial word. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

def inputBytes (n : Nat) (f : Nat → BitVec 8) : ByteArray :=
  ⟨((List.range n).map fun i => UInt8.ofBitVec (f i)).toArray⟩

theorem inputBytes_size (n : Nat) (f : Nat → BitVec 8) : (inputBytes n f).size = n := by
  rw [inputBytes, ← ByteArray.size_data]
  simp

theorem inputBytes_get (n : Nat) (f : Nat → BitVec 8) (i : Nat) (h : i < n) :
    ((inputBytes n f).get! i).toBitVec = f i := by
  change (inputBytes n f).data[i]!.toBitVec = f i
  rw [getElem!_pos _ _ (by simp [inputBytes, h])]
  simp [inputBytes]

def legacyRecordBytes (mem : Heap) (p i : Word) :=
  inputBytes (8 * recordWords mem p i) fun j => inputByte (legacyRecordWord mem p i (j/8)) (j%8)

def legacyPrefix (mem : Heap) (p : Word) : Nat → ByteArray
  | 0 => inputBytes 8 (inputByte (places mem p))
  | k+1 => legacyPrefix mem p k ++ legacyRecordBytes mem p (w64 k)

def legacyInstruction (mem : Heap) (p dataAt len : Word) :=
  inputBytes len.toNat fun i => (byteAtSpec mem (inputMsg mem p) (dataAt + w64 i)).setWidth 8

def legacyProgram (key : Dg) :=
  inputBytes 32 fun i => inputByte (keyPart key (w64 (i/8))) (i%8)

def legacyBytes (mem : Heap) (p dataAt len : Word) (key : Dg) : ByteArray :=
  legacyPrefix mem p (places mem p).toNat ++ inputBytes 8 (inputByte len) ++
    (legacyInstruction mem p dataAt len ++ legacyProgram key)

variable {mem : Heap} {p dataAt len : Word} {key : Dg} {pos : Nat} {w : Word}

theorem legacyPrefix_size (mem : Heap) (p : Word) (n : Nat) :
    (legacyPrefix mem p n).size = 8 * recordStart mem p n := by
  induction n with
  | zero => rw [legacyPrefix, recordStart, inputBytes_size]
  | succ n ih =>
    rw [legacyPrefix, ByteArray.size_append, ih, legacyRecordBytes, inputBytes_size,
      recordStart, Nat.mul_add]
    rfl

theorem legacyBytes_size (mem : Heap) (p dataAt len : Word) (key : Dg) :
    (legacyBytes mem p dataAt len key).size =
      8 * recordStart mem p (places mem p).toNat + len.toNat + 40 := by
  simp only [legacyBytes, ByteArray.size_append, legacyPrefix_size, legacyInstruction,
    legacyProgram, inputBytes_size]
  omega

private theorem left_byte (a b : ByteArray) (i : Nat) (h : i < a.size) :
    (a ++ b).get! i = a.get! i := by
  change (a ++ b).data[i]! = a.data[i]!
  rw [getElem!_pos _ _ (by rw [ByteArray.size_data, ByteArray.size_append]; omega),
    getElem!_pos _ _ (by rw [ByteArray.size_data]; exact h)]
  exact ByteArray.getElem_append_left h

private theorem right_byte (a b : ByteArray) (i : Nat) (h : i < b.size) :
    (a ++ b).get! (a.size+i) = b.get! i := by
  have eq (x : ByteArray) (j : Nat) (hj : j < x.size) : x.get! j = x[j] :=
    getElem!_pos x.data j hj
  rw [eq _ _ (by rw [ByteArray.size_append]; omega), ByteArray.getElem_append_right (by omega),
    eq _ _ h]
  simp

private theorem prefix_byte {m n i : Nat} (le : m ≤ n) (hi : i < 8 * recordStart mem p m) :
    (legacyPrefix mem p n).get! i = (legacyPrefix mem p m).get! i ∧
    i < 8 * recordStart mem p n := by
  induction le with
  | refl => exact ⟨rfl, hi⟩
  | step _ ih =>
    rw [legacyPrefix, left_byte _ _ _ (by rw [legacyPrefix_size]; exact ih.2), recordStart]
    exact ⟨ih.1, by omega⟩

private theorem prefix_read {m i : Nat} (le : m ≤ (places mem p).toNat)
    (hi : i < 8 * recordStart mem p m) :
    (legacyBytes mem p dataAt len key).get! i = (legacyPrefix mem p m).get! i := by
  obtain ⟨val, lt⟩ := prefix_byte le hi
  rw [legacyBytes, left_byte _ _ _ (by rw [ByteArray.size_append, legacyPrefix_size]; omega),
    left_byte _ _ _ (by rw [legacyPrefix_size]; exact lt), val]

private theorem instruction_byte (small : len.toNat < 2^32)
    (fit : dataAt.toNat + len.toNat < 2^64) (j k : Nat) (hk : k < 8)
    (lt : 8*j+k < len.toNat+32) :
    ((legacyInstruction mem p dataAt len ++ legacyProgram key).get! (8*j+k)).toBitVec =
      inputByte (tailWord mem (inputMsg mem p) dataAt len key (w64 j)) k := by
  rw [tailWord_inRange _ _ _ _ _ j k hk lt small fit]
  split
  · rename_i h
    rw [left_byte _ _ _ (by rw [legacyInstruction, inputBytes_size]; exact h),
      legacyInstruction, inputBytes_get _ _ _ h]
  · rename_i h
    have b := right_byte (legacyInstruction mem p dataAt len) (legacyProgram key)
      (8*j+k-len.toNat) (by rw [legacyProgram, inputBytes_size]; omega)
    rw [show (legacyInstruction mem p dataAt len).size = len.toNat from inputBytes_size ..,
      Nat.add_sub_of_le (by omega)] at b
    rw [b, legacyProgram, inputBytes_get _ _ _ (by omega)]

theorem LegacyWord.bytes (h : LegacyWord mem p dataAt len key pos w)
    (small : len.toNat < 2^32) (fit : dataAt.toNat + len.toNat < 2^64)
    (k : Nat) (hk : k < 8) (lt : 8*pos+k < (legacyBytes mem p dataAt len key).size) :
    ((legacyBytes mem p dataAt len key).get! (8*pos+k)).toBitVec = inputByte w k := by
  cases h with
  | head =>
    rw [prefix_read (Nat.zero_le _) (by rw [recordStart]; omega), legacyPrefix,
      inputBytes_get _ _ _ (by omega)]
    rw [Nat.mul_zero, Nat.zero_add]
  | record i j hi hj =>
    rw [prefix_read (m := i+1) hi (by rw [recordStart]; omega), legacyPrefix]
    have b := right_byte (legacyPrefix mem p i) (legacyRecordBytes mem p (w64 i)) (8*j+k)
      (by rw [legacyRecordBytes, inputBytes_size]; exact (show 8*j+k < 8*recordWords mem p (w64 i) by
        change j < recordWords mem p (w64 i) at hj
        omega))
    rw [legacyPrefix_size] at b
    rw [Nat.mul_add, Nat.add_assoc, b, legacyRecordBytes, inputBytes_get _ _ _ (by
      change j < recordWords mem p (w64 i) at hj
      omega)]
    rw [show (8*j+k)/8 = j by omega, show (8*j+k)%8 = k by omega]
    rfl
  | tail j _ =>
    rw [legacyBytes_size] at lt
    rw [legacyBytes]
    cases j with
    | zero =>
      rw [left_byte _ _ _ (by rw [ByteArray.size_append, legacyPrefix_size, inputBytes_size]; omega),
        Nat.add_zero, ← legacyPrefix_size, right_byte _ _ _ (by rw [inputBytes_size]; exact hk),
        inputBytes_get _ _ _ hk]
      rfl
    | succ j =>
      have l : 8*j+k < len.toNat+32 := by omega
      have b := right_byte (legacyPrefix mem p (places mem p).toNat ++ inputBytes 8 (inputByte len))
        (legacyInstruction mem p dataAt len ++ legacyProgram key) (8*j+k)
        (by rw [ByteArray.size_append, legacyInstruction, legacyProgram, inputBytes_size, inputBytes_size]; exact l)
      rw [ByteArray.size_append, legacyPrefix_size, inputBytes_size] at b
      rw [show 8*(recordStart mem p (places mem p).toNat+(j+1))+k =
          8*recordStart mem p (places mem p).toNat+8+(8*j+k) by omega, b]
      exact instruction_byte small fit j k hk l

#assert_std_axioms legacyBytes_size LegacyWord.bytes

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
