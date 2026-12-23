-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.SymStep
import SolanaLift.SbpfZkExec.SysBase
import SolanaLift.Sha256Stream

/-!
# Byte-level facts of the text, descriptor and hash syscalls

* `bytesAt`: the bytes of a slice of a buffer.
* `validUtf8_bytesAt`: the two UTF-8 checks agree.
* `sliceDescs_succ`: slice descriptors, as each machine reads them.

The byte lemmas `get!_eq`, `get!_extract`, ... and the streaming SHA-256 (`Streamed`,
`sha256_stream`) are in `SolanaLift.Sha256Stream`.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt

set_option autoImplicit false

/-! ## Bytes of a slice -/

/-- The `n` bytes of `buf` from `off`, as the word machine holds them. -/
def bytesAt (buf : ByteArray) (off n : Nat) : SbpfWordSem.ByteList :=
  byteList (buf.extract off (off + n))

theorem bytesAt_zero (buf : ByteArray) (off : Nat) : bytesAt buf off 0 = [] := by
  simp [bytesAt, byteList]

theorem bytesAt_succ (buf : ByteArray) (off n : Nat) (h : off + (n + 1) ≤ buf.size) :
    bytesAt buf off (n + 1) = (buf.get! off).toBitVec :: bytesAt buf (off + 1) n := by
  have e : buf.extract off (off + (n + 1)) =
      ⟨#[buf.get! off]⟩ ++ buf.extract (off + 1) (off + 1 + n) := by
    have hs : (⟨#[buf.get! off]⟩ : ByteArray).size = 1 := rfl
    apply ext_get!
    · simp only [ByteArray.size_extract, ByteArray.size_append, hs]; omega
    · intro i hi
      rw [ByteArray.size_extract] at hi
      rw [get!_extract _ _ _ _ (by omega) h]
      by_cases h0 : i = 0
      · subst h0
        rw [get!_append_left _ _ _ (by rw [hs]; omega)]
        rfl
      · rw [get!_append_right _ _ _ (by rw [hs]; omega)
          (by rw [ByteArray.size_extract, hs]; omega), hs, get!_extract _ _ _ _ (by omega) (by omega)]
        congr 1
        omega
  rw [bytesAt, e, byteList_append]
  simp [byteList, byteArray_toList, bytesAt]

theorem bytesAt_drop (buf : ByteArray) (off n k : Nat) (h : off + (n + k) ≤ buf.size) :
    (bytesAt buf off (n + k)).drop k = bytesAt buf (off + k) n := by
  induction k generalizing off with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, bytesAt_succ _ _ _ (by omega), List.drop_succ_cons, ih _ (by omega)]
    congr 1
    omega

/-! ## Text -/

theorem ite_false_eq_and (c : Prop) [Decidable c] (x : Bool) :
    (if c then x else false) = (decide c && x) := by
  by_cases h : c <;> simp [h]

theorem validUtf8_bytesAt (buf : ByteArray) (rem idx : Nat) (h : idx + rem ≤ buf.size) :
    SvmSyscalls.isValidUtf8Slice.go buf rem idx = SbpfWordSem.validUtf8 (bytesAt buf idx rem) := by
  induction rem using Nat.strongRecOn generalizing idx with
  | _ rem ih =>
  cases rem with
  | zero => rw [bytesAt_zero]; rfl
  | succ r =>
    rw [bytesAt_succ _ _ _ h, SvmSyscalls.isValidUtf8Slice.go.eq_def, SbpfWordSem.validUtf8.eq_def]
    have hb : ∀ x y : UInt8, (x == y) = (x.toBitVec == y.toBitVec) := by
      intro x y
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, UInt8.toBitVec_inj]
    have e1 := ih r (by omega) (idx + 1) (by omega)
    simp only [hb, UInt8.le_iff_toBitVec_le, ge_iff_le, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq, UInt8.toBitVec_and]
    generalize (buf.get! idx).toBitVec = b0
    rcases r with _ | _ | _ | r
    · simp only [e1, bytesAt_zero]
      rfl
    · have e2 := ih 0 (by omega) (idx + 2) (by omega)
      rw [bytesAt_succ _ _ _ (by omega : idx + 1 + (0 + 1) ≤ _)] at e1 ⊢
      simp only [e1, e2, bytesAt_zero]
      simp only [ite_false_eq_and, Bool.beq_eq_decide_eq]
      rfl
    · have e2 := ih 1 (by omega) (idx + 2) (by omega)
      have e3 := ih 0 (by omega) (idx + 3) (by omega)
      rw [bytesAt_succ _ _ _ (by omega : idx + 1 + (1 + 1) ≤ _),
        bytesAt_succ _ _ _ (by omega : idx + 1 + 1 + (0 + 1) ≤ _)] at e1 ⊢
      rw [bytesAt_succ _ _ _ (by omega : idx + 2 + (0 + 1) ≤ _)] at e2
      simp only [e1, e2, e3, bytesAt_zero]
      simp only [Nat.add_assoc, Nat.reduceAdd, ite_false_eq_and, Bool.decide_and, Bool.beq_eq_decide_eq]
      rfl
    · have e2 := ih (r + 2) (by omega) (idx + 2) (by omega)
      have e3 := ih (r + 1) (by omega) (idx + 3) (by omega)
      have e4 := ih r (by omega) (idx + 4) (by omega)
      rw [bytesAt_succ _ _ _ (by omega : idx + 1 + (r + 2 + 1) ≤ _),
        bytesAt_succ _ _ _ (by omega : idx + 1 + 1 + (r + 1 + 1) ≤ _),
        bytesAt_succ _ _ _ (by omega : idx + 1 + 1 + 1 + (r + 1) ≤ _)] at e1 ⊢
      rw [bytesAt_succ _ _ _ (by omega : idx + 2 + (r + 1 + 1) ≤ _),
        bytesAt_succ _ _ _ (by omega : idx + 2 + 1 + (r + 1) ≤ _)] at e2
      rw [bytesAt_succ _ _ _ (by omega : idx + 3 + (r + 1) ≤ _)] at e3
      simp only [e1, e2, e3, e4]
      simp only [Nat.add_assoc, Nat.reduceAdd, ite_false_eq_and, Bool.decide_and, Bool.beq_eq_decide_eq]
      rfl

theorem isValidUtf8Slice_eq (buf : ByteArray) (off len : Nat) (h : off + len ≤ buf.size) :
    SvmSyscalls.isValidUtf8Slice buf off len = SbpfWordSem.validUtf8 (bytesAt buf off len) :=
  validUtf8_bytesAt buf len off h

/-! ## Descriptors -/

theorem le_bits (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((b0.setWidth 32 ||| b1.setWidth 32 <<< 8 ||| b2.setWidth 32 <<< 16 |||
        b3.setWidth 32 <<< 24).setWidth 64 |||
      (b4.setWidth 32 ||| b5.setWidth 32 <<< 8 ||| b6.setWidth 32 <<< 16 |||
        b7.setWidth 32 <<< 24).setWidth 64 <<< 32 : BitVec 64) =
    b0.setWidth 64 ||| ((b1.setWidth 64 ||| ((b2.setWidth 64 ||| ((b3.setWidth 64 |||
      ((b4.setWidth 64 ||| ((b5.setWidth 64 ||| ((b6.setWidth 64 ||| ((b7.setWidth 64 |||
        (0#64 <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8) := by
  ext j hj
  simp
  grind

theorem leWord_bytesAt (b : ByteArray) (off n : Nat) (h : off + (n + 8) ≤ b.size) :
    SbpfWordSem.leWord (bytesAt b off (n + 8)) = (Sbpf.readU64LE b off).toBitVec := by
  iterate 8 rw [bytesAt_succ _ _ _ (by omega)]
  exact (le_bits _ _ _ _ _ _ _ _).symm

/-- The descriptors from `idx` on: the first, as the reference machine reads it, and the rest. -/
theorem sliceDescs_succ (descs : ByteArray) (dOff idx k : Nat)
    (h : dOff + (idx + (k + 1)) * 16 ≤ descs.size) :
    SbpfWordSem.sliceDescs (bytesAt descs (dOff + idx * 16) ((k + 1) * 16)) (k + 1) =
      ((Sbpf.readU64LE descs (dOff + idx * 16)).toBitVec,
        (Sbpf.readU64LE descs (dOff + idx * 16 + 8)).toBitVec) ::
      SbpfWordSem.sliceDescs (bytesAt descs (dOff + (idx + 1) * 16) (k * 16)) k := by
  have e : (k + 1) * 16 = k * 16 + 8 + 8 := by omega
  rw [SbpfWordSem.sliceDescs, e, leWord_bytesAt _ _ _ (by omega),
    bytesAt_drop _ _ _ _ (by omega), leWord_bytesAt _ _ _ (by omega),
    show k * 16 + 8 + 8 = k * 16 + 16 from rfl, bytesAt_drop _ _ _ _ (by omega)]
  congr 3
  omega

end SolanaLift.SbpfZkExec
