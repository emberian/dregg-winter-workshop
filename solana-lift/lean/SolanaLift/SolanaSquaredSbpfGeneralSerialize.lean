-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralRuntime
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputSerialize

/-! # Build the bank buffer agreement one position at a time

The instruction can end partway through a word. Its last byte is followed
immediately by byte zero of the program address. Both counts, the prefix
offsets and the program bytes follow from the two serializers.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Dg w64)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence
open SolanaLift.Refine (legacyRecords legacyRecord)
open SolanaLift.SolanaSquared.SbpfEvidence (byteArray_ext_get! pubkeyOfDg wordsToBytes
  wordsToBytes_get! u64le_size u64le_get!)

set_option autoImplicit false

private theorem word_bytes (w : Word) :
    Bytes.u64le w.toNat = inputBytes 8 (inputByte w) := by
  apply byteArray_ext_get! (by rw [u64le_size, inputBytes_size])
  intro i hi
  rw [u64le_size] at hi
  rw [u64le_get! _ _ hi, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    ← UInt8.ofBitVec_toBitVec ((inputBytes _ _).get! i), inputBytes_get _ _ _ hi]
  rfl

theorem program_bytes (key : Dg) : (pubkeyOfDg key).bytes = legacyProgram key := by
  apply byteArray_ext_get! (by rw [Pubkey.size_eq, legacyProgram, inputBytes_size])
  intro i hi
  rw [Pubkey.size_eq] at hi
  have part : key.words.getD (i/8) 0#64 = keyPart key (w64 (i/8)) := by
    have range : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
    rcases range with h | h | h | h <;> rw [h] <;> rfl
  change (wordsToBytes key.words 32).get! i = _
  rw [wordsToBytes_get! _ _ _ hi, part, ← UInt8.ofBitVec_toBitVec ((legacyProgram key).get! i),
    legacyProgram, inputBytes_get _ _ _ hi]
  rfl

theorem DeployedSparse.buffer_eq {env : ExecEnv} (d : DeployedSparse env)
    {mem : Heap} {p dataAt len : Word} {key : Dg} {t : TxnCtx} {instr : InstrInfo}
    (address : key = d.key) (count : instr.accounts.size = (places mem p).toNat)
    (positions : ∀ i < instr.accounts.size,
      legacyRecord t instr i = legacyRecordBytes mem p (w64 i))
    (size : instr.data.size = len.toNat)
    (msg : ∀ i < instr.data.size, (instr.data.get! i).toBitVec =
      (byteAtSpec mem (inputMsg mem p) (dataAt + w64 i)).setWidth 8) :
    d.buffer t instr = legacyBytes mem p dataAt len key := by
  have prefixEq (i : Nat) (lt : i ≤ instr.accounts.size) :
      Bytes.u64le instr.accounts.size ++ legacyRecords t instr i = legacyPrefix mem p i := by
    induction i with
    | zero => rw [legacyRecords, ByteArray.append_empty, count, word_bytes, legacyPrefix]
    | succ i ih =>
      rw [legacyRecords, ← ByteArray.append_assoc, ih (by omega), positions i lt, legacyPrefix]
  have data : instr.data = legacyInstruction mem p dataAt len := by
    apply byteArray_ext_get! (by rw [legacyInstruction, inputBytes_size, size])
    intro i hi
    have h := congrArg UInt8.ofBitVec (msg i hi)
    rw [UInt8.ofBitVec_toBitVec] at h
    rw [h, ← UInt8.ofBitVec_toBitVec ((legacyInstruction _ _ _ _).get! i),
      legacyInstruction, inputBytes_get _ _ _ (by omega)]
  rw [buffer, legacyBytes, prefixEq _ (Nat.le_refl _), count, size, word_bytes, data,
    address, program_bytes, ByteArray.append_assoc]

#assert_std_axioms program_bytes DeployedSparse.buffer_eq

end SolanaLift.SolanaSquared.SbpfGeneral
