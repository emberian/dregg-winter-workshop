-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralInput
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputPacked

/-! Use the byte equations of the outer account walk directly. The
serialization comparison is independent of the tape and dictionary. -/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open SolanaLift.Refine (Resolves)
open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP SolanaLift.Cpi
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence
open SolanaLift.SolanaSquared.SbpfEvidence (LegacyEnv pubkeyOfDg)

set_option autoImplicit false

theorem Entry.of_serialized {mem : Heap} {dict : Word} {n : Nat}
    {env : ExecEnv} {d : DeployedSparse env} {t : TxnCtx} {instr : InstrInfo} {c : Call}
    {buf : ByteArray}
    (legacy : LegacyEnv env) (height : t.stackHeight = 1)
    (key : t.programKey? instr = some (pubkeyOfDg d.key))
    (count : instr.accounts.size ≤ maxInstrAccounts) (resolves : Resolves t instr)
    (units : c.cu.toNat ≤ 200000) (bytes : d.buffer t instr = buf)
    (rows : c.dict = dictRowsFrom mem dict 0 n)
    (range : RowRange c.inputLen (dictRowsFrom mem dict 0 n))
    (size : buf.size = c.inputLen.toNat) (small : buf.size < 2^32)
    (serialized : ∀ w ∈ dictRowsFrom mem dict 0 n, if isInputWord w then
        ∀ k < 8, inputByte w.before k =
          if 8 * (wordPosition w).toNat + k < buf.size then
            (buf.get! (8 * (wordPosition w).toNat + k)).toBitVec else 0#8
      else w.before = 0#64) :
    Entry d c t instr := by
  rw [size] at small
  refine ⟨legacy, height, key, count, resolves, units, by rw [bytes, size], small, ?_⟩
  rw [rows, bytes]
  apply before_column (layout := Encodes buf) size small range (fun _ _ hw => hw)
  intro w hw
  have h := serialized w hw
  split <;> rename_i inp
  · rw [ite_eq_left inp] at h
    intro k hk lt
    exact ((h k hk).trans (ite_eq_left lt)).symm
  · rw [ite_eq_right inp] at h
    exact h

#assert_std_axioms Entry.of_serialized

end SolanaLift.SolanaSquared.SbpfGeneral
