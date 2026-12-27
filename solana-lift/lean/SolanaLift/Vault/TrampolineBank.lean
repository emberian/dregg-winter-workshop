-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.TrampolineSweep
import Svm.Proof.Rollback

/-!
# A refusal anywhere in the transaction leaves the exit available

A successful claim CPI writes into provisional transaction state. The bank
may charge the fee and advance a durable nonce on failure. Neither can
affect the vault's bitmap or inbox, or the SPL accounts. This also covers
an error after the last instruction, when every CPI has already returned.
-/

namespace SolanaLift.Vault.Trampoline
open Svm

set_option autoImplicit false

/-- The bit tested and set in Clean.claimExit, in the bank's outbox data. -/
def ClearBit (b : SlotBank) (program outbox : Pubkey) (i : Nat) : Prop :=
  ∃ a, b.programAccounts program outbox = some a ∧
    a.data.size = Clean.outboxLen ∧ i < Clean.maxExits ∧
    (a.data.get! (Clean.obBitmap + i / 8)).toNat.testBit (i % 8) = false

private theorem replicate_zero_get! (hdr : ByteArray) (n k : Nat) (hk : k < n) :
    (hdr ++ ByteArray.mk (Array.replicate n (0 : UInt8))).get! (hdr.size + k) = 0 := by
  have hle : hdr.data.size ≤ hdr.data.size + k := Nat.le_add_right _ _
  simp only [ByteArray.get!, ByteArray.size, ByteArray.data_append,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_append_right hle, Nat.add_sub_cancel_left,
    Array.getElem?_replicate, hk, ↓reduceIte, Option.getD_some]

/-- A freshly opened BatchOutbox account (`88`-byte header followed by a
256-byte zeroed bitmap, as created by `Clean.settle`) has every exit bit
clear. `failed_sweep` preserves this across any refused transaction. -/
theorem clearBit_of_fresh_outbox {b : SlotBank} {program outbox : Pubkey} {a : Account}
    {hdr : ByteArray} (stored : b.programAccounts program outbox = some a)
    (hdrLen : hdr.size = Clean.obBitmap)
    (layout : a.data = hdr ++ ByteArray.mk (Array.replicate 256 0))
    {i : Nat} (hi : i < Clean.maxExits) :
    ClearBit b program outbox i := by
  have hrep : (ByteArray.mk (Array.replicate 256 (0 : UInt8))).size = 256 := Array.size_replicate
  have hsize : a.data.size = Clean.outboxLen := by
    rw [layout, ByteArray.size_append, hdrLen, hrep]
    decide
  have hlt : i / 8 < 256 := by unfold Clean.maxExits at hi; omega
  have hbyte : a.data.get! (Clean.obBitmap + i / 8) = 0 := by
    rw [layout, ← hdrLen]
    exact replicate_zero_get! hdr 256 (i / 8) hlt
  refine ⟨a, stored, hsize, hi, ?_⟩
  rw [hbyte]
  change Nat.testBit 0 (i % 8) = false
  exact Nat.zero_testBit (i % 8)

/-- A failed transaction leaves every vault and token account exactly as
it was, including absence of any inbox entry just provisionally created. -/
theorem failed_sweep {b next : SlotBank} {tx : Txn} {o : TxnOutcome}
    (ran : executeTxn b.toBank tx = .ok o) (committed : b.commit tx o = .ok next)
    (failed : o.error.isNone = false) {program spl : Pubkey}
    (vaultProgram : program ≠ Pubkey.systemProgram) (tokenProgram : spl ≠ Pubkey.systemProgram) :
    (∀ outbox i, ClearBit next program outbox i ↔ ClearBit b program outbox i) ∧
    next.programAccounts program = b.programAccounts program ∧
    next.programAccounts spl = b.programAccounts spl := by
  have same : ∀ p, p ≠ Pubkey.systemProgram → next.programAccounts p = b.programAccounts p := by
    intro p owned
    rw [SlotBank.commit_ok_programAccounts committed, b.failed_txn_preserves_program tx p ran owned failed]
  refine ⟨?_, same program vaultProgram, same spl tokenProgram⟩
  intro outbox i
  unfold ClearBit
  rw [same program vaultProgram]

#assert_std_axioms clearBit_of_fresh_outbox failed_sweep

end SolanaLift.Vault.Trampoline
