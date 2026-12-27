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

/-- A failed transaction leaves every vault and token account exactly as
it was, including absence of any inbox entry just provisionally created. -/
theorem failed_sweep {b next : SlotBank} {tx : Txn} {o : TxnOutcome}
    (ran : executeTxn b.toBank tx = .ok o) (committed : b.commit tx o = .ok next)
    (failed : o.error.isNone = false) {program spl outbox : Pubkey} {i : Nat}
    (vaultProgram : program ≠ Pubkey.systemProgram) (tokenProgram : spl ≠ Pubkey.systemProgram)
    (available : ClearBit b program outbox i) :
    ClearBit next program outbox i ∧
    next.programAccounts program = b.programAccounts program ∧
    next.programAccounts spl = b.programAccounts spl := by
  have same : ∀ p, p ≠ Pubkey.systemProgram → next.programAccounts p = b.programAccounts p := by
    intro p owned
    rw [SlotBank.commit_ok_programAccounts committed, b.failed_txn_preserves_program tx p ran owned failed]
  refine ⟨?_, same program vaultProgram, same spl tokenProgram⟩
  unfold ClearBit
  rw [same program vaultProgram]
  exact available

#assert_std_axioms failed_sweep

end SolanaLift.Vault.Trampoline
