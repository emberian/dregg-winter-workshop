-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Halves

/-!
# The caller has the accounts that the callee left

What the runtime does for the caller when the callee is done writes the caller's memory and no account (`writes_accounts`), and to be told return data changes none (`told_accounts`).
-/

namespace SolanaLift.Ran
open Svm hiding exec
open Svm.Sys SolanaLift.Layout

set_option autoImplicit false

/-- The accounts of the transaction are these. -/
def HasAccounts (X : Array Account) : SysState → Prop := fun s => s.ctx.txn.accounts = X

variable (X : Array Account)
derive_inv_for (HasAccounts X) accts charge
derive_inv_for (HasAccounts X) accts chargeMemOp
derive_inv_for (HasAccounts X) accts setR0
derive_inv_for (HasAccounts X) accts getCtx
derive_inv_for (HasAccounts X) accts getMem
derive_inv_for (HasAccounts X) accts setMem
derive_inv_for (HasAccounts X) accts checkAlign
derive_inv_for (HasAccounts X) accts finishTranslate
derive_inv_for (HasAccounts X) accts ld
derive_inv_for (HasAccounts X) accts touchSt
derive_inv_for (HasAccounts X) accts st
derive_inv_for (HasAccounts X) accts sliceLd
derive_inv_for (HasAccounts X) accts sliceSt
derive_inv_for (HasAccounts X) accts translateMut
derive_inv_for (HasAccounts X) accts readBytes
derive_inv_for (HasAccounts X) accts readSlice
derive_inv_for (HasAccounts X) accts writeBytes
derive_inv_for (HasAccounts X) accts writeSlice
derive_inv_for (HasAccounts X) accts loadU64
derive_inv_for (HasAccounts X) accts storeU64
derive_inv_for (HasAccounts X) accts readSerialized
derive_inv_for (HasAccounts X) accts writeSerialized
derive_inv_for (HasAccounts X) accts zeroSerialized
derive_inv_for (HasAccounts X) accts updateCallerAccount
derive_inv_for (HasAccounts X) accts updateCallerRegion
derive_inv_for (HasAccounts X) accts getReturnData

theorem writes_accounts (cas : Array CallerAccount) (fl : Array Bool) : Inv (HasAccounts X) (writes cas fl) := by
  unfold writes
  inv_auto

theorem told_accounts (a b d i j : Nat) : Inv (HasAccounts X) (Sys.getReturnData a b d i j) := by inv_auto

#assert_std_axioms writes_accounts told_accounts
end SolanaLift.Ran
