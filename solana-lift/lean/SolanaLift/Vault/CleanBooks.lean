-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanReserve
import SolanaLift.Vault.StakeAside

/-!
# What the instructions of the custody and the stake program leave of a vault

* `Clean.clean_vault_state_root_changes_only_on_settle`, `Clean.clean_vault_settle_advances`: the cursor of a vault.
* `Clean.clean_vault_sol_reserve_accounting_sound`, `Clean.clean_vault_surplus`: its reserve and its lamports.
* `Stake.stake_program_touches_zero_vault_accounts`, `Stake.stake_leaves_vaults`: the stake program and the accounts of others.

Of the runtime they ask `AccountScan.Calls`, and the last two `AccountScan.OwnersPay`. `AccountScan.run_calls` and `AccountScan.run_owners_pay` show a runtime that has both.
-/

#assert_std_axioms
  SolanaLift.Vault.Clean.clean_vault_state_root_changes_only_on_settle
  SolanaLift.Vault.Clean.clean_vault_settle_advances
  SolanaLift.Vault.Clean.clean_vault_sol_reserve_accounting_sound
  SolanaLift.Vault.Clean.clean_vault_surplus
  SolanaLift.Vault.Stake.stake_program_touches_zero_vault_accounts
  SolanaLift.Vault.Stake.stake_leaves_vaults
  SolanaLift.Vault.AccountScan.run_calls
  SolanaLift.Vault.AccountScan.run_owners_pay
