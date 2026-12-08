// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Addresses and instruction builders for `UserVault` deposits and their `PayChannel`s.
//!
//! A payer opens one vault, then one channel per payee as it needs them
//! ([`dreggference_wire::pay_channel::channel_payer`] builds the channel's `PayWord` segment
//! with `settle_dom = program id` and `vault_id = vault address`). A payee settles any tick it
//! holds with one [`ix_settle_pay_channel`].

use dreggference_wire::pay_channel::{
    ix, ChannelTerms, OpenVaultArgs, SettleChannelArgs, SEED_PAY_CHANNEL, SEED_USER_VAULT,
    SEED_VAULT_TOKEN,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::config_pda;
use crate::pq_tab::TabToken;

/// `[SEED_USER_VAULT, owner, nonce]`; the address is the vault's id in every channel hash.
pub fn user_vault_pda(program: &Address, owner: &Address, nonce: &[u8; 32]) -> (Address, u8) {
    Address::find_program_address(&[SEED_USER_VAULT, owner.as_ref(), nonce], program)
}

/// `[SEED_VAULT_TOKEN, vault]`: the vault-owned token account of an SPL / Token-2022 vault.
pub fn vault_token_pda(program: &Address, vault: &Address) -> (Address, u8) {
    Address::find_program_address(&[SEED_VAULT_TOKEN, vault.as_ref()], program)
}

/// `[SEED_PAY_CHANNEL, vault, channel_id]`.
pub fn pay_channel_pda(program: &Address, vault: &Address, channel_id: &[u8; 32]) -> (Address, u8) {
    Address::find_program_address(&[SEED_PAY_CHANNEL, vault.as_ref(), channel_id], program)
}

/// The `[mint, user_token, vault_token, token_program]` tail of the owner and funder
/// instructions of a token vault.
fn token_tail(program: &Address, vault: &Address, token: &TabToken, user_token: &Address) -> [AccountMeta; 4] {
    [
        AccountMeta::new_readonly(token.mint, false),
        AccountMeta::new(*user_token, false),
        AccountMeta::new(vault_token_pda(program, vault).0, false),
        AccountMeta::new_readonly(token.token_program, false),
    ]
}

fn instruction(program: &Address, opcode: u8, body: &[u8], accounts: Vec<AccountMeta>) -> Instruction {
    let mut data = Vec::with_capacity(1 + body.len());
    data.push(opcode);
    data.extend_from_slice(body);
    Instruction { program_id: *program, accounts, data }
}

/// `OPEN_VAULT`: a SOL vault, or with `token = (mint and program, owner's token account)` a
/// token vault. `args.deposit` may be zero.
pub fn ix_open_vault(
    program: &Address,
    owner: &Address,
    args: &OpenVaultArgs,
    token: Option<(TabToken, Address)>,
) -> Instruction {
    let vault = user_vault_pda(program, owner, &args.nonce).0;
    let mut accounts = vec![
        AccountMeta::new(*owner, true),
        AccountMeta::new(vault, false),
        AccountMeta::new_readonly(system_program::ID, false),
    ];
    if let Some((token, owner_token)) = &token {
        accounts.extend(token_tail(program, &vault, token, owner_token));
    }
    instruction(program, ix::OPEN_VAULT, &args.encode(), accounts)
}

/// `TOP_UP_VAULT`: anyone adds `amount` to `vault`'s free balance.
pub fn ix_top_up_vault(
    program: &Address,
    funder: &Address,
    vault: &Address,
    amount: u64,
    token: Option<(TabToken, Address)>,
) -> Instruction {
    let accounts = match &token {
        None => vec![
            AccountMeta::new(*funder, true),
            AccountMeta::new(*vault, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        Some((token, funder_token)) => {
            let mut accounts = vec![
                AccountMeta::new_readonly(*funder, true),
                AccountMeta::new(*vault, false),
            ];
            accounts.extend(token_tail(program, vault, token, funder_token));
            accounts
        }
    };
    instruction(program, ix::TOP_UP_VAULT, &amount.to_le_bytes(), accounts)
}

fn owner_accounts(
    program: &Address,
    owner: &Address,
    vault: &Address,
    token: &Option<(TabToken, Address)>,
) -> Vec<AccountMeta> {
    let mut accounts = vec![AccountMeta::new(*owner, true), AccountMeta::new(*vault, false)];
    if let Some((token, owner_token)) = token {
        accounts.extend(token_tail(program, vault, token, owner_token));
    }
    accounts
}

/// `WITHDRAW_VAULT_FREE`: the owner takes `amount` of the free balance, at any time.
pub fn ix_withdraw_vault_free(
    program: &Address,
    owner: &Address,
    vault: &Address,
    amount: u64,
    token: Option<(TabToken, Address)>,
) -> Instruction {
    let accounts = owner_accounts(program, owner, vault, &token);
    instruction(program, ix::WITHDRAW_VAULT_FREE, &amount.to_le_bytes(), accounts)
}

/// `CLOSE_VAULT`: with every channel closed, the owner takes the free balance and the rent.
pub fn ix_close_vault(
    program: &Address,
    owner: &Address,
    vault: &Address,
    token: Option<(TabToken, Address)>,
) -> Instruction {
    let accounts = owner_accounts(program, owner, vault, &token);
    instruction(program, ix::CLOSE_VAULT, &[], accounts)
}

/// `OPEN_PAY_CHANNEL`: reserve `terms.cap_ticks * terms.unit_price` of the vault's free balance
/// for `terms.payee`.
pub fn ix_open_pay_channel(
    program: &Address,
    owner: &Address,
    vault: &Address,
    terms: &ChannelTerms,
) -> Instruction {
    let accounts = vec![
        AccountMeta::new(*owner, true),
        AccountMeta::new(*vault, false),
        AccountMeta::new(pay_channel_pda(program, vault, &terms.channel_id).0, false),
        AccountMeta::new_readonly(system_program::ID, false),
    ];
    instruction(program, ix::OPEN_PAY_CHANNEL, &terms.encode(), accounts)
}

/// Where one settlement pays. For a token vault the three payees are token accounts of the
/// vault's mint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelPayees {
    /// The vault's owner: receives the channel's rent if the settlement closes it.
    pub owner: Address,
    /// The channel's payee (or its token account).
    pub payee: Address,
    /// The protocol treasury (or its token account).
    pub treasury: Address,
    /// The channel's split recipient (or its token account); `None` for a channel without one.
    pub split: Option<Address>,
    /// The channel's payee wallet (`PayChannel::payee`). It signs a settlement that carries the
    /// release secret; for a SOL vault it is `payee`.
    pub payee_authority: Address,
}

/// `SETTLE_PAY_CHANNEL`: settle `args.tick` of the channel in one instruction; anyone may
/// submit it, except that a settlement carrying `args.release` must be signed by
/// `payees.payee_authority`. `token` is the vault's mint and program for a token vault.
pub fn ix_settle_pay_channel(
    program: &Address,
    vault: &Address,
    channel_id: &[u8; 32],
    payees: &ChannelPayees,
    args: &SettleChannelArgs,
    token: Option<TabToken>,
) -> Instruction {
    let (body, len) = args.encode();
    let mut accounts = vec![
        AccountMeta::new(*vault, false),
        AccountMeta::new(pay_channel_pda(program, vault, channel_id).0, false),
        AccountMeta::new_readonly(config_pda(program).0, false),
        AccountMeta::new(payees.owner, false),
        AccountMeta::new(payees.payee, false),
        AccountMeta::new(payees.treasury, false),
        AccountMeta::new(payees.split.unwrap_or(payees.treasury), false),
    ];
    if let Some(token) = &token {
        accounts.extend([
            AccountMeta::new_readonly(token.mint, false),
            AccountMeta::new(vault_token_pda(program, vault).0, false),
            AccountMeta::new_readonly(token.token_program, false),
        ]);
    }
    if args.release.is_some() {
        accounts.push(AccountMeta::new_readonly(payees.payee_authority, true));
    }
    instruction(program, ix::SETTLE_PAY_CHANNEL, &body[..len], accounts)
}

/// `REQUEST_CHANNEL_CLOSE`: the owner starts the channel's close grace.
pub fn ix_request_channel_close(
    program: &Address,
    owner: &Address,
    vault: &Address,
    channel_id: &[u8; 32],
) -> Instruction {
    let accounts = vec![
        AccountMeta::new_readonly(*owner, true),
        AccountMeta::new_readonly(*vault, false),
        AccountMeta::new(pay_channel_pda(program, vault, channel_id).0, false),
    ];
    instruction(program, ix::REQUEST_CHANNEL_CLOSE, &[], accounts)
}

/// `CLOSE_PAY_CHANNEL`: after the grace, anyone returns the channel's unsettled reservation to
/// the vault and its rent to `owner`.
pub fn ix_close_pay_channel(
    program: &Address,
    vault: &Address,
    channel_id: &[u8; 32],
    owner: &Address,
) -> Instruction {
    let accounts = vec![
        AccountMeta::new(*vault, false),
        AccountMeta::new(pay_channel_pda(program, vault, channel_id).0, false),
        AccountMeta::new(*owner, false),
    ];
    instruction(program, ix::CLOSE_PAY_CHANNEL, &[], accounts)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pay_channel::accounts as acc;

    #[test]
    fn builders_emit_the_account_lists_the_program_reads() {
        let program = Address::new_from_array([9; 32]);
        let owner = Address::new_from_array([1; 32]);
        let token = TabToken { mint: Address::new_from_array([2; 32]), token_program: crate::token_2022_program_address() };
        let user_token = Address::new_from_array([3; 32]);
        let args = OpenVaultArgs { nonce: [4; 32], deposit: 10, decimals: 6 };
        let vault = user_vault_pda(&program, &owner, &args.nonce).0;

        let sol = ix_open_vault(&program, &owner, &args, None);
        assert_eq!(sol.accounts.len(), acc::OPEN_VAULT_SOL_LEN);
        assert_eq!(sol.accounts[acc::OPEN_VAULT_SYSTEM].pubkey, system_program::ID);
        assert_eq!(sol.data[0], ix::OPEN_VAULT);
        let spl = ix_open_vault(&program, &owner, &args, Some((token, user_token)));
        assert_eq!(spl.accounts.len(), acc::OPEN_VAULT_SPL_LEN);
        let base = acc::OPEN_VAULT_SOL_LEN;
        assert_eq!(spl.accounts[base + acc::TOKEN_MINT].pubkey, token.mint);
        assert_eq!(spl.accounts[base + acc::TOKEN_USER].pubkey, user_token);
        assert_eq!(spl.accounts[base + acc::TOKEN_VAULT].pubkey, vault_token_pda(&program, &vault).0);
        assert_eq!(spl.accounts[base + acc::TOKEN_PROGRAM].pubkey, token.token_program);

        assert_eq!(ix_top_up_vault(&program, &owner, &vault, 5, None).accounts.len(), acc::TOP_UP_SOL_LEN);
        assert_eq!(
            ix_top_up_vault(&program, &owner, &vault, 5, Some((token, user_token))).accounts.len(),
            acc::TOP_UP_SPL_LEN
        );
        assert_eq!(ix_withdraw_vault_free(&program, &owner, &vault, 5, None).accounts.len(), acc::OWNER_SOL_LEN);
        assert_eq!(
            ix_close_vault(&program, &owner, &vault, Some((token, user_token))).accounts.len(),
            acc::OWNER_SPL_LEN
        );

        let channel_id = [7; 32];
        let payees = ChannelPayees {
            owner,
            payee: Address::new_from_array([5; 32]),
            treasury: Address::new_from_array([6; 32]),
            split: None,
            payee_authority: Address::new_from_array([5; 32]),
        };
        let plain_args = SettleChannelArgs::new(3, [8; 32], None, &[[1; 32]; 14]).unwrap();
        let plain = ix_settle_pay_channel(&program, &vault, &channel_id, &payees, &plain_args, None);
        assert_eq!(plain.accounts.len(), acc::SETTLE_SOL_LEN);
        assert!(plain.accounts.iter().all(|a| !a.is_signer), "a plain settlement is permissionless");
        let settle_args = SettleChannelArgs::new(3, [8; 32], Some([9; 32]), &[[1; 32]; 14]).unwrap();
        let settle = ix_settle_pay_channel(&program, &vault, &channel_id, &payees, &settle_args, None);
        assert_eq!(settle.accounts.len(), acc::SETTLE_RELEASE_SOL_LEN);
        assert_eq!(settle.accounts[acc::SETTLE_CHANNEL].pubkey, pay_channel_pda(&program, &vault, &channel_id).0);
        assert_eq!(settle.accounts[acc::SETTLE_OWNER].pubkey, owner);
        assert_eq!(settle.accounts[acc::SETTLE_PAYEE].pubkey, payees.payee);
        assert!(!settle.accounts[acc::SETTLE_CONFIG].is_writable);
        let signers: Vec<_> = settle.accounts.iter().filter(|a| a.is_signer).map(|a| a.pubkey).collect();
        assert_eq!(signers, [payees.payee_authority], "only the payee signs a release");
        assert_eq!(settle.data.len(), 1 + 37 + 32 + 14 * 32);
        let settle = ix_settle_pay_channel(&program, &vault, &channel_id, &payees, &settle_args, Some(token));
        assert_eq!(settle.accounts.len(), acc::SETTLE_RELEASE_SPL_LEN);
        assert_eq!(settle.accounts[acc::SETTLE_VAULT_TOKEN].pubkey, vault_token_pda(&program, &vault).0);

        assert_eq!(
            ix_request_channel_close(&program, &owner, &vault, &channel_id).accounts.len(),
            acc::REQUEST_CLOSE_LEN
        );
        assert_eq!(
            ix_close_pay_channel(&program, &vault, &channel_id, &owner).accounts.len(),
            acc::CLOSE_CHANNEL_LEN
        );
    }
}
