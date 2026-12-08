// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-alloc `UserVault` / `PayChannel` instructions (`64..=71`, `0 B` heap).
//!
//! The state machine is [`dreggference_wire::pay_channel`] (shared with every other settlement
//! layer); this module supplies account checks, custody and the `sol_keccak256` hash. An
//! instruction writes only the vault and the channel it names, plus the accounts it pays.

use dreggference_wire::pay_channel::{
    accounts as acc, ChannelTerms, OpenVaultArgs, PayChannel, SettleChannelArgs, UserVault,
    VaultError, CHANNEL_CLOSE_GRACE_SLOTS, SEED_PAY_CHANNEL, SEED_USER_VAULT, SEED_VAULT_TOKEN,
};
use dreggference_wire::protocol::{DreggError, NATIVE_SOL_MINT};
use pinocchio::{
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{clock::Clock, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::Transfer;

use crate::cpi::{
    close_pda_account, create_pda_account, credit_leaves_rent_paying, err, is_creditable,
    is_valid_token_program,
    token_account_amount, token_close_account, token_initialize_account3, token_transfer_checked,
    transfer_pda_lamports_indexed, verify_pda, writable_data, SPL_TOKEN_ACCOUNT_LEN,
};
use crate::pq_tab::{layout, payword_keccak};
use crate::processor::{check_bump, load_config, require_program_owned, verify_token_account};

fn vault_err(e: VaultError) -> ProgramError {
    err(e.into())
}

fn load_vault(account: &AccountView, program: &Address) -> Result<UserVault, ProgramError> {
    require_program_owned(account, program)?;
    let vault = UserVault::unpack(&account.try_borrow()?).ok_or(err(DreggError::VaultInvalid))?;
    check_bump(
        account,
        program,
        &[SEED_USER_VAULT, &vault.owner, &vault.nonce],
        vault.layer[0],
    )?;
    Ok(vault)
}

fn store_vault(account: &mut AccountView, vault: &UserVault) -> ProgramResult {
    vault
        .pack(&mut writable_data(account)?)
        .ok_or(err(DreggError::VaultInvalid))
}

/// The channel in `account`, checked to be a channel of the vault in `vault`.
fn load_channel(
    account: &AccountView,
    vault: &AccountView,
    program: &Address,
) -> Result<PayChannel, ProgramError> {
    require_program_owned(account, program)?;
    let channel =
        PayChannel::unpack(&account.try_borrow()?).ok_or(err(DreggError::VaultInvalid))?;
    check_bump(
        account,
        program,
        &[SEED_PAY_CHANNEL, vault.address().as_ref(), &channel.channel_id],
        channel.layer,
    )?;
    Ok(channel)
}

fn require_owner(signer: &AccountView, vault: &UserVault) -> ProgramResult {
    if !signer.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if signer.address().as_array() != &vault.owner {
        return Err(err(DreggError::Unauthorized));
    }
    Ok(())
}

/// A SOL vault takes the SOL account list and a token vault the token one.
fn custody(vault: &UserVault, spl: bool) -> ProgramResult {
    if (vault.asset == NATIVE_SOL_MINT) == spl {
        return Err(err(DreggError::MintMismatch));
    }
    Ok(())
}

/// The mint, token vault and token program passed are the ones the vault was opened with.
fn check_token_side(
    program: &Address,
    vault_account: &AccountView,
    vault: &UserVault,
    mint: &AccountView,
    vault_token: &AccountView,
    token_program: &AccountView,
) -> ProgramResult {
    if !is_valid_token_program(token_program.address()) {
        return Err(ProgramError::IncorrectProgramId);
    }
    if mint.address().as_array() != &vault.asset {
        return Err(err(DreggError::MintMismatch));
    }
    check_bump(
        vault_token,
        program,
        &[SEED_VAULT_TOKEN, vault_account.address().as_ref()],
        vault.layer[1],
    )
}

fn amount_body(body: &[u8]) -> Result<u64, ProgramError> {
    let bytes: [u8; 8] = body
        .try_into()
        .map_err(|_| err(DreggError::InvalidInstruction))?;
    Ok(u64::from_le_bytes(bytes))
}

/// `OPEN_VAULT`: `[owner (signer, w), vault (w), system]`, then for a token vault
/// `[mint, owner_token (w), vault_token (w), token_program]`.
#[inline(never)]
pub(crate) fn open_vault(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    const TOKEN: usize = acc::OPEN_VAULT_SOL_LEN;
    let spl = layout(accounts.len(), acc::OPEN_VAULT_SOL_LEN, acc::OPEN_VAULT_SPL_LEN)
        .ok_or(ProgramError::NotEnoughAccountKeys)?;
    let args = OpenVaultArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let owner = *accounts[0].address().as_array();
    let (asset, decimals) = if spl {
        if !is_valid_token_program(accounts[TOKEN + acc::TOKEN_PROGRAM].address()) {
            return Err(ProgramError::IncorrectProgramId);
        }
        let mint = *accounts[TOKEN + acc::TOKEN_MINT].address().as_array();
        if mint == NATIVE_SOL_MINT {
            return Err(err(DreggError::MintMismatch));
        }
        (mint, args.decimals)
    } else {
        (NATIVE_SOL_MINT, 9)
    };

    let bump = verify_pda(accounts[1].address(), &[SEED_USER_VAULT, &owner, &args.nonce], program)?;
    let bump_s = [bump];
    create_pda_account(
        &accounts[0],
        &accounts[1],
        UserVault::LEN,
        program,
        &[
            Seed::from(SEED_USER_VAULT),
            Seed::from(&owner[..]),
            Seed::from(&args.nonce[..]),
            Seed::from(&bump_s),
        ],
    )?;

    let token_bump = if spl {
        let vault_key = accounts[1].address().clone();
        let vault_token = &accounts[TOKEN + acc::TOKEN_VAULT];
        let token_program = &accounts[TOKEN + acc::TOKEN_PROGRAM];
        let mint = &accounts[TOKEN + acc::TOKEN_MINT];
        let token_bump =
            verify_pda(vault_token.address(), &[SEED_VAULT_TOKEN, vault_key.as_ref()], program)?;
        let token_bump_s = [token_bump];
        create_pda_account(
            &accounts[0],
            vault_token,
            SPL_TOKEN_ACCOUNT_LEN,
            token_program.address(),
            &[
                Seed::from(SEED_VAULT_TOKEN),
                Seed::from(vault_key.as_ref()),
                Seed::from(&token_bump_s),
            ],
        )?;
        token_initialize_account3(token_program, vault_token, mint, &vault_key)?;
        token_transfer_checked(
            token_program,
            &accounts[TOKEN + acc::TOKEN_USER],
            mint,
            vault_token,
            &accounts[0],
            args.deposit,
            decimals,
            &[],
        )?;
        token_bump
    } else {
        if args.deposit > 0 {
            Transfer { from: &accounts[0], to: &accounts[1], lamports: args.deposit }.invoke()?;
        }
        0
    };

    let vault = UserVault::opened(
        owner,
        args.nonce,
        asset,
        decimals,
        *program.as_array(),
        args.deposit,
        [bump, token_bump],
    )
    .map_err(vault_err)?;
    store_vault(&mut accounts[1], &vault)
}

/// `TOP_UP_VAULT`, body `amount (8)`. SOL: `[funder (signer, w), vault (w), system]`; tokens:
/// `[funder (signer), vault (w), mint, funder_token (w), vault_token (w), token_program]`.
#[inline(never)]
pub(crate) fn top_up(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    const TOKEN: usize = 2;
    let spl = layout(accounts.len(), acc::TOP_UP_SOL_LEN, acc::TOP_UP_SPL_LEN)
        .ok_or(ProgramError::NotEnoughAccountKeys)?;
    let amount = amount_body(body)?;
    if !accounts[0].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let mut vault = load_vault(&accounts[1], program)?;
    custody(&vault, spl)?;
    vault.top_up(amount).map_err(vault_err)?;
    if spl {
        check_token_side(
            program,
            &accounts[1],
            &vault,
            &accounts[TOKEN + acc::TOKEN_MINT],
            &accounts[TOKEN + acc::TOKEN_VAULT],
            &accounts[TOKEN + acc::TOKEN_PROGRAM],
        )?;
        token_transfer_checked(
            &accounts[TOKEN + acc::TOKEN_PROGRAM],
            &accounts[TOKEN + acc::TOKEN_USER],
            &accounts[TOKEN + acc::TOKEN_MINT],
            &accounts[TOKEN + acc::TOKEN_VAULT],
            &accounts[0],
            amount,
            vault.asset_decimals,
            &[],
        )?;
    } else {
        if accounts[2].address() != &pinocchio_system::ID {
            return Err(ProgramError::IncorrectProgramId);
        }
        Transfer { from: &accounts[0], to: &accounts[1], lamports: amount }.invoke()?;
    }
    store_vault(&mut accounts[1], &vault)
}

/// `WITHDRAW_VAULT_FREE` (body `amount (8)`, `amount = Some`) and `CLOSE_VAULT` (empty body,
/// `amount = None`): `[owner (signer, w), vault (w)]`, then for a token vault
/// `[mint, owner_token (w), vault_token (w), token_program]`.
///
/// A withdrawal takes any part of the free balance at any time. Closing needs every channel
/// closed; it pays out the token account's whole balance (the free balance plus anything sent to
/// it directly, which would otherwise keep `CloseAccount` from ever succeeding) and returns the
/// rent of the vault and its token account.
#[inline(never)]
pub(crate) fn owner_exit(
    program: &Address,
    accounts: &mut [AccountView],
    amount: Option<u64>,
) -> ProgramResult {
    const TOKEN: usize = acc::OWNER_SOL_LEN;
    let spl = layout(accounts.len(), acc::OWNER_SOL_LEN, acc::OWNER_SPL_LEN)
        .ok_or(ProgramError::NotEnoughAccountKeys)?;
    let mut vault = load_vault(&accounts[1], program)?;
    require_owner(&accounts[0], &vault)?;
    custody(&vault, spl)?;
    let (amount, closing) = match amount {
        Some(amount) => {
            vault.withdraw_free(amount).map_err(vault_err)?;
            (amount, false)
        }
        None => (vault.close().map_err(vault_err)?, true),
    };
    if spl {
        check_token_side(
            program,
            &accounts[1],
            &vault,
            &accounts[TOKEN + acc::TOKEN_MINT],
            &accounts[TOKEN + acc::TOKEN_VAULT],
            &accounts[TOKEN + acc::TOKEN_PROGRAM],
        )?;
        let bump = [vault.layer[0]];
        let seeds = [
            Seed::from(SEED_USER_VAULT),
            Seed::from(&vault.owner[..]),
            Seed::from(&vault.nonce[..]),
            Seed::from(&bump),
        ];
        let signers = [Signer::from(&seeds)];
        let amount = if closing {
            let held = token_account_amount(
                &accounts[TOKEN + acc::TOKEN_VAULT],
                accounts[TOKEN + acc::TOKEN_PROGRAM].address(),
            )?;
            if held < amount {
                return Err(err(DreggError::VaultInvalid));
            }
            held
        } else {
            amount
        };
        token_transfer_checked(
            &accounts[TOKEN + acc::TOKEN_PROGRAM],
            &accounts[TOKEN + acc::TOKEN_VAULT],
            &accounts[TOKEN + acc::TOKEN_MINT],
            &accounts[TOKEN + acc::TOKEN_USER],
            &accounts[1],
            amount,
            vault.asset_decimals,
            &signers,
        )?;
        if closing {
            token_close_account(
                &accounts[TOKEN + acc::TOKEN_PROGRAM],
                &accounts[TOKEN + acc::TOKEN_VAULT],
                &accounts[0],
                &accounts[1],
                &signers,
            )?;
        }
    }
    if closing {
        // A SOL vault's free balance sits in the account being closed and leaves with its rent.
        let (owner, rest) = accounts.split_at_mut(1);
        return close_pda_account(&mut rest[0], &mut owner[0]);
    }
    if !spl {
        transfer_pda_lamports_indexed(accounts, 1, 0, amount)?;
    }
    store_vault(&mut accounts[1], &vault)
}

/// `WITHDRAW_VAULT_FREE`.
pub(crate) fn withdraw_free(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    owner_exit(program, accounts, Some(amount_body(body)?))
}

/// `CLOSE_VAULT`.
pub(crate) fn close_vault(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    owner_exit(program, accounts, None)
}

/// `OPEN_PAY_CHANNEL`, body [`ChannelTerms`]: `[owner (signer, w), vault (w), channel (w), system]`.
/// Reserves the channel's whole cap out of the vault's free balance; the owner pays the
/// channel's rent and gets it back when the channel closes. The channel id must be above every
/// id the vault has opened, so a closed channel's address is never opened again.
#[inline(never)]
pub(crate) fn open_channel(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::OPEN_CHANNEL_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let terms = ChannelTerms::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let mut vault = load_vault(&accounts[1], program)?;
    require_owner(&accounts[0], &vault)?;
    let vault_key = accounts[1].address().clone();
    let bump = verify_pda(
        accounts[2].address(),
        &[SEED_PAY_CHANNEL, vault_key.as_ref(), &terms.channel_id],
        program,
    )?;
    // A split paid to the vault or the channel itself would move lamports between accounts the
    // settlement also debits or closes; no settlement of such a channel could ever succeed.
    if terms.split_recipient == *vault_key.as_array()
        || terms.split_recipient == *accounts[2].address().as_array()
    {
        return Err(err(DreggError::VaultInvalid));
    }
    let channel = vault.open_channel(&terms, bump).map_err(vault_err)?;
    let bump_s = [bump];
    create_pda_account(
        &accounts[0],
        &accounts[2],
        PayChannel::LEN,
        program,
        &[
            Seed::from(SEED_PAY_CHANNEL),
            Seed::from(vault_key.as_ref()),
            Seed::from(&terms.channel_id[..]),
            Seed::from(&bump_s),
        ],
    )?;
    channel
        .pack(&mut writable_data(&mut accounts[2])?)
        .ok_or(err(DreggError::VaultInvalid))?;
    store_vault(&mut accounts[1], &vault)
}

/// Pay each nonzero `(index, amount, recipient)` share in lamports out of `from`, checking each
/// account is its recipient. A share the runtime would refuse to credit (an executable or
/// otherwise uncreditable recipient, see [`is_creditable`]) or that would leave its recipient
/// below rent exemption is not paid and is folded into `primary` instead. Returns what the
/// primary payee is owed.
pub(crate) fn pay_lamports_or_fold(
    accounts: &mut [AccountView],
    from: usize,
    primary: u64,
    shares: &[(usize, u64, &[u8; 32])],
) -> Result<u64, ProgramError> {
    let mut primary = primary;
    for &(index, amount, recipient) in shares {
        if amount == 0 {
            continue;
        }
        if accounts[index].address().as_array() != recipient {
            return Err(err(DreggError::Unauthorized));
        }
        if !is_creditable(&accounts[index]) || credit_leaves_rent_paying(&accounts[index], amount)? {
            primary = primary
                .checked_add(amount)
                .ok_or(err(DreggError::ArithmeticOverflow))?;
            continue;
        }
        transfer_pda_lamports_indexed(accounts, from, index, amount)?;
    }
    Ok(primary)
}

/// `SETTLE_PAY_CHANNEL`, body [`SettleChannelArgs`]. Permissionless without a release.
/// `[vault (w), channel (w), config, owner (w), payee (w), treasury (w), split (w)]`, then for a
/// token vault `[mint, vault_token (w), token_program]`, the three payees being token accounts,
/// then with a release `[payee_authority (signer)]`, the channel's payee wallet.
///
/// Verifies the tick against the channel's segment root (`<= 2^log2_len + log2_chains + 1`
/// `sol_keccak256` calls, `+ 1` with a release) and pays `(tick - settled_tick) * unit_price`
/// out of the reservation: the channel's `split_bps` to its `split_recipient`, the protocol fee
/// on the rest to the treasury (none on a `$DREGG` vault), the remainder to the payee. A
/// settlement that closes the channel returns the rest of the reservation to the vault's free
/// balance and the channel's rent to the owner.
///
/// In SOL, a treasury or split share whose recipient cannot be credited (executable, or empty and
/// not a system account) or would be left below rent exemption goes to the payee instead, so no
/// recipient the owner named can revert the payee's settlement.
#[inline(never)]
pub(crate) fn settle(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let args = SettleChannelArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let (sol_len, spl_len) = if args.release.is_some() {
        (acc::SETTLE_RELEASE_SOL_LEN, acc::SETTLE_RELEASE_SPL_LEN)
    } else {
        (acc::SETTLE_SOL_LEN, acc::SETTLE_SPL_LEN)
    };
    let spl = layout(accounts.len(), sol_len, spl_len).ok_or(ProgramError::NotEnoughAccountKeys)?;
    let mut vault = load_vault(&accounts[acc::SETTLE_VAULT], program)?;
    custody(&vault, spl)?;
    let mut channel =
        load_channel(&accounts[acc::SETTLE_CHANNEL], &accounts[acc::SETTLE_VAULT], program)?;
    if args.release.is_some() {
        // Only the payee spends its release: the owner holds every tick's preimage and could
        // otherwise pair a release it saw in flight with `settled + 1` and close the channel.
        let payee_authority = &accounts[accounts.len() - 1];
        if !payee_authority.is_signer() {
            return Err(ProgramError::MissingRequiredSignature);
        }
        if payee_authority.address().as_array() != &channel.payee {
            return Err(err(DreggError::Unauthorized));
        }
    }
    if accounts[acc::SETTLE_OWNER].address().as_array() != &vault.owner {
        return Err(err(DreggError::Unauthorized));
    }
    let cfg = load_config(&accounts[acc::SETTLE_CONFIG], program)?;
    let fee_bps = if vault.asset == cfg.dregg_mint { 0 } else { cfg.treasury_bps };
    let vault_id = *accounts[acc::SETTLE_VAULT].address().as_array();
    let settled = vault
        .settle(
            &vault_id,
            &mut channel,
            args.tick,
            &args.preimage,
            args.path(),
            args.release.as_ref(),
            fee_bps,
            payword_keccak,
        )
        .map_err(vault_err)?;
    store_vault(&mut accounts[acc::SETTLE_VAULT], &vault)?;

    if spl {
        let payouts = [
            (acc::SETTLE_PAYEE, settled.split.payee, &channel.payee),
            (acc::SETTLE_TREASURY, settled.split.fee, &cfg.builder_treasury),
            (acc::SETTLE_SPLIT, settled.split.split, &channel.split_recipient),
        ];
        check_token_side(
            program,
            &accounts[acc::SETTLE_VAULT],
            &vault,
            &accounts[acc::SETTLE_MINT],
            &accounts[acc::SETTLE_VAULT_TOKEN],
            &accounts[acc::SETTLE_TOKEN_PROGRAM],
        )?;
        let token_program = accounts[acc::SETTLE_TOKEN_PROGRAM].address().clone();
        let bump = [vault.layer[0]];
        let seeds = [
            Seed::from(SEED_USER_VAULT),
            Seed::from(&vault.owner[..]),
            Seed::from(&vault.nonce[..]),
            Seed::from(&bump),
        ];
        let signers = [Signer::from(&seeds)];
        for (index, amount, recipient) in payouts {
            if amount == 0 {
                continue;
            }
            verify_token_account(&accounts[index], &token_program, &vault.asset, recipient)?;
            token_transfer_checked(
                &accounts[acc::SETTLE_TOKEN_PROGRAM],
                &accounts[acc::SETTLE_VAULT_TOKEN],
                &accounts[acc::SETTLE_MINT],
                &accounts[index],
                &accounts[acc::SETTLE_VAULT],
                amount,
                vault.asset_decimals,
                &signers,
            )?;
        }
    } else {
        let secondary = [
            (acc::SETTLE_TREASURY, settled.split.fee, &cfg.builder_treasury),
            (acc::SETTLE_SPLIT, settled.split.split, &channel.split_recipient),
        ];
        let to_payee = pay_lamports_or_fold(
            accounts,
            acc::SETTLE_VAULT,
            settled.split.payee,
            &secondary,
        )?;
        if to_payee > 0 {
            if accounts[acc::SETTLE_PAYEE].address().as_array() != &channel.payee {
                return Err(err(DreggError::Unauthorized));
            }
            transfer_pda_lamports_indexed(accounts, acc::SETTLE_VAULT, acc::SETTLE_PAYEE, to_payee)?;
        }
    }

    if settled.released.is_some() {
        let (head, tail) = accounts.split_at_mut(acc::SETTLE_OWNER);
        return close_pda_account(&mut head[acc::SETTLE_CHANNEL], &mut tail[0]);
    }
    channel
        .pack(&mut writable_data(&mut accounts[acc::SETTLE_CHANNEL])?)
        .ok_or(err(DreggError::VaultInvalid))
}

/// `REQUEST_CHANNEL_CLOSE`: `[owner (signer), vault, channel (w)]`. Starts the grace in which
/// the payee settles what it is owed.
#[inline(never)]
pub(crate) fn request_close(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::REQUEST_CLOSE_LEN || !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let vault = load_vault(&accounts[1], program)?;
    require_owner(&accounts[0], &vault)?;
    let mut channel = load_channel(&accounts[2], &accounts[1], program)?;
    channel
        .request_close(Clock::get()?.slot)
        .map_err(vault_err)?;
    channel
        .pack(&mut writable_data(&mut accounts[2])?)
        .ok_or(err(DreggError::VaultInvalid))
}

/// `CLOSE_PAY_CHANNEL`: `[vault (w), channel (w), owner (w)]`. Permissionless, once
/// [`CHANNEL_CLOSE_GRACE_SLOTS`] have passed since the owner's request: the unsettled
/// reservation returns to the vault's free balance and the channel's rent to the owner.
#[inline(never)]
pub(crate) fn close_channel(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::CLOSE_CHANNEL_LEN || !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let mut vault = load_vault(&accounts[0], program)?;
    let channel = load_channel(&accounts[1], &accounts[0], program)?;
    if accounts[2].address().as_array() != &vault.owner {
        return Err(err(DreggError::Unauthorized));
    }
    vault
        .close_channel(&channel, Clock::get()?.slot, CHANNEL_CLOSE_GRACE_SLOTS)
        .map_err(vault_err)?;
    store_vault(&mut accounts[0], &vault)?;
    let (head, tail) = accounts.split_at_mut(2);
    close_pda_account(&mut head[1], &mut tail[0])
}
