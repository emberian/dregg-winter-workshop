// SPDX-License-Identifier: AGPL-3.0-or-later
//! Token accounts that go down to a vault's instance and come home ([`crate::crossing`], Lean `PanZk.Zkvm.TokenHomes`). The token program has them, so they stay at their
//! addresses, empty and the vault's, and their tokens wait in the vault's reserve of the mint.

use super::bridge::{live, signs_with_vault, vault_of};
use super::crossing::{DENIED, copied, debit, departs, is_at, put_u64, shell_of};
use super::*;
use crate::crossing::*;
use dsig_solana_accounts::credit;
use pinocchio::{
    cpi::{Signer, invoke_signed},
    instruction::{InstructionAccount, InstructionView},
    sysvars::{Sysvar, rent::Rent},
};
use pinocchio_system::instructions::Transfer;

/// The kinds of authority of the token program.
const OWNER: u8 = 2;
const CLOSER: u8 = 3;

/// Move `amount` tokens, as `by` allows.
fn pay(program: &Address, from: &AccountView, to: &AccountView, by: &AccountView, amount: u64, signs: &[Signer]) -> ProgramResult {
    if amount == 0 {
        return Ok(());
    }
    let mut data = [3; 9];
    data[1..].copy_from_slice(&amount.to_le_bytes());
    let accounts = [InstructionAccount::writable(from.address()), InstructionAccount::writable(to.address()), InstructionAccount::readonly_signer(by.address())];
    invoke_signed(&InstructionView { program_id: program, accounts: &accounts, data: &data }, &[from, to, by], signs)
}

/// Give an authority over `account` to `to`.
fn give(program: &Address, account: &AccountView, by: &AccountView, kind: u8, to: &[u8; 32], signs: &[Signer]) -> ProgramResult {
    let mut data = [1; 35];
    data[..2].copy_from_slice(&[6, kind]);
    data[3..].copy_from_slice(to);
    let accounts = [InstructionAccount::writable(account.address()), InstructionAccount::readonly_signer(by.address())];
    invoke_signed(&InstructionView { program_id: program, accounts: &accounts, data: &data }, &[account, by], signs)
}

/// The reserve of `mint` in `vault`, made if there is none yet; `payer` pays for that, for all that come after.
fn reserve_of(id: &Address, program: &Address, payer: &AccountView, vault: &AccountView, mint: &AccountView, reserve: &mut AccountView) -> ProgramResult {
    let seeds: [&[u8]; 3] = [RESERVE_SEED, vault.address().as_ref(), mint.address().as_ref()];
    if reserve.owned_by(program) {
        return if is_at(reserve, &seeds, id) { Ok(()) } else { Err(STATE) };
    }
    create_pda_funded(id, payer, reserve, &seeds, TOKEN_LEN, TOKEN_LEN)?;
    reserve.assign(program);
    // InitializeAccount3.
    let mut data = [18; 33];
    data[1..].copy_from_slice(vault.address().as_ref());
    let accounts = [InstructionAccount::writable(reserve.address()), InstructionAccount::readonly(mint.address())];
    invoke_signed(&InstructionView { program_id: program, accounts: &accounts, data: &data }, &[&*reserve, mint], &[])
}

/// Accounts: the token account, its owner (signer), payer (signer), shell, vault, the record of the deposit, system program, mint, the mint's reserve, token program. The first five are where
/// an instance's bridge has them.
///
/// The payer lends the account the lamports that it has below, as many as one needs, for its own cannot leave it. What it has more stays in it.
#[inline(never)]
fn send(id: &Address, a: &mut [AccountView]) -> ProgramResult {
    let [key, owner, payer, shell, vault, record, system, mint, reserve, token] = a else { return Err(BAD) };
    let unfit = |e: Unfit| ProgramError::Custom(e as u32);
    let program = key.owner();
    live(id, vault)?;
    if !is_token(program.as_array()) || token.address() != &program || system.address() != &pinocchio_system::ID {
        return Err(BAD);
    }
    let t = TokenAccount::leaves(&key.try_borrow()?).map_err(unfit)?;
    if t.closer.is_some() {
        return Err(unfit(Unfit::Closable));
    }
    if !owner.is_signer() || owner.address().as_array() != &t.owner {
        return Err(DENIED);
    }
    if mint.address().as_array() != &t.mint || !mint.owned_by(&program) {
        return Err(STATE);
    }
    if mint.data_len() != MINT_LEN {
        return Err(unfit(Unfit::Extended));
    }
    reserve_of(id, &program, payer, vault, mint, reserve)?;
    copied(id, key, payer, shell, vault)?;
    pay(&program, key, reserve, owner, t.amount, &[])?;
    give(&program, key, owner, OWNER, vault.address().as_array(), &[])?;
    // Nobody has a say over it now but the vault.
    let left = TokenAccount::leaves(&key.try_borrow()?).map_err(unfit)?;
    if left != (TokenAccount { mint: t.mint, owner: *vault.address().as_array(), amount: 0, closer: None }) {
        return Err(STATE);
    }
    let lent = Rent::get()?.try_minimum_balance(TOKEN_LEN)?;
    put_u64(&mut shell.try_borrow_mut()?, S_GROWTH, lent);
    departs(id, key.address(), &program, payer, shell, vault, record, lent)?;
    Transfer { from: payer, to: vault, lamports: lent }.invoke()
}

/// A token account that is home is its owner's again, with its tokens. Anybody's call; it fails while the mint's authority has the account or the reserve frozen, and waits.
/// Accounts: the token account, shell, who paid for the shell, vault, the mint's reserve, token program.
#[inline(never)]
fn fetch(id: &Address, a: &mut [AccountView]) -> ProgramResult {
    let [key, shell, payer, vault, reserve, token] = a else { return Err(BAD) };
    let s = shell_of(id, shell, key)?;
    if s.phase != HOME || !is_token(s.owner.as_array()) || token.address() != &s.owner || payer.address().as_array() != &s.payer || vault.address().as_array() != &s.vault {
        return Err(STATE);
    }
    let v = vault_of(id, vault)?;
    let t = TokenAccount::read(&shell.try_borrow()?[S_DATA..]).ok_or(STATE)?;
    if !reserve.owned_by(&s.owner) || !is_at(reserve, &[RESERVE_SEED, vault.address().as_ref(), &t.mint], id) {
        return Err(STATE);
    }
    signs_with_vault(&v, |by| {
        pay(&s.owner, reserve, key, vault, t.amount, by)?;
        if let Some(closer) = &t.closer {
            give(&s.owner, key, vault, CLOSER, closer, by)?;
        }
        give(&s.owner, key, vault, OWNER, &t.owner, by)
    })?;
    // What it got below beyond what the payer lent it is its own.
    let more = rd_u64(&s.lander, 0).saturating_sub(s.growth);
    debit(shell, more)?;
    credit(key, more)?;
    wipe_close_and_refund(shell, payer)
}

pub(super) fn process(id: &Address, a: &mut [AccountView], op: u8, data: &[u8]) -> ProgramResult {
    match op {
        SEND_TOKEN if data.is_empty() => send(id, a),
        FETCH_TOKEN if data.is_empty() => fetch(id, a),
        _ => Err(BAD),
    }
}
