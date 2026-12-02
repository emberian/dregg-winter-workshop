// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-bloat CPI helpers for System Program, SPL Token, and Token-2022 (`InitializeAccount3`,
//! `TransferChecked`) plus PDA creation, rent-exempt resizing, and account closure.

use core::mem::MaybeUninit;
use core::slice::from_raw_parts;

use dreggference_wire::protocol::{DreggError, TOKEN_2022_PROGRAM_ID, TOKEN_PROGRAM_ID};
use pinocchio::{
    cpi::{invoke_signed_unchecked, CpiAccount, Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{rent::Rent, Sysvar},
    AccountView, Address, ProgramResult, Resize,
};
use pinocchio_system::instructions::{CreateAccount, Transfer};

pub const SPL_TOKEN_ACCOUNT_LEN: usize = 165;
pub const MAX_CPI_ALLOC_PER_IX: usize = 10_240;

#[inline]
pub fn err(e: DreggError) -> ProgramError {
    ProgramError::Custom(e as u32)
}

#[inline]
pub fn is_valid_token_program(addr: &Address) -> bool {
    let b = addr.as_ref();
    b == TOKEN_2022_PROGRAM_ID || b == TOKEN_PROGRAM_ID
}

#[inline]
pub fn is_token_2022_program(addr: &Address) -> bool {
    addr.as_ref() == TOKEN_2022_PROGRAM_ID
}

/// Verify PDA address and return its canonical bump.
pub fn verify_pda(expected: &Address, seeds: &[&[u8]], program_id: &Address) -> Result<u8, ProgramError> {
    let (derived, bump) = Address::find_program_address(seeds, program_id);
    if &derived != expected {
        return Err(err(DreggError::InvalidPda));
    }
    Ok(bump)
}

/// Create a rent-exempt PDA account via System `CreateAccount` CPI.
pub fn create_pda_account(
    payer: &AccountView,
    pda: &AccountView,
    space: usize,
    owner: &Address,
    seeds: &[Seed],
) -> ProgramResult {
    let rent = Rent::get()?;
    let lamports = rent.try_minimum_balance(space)?;
    let signer = [Signer::from(seeds)];
    CreateAccount {
        from: payer,
        to: pda,
        lamports,
        space: space as u64,
        owner,
    }
    .invoke_signed(&signer)
}

/// Grow `account` to `new_len` (at most `+10_240` bytes per tx) and top up rent from `payer`.
pub fn ensure_account_size(
    payer: &AccountView,
    account: &mut AccountView,
    needed_len: usize,
) -> ProgramResult {
    let cur_len = account.data_len();
    if needed_len <= cur_len {
        return Ok(());
    }
    let delta = needed_len - cur_len;
    if delta > MAX_CPI_ALLOC_PER_IX {
        return Err(ProgramError::InvalidRealloc);
    }
    let rent = Rent::get()?;
    let min_lamports = rent.try_minimum_balance(needed_len)?;
    let cur_lamports = account.lamports();
    if min_lamports > cur_lamports {
        Transfer {
            from: payer,
            to: account,
            lamports: min_lamports - cur_lamports,
        }
        .invoke()?;
    }
    account.resize(needed_len)?;
    Ok(())
}

/// Transfer lamports from a program-owned PDA directly (no CPI needed).
pub fn transfer_pda_lamports(
    from_pda: &mut AccountView,
    to: &mut AccountView,
    lamports: u64,
) -> ProgramResult {
    if from_pda.address() == to.address() {
        return Err(err(DreggError::InvalidAccountData));
    }
    if lamports == 0 {
        return Ok(());
    }
    let from_bal = from_pda.lamports();
    let to_bal = to.lamports();
    let new_from = from_bal
        .checked_sub(lamports)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    let new_to = to_bal
        .checked_add(lamports)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    from_pda.set_lamports(new_from);
    to.set_lamports(new_to);
    Ok(())
}

/// Transfer lamports between two distinct indexed accounts in a mutable slice.
pub fn transfer_pda_lamports_indexed(
    accounts: &mut [AccountView],
    from_idx: usize,
    to_idx: usize,
    lamports: u64,
) -> ProgramResult {
    if from_idx == to_idx || accounts[from_idx].address() == accounts[to_idx].address() {
        return Err(err(DreggError::InvalidAccountData));
    }
    if lamports == 0 {
        return Ok(());
    }
    let from_bal = accounts[from_idx].lamports();
    let to_bal = accounts[to_idx].lamports();
    let new_from = from_bal
        .checked_sub(lamports)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    let new_to = to_bal
        .checked_add(lamports)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    accounts[from_idx].set_lamports(new_from);
    accounts[to_idx].set_lamports(new_to);
    Ok(())
}

/// Close a program-owned PDA, reclaiming all lamports to `recipient` and zeroing data.
pub fn close_pda_account(pda: &mut AccountView, recipient: &mut AccountView) -> ProgramResult {
    {
        let mut data = pda.try_borrow_mut()?;
        for b in data.iter_mut() {
            *b = 0;
        }
    }
    let lamports = pda.lamports();
    transfer_pda_lamports(pda, recipient, lamports)?;
    pda.resize(0)?;
    Ok(())
}

/// Invoke SPL Token or Token-2022 `InitializeAccount3` (opcode `18`).
pub fn token_initialize_account3(
    token_program: &AccountView,
    token_account: &AccountView,
    mint: &AccountView,
    owner: &Address,
) -> ProgramResult {
    if !is_valid_token_program(token_program.address()) {
        return Err(ProgramError::IncorrectProgramId);
    }
    let mut data = [0u8; 33];
    data[0] = 18; // InitializeAccount3
    data[1..33].copy_from_slice(owner.as_ref());

    let ix_accounts = [
        InstructionAccount::writable(token_account.address()),
        InstructionAccount::readonly(mint.address()),
    ];
    let ix = InstructionView {
        program_id: token_program.address(),
        accounts: &ix_accounts,
        data: &data,
    };

    if token_account.is_borrowed() || mint.is_borrowed() {
        return Err(ProgramError::AccountBorrowFailed);
    }
    let mut cpi_accounts = [const { MaybeUninit::<CpiAccount>::uninit() }; 2];
    CpiAccount::init_from_account_view(token_account, &mut cpi_accounts[0]);
    CpiAccount::init_from_account_view(mint, &mut cpi_accounts[1]);
    unsafe {
        invoke_signed_unchecked(&ix, from_raw_parts(cpi_accounts.as_ptr() as _, 2), &[]);
    }
    Ok(())
}

/// Invoke SPL Token or Token-2022 `TransferChecked` (opcode `12`) with optional PDA signers.
#[allow(clippy::too_many_arguments)]
pub fn token_transfer_checked(
    token_program: &AccountView,
    source: &AccountView,
    mint: &AccountView,
    destination: &AccountView,
    authority: &AccountView,
    amount: u64,
    decimals: u8,
    signers: &[Signer],
) -> ProgramResult {
    if amount == 0 {
        return Ok(());
    }
    if !is_valid_token_program(token_program.address()) {
        return Err(ProgramError::IncorrectProgramId);
    }
    let mut data = [0u8; 10];
    data[0] = 12; // TransferChecked
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    data[9] = decimals;

    let ix_accounts = [
        InstructionAccount::writable(source.address()),
        InstructionAccount::readonly(mint.address()),
        InstructionAccount::writable(destination.address()),
        InstructionAccount::readonly_signer(authority.address()),
    ];
    let ix = InstructionView {
        program_id: token_program.address(),
        accounts: &ix_accounts,
        data: &data,
    };

    if source.is_borrowed()
        || mint.is_borrowed()
        || destination.is_borrowed()
        || authority.is_borrowed()
    {
        return Err(ProgramError::AccountBorrowFailed);
    }
    let mut cpi_accounts = [const { MaybeUninit::<CpiAccount>::uninit() }; 4];
    CpiAccount::init_from_account_view(source, &mut cpi_accounts[0]);
    CpiAccount::init_from_account_view(mint, &mut cpi_accounts[1]);
    CpiAccount::init_from_account_view(destination, &mut cpi_accounts[2]);
    CpiAccount::init_from_account_view(authority, &mut cpi_accounts[3]);
    unsafe {
        invoke_signed_unchecked(&ix, from_raw_parts(cpi_accounts.as_ptr() as _, 4), signers);
    }
    Ok(())
}
