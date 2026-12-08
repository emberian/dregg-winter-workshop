// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-alloc CPI helpers for System Program, SPL Token, and Token-2022 (`InitializeAccount3`,
//! `TransferChecked`) plus PDA creation, account closure, and strict Ed25519 point checks.

use core::mem::MaybeUninit;
use core::slice::from_raw_parts;

use dreggference_wire::protocol::{
    ed25519_y_is_canonical, DreggError, TOKEN_2022_PROGRAM_ID, TOKEN_PROGRAM_ID,
};
use pinocchio::{
    cpi::{invoke_signed_unchecked, CpiAccount, Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::CreateAccountAllowPrefund;

pub const SPL_TOKEN_ACCOUNT_LEN: usize = 165;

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

pub fn writable_data(
    account: &mut AccountView,
) -> Result<pinocchio::account::RefMut<'_, [u8]>, ProgramError> {
    if !account.is_writable() {
        return Err(ProgramError::InvalidAccountData);
    }
    account.try_borrow_mut()
}

/// Verify PDA address and return its canonical bump.
pub fn verify_pda(
    expected: &Address,
    seeds: &[&[u8]],
    program_id: &Address,
) -> Result<u8, ProgramError> {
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
    if !payer.is_signer()
        || !payer.is_writable()
        || !pda.is_writable()
        || payer.address() == pda.address()
        || !pda.owned_by(&pinocchio_system::ID)
        || pda.data_len() != 0
    {
        return Err(err(DreggError::InvalidAccountData));
    }
    CreateAccountAllowPrefund::with_minimum_balance(payer, pda, space as u64, owner, None)?
        .invoke_signed(&[Signer::from(seeds)])
}

/// Transfer lamports from a program-owned PDA directly (no CPI needed).
pub fn transfer_pda_lamports(
    from_pda: &mut AccountView,
    to: &mut AccountView,
    lamports: u64,
) -> ProgramResult {
    if !from_pda.is_writable() || !to.is_writable() || from_pda.address() == to.address() {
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
    if !accounts[from_idx].is_writable()
        || !accounts[to_idx].is_writable()
        || from_idx == to_idx
        || accounts[from_idx].address() == accounts[to_idx].address()
    {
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

/// `true` if crediting `lamports` to `to` would leave it below rent exemption for its data
/// length. The runtime fails a transaction that leaves an account rent-paying, so a payout of
/// this kind (a sub-rent share to an empty wallet) would revert the whole settlement.
pub fn credit_leaves_rent_paying(to: &AccountView, lamports: u64) -> Result<bool, ProgramError> {
    use pinocchio::sysvars::{rent::Rent, Sysvar};
    let after = to.lamports().saturating_add(lamports);
    Ok(after < Rent::get()?.try_minimum_balance(to.data_len())?)
}

/// `true` if the runtime lets this program credit lamports to `to`. An executable account's
/// balance cannot change, and an account that holds nothing and is not owned by the system program
/// is no wallet a payout can land in; crediting either fails the whole transaction.
/// Writability is not judged here: the caller's account metas decide it, so a payout to a
/// read-only recipient still reverts rather than letting the caller redirect the share.
pub fn is_creditable(to: &AccountView) -> bool {
    !to.executable() && (to.owned_by(&pinocchio_system::ID) || to.lamports() > 0)
}

/// The `amount` field (bytes `64..72`) of an initialized SPL Token / Token-2022 account owned by
/// `token_program`.
pub fn token_account_amount(account: &AccountView, token_program: &Address) -> Result<u64, ProgramError> {
    if !account.owned_by(token_program) {
        return Err(ProgramError::IncorrectProgramId);
    }
    let data = account.try_borrow()?;
    let bytes: [u8; 8] = data
        .get(64..72)
        .and_then(|b| b.try_into().ok())
        .ok_or(err(DreggError::InvalidAccountData))?;
    Ok(u64::from_le_bytes(bytes))
}

/// Close a program-owned PDA, reclaiming all lamports to `recipient` and zeroing data.
pub fn close_pda_account(pda: &mut AccountView, recipient: &mut AccountView) -> ProgramResult {
    transfer_pda_lamports(pda, recipient, pda.lamports())?;
    pda.close()
}

/// Canonical, decompressible Edwards point outside the small-order subgroup (`0 B` heap).
#[cfg(target_os = "solana")]
#[inline(never)]
pub fn strict_ed25519_point(bytes: &[u8; 32]) -> bool {
    if !ed25519_y_is_canonical(bytes) {
        return false;
    }
    let mut cofactor = [0u8; 32];
    cofactor[0] = 8;
    let mut product = [0u8; 32];
    let mut identity = [0u8; 32];
    identity[0] = 1;
    let rc = unsafe {
        pinocchio::syscalls::sol_curve_group_op(
            0, // CURVE25519_EDWARDS
            2, // MUL
            cofactor.as_ptr(),
            bytes.as_ptr(),
            product.as_mut_ptr(),
        )
    };
    rc == 0 && product != identity
}

#[cfg(not(target_os = "solana"))]
pub fn strict_ed25519_point(bytes: &[u8; 32]) -> bool {
    ed25519_y_is_canonical(bytes) && *bytes != [0; 32]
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

const SPL_MINT_LEN: usize = 82;
const TOKEN_2022_ACCOUNT_TYPE_OFFSET: usize = 165;
const TOKEN_2022_ACCOUNT_TYPE_MINT: u8 = 1;

/// Validate SPL / Token-2022 mint layout: initialized, matching decimals, `freeze_authority == None`,
/// and only custody-safe metadata/group extensions (`18..=23`).
pub(crate) fn validate_transfer_mint(data: &[u8], decimals: u8) -> ProgramResult {
    if data.len() < SPL_MINT_LEN {
        return Err(err(DreggError::InvalidAccountData));
    }
    let mint_auth_tag = u32::from_le_bytes(data[0..4].try_into().unwrap());
    let freeze_auth_tag = u32::from_le_bytes(data[46..50].try_into().unwrap());
    if mint_auth_tag > 1 || freeze_auth_tag != 0 || data[45] != 1 {
        return Err(err(DreggError::InvalidAccountData));
    }
    if data[44] != decimals {
        return Err(err(DreggError::MintMismatch));
    }
    if data.len() == SPL_MINT_LEN {
        return Ok(());
    }
    if data.len() <= TOKEN_2022_ACCOUNT_TYPE_OFFSET
        || data[TOKEN_2022_ACCOUNT_TYPE_OFFSET] != TOKEN_2022_ACCOUNT_TYPE_MINT
    {
        return Err(err(DreggError::InvalidAccountData));
    }
    let mut off = TOKEN_2022_ACCOUNT_TYPE_OFFSET + 1;
    while off < data.len() {
        if off + 2 > data.len() {
            return Err(err(DreggError::InvalidAccountData));
        }
        let ext_type = u16::from_le_bytes(data[off..off + 2].try_into().unwrap());
        if ext_type == 0 {
            if data[off..].iter().any(|&b| b != 0) {
                return Err(err(DreggError::InvalidAccountData));
            }
            break;
        }
        if off + 4 > data.len() {
            return Err(err(DreggError::InvalidAccountData));
        }
        let ext_len = u16::from_le_bytes(data[off + 2..off + 4].try_into().unwrap()) as usize;
        off += 4;
        if off.checked_add(ext_len).is_none_or(|end| end > data.len()) {
            return Err(err(DreggError::InvalidAccountData));
        }
        if !matches!(ext_type, 18..=23) {
            return Err(err(DreggError::InvalidAccountData));
        }
        off += ext_len;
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
    if source.address() == destination.address() {
        return Err(err(DreggError::InvalidAccountData));
    }
    if !is_valid_token_program(token_program.address()) || !mint.owned_by(token_program.address()) {
        return Err(ProgramError::IncorrectProgramId);
    }
    validate_transfer_mint(&mint.try_borrow()?, decimals)?;
    if !source.is_writable()
        || !destination.is_writable()
        || !source.owned_by(token_program.address())
        || !destination.owned_by(token_program.address())
    {
        return Err(err(DreggError::InvalidAccountData));
    }
    if amount == 0 {
        return Ok(());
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

/// Invoke SPL Token or Token-2022 `CloseAccount` (opcode `9`) on an empty token account, sending
/// its lamports to `destination`, with optional PDA signers for `authority`.
pub fn token_close_account(
    token_program: &AccountView,
    account: &AccountView,
    destination: &AccountView,
    authority: &AccountView,
    signers: &[Signer],
) -> ProgramResult {
    if !is_valid_token_program(token_program.address()) {
        return Err(ProgramError::IncorrectProgramId);
    }
    if !account.is_writable()
        || !destination.is_writable()
        || !account.owned_by(token_program.address())
        || account.address() == destination.address()
    {
        return Err(err(DreggError::InvalidAccountData));
    }
    let data = [9u8]; // CloseAccount
    let ix_accounts = [
        InstructionAccount::writable(account.address()),
        InstructionAccount::writable(destination.address()),
        InstructionAccount::readonly_signer(authority.address()),
    ];
    let ix = InstructionView {
        program_id: token_program.address(),
        accounts: &ix_accounts,
        data: &data,
    };

    if account.is_borrowed() || destination.is_borrowed() || authority.is_borrowed() {
        return Err(ProgramError::AccountBorrowFailed);
    }
    let mut cpi_accounts = [const { MaybeUninit::<CpiAccount>::uninit() }; 3];
    CpiAccount::init_from_account_view(account, &mut cpi_accounts[0]);
    CpiAccount::init_from_account_view(destination, &mut cpi_accounts[1]);
    CpiAccount::init_from_account_view(authority, &mut cpi_accounts[2]);
    unsafe {
        invoke_signed_unchecked(&ix, from_raw_parts(cpi_accounts.as_ptr() as _, 3), signers);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn transfer_mints_require_matching_decimals_and_custody_safe_extensions() {
        use spl_token_2022_interface::extension::ExtensionType;
        assert_eq!(u16::from(ExtensionType::MetadataPointer), 18);
        assert_eq!(u16::from(ExtensionType::TokenMetadata), 19);
        assert_eq!(u16::from(ExtensionType::GroupPointer), 20);
        assert_eq!(u16::from(ExtensionType::TokenGroup), 21);
        assert_eq!(u16::from(ExtensionType::GroupMemberPointer), 22);
        assert_eq!(u16::from(ExtensionType::TokenGroupMember), 23);
        let mut data = vec![0u8; 82];
        data[44] = 6;
        data[45] = 1;
        assert!(validate_transfer_mint(&data, 6).is_ok());
        assert!(validate_transfer_mint(&data, 9).is_err());
        let mut frozen = data.clone();
        frozen[46..50].copy_from_slice(&1u32.to_le_bytes());
        assert!(validate_transfer_mint(&frozen, 6).is_err());
        for (kind, len, allowed) in [
            (ExtensionType::TransferFeeConfig, 108, false),
            (ExtensionType::PermanentDelegate, 32, false),
            (ExtensionType::MetadataPointer, 64, true),
        ] {
            let mut extended = data.clone();
            extended.resize(166, 0);
            extended[165] = 1;
            extended.extend_from_slice(&u16::from(kind).to_le_bytes());
            extended.extend_from_slice(&(len as u16).to_le_bytes());
            extended.resize(170 + len, 0);
            assert_eq!(validate_transfer_mint(&extended, 6).is_ok(), allowed);
        }
    }
}
