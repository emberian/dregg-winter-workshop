// SPDX-License-Identifier: AGPL-3.0-or-later
//! Let a program's accounts live on an instance settled on Solana, and come back.
//!
//! A program calls [`cross`] first in its entrypoint, with the address of the bridge program on Solana and its own rule of who may send an
//! account away:
//!
//! ```ignore
//! if let Some(done) = solana_crossing::cross(id, accounts, data, &BRIDGE, |account, accounts| owner_signed(account, accounts)) {
//!     return done;
//! }
//! ```
//!
//! That is all it writes. The same program then runs on Solana and on the instance, on the same accounts, and does not know which it is
//! on. An account is on one of them at a time (Lean `PanZk.Zkvm.AccountHomes`).
//!
//! **What the program must be**
//! * Deployed for good, with no upgrade authority, and built for SBPF version 3. The bridge refuses the accounts of another: a program that
//!   could change above or below would find in its accounts what it never wrote.
//! * One that asks the runtime for nothing that differs between the two. An instance runs no clock, rent or other sysvar, and a program there can
//!   invoke the bridge, the System program's transfer, and programs that the instance has. Where Solana itself runs a batch's transactions
//!   again, as it does for a vault that takes nobody's word, a run can invoke the bridge alone, through `sol_invoke_signed_c` as [`cross`] does,
//!   before it changes anything but the account it gives.
//!
//! **What an account can be**
//! * At most 10,048 bytes, when it leaves and when it comes home: Solana lets an account grow by 10,240 bytes in one instruction, and what is kept of it
//!   meanwhile has 192 of its own.
//! * One that exists before it goes down. A program makes no accounts on an instance yet, and one that it closes there leaves its address on Solana
//!   taken for good.
//! * An account of this program. SPL Token accounts do not cross.
//!
//! While it is away its payer lends the rent of what is kept on Solana, and has it back when the account is home.
//!
//! An instruction for [`cross`] is [`TAG`], one of these bytes, and the bump of the program's [signing address](SIGNER_SEED), which the runtime checks when the program
//! signs (an instance has no syscall to look for it):
//! * [`LEAVE`]. Accounts: the account, the signing address, payer (signer, writable), and what the bridge asks for besides:
//!   shell, vault, mover record, deposit record, system program, bridge program; then what the program's rule reads.
//! * [`FETCH`], for an account that is home. Accounts: the account, the signing address, shell, who paid for the shell, who paid for its growth, bridge
//!   program. Anybody's: it is the program's own account that it gets back.
#![no_std]

use pinocchio::{
    AccountView, Address, ProgramResult, Resize,
    cpi::{Seed, Signer, invoke_signed},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
};

/// The first eight bytes of an instruction for the crossing.
pub const TAG: [u8; 8] = *b"SSQcross";
pub const LEAVE: u8 = 0;
pub const FETCH: u8 = 1;

/// The bridge program of every instance. Nobody can deploy a program at this address on Solana, so a program may trust both.
const BELOW: Address = Address::new_from_array(*b"SolanaSquared bridge program v1.");

/// The one seed of the address by which a program signs for its accounts' crossings.
pub const SIGNER_SEED: &[u8; 8] = b"crossing";
const TAKE: u8 = 70;
const SEAL: u8 = 71;
const BACK: u8 = 73;
/// Where the account's data is in its shell.
const SHELL_DATA: usize = 192;

/// Carry out `data` if it is an instruction for the crossing. `solana` is the bridge program on Solana. `may` says whether the account, its first
/// argument, may be sent away, given the accounts after those the crossing uses.
pub fn cross(
    id: &Address, accounts: &mut [AccountView], data: &[u8], solana: &Address, may: impl FnOnce(&AccountView, &[AccountView]) -> bool,
) -> Option<ProgramResult> {
    match data.strip_prefix(&TAG)? {
        &[LEAVE, bump] => Some(leave(id, accounts, solana, bump, may)),
        &[FETCH, bump] => Some(fetch(id, accounts, solana, bump)),
        _ => Some(Err(ProgramError::InvalidInstructionData)),
    }
}

fn known<'a>(at: &AccountView, solana: &'a Address) -> Result<&'a Address, ProgramError> {
    [solana, &BELOW].into_iter().find(|b| *b == at.address()).ok_or(ProgramError::IncorrectProgramId)
}

fn leave(id: &Address, accounts: &mut [AccountView], solana: &Address, bump: u8, may: impl FnOnce(&AccountView, &[AccountView]) -> bool) -> ProgramResult {
    let [key, signer, payer, shell, vault, mover, record, system, to, rest @ ..] = accounts else { return Err(ProgramError::NotEnoughAccountKeys) };
    let bridge = known(to, solana)?;
    if !key.owned_by(id) || !may(key, rest) {
        return Err(ProgramError::MissingRequiredSignature);
    }
    signed(bump, |by| {
        let accounts = [
            InstructionAccount::writable(key.address()),
            InstructionAccount::readonly_signer(signer.address()),
            InstructionAccount::writable_signer(payer.address()),
            like(shell),
            like(vault),
            InstructionAccount::readonly(mover.address()),
            InstructionAccount::readonly(system.address()),
        ];
        let ix = InstructionView { program_id: bridge, accounts: &accounts, data: &[TAKE, bump] };
        invoke_signed(&ix, &[&*key, &*signer, &*payer, &*shell, &*vault, &*mover, &*system], by)
    })?;
    // An instance's bridge has taken the account by now. Solana's cannot: the runtime lets only its program give it, and only empty.
    if key.owned_by(bridge) {
        return Ok(());
    }
    key.try_borrow_mut()?.fill(0);
    key.resize(0)?;
    key.assign(bridge);
    let accounts = [
        InstructionAccount::writable(key.address()),
        InstructionAccount::writable_signer(payer.address()),
        like(shell),
        like(vault),
        like(record),
        InstructionAccount::readonly(system.address()),
    ];
    let ix = InstructionView { program_id: bridge, accounts: &accounts, data: &[SEAL] };
    invoke_signed(&ix, &[&*key, &*payer, &*shell, &*vault, &*record, &*system], &[])
}

fn fetch(id: &Address, accounts: &mut [AccountView], solana: &Address, bump: u8) -> ProgramResult {
    let [key, signer, shell, payer, lander, to] = accounts else { return Err(ProgramError::NotEnoughAccountKeys) };
    let bridge = known(to, solana)?;
    let back = |key: &AccountView| {
        signed(bump, |by| {
            let accounts = [
                InstructionAccount::writable(key.address()),
                InstructionAccount::readonly_signer(signer.address()),
                like(shell),
                InstructionAccount::writable(payer.address()),
                InstructionAccount::writable(lander.address()),
            ];
            let ix = InstructionView { program_id: bridge, accounts: &accounts, data: &[BACK, bump] };
            invoke_signed(&ix, &[key, &*signer, &*shell, &*payer, &*lander], by)
        })
    };
    // The bridge checks that the shell is this account's and that the account was this program's.
    back(key)?;
    if !key.owned_by(id) {
        return Err(ProgramError::IllegalOwner);
    }
    let len = shell.data_len().checked_sub(SHELL_DATA).ok_or(ProgramError::InvalidAccountData)?;
    key.resize(len)?;
    key.try_borrow_mut()?.copy_from_slice(&shell.try_borrow()?[SHELL_DATA..]);
    back(key)
}

/// With what the caller gave: on an instance nothing is written of the accounts that only Solana's bridge asks for, and none is there.
fn like(a: &AccountView) -> InstructionAccount<'_> {
    if a.is_writable() { InstructionAccount::writable(a.address()) } else { InstructionAccount::readonly(a.address()) }
}

fn signed(bump: u8, call: impl FnOnce(&[Signer]) -> ProgramResult) -> ProgramResult {
    let bump = [bump];
    let seeds = [Seed::from(SIGNER_SEED.as_slice()), Seed::from(&bump)];
    call(&[Signer::from(&seeds[..])])
}
