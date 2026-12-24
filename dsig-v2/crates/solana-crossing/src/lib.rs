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
//! **Whom this trusts.** Whoever settles the vault that an account goes to: it comes back as that vault's settled batch says, and anybody can open a vault with a committee of
//! their own. Nothing here looks at which vault it is, on the way out or back. So whoever `may` lets send an account can have it come back with any contents, and the holder of a
//! wallet can bring home, at the wallet's address, an account of this program that the program never wrote. A program whose accounts say what their holders must not write
//! themselves cannot use this crate as it is.
//!
//! The call is all it writes. The same program then runs on Solana and on the instance, on the same accounts, and does not know which it is
//! on. An account is on one of them at a time (Lean `PanZk.Zkvm.AccountHomes`).
//!
//! **What the program must be**
//! * Deployed for good, with no upgrade authority, and built for SBPF version 3. The bridge refuses the accounts of another: a program that
//!   could change above or below would find in its accounts what it never wrote.
//! * One that asks the runtime for nothing that differs between the two. Rent is the same, and a program asks for it as it does on Solana, by
//!   `sol_get_sysvar` or `sol_get_rent_sysvar`. An instance has no clock and no other sysvar. It looks for a program's address as
//!   Solana does (`Address::try_find_program_address`, Anchor's `bump`), at the same cost.
//!   A program there can invoke the bridge, the System program (to create an account, transfer, allocate and assign, not with a seed) and programs that the instance has.
//!   Where Solana itself runs a batch's transactions again, as it does for a vault that takes nobody's word, a run can invoke the first two, each time with at
//!   most 16 accounts and signing by at most 4 addresses.
//!
//! **What an account can be**
//! * At most 10,048 bytes, when it leaves and when it comes home: Solana lets an account grow by 10,240 bytes in one instruction, and what is kept of it
//!   meanwhile has 192 of its own.
//! * An account of this program, or one that it makes on the instance ([`empty`]). A token account is sent by whoever owns it and not by this crate:
//!   the bridge's instruction `SEND_TOKEN`, which a program signs for one of its own. None is made below.
//!
//! **Accounts made below.** That nothing is at an address is true on one layer at a time, as an account is on one (Lean `one_ledger`). So an address goes down empty first,
//! which who has its signature decides: the program for one that it derives, by [`empty`], and a holder for the address of a key, by the bridge's own
//! instruction. Then the program makes its account there by the code that makes it on Solana. The two answers it can get otherwise are the ones it knows from Solana: at an
//! address that is away the System program refuses on Solana, and at one that did not come down it refuses on the instance.
//! * An address that came down has at least one lamport, so `CreateAccount` refuses it, as on Solana. Transfer, allocate and assign, which is what Anchor and pinocchio do
//!   then, or `CreateAccountAllowPrefund`, make the account.
//! * What an account becomes below comes home, whoever has it then. One that the program closed there is an empty address again. It goes home by [`empty`] too, and is free
//!   on Solana when it is fetched, for which nobody's signature is needed.
//! * On an instance a program is given no derived address where nothing is unless it was sent down: the instruction is refused, for there may be an account above, and a program would take
//!   its absence for an answer.
//! * A program that signs with a derived address of its own sends that address down once, too, by [`empty`]; only the [signing address](SIGNER_SEED) of the crossing need not go, which in [`LEAVE`]
//!   itself, sent as a message's own instruction, reads as an account of the bridge.
//! * The address of a wallet is given as it is on the instance, with the lamports it has there.
//! * An account is left with its rent or, if it had less, with no less than it had; so it is exempt from rent when it is home.
//!
//! While it is away its payer lends the rent of what is kept on Solana, and has it back when the account is home.
//!
//! An instruction for [`cross`] is [`TAG`], one of these bytes, and the bump of the program's [signing address](SIGNER_SEED), which the runtime checks when the program
//! signs:
//! * [`LEAVE`]. Accounts: the account, the signing address, payer (signer, writable), and what the bridge asks for besides:
//!   shell, vault, mover record, deposit record, system program, bridge program; then what the program's rule reads.
//! * [`FETCH`], for an account that is home. Accounts: the account, the signing address, shell, who paid for the shell, who paid for its growth, bridge
//!   program. Anybody's: it is the program's own account that it gets back.
//!
//! An instruction for [`empty`] is [`TAG`], [`EMPTY`], and what the program's rule reads. Accounts: the address, payer (signer, writable), shell, vault, deposit record,
//! system program, bridge program; then what the program's rule reads. On an instance the vault's place has where the address goes, as for [`LEAVE`].
#![no_std]

use core::mem::MaybeUninit;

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
pub const EMPTY: u8 = 2;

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

/// An address where nothing is, which the program is asked to send to the other side ([`empty`]).
pub struct Empty<'a> {
    accounts: &'a mut [AccountView],
    bridge: &'a Address,
    /// What follows in the instruction's data and in its accounts, for the program's rule.
    pub data: &'a [u8],
}

/// The accounts of an instruction [`EMPTY`] before the rule's.
const NAMED: usize = 7;

/// `data` if it asks to send an address where nothing is. The program checks who asks and which address it is, and then sends it with its seeds, as it would sign to
/// make the account:
///
/// ```ignore
/// if let Some(e) = solana_crossing::empty(accounts, data, &BRIDGE) {
///     let e = e?;
///     // The address of a counter is for its holder to send.
///     let (&[bump], [holder, ..]) = (e.data, e.rest()) else { return Err(ProgramError::InvalidInstructionData) };
///     if !holder.is_signer() { return Err(ProgramError::MissingRequiredSignature) }
///     return e.send(&[b"counter", holder.address().as_ref(), &[bump]]);
/// }
/// ```
pub fn empty<'a>(accounts: &'a mut [AccountView], data: &'a [u8], solana: &'a Address) -> Option<Result<Empty<'a>, ProgramError>> {
    let data = data.strip_prefix(&TAG)?.strip_prefix(&[EMPTY])?;
    if accounts.len() < NAMED {
        return Some(Err(ProgramError::NotEnoughAccountKeys));
    }
    Some(known(&accounts[NAMED - 1], solana).map(|bridge| Empty { accounts, bridge, data }))
}

impl Empty<'_> {
    pub fn address(&self) -> &Address {
        self.accounts[0].address()
    }

    pub fn rest(&self) -> &[AccountView] {
        &self.accounts[NAMED..]
    }

    /// Send it, signed with the seeds of the address, the bump among them; without seeds, when its holder signed the instruction. An address without a lamport gets one from
    /// the payer.
    pub fn send(self, seeds: &[&[u8]]) -> ProgramResult {
        let [key, payer, shell, vault, record, system, ..] = self.accounts else { return Err(ProgramError::NotEnoughAccountKeys) };
        if seeds.len() > 16 {
            return Err(ProgramError::MaxSeedLengthExceeded);
        }
        if key.lamports() == 0 {
            let accounts = [InstructionAccount::writable_signer(payer.address()), InstructionAccount::writable(key.address())];
            // The System program's transfer of 1.
            let data = [2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0];
            invoke_signed(&InstructionView { program_id: system.address(), accounts: &accounts, data: &data }, &[&*payer, &*key], &[])?;
        }
        let accounts = [
            InstructionAccount::writable_signer(key.address()),
            InstructionAccount::writable_signer(key.address()),
            InstructionAccount::writable_signer(payer.address()),
            like(shell),
            like(vault),
            like(record),
            InstructionAccount::readonly(system.address()),
        ];
        let ix = InstructionView { program_id: self.bridge, accounts: &accounts, data: &[TAKE] };
        let views = [&*key, &*key, &*payer, &*shell, &*vault, &*record, &*system];
        let mut list = [const { MaybeUninit::<Seed>::uninit() }; 16];
        let list = &mut list[..seeds.len()];
        for (at, seed) in list.iter_mut().zip(seeds) {
            at.write(Seed::from(*seed));
        }
        // SAFETY: each was written.
        let list = unsafe { core::slice::from_raw_parts(list.as_ptr().cast::<Seed>(), seeds.len()) };
        let by = [Signer::from(list)];
        invoke_signed(&ix, &views, if seeds.is_empty() { &[] } else { &by })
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
