// SPDX-License-Identifier: AGPL-3.0-or-later
//! A desk: a Solana program that uses a SolanaSquared ledger by cross-program calls alone. It has no crate of the ledger's; what it knows of
//! the vault is three opcodes and their bytes (`bridge_vault`).
//!
//! The desk is one account, at the program address of `"desk"`. The same address has an account in the ledger below, and there too the desk is
//! who signs for it: by signing the vault's `POST`.
//!
//! * [`SEND`] posts a message of the desk's into the ledger, with lamports of whoever pays.
//! * [`ANSWER`] is for the message to call back: it takes the word of one address alone, the one that signs above for the desk's account
//!   below, and writes down the answer, the batch it came from and its lamports.
//! * [`LOOK`] has the vault read an account of the settled ledger, and writes down its lamports ([`lamports`]).
#![cfg_attr(target_os = "solana", no_std)]

pub const SEND: u8 = 0;
pub const ANSWER: u8 = 1;
pub const LOOK: u8 = 2;

pub const SEED: &[u8] = b"desk";
// The desk's bytes: the vault's program, the address that answers, then numbers.
pub const PROGRAM: usize = 0;
pub const CALLER: usize = 32;
pub const ANSWERS: usize = 64;
pub const SEQ: usize = 72;
pub const EXIT: usize = 80;
pub const AMOUNT: usize = 88;
pub const SAID: usize = 96;
pub const SEEN: usize = 104;
pub const LEN: usize = 112;

// What follows, up to the end mark, is what the guide and the web app's Build page show: `scripts/check_docs.py` compares them.
// <shown: lamports>
/// The lamports that the vault's `READ` says `account` has. `None` when it speaks of another account, or of a kind that this does not know.
pub fn lamports(said: &[u8], account: &[u8; 32]) -> Option<u64> {
    if said.len() != 200 || said[8..40] != account[..] {
        return None;
    }
    let u64_at = |i: usize| Some(u64::from_le_bytes(said[i..i + 8].try_into().ok()?));
    match u64_at(72)? {
        1..=3 => u64_at(80),                                              // an account, a token account or a mint of Solana's
        5 | 6 => if u64_at(168)? == 0 { Some(0) } else { u64_at(176) },   // an account under a key
        _ => None,
    }
}
// </shown>

#[cfg(target_os = "solana")]
mod program {
    use super::*;
    use pinocchio::{
        AccountView, Address, ProgramResult,
        cpi::{Seed, Signer, get_return_data, invoke_signed_with_bounds},
        error::ProgramError,
        instruction::{InstructionAccount, InstructionView},
    };

    pinocchio::no_allocator!();
    pinocchio::nostd_panic_handler!();
    pinocchio::program_entrypoint!(process, 12);

    const POST: u8 = 80;
    const READ: u8 = 82;
    const BAD: ProgramError = ProgramError::InvalidInstructionData;
    const DENIED: ProgramError = ProgramError::MissingRequiredSignature;

    fn process(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
        let (&op, rest) = data.split_first().ok_or(BAD)?;
        match (op, a) {
            // Data: the desk's bump, what `POST` takes. Accounts: payer (signer), vault, record, system program, desk, the vault's program.
            (SEND, [payer, vault, record, system, desk, program]) if rest.len() > 1 && rest.len() <= 900 => {
                if program.address().as_ref() != &desk.try_borrow()?[PROGRAM..CALLER] {
                    return Err(DENIED);
                }
                let mut say = [0; 900];
                say[..rest.len()].copy_from_slice(rest);
                let bump = [core::mem::replace(&mut say[0], POST)];
                let seeds = [Seed::from(SEED), Seed::from(&bump)];
                let accounts = [
                    InstructionAccount::writable_signer(payer.address()),
                    InstructionAccount::writable(vault.address()),
                    InstructionAccount::writable(record.address()),
                    InstructionAccount::readonly(system.address()),
                    InstructionAccount::readonly_signer(desk.address()),
                ];
                let ix = InstructionView { program_id: program.address(), accounts: &accounts, data: &say[..rest.len()] };
                invoke_signed_with_bounds::<5, _>(&ix, &[&*payer, &*vault, &*record, &*system, &*desk], &[Signer::from(&seeds[..])])
            }
            // Data: a number; then the origin that the vault adds. Accounts: who calls (signer), desk.
            (ANSWER, [by, desk]) if rest.len() == 8 + 64 && desk.owned_by(id) => {
                let mut d = desk.try_borrow_mut()?;
                if !by.is_signer() || by.address().as_ref() != &d[CALLER..ANSWERS] || &rest[8..16] != b"SSQCALL1" {
                    return Err(DENIED);
                }
                let n = u64::from_le_bytes(d[ANSWERS..SEQ].try_into().map_err(|_| BAD)?) + 1;
                d[ANSWERS..SEQ].copy_from_slice(&n.to_le_bytes());
                d[SEQ..SAID].copy_from_slice(&rest[16..40]);
                d[SAID..SEEN].copy_from_slice(&rest[..8]);
                Ok(())
            }
            // Data: an address of the ledger, then what `READ` takes. Accounts: desk, vault, the vault's program.
            (LOOK, [desk, vault, program]) if desk.owned_by(id) => {
                let (account, rest) = rest.split_first_chunk::<32>().filter(|(_, r)| r.len() <= 1_500).ok_or(BAD)?;
                if program.address().as_ref() != &desk.try_borrow()?[PROGRAM..CALLER] {
                    return Err(DENIED);
                }
                let mut say = [0; 1_501];
                say[0] = READ;
                say[1..1 + rest.len()].copy_from_slice(rest);
                let accounts = [InstructionAccount::readonly(vault.address())];
                let ix = InstructionView { program_id: program.address(), accounts: &accounts, data: &say[..1 + rest.len()] };
                invoke_signed_with_bounds::<1, _>(&ix, &[&*vault], &[])?;
                let told = get_return_data().ok_or(BAD)?;
                if told.program_id() != program.address() {
                    return Err(DENIED);
                }
                let has = lamports(told.as_slice(), account).ok_or(DENIED)?;
                desk.try_borrow_mut()?[SEEN..LEN].copy_from_slice(&has.to_le_bytes());
                Ok(())
            }
            _ => Err(BAD),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A record as `READ` returns it, of the account 7: its kind, then the words at 80, 168 and 176.
    fn record(kind: u64, [at80, at168, at176]: [u64; 3]) -> [u8; 200] {
        let mut b = [0; 200];
        b[8..40].fill(7);
        for (at, n) in [(72, kind), (80, at80), (168, at168), (176, at176)] {
            b[at..at + 8].copy_from_slice(&n.to_le_bytes());
        }
        b
    }

    /// The cases of Lean's `lamportsRead`. A key's count of updates is not its lamports, and a Solana account's empty blocks are no balance of zero.
    #[test]
    fn lamports_are_read_by_the_kind_and_of_the_account() {
        for (kind, words, has) in [(1, [9, 0, 0], Some(9)), (2, [9, 0, 0], Some(9)), (3, [9, 0, 0], Some(9)), (5, [4, 1, 9], Some(9)), (6, [4, 2, 9], Some(9)), (5, [4, 0, 0], Some(0)), (0, [9, 1, 9], None), (4, [9, 1, 9], None), (7, [9, 1, 9], None)] {
            let b = record(kind, words);
            assert_eq!(lamports(&b, &[7; 32]), has, "{kind} {words:?}");
            assert_eq!((lamports(&b, &[8; 32]), lamports(&b[..199], &[7; 32])), (None, None));
        }
    }
}
