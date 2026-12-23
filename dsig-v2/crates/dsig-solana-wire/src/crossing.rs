// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts that cross between Solana and an instance settled on it (Lean `PanZk.Zkvm.AccountHomes`).
//!
//! A Solana program's account goes down to an instance, is changed there by the same program, and comes back. It is on one layer at a
//! time. While it is away, its address on Solana belongs to the bridge, so the runtime lets no program write to it or make another
//! account there; a *shell* beside it ([`SHELL_SEED`]) holds the number of its departure. Below, the account wears that number: it is in the
//! digest the ledger keeps of its owner and data ([`marked`]). An exit that is an account has that digest, so only the shell with that
//! number takes it.
//!
//! **Going down.** The program that owns the account does it, in one instruction and three steps, because on Solana nobody else can:
//! 1. [`TAKE`], signed by the program's own address [`SIGNER_SEED`]: the bridge copies the account into a new shell. That the program
//!    owns the account the bridge reads from the runtime.
//! 2. The program empties the account and assigns it to the bridge.
//! 3. [`SEAL`]: the bridge has the account, takes its lamports into the vault and puts the crossing in the vault's queue as a deposit of
//!    kind [`crate::ledger_run::ACCOUNT`] whose data is the account's digest.
//!
//! **Coming home.** [`LAND`] is anybody's call, with an exit of a settled batch that is the account's digest and the bytes it is of; or, for an account that
//! found its place below taken, with the exit that gives back the deposit of its number, whose bytes the shell has. The shell has the bytes then and the
//! account its lamports. Then the program takes the account back with [`BACK`], signed as before, and
//! copies the bytes out of the shell; a second [`BACK`] closes the shell. The runtime lets a program give away only an account that is empty,
//! so this step too is the owner's.
//!
//! **The end.** When the vault is frozen, [`ESCAPE`] lands an account out of the last settled state, by its path there, and [`RECLAIM`] one whose
//! departure no batch took in. Both are anybody's.
//!
//! **Which programs.** Those the vault's ledger runs, whose code on Solana is the code the ledger has and can never change ([`MOVER`]). A
//! program that was another below, or became another above, would find in its accounts what it never wrote.

use crate::claim_run::{BRIDGE, Key, dg};
use crate::ledger_run::Dg;
use dsig_field::keccak::Sponge;

pub const TAKE: u8 = 70;
pub const SEAL: u8 = 71;
pub const LAND: u8 = 72;
pub const BACK: u8 = 73;
pub const ESCAPE: u8 = 74;
pub const RECLAIM: u8 = 75;
pub const MOVER: u8 = 76;


/// The shell of an account, at `[SHELL_SEED, account]`.
pub const SHELL_SEED: &[u8; 8] = b"SSQSHELL";
/// That a program's accounts cross to a vault, at `[MOVER_SEED, vault, program]`. The record has no data but its name.
pub const MOVER_SEED: &[u8; 8] = b"SSQMOVER";
/// A program signs for its accounts with its address of this one seed.
pub const SIGNER_SEED: &[u8; 8] = b"crossing";

pub const S_VAULT: usize = 8;
pub const S_KEY: usize = S_VAULT + 32;
/// The program whose account it is.
pub const S_OWNER: usize = S_KEY + 32;
/// Who paid for the shell, and gets that back.
pub const S_PAYER: usize = S_OWNER + 32;
/// Who paid for its growth when the account came home larger, and how much.
pub const S_LANDER: usize = S_PAYER + 32;
pub const S_GROWTH: usize = S_LANDER + 32;
/// The number of the departure: the deposit's.
pub const S_MARK: usize = S_GROWTH + 8;
pub const S_PHASE: usize = S_MARK + 8;
/// The account's data.
pub const S_DATA: usize = S_PHASE + 8;

/// The bridge has a copy, and the program the account.
pub const TAKEN: u8 = 1;
pub const AWAY: u8 = 2;
/// It is back, and its program has not fetched it.
pub const HOME: u8 = 3;
/// Its program has it, and may still read the shell.
pub const FETCHED: u8 = 4;

/// The longest account that crosses: a shell is made in one instruction, which may give an account 10,240 bytes.
pub const MAX_DATA: usize = 10_240 - S_DATA;

/// The digest a ledger keeps of an account's owner and data while the account is below under the number `mark`. It is another than that
/// of an account born there with the same bytes.
pub fn marked(mark: u64, owner: &Key, data: &[u8]) -> Dg {
    parts(mark, owner, &[data])
}

/// The digest of the same account once its program below gave it to the bridge there, to go to `to`: the instance's own bridge, for home, or
/// a child's account. The bridge has it, and its data is `to`, who owned it and what it had ([`sealed_data`]). Nothing changes it any more.
pub fn sealed(mark: u64, to: &Key, owner: &Key, data: &[u8]) -> Dg {
    parts(mark, &BRIDGE, &[to, owner, data])
}

/// What the bridge's work costs a program on an instance, in the runtime's units.
pub const TAKE_UNITS: u64 = 1_500;

/// Bytes of a sealed account before its data.
pub const SEALED: usize = 64;

#[cfg(feature = "std")]
pub fn sealed_data(to: &Key, owner: &Key, data: &[u8]) -> alloc::vec::Vec<u8> {
    [&to[..], owner, data].concat()
}

fn parts(mark: u64, owner: &Key, data: &[&[u8]]) -> Dg {
    let label = b"solana-squared.guest/v1";
    let mut s = Sponge::new(12);
    s.absorb_u64(label.len() as u64).absorb(label).absorb_u64(8).absorb_u64(mark).absorb_u64(32).absorb(owner);
    s.absorb_u64(data.iter().map(|d| d.len() as u64).sum());
    data.iter().for_each(|d| {
        s.absorb(d);
    });
    let mut d = [0; 50];
    s.finalize_into(0x1F, &mut d);
    dg(&d[..32])
}

/// The code and the read-only data of an ELF of the third version, as the runtime maps them, and its entry. The runtime loads a program of this
/// version only in this form: read-only data first, if any, then the code, which it runs from 2^32 on, and it changes neither.
pub fn strict_elf(elf: &[u8]) -> Option<(&[u8], &[u8], u64)> {
    let word = |at: usize| elf.get(at..at + 8).map(|b| u64::from_le_bytes(b.try_into().expect("8 bytes")));
    let part = |i: usize| -> Option<(u32, &[u8])> {
        let h = 64 + 56 * i;
        let (at, len) = (word(h + 8)? as usize, word(h + 32)? as usize);
        Some(((word(h)? >> 32) as u32, elf.get(at..)?.get(..len)?))
    };
    if elf.get(..4)? != b"\x7fELF" || word(48)? as u32 != 3 {
        return None;
    }
    let (ro, code) = match part(0)? {
        (4, ro) => (ro, part(1)?),
        code => (&[][..], code),
    };
    (code.0 == 1).then_some((code.1, ro, word(24)?.checked_sub(1 << 32)? / 8))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::keccak::digest50_framed;

    /// The frame is the ledger's, and each part of an account is in its digest.
    #[test]
    fn a_marked_digest_is_of_all_of_it() {
        let (owner, data) = ([7; 32], [1u8, 2, 3]);
        let x = marked(5, &owner, &data);
        let framed = digest50_framed(b"solana-squared.guest/v1", &[&5u64.to_le_bytes(), &owner, &data]);
        assert_eq!(x, dg(&framed[..32]));
        for y in [marked(6, &owner, &data), marked(5, &[8; 32], &data), marked(5, &owner, &data[..2]), marked(5, &owner, &[1, 2, 3, 0])] {
            assert_ne!(x, y);
        }
        assert_eq!(sealed(5, &[9; 32], &owner, &data), marked(5, &BRIDGE, &sealed_data(&[9; 32], &owner, &data)));
    }
}
