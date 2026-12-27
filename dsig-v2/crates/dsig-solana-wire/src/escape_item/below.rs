// SPDX-License-Identifier: AGPL-3.0-or-later
//! Out of a ledger inside the vault's, for the two kinds of account that do not leave by one signature ([`super::Account::below_data`] is for those that do; Lean `SolanaLift.Shown.EscapeBelow`).
//!
//! * **A treasury or an account under a book's key** leaves by steps: [`STEPS`] begins a run at `[STEPS_SEED, payer, salt]`, [`STEP`] adds an update or a proof to it as [`super::STEP`] does to one of the vault's own ledger, and what is signed or
//!   proved names the ledger that the account is in ([`crate::crossing::name_along`]). The holder says which step is the last; then [`CERTIFY`] counts the sum at each ledger on the way and makes the receipt.
//! * **The account of a Solana program that came down and went on into a ledger inside** goes to its own address ([`HOME`]). Each ledger that it left says where it went, so whoever runs a ledger cannot make up the account of a program.

use crate::keccak::{Digest, Keccak256Oracle};
use crate::ledger_run::Dg;
use crate::claim_run::bytes;
#[cfg(feature = "std")]
use super::{Account, Down};
#[cfg(feature = "std")]
use alloc::vec::Vec;

pub const STEPS: u8 = 20;
pub const HOME: u8 = 21;
pub const STEP: u8 = 28;
pub const CERTIFY: u8 = 29;
pub const STEPS_SEED: &[u8; 8] = b"SSQESBLW";
/// Ledgers that an account is followed into on its way home: each is two openings more.
pub const MOST_HOME: usize = 2;

/// The id under which the account at `key`, of a program that came down, goes home from the ledger named `name`, where its digest is `x` ([`crate::crossing::marked`]). `crossing.so` makes the same
/// ([`crate::crossing::ESCAPE_BELOW`]).
pub fn home_id(h: &impl Keccak256Oracle, name: &[u8; 32], key: &Dg, x: &Dg) -> Digest {
    h.keccak256_slices(&[b"SSQEBELG", name, bytes(key), bytes(x)])
}

/// A ledger that the account of a program went on into: what the record that it left behind says ([`crate::crossing::BELOW`]: the ledger's account, whose the account was and what it left with), the ledger, and what opens the account's record there.
#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug)]
pub struct Went<'a> {
    pub gone: &'a [u8; crate::crossing::AWAY_LEN],
    pub into: Down<'a>,
    pub opening: &'a [u8],
}

#[cfg(feature = "std")]
impl Account<'_> {
    /// The data of [`STEPS`]. `all` is [`Account::below`]'s with nothing shown.
    pub fn below_steps_data(&self, salt: u64, deep: u8, all: Result<&[u8], (u32, u32)>) -> Vec<u8> {
        self.asked_as(STEPS, salt, deep, all)
    }

    /// What [`HOME`] reads of the account that left L1 under `mark` and is `data`, of `owner`, in the last ledger of `way`. `self.opening` is of its record in the vault's own, `self.to` its own address, and nothing else is said by how it asks.
    pub fn home(&self, mark: u64, way: &[Went<'_>], owner: &[u8; 32], data: &[u8]) -> Vec<u8> {
        let mut all = [&mark.to_le_bytes()[..], self.opening].concat();
        for w in way {
            all.extend([&w.gone[..], w.into.opening, bytes(&w.into.program), bytes(&w.into.tree), &w.into.inbox.to_le_bytes(), w.opening].concat());
        }
        all.extend([&owner[..], data].concat());
        all
    }

    /// The data of [`HOME`].
    pub fn home_data(&self, salt: u64, deep: u8, all: Result<&[u8], (u32, u32)>) -> Vec<u8> {
        self.asked_as(HOME, salt, deep, all)
    }

    fn asked_as(&self, op: u8, salt: u64, deep: u8, all: Result<&[u8], (u32, u32)>) -> Vec<u8> {
        let mut d = self.below_data(salt, deep, all);
        d[0] = op;
        d
    }
}
