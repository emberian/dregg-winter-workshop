// SPDX-License-Identifier: AGPL-3.0-or-later
//! Where a Solana program is that somebody deployed on a ledger, and what its deployer signs. The ledger, its nodes and a wallet have these from here.
//!
//! The program is an account under one key that all of them have and that nobody signs for, and its commitment is its name (the engine's `solana_squared::deployed`).

use dsig_field::keccak::digest50_framed;

use crate::claim_run::{Key, dg};
use crate::ledger_run::{Dg, ZERO, chain_from, home_of};

/// Lamports for each byte that everybody keeps from then on, and the bytes that an account has beside its data: what Solana asks of an account that is to stay.
pub const PER_BYTE: u64 = 6_960;
pub const OVERHEAD: u64 = 128;

fn label(of: &[u8]) -> Dg {
    dg(digest50_framed(of, &[]).first_chunk::<32>().expect("50 bytes"))
}

/// The key of every deployed program's account.
pub fn vk() -> Dg {
    label(b"solana-squared.vk.deployed-program/v1")
}

/// The address of the program with this name that is number `number` of its kind.
pub fn home(name: &Dg, number: u64) -> Dg {
    home_of(&vk(), None, name, number)
}

/// What a deployment of a file of `len` bytes pays the ledger. It is not given back.
pub fn price(len: usize) -> u64 {
    (OVERHEAD + len as u64) * PER_BYTE
}

/// The salt of the transaction that pays for the deployment at `at`, `file` being the SHA-256 of the program's file. Whoever signs the payment signs for these bytes at this address: a node that
/// told them another name for their file gets a payment that no ledger takes.
pub fn salt(at: &Dg, name: &Dg, file: &Key) -> Dg {
    chain_from(ZERO, &[label(b"solana-squared.deploy/v1"), *at, *name, dg(file)])
}
