// SPDX-License-Identifier: AGPL-3.0-or-later
//! A ledger inside another (Lean `SolanaSquaredBook/ChildSettles`): what it is called, what the key of its account is of, and what a transaction that settles it is of.
//!
//! A child is an account of its parent whose commitment is the child's root. A batch of it is a leg of that account, and the parent's own proof takes in the proof of the child's batch and shows the leg by it (Lean
//! `SolanaSquaredClosing.belowProg`), at any depth. So L1 checks one proof and hears of no child. This is what whoever makes those proofs computes as the program does, of the ledger's own hash.

use super::{Dg, chain, chain_from, compress, short};
use crate::ledger_run::Crossing;
use dsig_field::keccak::digest50_framed;

/// The data of an exit of lamports that is for an account of the ledger above (Lean `landing`).
pub const LANDING: Dg = [17, 0, 0, 0];
/// Entries and exits of one batch of a child, and accounts of the parent's transaction.
pub const MOST: usize = 32;
pub const MOST_TOUCHED: usize = 16;
/// How many times the digest of a child's key ends in its last block: the levels of a tree of one-time keys, so nobody signs for it (Lean `ledgerKey_is_not_one`).
const TAIL: usize = 10;

/// What a child runs, as its key names it: the digest of the step book.
pub fn program(book: &[u8]) -> Dg {
    short(&digest50_framed(b"solana-squared.vk.child/v2", &[book]))
}

/// The key of a child's account, by its code (Lean `ledgerKey`): its [`program`], and the keys of the tree of proofs that shows its legs.
pub fn vk(program: &Dg, tree: &Dg) -> Dg {
    chain_from(compress(&compress(&[20, 0, 0, 0], program), tree), &[[19, 0, 0, 0]; TAIL])
}

/// Who the child at `key` of the ledger `parent` is (Lean `childOf`), which is what its own statements call it: its parent's name has the program.
pub fn name(parent: &Dg, key: &Dg) -> Dg {
    chain(&[*parent, *key, [13, 0, 0, 0]])
}

/// The salt of the transaction that settles a batch which took in the entries and paid the exits with these digests (Lean `settleSalt`). `number` tells apart two alike.
pub fn settle_salt(deposits: &Dg, exits: &Dg, number: u64) -> Dg {
    chain(&[*deposits, *exits, [16, number, 0, 0]])
}

pub fn lands(x: &Crossing) -> bool {
    x.data == LANDING
}
