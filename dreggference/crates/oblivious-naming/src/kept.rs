// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a Solana² ledger's committee keeps beside the ledger, and where whoever reads it finds its root: the state of one account is of the directory of names, of
//! the studio's collection of pieces and of the doors that take a credential (`solana_squared_node::{names, doors}`, `panzk_zkvm::solana_squared::collection`). A reader of
//! one is told the digests of the others.

use dsig_field::keccak::digest50_framed;

/// The account that has their root. It is the same on every ledger, under one key after another. A reader takes a root from no other account: anybody can have one with a state of their
/// choice.
#[rustfmt::skip]
pub const ACCOUNT: [u8; 32] = [0x4d, 0x31, 0xeb, 0x9d, 0x0d, 0xbb, 0xea, 0x41, 0x1c, 0x31, 0x15, 0x16, 0x93, 0x1e, 0x44, 0x89, 0x05, 0x90, 0x0b, 0x96, 0x90, 0x64, 0xbf, 0x20, 0x1e, 0xb8, 0x25, 0x8d, 0x56, 0xf7, 0xf1, 0x2d];

pub(crate) fn first(d: [u8; 50]) -> [u8; 32] {
    d[..32].try_into().expect("32 bytes")
}

/// The account's state, of [`names`](super::ledger::names), the commitment of the studio's collection, and the digest of the doors, which is zeros where a ledger has none.
pub fn state(names: &[u8; 32], studio: &[u8; 50], doors: &[u8; 32]) -> [u8; 32] {
    first(digest50_framed(b"solana-squared.kept/v2", &[names, studio, doors]))
}

/// What the proofs of the studio's pieces are bound to in place of an account: the ledger whose instance is `instance`.
pub fn studio(instance: &[u8; 32]) -> [u8; 50] {
    digest50_framed(b"solana-squared.studio/v1", &[instance])
}
