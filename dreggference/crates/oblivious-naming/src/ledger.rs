// SPDX-License-Identifier: AGPL-3.0-or-later
//! A directory on a Solana² ledger, as its nodes keep it (`solana_squared_node::names`) and its readers check it: the state of one account is the directory's root.

use dsig_field::keccak::digest50_framed;

use super::DirectoryRoot;

/// Levels of the directory's trees: a million names.
pub const DEPTH: usize = 20;

/// The accounts that have the root, one after another: each is good for a thousand batches that change names, and is left in the state `solana_squared_node::names::MOVED`.
/// They are the same on every ledger. A reader takes the root from no other account: anybody can have one with a state of their choice.
pub const ACCOUNTS: [[u8; 32]; 16] = [[0; 32]; 16];

fn first(d: [u8; 50]) -> [u8; 32] {
    d[..32].try_into().expect("32 bytes")
}

/// The scope of the directory of the ledger whose instance is `instance`.
pub fn scope(instance: &[u8; 32]) -> [u8; 32] {
    let mut wide = [0; 50];
    wide[..32].copy_from_slice(instance);
    first(digest50_framed(b"solana-squared.names/v1", &[&wide]))
}

/// The chain of letters after one more.
pub fn letter_after(chain: &[u8; 32], envelope: &[u8]) -> [u8; 32] {
    first(digest50_framed(b"solana-squared.names-mail/v1", &[chain, envelope]))
}

/// The account's state: the directory's root digest, the chain of the letters, and how many there were.
pub fn state(root: &DirectoryRoot, letters: &[u8; 32], sent: u64) -> [u8; 32] {
    first(digest50_framed(b"solana-squared.names-state/v1", &[&root.root_digest, letters, &sent.to_le_bytes()]))
}
