// SPDX-License-Identifier: AGPL-3.0-or-later
//! A directory on a Solana² ledger, as its nodes keep it (`solana_squared_node::names`) and its readers check it.

use dsig_field::keccak::digest50_framed;

use super::DirectoryRoot;
use super::kept::first;
pub use super::kept::{ACCOUNTS, state};

/// Levels of the directory's trees: a million names.
pub const DEPTH: usize = 20;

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

/// The names' part of the account's [`state`]: the directory's root digest, the chain of the letters, and how many there were.
pub fn names(root: &DirectoryRoot, letters: &[u8; 32], sent: u64) -> [u8; 32] {
    first(digest50_framed(b"solana-squared.names-state/v1", &[&root.root_digest, letters, &sent.to_le_bytes()]))
}
