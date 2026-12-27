// SPDX-License-Identifier: AGPL-3.0-or-later
//! A directory on a Solana² ledger, as its nodes keep it (`solana_squared_node::names`) and its readers check it.

use dsig_field::keccak::digest50_framed;

use super::DirectoryRoot;
use super::kept::first;
pub use super::kept::{ACCOUNT, state};

/// Levels of the directory's trees: a million names.
pub const DEPTH: usize = 20;

/// The scope of the directory of the ledger whose instance is `instance`.
pub fn scope(instance: &[u8; 32]) -> [u8; 32] {
    let mut wide = [0; 50];
    wide[..32].copy_from_slice(instance);
    first(digest50_framed(b"solana-squared.names/v1", &[&wide]))
}

/// Versioned opening of the certified directory account. Only committees
/// with receipt keys expose registration terms. Earlier accounts retain
/// their old binding and cannot serve a paid quote.
pub fn registration_terms(next: u64, slot: u64, web: bool, lease: Option<([u8;32],u64,u64)>) -> Vec<u8> {
    let (treasury,fee,duration) = lease.unwrap_or_default();
    [&next.to_le_bytes()[..], &slot.to_le_bytes(), &[u8::from(web)], &treasury,
        &fee.to_le_bytes(), &duration.to_le_bytes()].concat()
}

pub fn directory_binding(scope: &[u8;32], mail: &[u8;32], chain: &[u8;32], state: &[u8;50],
    descriptor: &[u8;32], root: &DirectoryRoot, terms: Option<&[u8]>) -> [u8;32] {
    let bytes = root.to_bytes();
    let mut parts: Vec<&[u8]> = vec![scope,mail,chain,state,descriptor,&bytes];
    let label = if let Some(t) = terms {
        parts.push(t);
        b"solana-squared.directory-binding/v3"
    } else { b"solana-squared.directory-binding/v2" };
    first(digest50_framed(label,&parts))
}

/// The chain of letters after one more.
pub fn letter_after(chain: &[u8; 32], envelope: &[u8]) -> [u8; 32] {
    first(digest50_framed(b"solana-squared.names-mail/v1", &[chain, envelope]))
}

/// The names' part of the account's [`state`]: the directory's root digest, the chain of the letters, and how many there were.
pub fn names(root: &DirectoryRoot, letters: &[u8; 32], sent: u64) -> [u8; 32] {
    first(digest50_framed(b"solana-squared.names-state/v1", &[&root.root_digest, letters, &sent.to_le_bytes()]))
}
