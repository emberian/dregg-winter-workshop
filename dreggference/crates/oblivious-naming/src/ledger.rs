// SPDX-License-Identifier: AGPL-3.0-or-later
//! Where a Solana² ledger has its directory of names: the account, the state that the account commits to, and the scope that the directory's keys and signatures are of.

use dsig_field::keccak::digest50_framed;

use super::kept::first;
pub use super::kept::{ACCOUNT, state};

/// The scope of the directory of the ledger whose instance is `instance`.
pub fn scope(instance: &[u8; 32]) -> [u8; 32] {
    let mut wide = [0; 50];
    wide[..32].copy_from_slice(instance);
    first(digest50_framed(b"solana-squared.names/v1", &[&wide]))
}
