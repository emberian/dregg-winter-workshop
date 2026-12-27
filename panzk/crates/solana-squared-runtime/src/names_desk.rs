// SPDX-License-Identifier: AGPL-3.0-or-later
//! Looking a name up without saying which ([`v2`]). `GET /names` gives the directory's root with the account that commits to it, and what shows that account under a certified header. Nothing
//! else here is believed by whoever asks: a snapshot is the directory's by the digest in the account, and a row opens under the snapshot.

pub mod v2;

use std::sync::Mutex;

use dsig_field::keccak::digest50_framed;

/// Readers with a key here. Each takes some megabytes for as long as the directory does not change.
const READERS: usize = 32;
/// Largest body of a query.
pub const MOST_ASK: usize = 8 << 20;

/// What a reader's key goes by. Whoever sent the key knows it, and nobody else has seen the key.
fn id_of(root: &[u8; 32], key: &[u8]) -> [u8; 16] {
    digest50_framed(b"solana-squared.names-reader/v1", &[root, key])[..16].try_into().expect("16 bytes")
}

fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Why a query has no answer.
#[derive(Debug, PartialEq, Eq)]
pub enum No {
    /// The directory has changed: begin again.
    Again,
    Bad(String),
}
