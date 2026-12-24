// SPDX-License-Identifier: AGPL-3.0-or-later
//! What is signed for the ranges of a concentrated pool: the salts of their transactions and the digests of their owners. A wallet and a ledger's
//! receivers both take them from here.

use dsig_field::keccak::digest50_framed as digest50;

use crate::Hash;
use crate::ticket::Digest;

/// A range as it is asked for: liquidity between two square-root prices in Q64.64.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wanted {
    pub owner: Hash,
    pub lower: u128,
    pub upper: u128,
    pub liquidity: u64,
}

fn numbers<const N: usize>(l: [u64; N]) -> Vec<u8> {
    l.iter().flat_map(|n| n.to_le_bytes()).collect()
}

/// What the salt is of that a transaction has which pays `paid`, lamports and tokens, for a range of the pool's account `key`: whoever signs a leg of it
/// pays for this and nothing else. `nonce` tells like ones apart.
pub fn mint(key: &Digest, n: &Wanted, paid: [u64; 2], nonce: u64) -> Digest {
    digest50(b"solana-squared.range-mint/v1", &[key, &n.owner, &n.lower.to_le_bytes(), &n.upper.to_le_bytes(), &numbers([n.liquidity, paid[0], paid[1], nonce])])
}

/// Of the transaction in which `liquidity` of the range `id` is taken out, after `acts` others of its owner's. It touches the pool's account alone.
pub fn burn(key: &Digest, id: u64, acts: u64, liquidity: u64) -> Digest {
    digest50(b"solana-squared.range-burn/v1", &[key, &numbers([id, acts, liquidity])])
}

/// Of the transaction in which the lamports and tokens `owed` leave the range `id`.
pub fn collect(key: &Digest, id: u64, acts: u64, owed: [u64; 2]) -> Digest {
    digest50(b"solana-squared.range-collect/v1", &[key, &numbers([id, acts, owed[0], owed[1]])])
}

/// What a range's owner signs to take `liquidity` out in the transaction `tx` of `ledger`.
pub fn burn_signed(ledger: &Digest, key: &Digest, tx: &Digest, id: u64, acts: u64, liquidity: u64) -> Digest {
    digest50(b"solana-squared.range-burn-signed/v1", &[ledger, key, tx, &numbers([id, acts, liquidity])])
}

/// What it signs to take out what the range is owed by the transaction `tx`, which says where to.
pub fn collect_signed(ledger: &Digest, key: &Digest, tx: &Digest, id: u64, acts: u64, owed: [u64; 2]) -> Digest {
    digest50(b"solana-squared.range-collect-signed/v1", &[ledger, key, tx, &numbers([id, acts, owed[0], owed[1]])])
}
