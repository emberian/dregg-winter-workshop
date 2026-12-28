// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a gift is, and the leaf that the board has of it (Lean `PanZk.Zkvm.SolanaSquared.GiftBoard`).
//!
//! The sender's wallet signs these terms,
//! and the claimant's names them in its registration. It takes from the module around it `Root`, `chain` and `h` of a step ledger.

use dsig_field::keccak::digest50_framed;

use super::{Root, chain, h};

/// Levels of the board: a gift is at the first word of the digest of its id.
pub const LEVELS: usize = 64;

/// The bytes of a slot of the release seats (`pqtr_sched::Tag::encode`).
pub const TAG_BYTES: usize = 41;

fn digest32(label: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    digest50_framed(label, parts)[..32].try_into().expect("32 bytes")
}

pub fn root_of(b: &[u8; 32]) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

pub fn root_bytes(r: &Root) -> [u8; 32] {
    std::array::from_fn(|i| r[i / 8].to_le_bytes()[i % 8])
}

/// The id of the gift in the slot `tag` of the release seats.
pub fn gift_id(tag: &[u8; TAG_BYTES]) -> [u8; 32] {
    digest32(b"solana-squared.gift-id/v1", &[tag])
}

/// The digest of the encrypted seed and of the seats' keys that it is encrypted to.
pub fn sealed_digest(ciphertext: &[u8], published: &[Vec<u8>]) -> [u8; 32] {
    let parts: Vec<&[u8]> = std::iter::once(ciphertext).chain(published.iter().map(Vec::as_slice)).collect();
    digest32(b"solana-squared.gift-sealed/v1", &parts)
}

/// What a sender signs, by the salt of the transaction that pays the gift in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terms {
    pub id: Root,
    /// `h(identity, salt)`: whom it is for. Keep the salt private until claim to prevent guessing the account.
    pub policy: Root,
    /// Digest of what the release seats keep: the encrypted seed, their slot and their published keys.
    pub sealed: Root,
    /// `h(seed, id)`.
    pub lock: Root,
    /// The account of private notes.
    pub notes: Root,
    /// The sender's own note, paid from `expires` on when nobody was approved, and the digest of its record.
    pub back: Root,
    pub back_memo: Root,
    pub value: u64,
    pub expires: u64,
}

/// The note that a claimant named, its record, and the digest of the one-time key that the release seats seal to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Payee {
    pub note: Root,
    pub memo: Root,
    pub to: Root,
}

impl Terms {
    pub fn blocks(&self) -> [Root; 8] {
        [self.id, self.policy, self.sealed, self.lock, self.notes, self.back, self.back_memo, [self.value, self.expires, 0, 0]]
    }

    pub fn commitment(&self) -> Root {
        chain(&self.blocks())
    }

    pub fn open_leaf(&self) -> Root {
        chain(&[self.commitment()])
    }

    /// The fee nullifier of the registration that the web account's challenge is of.
    pub fn approved_leaf(&self, p: &Payee) -> Root {
        chain(&[self.commitment(), p.note, p.memo, p.to])
    }

    pub fn closed_leaf(&self) -> Root {
        let t = self.commitment();
        chain(&[t, t])
    }

    pub fn place(&self) -> u64 {
        h([0; 4], self.id)[0]
    }
}

pub fn policy(identity: Root, salt: Root) -> Root {
    h(identity, salt)
}

pub fn seed_lock(seed: Root, id: Root) -> Root {
    h(seed, id)
}

/// The root of a board with `leaf` at `place`, where `path` are its siblings from the leaf up. A sibling that is left out is an empty one.
pub fn board_root(leaf: Root, place: u64, path: &[Option<Root>; LEVELS]) -> Root {
    let (mut at, mut empty) = (leaf, [0; 4]);
    for (level, sibling) in path.iter().enumerate() {
        let s = sibling.unwrap_or(empty);
        at = if place >> level & 1 == 0 { h(at, s) } else { h(s, at) };
        empty = h(empty, empty);
    }
    at
}
