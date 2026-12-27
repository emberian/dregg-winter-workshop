// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a Solana² ledger's committee keeps beside the ledger, and where whoever reads it finds its root: the state of one account is of the directory of names, of
//! the studio's collection of pieces and of the doors that take a credential (`solana_squared_node::{names, doors}`, `panzk_zkvm::solana_squared::collection`). A reader of
//! one is told the roots of the others, and of the terms that the account's key is of.

use dsig_field::keccak::{digest50_framed, keccak_p12};

/// The account that has their root. It is the same on every ledger, under one key after another. A reader takes a root from no other account: anybody can have one with a state of their
/// choice.
#[rustfmt::skip]
pub const ACCOUNT: [u8; 32] = [0x4d, 0x31, 0xeb, 0x9d, 0x0d, 0xbb, 0xea, 0x41, 0x1c, 0x31, 0x15, 0x16, 0x93, 0x1e, 0x44, 0x89, 0x05, 0x90, 0x0b, 0x96, 0x90, 0x64, 0xbf, 0x20, 0x1e, 0xb8, 0x25, 0x8d, 0x56, 0xf7, 0xf1, 0x2d];

pub(crate) fn first(d: [u8; 50]) -> [u8; 32] {
    d[..32].try_into().expect("32 bytes")
}

/// The account's state, of the root of the directory of names, the commitment of the studio's collection, the root of the doors, and the terms that the account's key is of
/// (`Frame::commitment` in `panzk_zkvm::solana_squared::step::closing::directory`): four roots folded from nothing with twelve rounds of Keccak.
pub fn state(directory: &[u8; 32], studio: &[u8; 50], doors: &[u8; 32], config: &[u8; 32]) -> [u8; 32] {
    let words = |b: &[u8]| -> [u64; 4] { std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes"))) };
    let root = [&directory[..], &studio[..32], &doors[..], &config[..]].into_iter().fold([0; 4], |acc: [u64; 4], part| {
        let mut s = [0; 25];
        s[..4].copy_from_slice(&acc);
        s[4..8].copy_from_slice(&words(part));
        (s[8], s[16]) = (0x1f, 1 << 63);
        keccak_p12(&mut s);
        [s[0], s[1], s[2], s[3]]
    });
    std::array::from_fn(|i| root[i / 8].to_le_bytes()[i % 8])
}

/// What the proofs of the studio's pieces are bound to in place of an account: the ledger whose instance is `instance`.
pub fn studio(instance: &[u8; 32]) -> [u8; 50] {
    digest50_framed(b"solana-squared.studio/v1", &[instance])
}
