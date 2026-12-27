// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public share receipts. Only the opening can be in a buffer. Everything the payer asks the
//! program to pay is in the signed instruction, including the holding account and selector.

use super::*;

pub const MAKER: u8 = 17;
pub const RANGE: u8 = 23;
pub const BASKET: u8 = 24;
pub const BOOK_BLOCKS: usize = 18;

#[derive(Clone, Copy)]
pub struct Share {
    pub op: u8,
    pub holding: Dg,
    pub selector: Digest,
    pub amount: u64,
    pub to: Digest,
}

impl Share {
    pub fn id(&self, h: &impl Keccak256Oracle) -> Option<Digest> {
        match self.op {
            BASKET => Some(h.keccak256_slices(&[b"SSQEBASK", bytes(&self.holding), &self.selector])),
            RANGE => Some(h.keccak256_slices(&[b"SSQERANG", bytes(&self.holding), &self.selector[..8]])),
            MAKER => Some(h.keccak256_slices(&[b"SSQELOBS", bytes(&self.holding), &self.selector[..8]])),
            _ => None,
        }
    }

    #[cfg(feature = "std")]
    pub fn data(&self, salt: u64, vault: &Digest, root: &Digest, inbox: u64, pins: &[u8; PINS], brought: &[u8]) -> Vec<u8> {
        [
            &[self.op][..], &salt.to_le_bytes(), &[0], vault, root, &inbox.to_le_bytes(), pins,
            &self.to, &self.amount.to_le_bytes(), bytes(&self.holding), &self.selector, brought,
        ].concat()
    }
}

/// Following the holding account opening. The signer account comes first so the rest
/// of the opening, after the fixed-size blocks, is exactly the ring hashed in the key.
#[cfg(feature = "std")]
pub fn maker_body(signer: &[u8], program: &[u8; 48], terms: [u64; 5], blocks: &[Dg; BOOK_BLOCKS], ring: &[[u8; 50]]) -> Vec<u8> {
    let mut b = signer.to_vec();
    b.extend(program);
    b.extend(terms.into_iter().flat_map(u64::to_le_bytes));
    b.extend(blocks.as_flattened().iter().flat_map(|w| w.to_le_bytes()));
    b.extend(ring.as_flattened());
    b
}

/// The common prefix of an active or closed range. The two paths commit to
/// the same active list, count, next id and root of uncollected balances.
#[cfg(feature = "std")]
pub fn range_header(program: &[u8; 48], terms: [u64; 5], mode: u64, active: u64, index: u64, next: u64, ticks: u64) -> Vec<u8> {
    let mut data = program.to_vec();
    data.extend(terms.into_iter().chain([mode, active, index, next, ticks]).flat_map(u64::to_le_bytes));
    data
}

/// After the account opening. State ends with the trie root. The entry is a
/// canonical Thing::write, followed by the siblings in root-to-leaf order.
#[cfg(feature = "std")]
pub fn basket_body(market: &Digest, roster: &[u8], state: &[u8], entry: &[u8], path: &[Digest]) -> Vec<u8> {
    let mut data = market.to_vec();
    data.extend((roster.len() as u32).to_le_bytes());
    data.extend((state.len() as u32).to_le_bytes());
    data.extend(roster);
    data.extend(state);
    data.extend(entry);
    data.extend(path.iter().rev().flatten());
    data
}
