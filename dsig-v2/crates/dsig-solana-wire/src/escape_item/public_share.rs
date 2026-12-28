// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public share receipts. Only the opening can be in a buffer. Everything the payer asks the
//! program to pay is in the signed instruction, including the holding account and selector.

use super::*;

pub const MAKER: u8 = 17;
pub const RANGE: u8 = 23;
pub const BASKET: u8 = 24;
pub const HOUSE: u8 = 25;
pub const BOUNTY: u8 = 26;
pub const CHANNEL: u8 = 27;
pub const AGENT: u8 = 31;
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
            HOUSE | BOUNTY | super::port::PORT => Some(super::account_id(h, &self.holding)),
            AGENT => Some(h.keccak256_slices(&[b"SSQEAGNT", bytes(&self.holding), &self.selector[..8]])),
            CHANNEL => Some(h.keccak256_slices(&[b"SSQECHAN", bytes(&self.holding), &self.selector[..8]])),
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

/// Exact key and commitment preimages, plus the owner's ledger opening.
#[cfg(feature = "std")]
pub fn house_body(signer: &[u8], programs: &[u8; 50], authors: &[u8], state: &[u8]) -> Vec<u8> {
    [signer, programs, &(authors.len() as u32).to_le_bytes(), authors, state].concat()
}

#[cfg(feature = "std")]
pub fn bounty_body(numbers: Dg, genesis: &[u8; 50], admits: &[u8; 50], ratchets: &[u8; 50]) -> Vec<u8> {
    [&bytes(&numbers)[..], genesis, admits, ratchets].concat()
}

/// The payer need not know the word. Its claim uses the payee's share record.
#[cfg(feature = "std")]
pub fn channel_body(payer: &Digest, payee: &Digest, terms: Dg, root: &Digest, settled: u64, anchor: &Digest, last: Option<(u64, Digest)>) -> Vec<u8> {
    let mut b = [&payer[..], payee, bytes(&terms), root, &settled.to_le_bytes()].concat();
    b.extend(anchor);
    if let Some((tick, word)) = last {
        b.extend(tick.to_le_bytes());
        b.extend(word);
    }
    b
}

/// Terms and full canonical `Agent::to_bytes()` after the holding account opening.
#[cfg(feature = "std")]
pub fn agent_body(terms: &[u8], agent: &[u8]) -> Vec<u8> {
    [&(terms.len() as u32).to_le_bytes()[..], terms, agent].concat()
}
