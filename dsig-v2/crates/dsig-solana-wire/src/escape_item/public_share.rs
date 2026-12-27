// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public share receipts. Only the opening can be in a buffer. Everything the payer asks the
//! program to pay is in the signed instruction, including the holding account and selector.

use super::*;

pub const MAKER: u8 = 17;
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
