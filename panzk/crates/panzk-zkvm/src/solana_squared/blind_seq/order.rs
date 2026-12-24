// SPDX-License-Identifier: AGPL-3.0-or-later
//! A sealed order as its sender makes it: a wallet has this file too.

use super::{Address, Digest, digest50};

/// A round of a sequence number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Lane {
    pub instance: [u8; 32],
    pub epoch: u64,
    pub seq: u64,
    pub round: u8,
}

impl Lane {
    pub fn bytes(&self) -> [u8; 49] {
        let mut b = [0; 49];
        b[..32].copy_from_slice(&self.instance);
        b[32..40].copy_from_slice(&self.epoch.to_le_bytes());
        b[40..48].copy_from_slice(&self.seq.to_le_bytes());
        b[48] = self.round;
        b
    }
}

// --- Orders ---

/// What a sealed order holds: a message of the instance with its signatures.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Payload {
    pub message: Vec<u8>,
    pub signatures: Vec<[u8; 64]>,
}

impl Payload {
    pub fn to_bytes(&self) -> Vec<u8> {
        [&[self.signatures.len() as u8][..], self.signatures.as_flattened(), &self.message].concat()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (&n, rest) = b.split_first()?;
        let (sigs, message) = rest.split_at_checked(64 * n as usize)?;
        let signatures = sigs.chunks_exact(64).map(|s| s.try_into().expect("64 bytes")).collect();
        Some(Payload { message: message.to_vec(), signatures })
    }
}

/// An order as the sequencer gets it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedOrder {
    pub ticket: u32,
    pub payer: Address,
    pub ciphertext: Vec<u8>,
    /// The trace bits its transaction may take. One that takes more does not run.
    pub bits: u64,
    /// Lamports over what the bytes and bits cost.
    pub tip: u64,
    /// The message that pays for the order, and its signature.
    pub fee: Vec<u8>,
    pub fee_signature: [u8; 64],
    /// Of an order under slot encryption: what it pays in place of `fee` when it does not open, and the signature. Both are for the
    /// payer's one nonce, so the ledger takes one.
    pub void: Option<(Vec<u8>, [u8; 64])>,
    /// The payer's signature of [`Self::digest`].
    pub signature: [u8; 64],
}

/// The tickets of orders under slot encryption begin here: they come after those that were reserved.
pub const SLOT_TICKETS: u32 = 1 << 31;
/// Orders under slot encryption in a batch, at most.
pub const MOST_SLOT_ORDERS: usize = 1_024;

/// The ticket of `payer`'s order under slot encryption in `lane`, over the batch before with root `prev`.
pub fn slot_ticket(lane: &Lane, prev: &Digest, payer: &Address) -> u32 {
    let d = digest50(b"solana-squared.slot-ticket/v1", &[&lane.bytes(), prev, payer]);
    SLOT_TICKETS | u32::from_le_bytes(*d.first_chunk().expect("4 bytes"))
}

impl SealedOrder {
    /// The number in the fee message that ties it to the ciphertext.
    pub fn fee_nonce(ciphertext: &[u8]) -> u64 {
        u64::from_le_bytes(*digest50(b"solana-squared.sealed/v1", &[ciphertext]).first_chunk().expect("8 bytes"))
    }

    /// The salt of the transaction that pays for it. It names the ciphertext.
    pub fn fee_salt(ciphertext: &[u8]) -> [u64; 4] {
        [Self::fee_nonce(ciphertext), u64::from_le_bytes(*b"ssq-fee\0"), 0, 0]
    }

    /// The order by the wire: lengths and numbers with their low bytes first.
    pub fn to_bytes(&self) -> Vec<u8> {
        fn sized(out: &mut Vec<u8>, b: &[u8]) {
            out.extend((b.len() as u32).to_le_bytes());
            out.extend(b);
        }
        let mut out = [&self.ticket.to_le_bytes()[..], &self.payer].concat();
        sized(&mut out, &self.ciphertext);
        out.extend([self.bits, self.tip].map(u64::to_le_bytes).as_flattened());
        sized(&mut out, &self.fee);
        out.extend(self.fee_signature);
        out.push(self.void.is_some() as u8);
        if let Some((m, s)) = &self.void {
            sized(&mut out, m);
            out.extend(s);
        }
        out.extend(self.signature);
        out
    }

    /// Whether it is under slot encryption.
    pub fn slotted(&self) -> bool {
        self.ticket >= SLOT_TICKETS
    }

    /// What the payer signs, and all of the order that a batch's root has.
    pub fn digest(&self, lane: &Lane) -> Digest {
        let sealed = digest50(b"solana-squared.sealed/v1", &[&self.ciphertext]);
        let fee = digest50(b"solana-squared.tx/v1", &[&self.fee]);
        let (lane, ticket, bits, tip) = (lane.bytes(), self.ticket.to_le_bytes(), self.bits.to_le_bytes(), self.tip.to_le_bytes());
        let parts: [&[u8]; 7] = [&lane, &ticket, &self.payer, &sealed, &bits, &tip, &fee];
        match &self.void {
            None => digest50(b"solana-squared.order/v1", &parts),
            Some((void, _)) => digest50(b"solana-squared.slot-order/v1", &[&parts[..], &[&digest50(b"solana-squared.tx/v1", &[void])]].concat()),
        }
    }
}
