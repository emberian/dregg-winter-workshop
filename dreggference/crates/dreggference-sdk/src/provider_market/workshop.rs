//! Buyer-exported selection constraints, followed by the bids it was offered,
//! each a `DRGOFFR1` bid ([`SignedOffer`]) after its length. Only the bids are
//! operator-signed. The buyer retains a digest
//! independently to authenticate this exact selection, order and policy.
use super::{BuyerPolicy, SignedOffer};
use dreggference_wire::receipt::sha256;

/// The public fingerprint of the registered PTQ1 plan, including the
/// projection root, activation policy and fused output splits. Discovery
/// can use this without reading weights. Both trading peers check it
/// against the plan derived independently from their verified GGUF.
pub const BONSAI_PLAN: [u8; 32] = [
    0x5f, 0x12, 0x2d, 0x2e, 0xa2, 0x06, 0x24, 0xac, 0xae, 0x43, 0x66, 0x4f, 0xe8, 0xbb, 0x00, 0xea,
    0x2f, 0x50, 0xf3, 0x02, 0xb6, 0xd5, 0x3e, 0x14, 0x80, 0xe0, 0x07, 0x87, 0x12, 0xa4, 0xe7, 0x49,
];
/// A forecast until the buyer independently opens the spendable auction note.
pub const EXPECTED_PROCEEDS: u64 = 140;

pub fn policy_digest(tier: u8) -> [u8; 32] {
    sha256(&[b"registered-sampled-local-auction/v1", &[tier]])
}

pub const MAGIC: &[u8; 8] = b"DRGBID02";
pub const HEADER: usize = 28;

pub fn header(policy: &BuyerPolicy) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(HEADER);
    bytes.extend_from_slice(MAGIC);
    bytes.extend_from_slice(&policy.ticks.to_le_bytes());
    bytes.extend_from_slice(&policy.cap.to_le_bytes());
    bytes.extend_from_slice(&policy.max_price.to_le_bytes());
    bytes
}

/// Local recomputation, with a worker-signed transcript instead of OuterLab71.
pub fn signed_replay_policy(tier: u8) -> [u8; 32] {
    sha256(&[b"registered-signed-replay-local-auction/v1", &[tier]])
}

/// Append one bid record: the bid's length (`u16`, little-endian) and its `DRGOFFR1` bytes.
pub fn push_bid(bytes: &mut Vec<u8>, bid: &SignedOffer) {
    let wire = bid.to_bytes();
    bytes.extend_from_slice(&(wire.len() as u16).to_le_bytes());
    bytes.extend_from_slice(&wire);
}

/// The bid frames of the records after the header, or `None` unless they split exactly into
/// records of at most [`dreggference_wire::service_offer::SignedServiceOffer::MAX_LEN`] bytes.
pub fn bids(mut records: &[u8]) -> Option<Vec<&[u8]>> {
    let mut out = Vec::new();
    while !records.is_empty() {
        let (len, rest) = records.split_first_chunk::<2>()?;
        let len = usize::from(u16::from_le_bytes(*len));
        if len > dreggference_wire::service_offer::SignedServiceOffer::MAX_LEN {
            return None;
        }
        let (frame, rest) = rest.split_at_checked(len)?;
        out.push(frame);
        records = rest;
    }
    Some(out)
}
