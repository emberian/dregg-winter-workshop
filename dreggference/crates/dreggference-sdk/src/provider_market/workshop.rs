//! Buyer-exported selection constraints, followed by complete SDK SignedOffer
//! records. Only the offers are operator-signed. The buyer retains a digest
//! independently to authenticate this exact selection, order and policy.
use super::BuyerPolicy;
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

pub const MAGIC: &[u8; 8] = b"DRGBID01";
pub const HEADER: usize = 28;

pub fn header(policy: &BuyerPolicy) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(HEADER);
    bytes.extend_from_slice(MAGIC);
    bytes.extend_from_slice(&policy.ticks.to_le_bytes());
    bytes.extend_from_slice(&policy.cap.to_le_bytes());
    bytes.extend_from_slice(&policy.max_price.to_le_bytes());
    bytes
}

/// Local recomputation, with a worker-signed transcript instead of Akita.
pub fn signed_replay_policy(tier: u8) -> [u8; 32] {
    sha256(&[b"registered-signed-replay-local-auction/v1", &[tier]])
}
