//! Direct MMR policy for short public WPRG predicates. The entire trace
//! appears on chain. The policy pin is deliberately different from a slab
//! VK, so neither this path nor an MMR leaf can impersonate a ZK receipt.
use crate::keccak::{Digest, Keccak256Oracle};
use crate::pcs::{TIER_EVERYDAY80, TIER_STANDARD128};
use crate::wprg::VkView;

pub const APPEND_PUBLIC: u8 = 27;
pub const MAX_KEY: usize = 2048;
pub const MAX_WORDS: usize = 64;

pub fn pin(h: &impl Keccak256Oracle, tier: u8, payload: &[u8]) -> Digest {
    h.keccak256_slices(&[b"DRG/WPRG/public-inputs/v1", &[tier], payload])
}

/// Publish only the input words as the MMR statement, though all
/// intermediates are public in the transaction. The verifier checks every
/// constraint, including public lookups. A caller needing an output to be
/// part of the statement must constrain an input to equal that output.
#[inline(never)]
pub fn evaluate(h: &impl Keccak256Oracle, body: &[u8]) -> Option<(Digest, Digest, u8)> {
    let (&tier, rest) = body.split_first()?;
    let (&[lo, hi], rest) = rest.split_first_chunk::<2>()?;
    let len = u16::from_le_bytes([lo, hi]) as usize;
    if !matches!(tier, TIER_EVERYDAY80 | TIER_STANDARD128) || len > MAX_KEY {
        return None;
    }
    let (payload, raw) = rest.split_at_checked(len)?;
    if payload.get(4..8) != Some(b"WPRG") {
        return None;
    }
    let vk = VkView::parse(payload)?;
    let n = vk.wprg.num_words;
    let count = vk.wprg.input_words;
    if n > MAX_WORDS || count == 0 || raw.len() != 8 * n {
        return None;
    }
    let mut trace = [0u64; MAX_WORDS];
    for (dst, chunk) in trace.iter_mut().zip(raw.as_chunks::<8>().0) {
        *dst = u64::from_le_bytes(*chunk);
    }
    if !vk.wprg.eval_check(&trace[..n]) || !vk.shout.eval_check(&trace[..n]) {
        return None;
    }
    let mut io = [0u8; 2 + 10 * MAX_WORDS];
    io[..2].copy_from_slice(&(count as u16).to_le_bytes());
    for i in 0..count {
        let at = 2 + 10 * i;
        io[at..at + 2].copy_from_slice(&(i as u16).to_le_bytes());
        io[at + 2..at + 10].copy_from_slice(&trace[i].to_le_bytes());
    }
    let root = h.keccak256_slices(&[&1u16.to_le_bytes(), &h.keccak256(&io[..2 + 10 * count])]);
    Some((pin(h, tier, payload), root, tier))
}

/// Construct instruction data for a deliberately public trace. Check the
/// requested policy and input statement locally before serializing it.
/// Never pass a private spend witness to this function.
#[cfg(feature = "std")]
pub fn append_data(
    tier: u8,
    payload: &[u8],
    public_trace: &[u64],
    expected_pin: &Digest,
    expected_root: &Digest,
) -> Option<alloc::vec::Vec<u8>> {
    if payload.len() > MAX_KEY || public_trace.len() > MAX_WORDS {
        return None;
    }
    let mut data = alloc::vec![APPEND_PUBLIC, tier];
    data.extend_from_slice(&(payload.len() as u16).to_le_bytes());
    data.extend_from_slice(payload);
    for word in public_trace {
        data.extend_from_slice(&word.to_le_bytes());
    }
    let (key, root, _) = evaluate(&crate::keccak::HostKeccak256, &data[1..])?;
    (key == *expected_pin && root == *expected_root).then_some(data)
}
