//! Addressed Merkle authentication for the experimental EVM `row_lab` opening.
//!
//! Independent of the Solana slab protocol. The caller supplies transcript-derived
//! indices and the committed root, and reconstructs each full column (including
//! the five omitted symbols) before hashing. This checks only tree membership.

use crate::keccak::{Digest48, Keccak256Oracle};
use core::borrow::Borrow;

const HEIGHT: usize = 18;
const DRAWS: usize = 56;
/// 32 base-field words, each little endian.
pub type Column = [u8; 256];

// The branch byte follows the address. The slab's prefix-tagged keccak384
// has the same output width but hashes a different preimage.
#[inline]
fn addressed(h: &impl Keccak256Oracle, level: usize, index: u32, payload: &[u8]) -> Digest48 {
    let mut header = [0u8; 10];
    header[0] = level as u8;
    header[1..9].copy_from_slice(&u64::from(index).to_be_bytes());
    let mut out = [0; 48];
    out[..32].copy_from_slice(&h.keccak256_slices(&[&header, payload]));
    header[9] = 1;
    out[32..].copy_from_slice(&h.keccak256_slices(&[&header, payload])[..16]);
    out
}

/// Verify sorted, deduplicated samples. `column(draw, position)` may borrow an
/// expanded payload or produce a single reconstructed column by value. The
/// sibling slice is the canonical bottom-up, left-to-right sequence.
///
/// The frontier holds one pending left digest per level (864 bytes), independent
/// of the number of samples. No heap, recursion or expanded leaf table.
pub fn verify<C: Borrow<Column>>(
    h: &impl Keccak256Oracle,
    root: &Digest48,
    positions: &[u32],
    siblings: &[Digest48],
    mut column: impl FnMut(usize, u32) -> Option<C>,
) -> bool {
    let mut state = [0; FRONTIER_BYTES];
    if init_frontier(&mut state, positions, siblings.len()).is_none() {
        return false;
    }
    for (i, &pos) in positions.iter().enumerate() {
        let Some(bytes) = column(i, pos) else {
            return false;
        };
        if push_column(
            h,
            &mut state,
            siblings,
            pos,
            positions.get(i + 1).copied(),
            bytes.borrow(),
        )
        .is_none()
        {
            return false;
        }
    }
    state[LEFT..LEFT + 48] == *root
}

// Persist one pending digest and one u16 sibling index per level. Even
// disjoint paths use at most 56*18 siblings. Slot zero holds the final root.
const FRONTIER_BYTES: usize = 4 + (2 + 48) * HEIGHT;
const LEFT: usize = 4 + 2 * HEIGHT;
fn init_frontier(state: &mut [u8], positions: &[u32], siblings: usize) -> Option<()> {
    let mut width = positions.len();
    if width == 0 || width > DRAWS || positions[width - 1] >= 1 << HEIGHT {
        return None;
    }
    // Adjacent leaves split at the highest differing bit. Each such split is
    // exactly one parent with both children sampled. With m active children
    // and b splits, m - 2b siblings come from the wire and m - b parents remain.
    let mut cursor = [0usize; HEIGHT];
    for pair in positions.windows(2) {
        if pair[0] >= pair[1] || pair[1] >= 1 << HEIGHT {
            return None;
        }
        cursor[(pair[0] ^ pair[1]).ilog2() as usize] += 1;
    }
    let mut required = 0u16;
    state[..4].fill(0);
    for (slot, splits) in state[4..LEFT].chunks_exact_mut(2).zip(cursor) {
        slot.copy_from_slice(&required.to_le_bytes());
        required += (width - 2 * splits) as u16;
        width -= splits;
    }
    (usize::from(required) == siblings).then_some(())
}

// A subtree is complete once the next sample lies outside it. Park it
// immediately below its first shared ancestor, then resume when that
// ancestor's right subtree finishes. Each level consumes siblings in order.
#[inline(never)]
fn push_column(
    h: &impl Keccak256Oracle,
    state: &mut [u8],
    siblings: &[Digest48],
    pos: u32,
    next: Option<u32>,
    bytes: &Column,
) -> Option<()> {
    let end = match next {
        Some(n) if n > pos => (n ^ pos).ilog2() as usize,
        Some(_) => return None,
        None => HEIGHT,
    };
    let mut digest = addressed(h, 0, pos, bytes);
    let mut node = pos;
    let mut pending = u32::from_le_bytes(state[..4].try_into().ok()?);
    let (head, leaves) = state.split_at_mut(LEFT);
    let leaves = leaves.as_chunks_mut::<48>().0;
    for level in 0..end {
        let bit = 1 << level;
        let pair = if pending & bit != 0 {
            pending ^= bit;
            [*leaves.get(level)?, digest]
        } else {
            let slot = &mut head[4 + 2 * level..6 + 2 * level];
            let cursor = u16::from_le_bytes(slot.try_into().ok()?);
            let sibling = *siblings.get(usize::from(cursor))?;
            slot.copy_from_slice(&(cursor + 1).to_le_bytes());
            if node & 1 == 0 {
                [digest, sibling]
            } else {
                [sibling, digest]
            }
        };
        node >>= 1;
        digest = addressed(h, level + 1, node, pair.as_flattened());
    }
    if end == HEIGHT {
        if pending != 0 {
            return None;
        }
        leaves[0] = digest;
    } else {
        *leaves.get_mut(end)? = digest;
        pending |= 1 << end;
    }
    head[..4].copy_from_slice(&pending.to_le_bytes());
    Some(())
}

#[path = "row_suffix.rs"]
pub mod suffix;
