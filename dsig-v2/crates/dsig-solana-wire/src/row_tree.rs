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
    let n = positions.len();
    if n == 0 || n > DRAWS || positions[n - 1] >= (1 << HEIGHT) {
        return false;
    }

    // Adjacent leaves split at the highest differing bit. Each such split is
    // exactly one parent with both children sampled. With m active children
    // and b splits, m - 2b siblings come from the wire and m - b parents remain.
    // Overwrite the histogram with one independent sibling cursor per level.
    let mut cursor = [0usize; HEIGHT];
    let mut stop = [HEIGHT as u8; DRAWS];
    for (i, pair) in positions.windows(2).enumerate() {
        if pair[0] >= pair[1] || pair[1] >= (1 << HEIGHT) {
            return false;
        }
        let level = (pair[0] ^ pair[1]).ilog2() as usize;
        stop[i] = level as u8;
        cursor[level] += 1;
    }
    let mut width = n;
    let mut required = 0;
    for entry in &mut cursor {
        let splits = *entry;
        *entry = required;
        required += width - 2 * splits;
        width -= splits;
    }
    if required != siblings.len() {
        return false;
    }

    // A subtree is complete once the next sample lies outside it. Park it
    // immediately below its first shared ancestor, then resume when that
    // ancestor's right subtree finishes. Each level consumes siblings in order.
    let mut left = [[0; 48]; HEIGHT];
    let mut pending = 0u32;
    for (draw, &pos) in positions.iter().enumerate() {
        let Some(bytes) = column(draw, pos) else {
            return false;
        };
        let mut digest = addressed(h, 0, pos, bytes.borrow());
        let end = stop[draw] as usize;
        let mut node = pos;
        for level in 0..end {
            let bit = 1 << level;
            let pair = if pending & bit != 0 {
                pending ^= bit;
                [left[level], digest]
            } else {
                let sibling = siblings[cursor[level]];
                cursor[level] += 1;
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
            return pending == 0 && &digest == root;
        }
        left[end] = digest;
        pending |= 1 << end;
    }
    false
}

#[path = "row_suffix.rs"]
pub mod suffix;
