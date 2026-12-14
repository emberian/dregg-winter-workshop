//! The binary proof system's 48-byte addressed Merkle hashes on the stack (`notes/wire.md` 3.1),
//! the allocation-free core that `dsig_binfield::merkle` re-exports and on-chain verifiers call.
//!
//! - **Leaf** at horizontal `index` (`< 2^56`) of stage `tree` (`< 256`):
//!   `TurboSHAKE256(data | le64((tree << 56) | index), 0x1A, 48)`.
//! - **Internal node** at `level >= 1`, horizontal `index`, stage `tree`:
//!   `TurboSHAKE256(left | right | le64(tree) | le64(level) | le64(index), 0x1B, 48)`.

use crate::keccak::{DOMAIN_LEAF, Digest48, Sponge, hash_addressed_node48};

/// Pack `(tree, index)` into the single trailing `u64` leaf-address word `(tree << 56) | index`.
#[inline(always)]
pub const fn bin_leaf_addr(tree: u64, index: u64) -> u64 {
    assert!(tree < 256 && index < (1u64 << 56), "binary Merkle leaf address out of range");
    (tree << 56) | index
}

/// The addressed node hash at `level >= 1`.
#[inline]
pub fn bin_hash_node(tree: u64, level: u32, index: u64, left: &Digest48, right: &Digest48) -> Digest48 {
    debug_assert!(level >= 1, "internal Merkle node level must be >= 1");
    hash_addressed_node48(tree, level, index, left, right)
}

/// The addressed leaf hash of a byte string.
#[inline]
pub fn bin_hash_leaf(tree: u64, index: u64, bytes: &[u8]) -> Digest48 {
    let mut sponge = Sponge::new(12);
    sponge.absorb(bytes);
    sponge.absorb_u64(bin_leaf_addr(tree, index));
    let mut out = [0u8; 48];
    sponge.finalize_into(DOMAIN_LEAF, &mut out);
    out
}

/// The addressed leaf hash of little-endian words (a fiber of `GF(2^64)` or `GF(2^320)` limbs as
/// the wire writes them): the same bytes as [`bin_hash_leaf`] of their little-endian encoding.
#[inline]
pub fn bin_hash_leaf_words(tree: u64, index: u64, words: &[u64]) -> Digest48 {
    let mut sponge = Sponge::new(12);
    for &w in words {
        sponge.absorb_u64(w);
    }
    sponge.absorb_u64(bin_leaf_addr(tree, index));
    let mut out = [0u8; 48];
    sponge.finalize_into(DOMAIN_LEAF, &mut out);
    out
}

/// The node above leaf `index` of stage `tree` that `path` (its siblings from level 0 up) climbs
/// to: step `step` hashes the parent at `level = step + 1` and horizontal index `index >> (step + 1)`.
pub fn bin_climb_path(tree: u64, index: usize, leaf: Digest48, path: &[Digest48]) -> Digest48 {
    let mut node = leaf;
    for (step, sibling) in path.iter().enumerate() {
        let lvl = (step + 1) as u32;
        let parent_idx = (index >> (step + 1)) as u64;
        node = if (index >> step) & 1 == 0 {
            bin_hash_node(tree, lvl, parent_idx, &node, sibling)
        } else {
            bin_hash_node(tree, lvl, parent_idx, sibling, &node)
        };
    }
    node
}

/// A one-leaf opening of a tree of height `path.len()`: the root it climbs to, `None` when
/// `index` is not a leaf of that tree (`bin_root_from_opening` with one leaf).
pub fn bin_root_from_path(tree: u64, index: usize, leaf: Digest48, path: &[Digest48]) -> Option<Digest48> {
    if path.len() >= usize::BITS as usize || index >> path.len() != 0 {
        return None;
    }
    Some(bin_climb_path(tree, index, leaf, path))
}
