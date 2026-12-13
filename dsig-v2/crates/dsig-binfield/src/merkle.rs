//! The binary proof system's 48-byte addressed Merkle digests, trees and leaf hashers (`notes/wire.md` 3.1).
//!
//! Every hash of a binary-system 48-byte tree binds its `(tree, level, index)` address:
//! - **Internal node** at `level >= 1` (height above leaves, where leaves are level 0), horizontal
//!   `index` (`0` leftmost), in stage `tree`:
//!   `TurboSHAKE256(left[0..48] | right[0..48] | le64(tree) | le64(level as u64) | le64(index), 0x1B, 48)`
//!   (120 data bytes = words `0..15`, domain byte `0x1B` at byte 120 = word 15, one permutation).
//! - **Leaf** at horizontal `index` (`< 2^56`) of stage `tree` (`< 256`), level 0 (separated from
//!   `level >= 1` by `DOMAIN_LEAF = 0x1A != DOMAIN_NODE = 0x1B`):
//!   `TurboSHAKE256(data | le64((tree << 56) | index), 0x1A, 48)` (one trailing address word).
//!
//! Application digests (`Digest50`), prime-field trees, and 32-byte `Everyday80` trees are untouched.

use dsig_field::Field;
use dsig_field::keccak::{
    DIGEST32_BYTES, DOMAIN_LEAF, DOMAIN_NODE, Digest32, Sponge, State,
    hash_addressed_node48, hash_addressed_nodes48_batch, hash_nodes32_batch, keccak_p,
    keccak_p12_batch,
};
use dsig_field::par;

use crate::ext::BinExt;
use crate::gf64::GF2_64;

/// The width in bytes of every digest of the binary proof system's Merkle trees: commitment
/// roots, siblings, inner roots, the hiding openings' `Standard128` trees, Twist's memory roots
/// (`notes/wire.md` 4.1, class B). Application digests (`Digest50`) and the prime-field systems
/// keep [`dsig_field::keccak::DIGEST_BYTES`].
pub const BIN_DIGEST_BYTES: usize = dsig_field::keccak::DIGEST48_BYTES;
/// A digest of the binary proof system's Merkle trees.
pub type BinDigest = [u8; BIN_DIGEST_BYTES];

/// Pack `(tree, index)` into the single trailing `u64` leaf-address word `(tree << 56) | index`.
#[inline(always)]
pub const fn bin_leaf_addr(tree: u64, index: u64) -> u64 {
    assert!(tree < 256 && index < (1u64 << 56), "binary Merkle leaf address out of range");
    (tree << 56) | index
}

/// The binary system's addressed node hash at `level >= 1`:
/// `TurboSHAKE256(left | right | le64(tree) | le64(level) | le64(index), DOMAIN_NODE, 48)`.
#[inline]
pub fn bin_hash_node(
    tree: u64,
    level: u32,
    index: u64,
    left: &BinDigest,
    right: &BinDigest,
) -> BinDigest {
    debug_assert!(level >= 1, "internal Merkle node level must be >= 1");
    hash_addressed_node48(tree, level, index, left, right)
}

/// The binary system's addressed leaf hash of a byte string:
/// `TurboSHAKE256(bytes | le64((tree << 56) | index), DOMAIN_LEAF, 48)`.
#[inline]
pub fn bin_hash_leaf(tree: u64, index: u64, bytes: &[u8]) -> BinDigest {
    let mut sponge = Sponge::new(12);
    sponge.absorb(bytes);
    sponge.absorb_u64(bin_leaf_addr(tree, index));
    let mut out = [0u8; BIN_DIGEST_BYTES];
    sponge.finalize_into(DOMAIN_LEAF, &mut out);
    out
}

/// The binary system's addressed leaf hash over a slice of field elements:
/// `TurboSHAKE256(field_bytes | le64((tree << 56) | index), DOMAIN_LEAF, 48)`.
#[inline]
pub fn bin_hash_field_leaf<F: Field>(tree: u64, index: u64, values: &[F]) -> BinDigest {
    let mut sponge = Sponge::new(12);
    for v in values {
        v.absorb_bytes(&mut sponge);
    }
    sponge.absorb_u64(bin_leaf_addr(tree, index));
    let mut out = [0u8; BIN_DIGEST_BYTES];
    sponge.finalize_into(DOMAIN_LEAF, &mut out);
    out
}

/// Compute `count` leaf digests of `tree` in parallel via `leaf(tree, j)`.
pub fn bin_hash_leaves(
    tree: u64,
    count: usize,
    leaf: impl Fn(u64, usize) -> BinDigest + Sync,
) -> Vec<BinDigest> {
    let mut out = vec![[0u8; BIN_DIGEST_BYTES]; count];
    par::for_each_chunk_mut(&mut out, 256, |off, chunk| {
        for (k, d) in chunk.iter_mut().enumerate() {
            *d = leaf(tree, off + k);
        }
    });
    out
}

/// Heap-ordered addressed 48-byte `TurboSHAKE256` Merkle tree of stage `tree`.
pub struct BinMerkleTree {
    tree: u64,
    nodes: Vec<BinDigest>,
    leaves: usize,
}

impl BinMerkleTree {
    fn build_internal(tree: u64, mut nodes: Vec<BinDigest>, leaves: usize) -> Self {
        debug_assert_eq!(nodes.len(), 2 * leaves);
        let mut width = leaves;
        let mut level = 1u32;
        while width > 1 {
            let half = width / 2;
            let (upper, lower) = nodes.split_at_mut(width);
            let children = &lower[..width];
            let parents = &mut upper[half..width];
            par::for_each_chunk_mut(parents, 512, |off, chunk| {
                hash_addressed_nodes48_batch(
                    tree,
                    level,
                    off as u64,
                    &children[2 * off..2 * (off + chunk.len())],
                    chunk,
                );
            });
            width = half;
            level += 1;
        }
        Self { tree, nodes, leaves }
    }

    /// Build an addressed Merkle tree for stage `tree` from `leaf_digests`.
    pub fn new(tree: u64, leaf_digests: Vec<BinDigest>) -> Self {
        let leaves = leaf_digests.len();
        assert!(leaves.is_power_of_two() && leaves >= 1);
        let mut nodes = vec![[0u8; BIN_DIGEST_BYTES]; 2 * leaves];
        nodes[leaves..].copy_from_slice(&leaf_digests);
        Self::build_internal(tree, nodes, leaves)
    }

    /// Build an addressed Merkle tree for stage `tree` from a pre-allocated `2 * leaves` buffer
    /// whose second half (`nodes[leaves..]`) holds the leaf digests.
    pub fn from_heap_nodes(tree: u64, nodes: Vec<BinDigest>) -> Self {
        assert!(nodes.len() >= 2 && nodes.len().is_power_of_two());
        let leaves = nodes.len() / 2;
        Self::build_internal(tree, nodes, leaves)
    }

    /// Build an addressed Merkle tree for stage `tree` over `count` leaves hashed in parallel.
    pub fn from_leaves(tree: u64, count: usize, leaf: impl Fn(usize) -> BinDigest + Sync) -> Self {
        assert!(count.is_power_of_two() && count >= 1);
        let mut nodes = vec![[0u8; BIN_DIGEST_BYTES]; 2 * count];
        par::for_each_chunk_mut(&mut nodes[count..], 256, |off, chunk| {
            for (k, d) in chunk.iter_mut().enumerate() {
                *d = leaf(off + k);
            }
        });
        Self::build_internal(tree, nodes, count)
    }

    #[inline]
    pub fn tree(&self) -> u64 {
        self.tree
    }

    #[inline]
    pub fn root(&self) -> BinDigest {
        self.nodes[1]
    }

    #[inline]
    pub fn num_leaves(&self) -> usize {
        self.leaves
    }

    /// The `2^min(depth, log2 leaves)` nodes `depth` levels below the root, left to right (the
    /// tree's canopy at that depth).
    pub fn level(&self, depth: usize) -> &[BinDigest] {
        let depth = depth.min(self.leaves.trailing_zeros() as usize);
        &self.nodes[1 << depth..2 << depth]
    }

    /// The siblings of leaf `index` from the leaf up, stopping `depth` levels below the root: the
    /// path of a canopy-path opening (`notes/wire.md` 3.3), `log2 leaves - depth` digests.
    pub fn path(&self, index: usize, depth: usize) -> Vec<BinDigest> {
        let height = self.leaves.trailing_zeros() as usize;
        assert!(index < self.leaves, "leaf index out of range");
        let mut node = self.leaves + index;
        (depth.min(height)..height)
            .map(|_| {
                let sibling = self.nodes[node ^ 1];
                node /= 2;
                sibling
            })
            .collect()
    }

    /// Minimal Steiner/Octopus-deduplicated sibling frontier for sorted, strictly increasing `indices`.
    pub fn open(&self, indices: &[usize]) -> Vec<BinDigest> {
        debug_assert!(indices.windows(2).all(|w| w[0] < w[1]));
        if self.leaves == 1 || indices.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::new();
        let mut level: Vec<usize> = indices.iter().map(|&i| self.leaves + i).collect();
        while level[0] > 1 {
            let mut next = Vec::with_capacity(level.len());
            let mut k = 0;
            while k < level.len() {
                let node = level[k];
                if k + 1 < level.len() && level[k + 1] == node ^ 1 {
                    k += 2;
                } else {
                    out.push(self.nodes[node ^ 1]);
                    k += 1;
                }
                next.push(node / 2);
            }
            level = next;
        }
        out
    }
}

/// The root a merged opening of stage `tree` reconstructs from sorted, strictly increasing
/// `(index, leaf_digest)` pairs and deduplicated siblings.
pub fn bin_root_from_opening(
    tree: u64,
    height: usize,
    leaves: &[(usize, BinDigest)],
    siblings: &[BinDigest],
) -> Option<BinDigest> {
    if leaves.is_empty() || leaves.windows(2).any(|w| w[0].0 >= w[1].0) {
        return None;
    }
    if height == 0 {
        return (leaves.len() == 1 && leaves[0].0 == 0 && siblings.is_empty()).then_some(leaves[0].1);
    }
    if height >= usize::BITS as usize || leaves.last()?.0 >> height != 0 {
        return None;
    }
    let mut level: Vec<(usize, BinDigest)> = leaves.iter().map(|&(i, d)| ((1 << height) + i, d)).collect();
    let mut sib = siblings.iter();
    let mut cur_level = 1u32;
    while level[0].0 > 1 {
        let half = 1usize << (height - cur_level as usize);
        let mut next = Vec::with_capacity(level.len());
        let mut k = 0;
        while k < level.len() {
            let (node, digest) = level[k];
            let (left, right) = if k + 1 < level.len() && level[k + 1].0 == node ^ 1 {
                k += 2;
                (digest, level[k - 1].1)
            } else {
                k += 1;
                let s = *sib.next()?;
                if node & 1 == 0 { (digest, s) } else { (s, digest) }
            };
            let parent = node / 2;
            let parent_idx = (parent - half) as u64;
            next.push((parent, bin_hash_node(tree, cur_level, parent_idx, &left, &right)));
        }
        level = next;
        cur_level += 1;
    }
    sib.next().is_none().then_some(level[0].1)
}

/// The node above leaf `index` of stage `tree` that `path` (its siblings from level 0 up) climbs
/// to: step `step` (`0 <= step < path.len()`) hashes the parent at `level = step + 1` and
/// horizontal index `index >> (step + 1)`.
pub fn bin_climb_path(tree: u64, index: usize, leaf: BinDigest, path: &[BinDigest]) -> BinDigest {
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

/// Hash the `2^c` canopy digests (at depth `c <= height` below the root, i.e. height `height - c`
/// above the leaves) of stage `tree` up to the commitment root at `level = height, index = 0`.
pub fn bin_canopy_root(tree: u64, height: usize, canopy: &[BinDigest]) -> Option<BinDigest> {
    if canopy.is_empty() || !canopy.len().is_power_of_two() {
        return None;
    }
    let c = canopy.len().trailing_zeros() as usize;
    if c > height {
        return None;
    }
    if c == 0 {
        return Some(canopy[0]);
    }
    let mut cur = canopy.to_vec();
    let mut lvl = (height - c + 1) as u32;
    while cur.len() > 1 {
        let mut next = vec![[0u8; BIN_DIGEST_BYTES]; cur.len() / 2];
        hash_addressed_nodes48_batch(tree, lvl, 0, &cur, &mut next);
        cur = next;
        lvl += 1;
    }
    Some(cur[0])
}

#[inline]
pub fn hash_leaf_gf64(tree: u64, index: u64, values: &[GF2_64]) -> BinDigest {
    bin_hash_field_leaf(tree, index, values)
}

#[inline]
pub fn hash_leaf_ext(tree: u64, index: u64, values: &[BinExt]) -> BinDigest {
    bin_hash_field_leaf(tree, index, values)
}

/// The first [`BIN_DIGEST_BYTES`] bytes of a permuted state, little-endian by word: the digest a
/// leaf or node hash squeezes from one block.
#[inline(always)]
pub fn squeeze_bin_digest(s: &State, out: &mut BinDigest) {
    for (chunk, w) in out.chunks_mut(8).zip(s) {
        chunk.copy_from_slice(&w.to_le_bytes()[..chunk.len()]);
    }
}

/// Hash `values.len() / width` contiguous `GF2_64` fibers of stage `tree` into 48-byte addressed
/// leaf digests using 8-way SIMD `keccak_p12_batch` (bit-exact to [`hash_leaf_gf64`]).
pub fn hash_leaves_gf64_batch(tree: u64, values: &[GF2_64], width: usize) -> Vec<BinDigest> {
    assert!(width > 0 && values.len().is_multiple_of(width));
    let mut out = vec![[0u8; BIN_DIGEST_BYTES]; values.len() / width];
    hash_leaves_gf64_into(tree, values, width, &mut out);
    out
}

/// [`hash_leaves_gf64_batch`] into `out` (one digest per fiber), such as the leaf half of a
/// [`BinMerkleTree::from_heap_nodes`] buffer.
pub fn hash_leaves_gf64_into(tree: u64, values: &[GF2_64], width: usize, out: &mut [BinDigest]) {
    const RATE_LANES: usize = 17;
    const BATCH: usize = 8;
    assert!(tree < 256, "binary Merkle tree id out of range");
    assert!(width > 0 && values.len() == out.len() * width);
    par::for_each_chunk_mut(out, 256, |off, chunk| {
        let mut states = [[0u64; 25]; BATCH];
        let mut i = 0usize;
        while i < chunk.len() {
            let take = BATCH.min(chunk.len() - i);
            let base = off + i;
            for st in &mut states[..take] {
                *st = [0u64; 25];
            }
            let mut pos = 0usize;
            for u in 0..width {
                for k in 0..take {
                    states[k][pos] ^= values[(base + k) * width + u].0;
                }
                pos += 1;
                if pos == RATE_LANES {
                    keccak_p12_batch(&mut states[..take]);
                    pos = 0;
                }
            }
            for k in 0..take {
                states[k][pos] ^= bin_leaf_addr(tree, (base + k) as u64);
            }
            pos += 1;
            if pos == RATE_LANES {
                keccak_p12_batch(&mut states[..take]);
                pos = 0;
            }
            for st in &mut states[..take] {
                st[pos] ^= DOMAIN_LEAF as u64;
                st[RATE_LANES - 1] ^= 0x8000_0000_0000_0000;
            }
            keccak_p12_batch(&mut states[..take]);
            for k in 0..take {
                squeeze_bin_digest(&states[k], &mut chunk[i + k]);
            }
            i += take;
        }
    });
}

/// Hash `values.len() / width` contiguous `BinExt` fibers of stage `tree` into 48-byte addressed
/// leaf digests using 8-way SIMD `keccak_p12_batch` (bit-exact to [`hash_leaf_ext`]).
pub fn hash_leaves_ext_batch(tree: u64, values: &[BinExt], width: usize) -> Vec<BinDigest> {
    assert!(width > 0 && values.len().is_multiple_of(width));
    let mut out = vec![[0u8; BIN_DIGEST_BYTES]; values.len() / width];
    hash_leaves_ext_into(tree, values, width, &mut out);
    out
}

/// [`hash_leaves_ext_batch`] into `out` (one digest per fiber).
pub fn hash_leaves_ext_into(tree: u64, values: &[BinExt], width: usize, out: &mut [BinDigest]) {
    const RATE_LANES: usize = 17;
    const BATCH: usize = 8;
    assert!(tree < 256, "binary Merkle tree id out of range");
    assert!(width > 0 && values.len() == out.len() * width);
    par::for_each_chunk_mut(out, 256, |off, chunk| {
        let mut states = [[0u64; 25]; BATCH];
        let mut i = 0usize;
        while i < chunk.len() {
            let take = BATCH.min(chunk.len() - i);
            let base = off + i;
            for st in &mut states[..take] {
                *st = [0u64; 25];
            }
            let mut pos = 0usize;
            for u in 0..width {
                for limb in 0..5 {
                    for k in 0..take {
                        states[k][pos] ^= values[(base + k) * width + u].0[limb].0;
                    }
                    pos += 1;
                    if pos == RATE_LANES {
                        keccak_p12_batch(&mut states[..take]);
                        pos = 0;
                    }
                }
            }
            for k in 0..take {
                states[k][pos] ^= bin_leaf_addr(tree, (base + k) as u64);
            }
            pos += 1;
            if pos == RATE_LANES {
                keccak_p12_batch(&mut states[..take]);
                pos = 0;
            }
            for st in &mut states[..take] {
                st[pos] ^= DOMAIN_LEAF as u64;
                st[RATE_LANES - 1] ^= 0x8000_0000_0000_0000;
            }
            keccak_p12_batch(&mut states[..take]);
            for k in 0..take {
                squeeze_bin_digest(&states[k], &mut chunk[i + k]);
            }
            i += take;
        }
    });
}

/// The addressed Merkle tree for stage `tree` over the `GF2_64` fibers of `width` words of `values`.
pub fn tree_of_gf64_fibers(tree: u64, values: &[GF2_64], width: usize) -> BinMerkleTree {
    let count = values.len() / width;
    let mut nodes = vec![[0u8; BIN_DIGEST_BYTES]; 2 * count];
    hash_leaves_gf64_into(tree, values, width, &mut nodes[count..]);
    dsig_field::traffic::stream(
        core::mem::size_of_val(values) + count * BIN_DIGEST_BYTES,
        2 * count * BIN_DIGEST_BYTES,
    );
    BinMerkleTree::from_heap_nodes(tree, nodes)
}

/// [`tree_of_gf64_fibers`] for `BinExt` fibers.
pub fn tree_of_ext_fibers(tree: u64, values: &[BinExt], width: usize) -> BinMerkleTree {
    let count = values.len() / width;
    let mut nodes = vec![[0u8; BIN_DIGEST_BYTES]; 2 * count];
    hash_leaves_ext_into(tree, values, width, &mut nodes[count..]);
    dsig_field::traffic::stream(
        core::mem::size_of_val(values) + count * BIN_DIGEST_BYTES,
        2 * count * BIN_DIGEST_BYTES,
    );
    BinMerkleTree::from_heap_nodes(tree, nodes)
}

/// Reverse the low `bits` of `x`; a zero-width reversal is zero.
#[inline(always)]
pub fn bit_reverse(x: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        x.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

/// Hash two 32-byte child digests into a 32-byte parent digest (`TurboSHAKE256(left || right, DOMAIN_NODE, 32)`).
#[inline]
fn hash_node32_state(left: &Digest32, right: &Digest32) -> State {
    let mut s = [0u64; 25];
    for i in 0..4 {
        s[i] = u64::from_le_bytes(left[8 * i..8 * i + 8].try_into().unwrap());
    }
    for i in 0..4 {
        s[4 + i] = u64::from_le_bytes(right[8 * i..8 * i + 8].try_into().unwrap());
    }
    // 64 bytes absorbed (lanes 0..8); byte 64 is lane 8 low byte (`DOMAIN_NODE`), byte 135 is `0x80`.
    s[8] = DOMAIN_NODE as u64;
    s[16] = 0x8000_0000_0000_0000;
    s
}

#[inline]
pub(crate) fn hash_node32(left: &Digest32, right: &Digest32) -> Digest32 {
    let mut s = hash_node32_state(left, right);
    keccak_p(&mut s, 12);
    let mut out = [0u8; DIGEST32_BYTES];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&s[i].to_le_bytes());
    }
    out
}

pub(crate) struct MerkleTree32 {
    nodes: Vec<Digest32>,
    leaves: usize,
}

impl MerkleTree32 {
    #[cfg(test)]
    pub(crate) fn from_leaves(count: usize, leaf: impl Fn(usize) -> Digest32 + Sync) -> Self {
        assert!(count.is_power_of_two() && count >= 1);
        let mut nodes = vec![[0u8; DIGEST32_BYTES]; 2 * count];
        par::for_each_chunk_mut(&mut nodes[count..], 256, |off, chunk| {
            for (k, d) in chunk.iter_mut().enumerate() {
                *d = leaf(off + k);
            }
        });
        Self::from_heap_nodes(nodes)
    }

    pub(crate) fn from_heap_nodes(mut nodes: Vec<Digest32>) -> Self {
        assert!(nodes.len() >= 2 && nodes.len().is_power_of_two());
        let count = nodes.len() / 2;
        let mut width = count;
        while width > 1 {
            let half = width / 2;
            let (upper, lower) = nodes.split_at_mut(width);
            let children = &lower[..width];
            let parents = &mut upper[half..width];
            par::for_each_chunk_mut(parents, 512, |off, chunk| {
                hash_nodes32_batch(&children[2 * off..2 * (off + chunk.len())], chunk);
            });
            width = half;
        }
        Self { nodes, leaves: count }
    }

    pub(crate) fn from_digests(leaves: Vec<Digest32>) -> Self {
        let count = leaves.len();
        assert!(count.is_power_of_two() && count >= 1);
        let mut nodes = vec![[0u8; DIGEST32_BYTES]; 2 * count];
        nodes[count..].copy_from_slice(&leaves);
        Self::from_heap_nodes(nodes)
    }

    #[inline]
    pub(crate) fn root(&self) -> Digest32 {
        self.nodes[1]
    }

    pub(crate) fn open(&self, indices: &[usize]) -> Vec<u8> {
        debug_assert!(indices.windows(2).all(|w| w[0] < w[1]));
        if self.leaves == 1 || indices.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::new();
        let mut level: Vec<usize> = indices.iter().map(|&i| self.leaves + i).collect();
        while level[0] > 1 {
            let mut next = Vec::with_capacity(level.len());
            let mut k = 0;
            while k < level.len() {
                let node = level[k];
                if k + 1 < level.len() && level[k + 1] == node ^ 1 {
                    k += 2;
                } else {
                    out.extend_from_slice(&self.nodes[node ^ 1]);
                    k += 1;
                }
                next.push(node / 2);
            }
            level = next;
        }
        out
    }
}

pub(crate) fn root_from_opening32(
    height: usize,
    leaves: &[(usize, Digest32)],
    siblings_bytes: &[u8],
) -> Option<Digest32> {
    if leaves.is_empty()
        || leaves.windows(2).any(|w| w[0].0 >= w[1].0)
        || !siblings_bytes.len().is_multiple_of(DIGEST32_BYTES)
    {
        return None;
    }
    if height == 0 {
        return (leaves.len() == 1 && leaves[0].0 == 0 && siblings_bytes.is_empty())
            .then_some(leaves[0].1);
    }
    if height >= usize::BITS as usize || leaves.last()?.0 >> height != 0 {
        return None;
    }
    let mut level: Vec<(usize, Digest32)> =
        leaves.iter().map(|&(i, d)| ((1usize << height) + i, d)).collect();
    let mut sib = siblings_bytes.chunks_exact(DIGEST32_BYTES);
    while level[0].0 > 1 {
        let mut next = Vec::with_capacity(level.len());
        let mut k = 0;
        while k < level.len() {
            let (node, digest) = level[k];
            let (left, right) = if k + 1 < level.len() && level[k + 1].0 == node ^ 1 {
                k += 2;
                (digest, level[k - 1].1)
            } else {
                k += 1;
                let s: Digest32 = sib.next()?.try_into().ok()?;
                if node & 1 == 0 { (digest, s) } else { (s, digest) }
            };
            next.push((node / 2, hash_node32(&left, &right)));
        }
        level = next;
    }
    sib.next().is_none().then_some(level[0].1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::keccak::turboshake256;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn batched_leaf_hashers_match_scalar() {
        let mut rng = SplitMix64::new(0x1EAF_BEEF);
        for tree in [0u64, 1, 7, 255] {
            for width in [1usize, 2, 3, 4, 8, 16, 17, 18, 32, 33] {
                for count in [1usize, 3, 8, 13, 16] {
                    let gfs: Vec<GF2_64> = (0..count * width).map(|_| GF2_64(rng.next_u64())).collect();
                    let want_gf: Vec<BinDigest> = (0..count)
                        .map(|j| hash_leaf_gf64(tree, j as u64, &gfs[j * width..(j + 1) * width]))
                        .collect();
                    assert_eq!(
                        hash_leaves_gf64_batch(tree, &gfs, width),
                        want_gf,
                        "gf64 tree={tree} w={width} n={count}"
                    );

                    let exts: Vec<BinExt> = (0..count * width)
                        .map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64()))))
                        .collect();
                    let want_ext: Vec<BinDigest> = (0..count)
                        .map(|j| hash_leaf_ext(tree, j as u64, &exts[j * width..(j + 1) * width]))
                        .collect();
                    assert_eq!(
                        hash_leaves_ext_batch(tree, &exts, width),
                        want_ext,
                        "ext tree={tree} w={width} n={count}"
                    );
                }
            }
        }
    }

    #[test]
    fn node_and_leaf_known_answers_match_turboshake256() {
        let left: BinDigest = core::array::from_fn(|i| (i as u8).wrapping_mul(17).wrapping_add(3));
        let right: BinDigest = core::array::from_fn(|i| (i as u8).wrapping_mul(29).wrapping_add(11));
        let (tree, level, index) = (5u64, 3u32, 42u64);

        let mut node_block = [0u8; 120];
        node_block[..48].copy_from_slice(&left);
        node_block[48..96].copy_from_slice(&right);
        node_block[96..104].copy_from_slice(&tree.to_le_bytes());
        node_block[104..112].copy_from_slice(&(level as u64).to_le_bytes());
        node_block[112..120].copy_from_slice(&index.to_le_bytes());
        let mut want_node = [0u8; BIN_DIGEST_BYTES];
        turboshake256(&node_block, DOMAIN_NODE, &mut want_node);
        assert_eq!(bin_hash_node(tree, level, index, &left, &right), want_node);
        assert_ne!(bin_hash_node(tree + 1, level, index, &left, &right), want_node);
        assert_ne!(bin_hash_node(tree, level + 1, index, &left, &right), want_node);
        assert_ne!(bin_hash_node(tree, level, index + 1, &left, &right), want_node);

        let payload: Vec<u8> = (0..73u8).map(|b| b ^ 0xA5).collect();
        let addr_word: u64 = (tree << 56) | index;
        let mut leaf_in = payload.clone();
        leaf_in.extend_from_slice(&addr_word.to_le_bytes());
        let mut want_leaf = [0u8; BIN_DIGEST_BYTES];
        turboshake256(&leaf_in, DOMAIN_LEAF, &mut want_leaf);
        assert_eq!(bin_hash_leaf(tree, index, &payload), want_leaf);
        assert_ne!(bin_hash_leaf(tree + 1, index, &payload), want_leaf);
        assert_ne!(bin_hash_leaf(tree, index + 1, &payload), want_leaf);
    }

    #[test]
    fn bin_merkle_tree_round_trips_and_refuses_relocated_subtree_or_wrong_tree() {
        // Height-0 single-leaf edge case.
        let leaf0 = bin_hash_leaf(2, 0, b"single");
        let one = BinMerkleTree::from_leaves(2, 1, |i| bin_hash_leaf(2, i as u64, b"single"));
        assert_eq!(one.tree(), 2);
        assert_eq!(one.root(), leaf0);
        assert_eq!(bin_root_from_opening(2, 0, &[(0, leaf0)], &[]), Some(one.root()));
        assert_eq!(bin_canopy_root(2, 0, &[leaf0]), Some(one.root()));
        // Wrong tree id on leaf fails even at height 0 because leaf binds `(tree << 56) | index`.
        assert_ne!(bin_hash_leaf(3, 0, b"single"), one.root());

        // Full 64-leaf tree (height 6): merged openings and canopy paths at every canopy depth `0..=6`.
        let tree_id = 4u64;
        let payloads: Vec<[u8; 16]> = (0u64..64)
            .map(|i| {
                let mut b = [0u8; 16];
                b[..8].copy_from_slice(&(i * 13 + 7).to_le_bytes());
                b[8..].copy_from_slice(&(i ^ 0x55AA).to_le_bytes());
                b
            })
            .collect();
        let leaves: Vec<BinDigest> = (0..64)
            .map(|i| bin_hash_leaf(tree_id, i as u64, &payloads[i]))
            .collect();
        let tree = BinMerkleTree::new(tree_id, leaves.clone());
        let tree_from = BinMerkleTree::from_leaves(tree_id, 64, |i| bin_hash_leaf(tree_id, i as u64, &payloads[i]));
        assert_eq!(tree.root(), tree_from.root());

        for set in [vec![0usize], vec![0, 1], vec![5], vec![3, 9, 10, 11, 40, 63], (0..64).collect()] {
            let sib = tree.open(&set);
            let opened: Vec<_> = set.iter().map(|&i| (i, leaves[i])).collect();
            assert_eq!(bin_root_from_opening(tree_id, 6, &opened, &sib), Some(tree.root()));
            assert_ne!(bin_root_from_opening(tree_id + 1, 6, &opened, &sib), Some(tree.root()));
        }

        for c in 0..=6usize {
            let canopy = tree.level(c);
            assert_eq!(canopy.len(), 1 << c);
            assert_eq!(bin_canopy_root(tree_id, 6, canopy), Some(tree.root()), "canopy c={c}");
            if c > 0 {
                assert_ne!(bin_canopy_root(tree_id + 1, 6, canopy), Some(tree.root()), "wrong tree canopy c={c}");
            }
            for idx in [0usize, 1, 17, 32, 63] {
                let path = tree.path(idx, c);
                assert_eq!(path.len(), 6 - c);
                let climbed = bin_climb_path(tree_id, idx, leaves[idx], &path);
                assert_eq!(climbed, canopy[idx >> (6 - c)], "climb c={c} idx={idx}");
            }
        }

        // Subtree relocation refusal (owner's tooth):
        // Construct a 4-leaf tree whose left subtree `[A, B]` and right subtree `[A, B]` have
        // identical payloads, OR present an internal node digest `H(L0, L1)` as a leaf of a height-1
        // opening (height-truncation / second-preimage-free grafting), AND relocate leaf 0's valid
        // subtree opening `[sibling_at_lvl0, sibling_at_lvl1]` to index 2 in a symmetric tree where
        // left and right subtrees carry identical payloads!
        let sym_payloads = [*b"payload_alpha_00", *b"payload_beta__01", *b"payload_alpha_00", *b"payload_beta__01"];

        // 1. Address-free control variant (lives ONLY in this test): accepts the relocated opening!
        {
            use dsig_field::keccak::hash_leaf_n;
            use dsig_field::merkle::{MerkleTree48, root_from_opening_n};
            let unaddr_leaves: Vec<BinDigest> = sym_payloads.iter().map(|p| hash_leaf_n(p)).collect();
            let unaddr_tree = MerkleTree48::new(unaddr_leaves.clone());
            let sib_for_0 = unaddr_tree.open(&[0]);
            // Forgery: take the exact opening and leaf digest generated for index 0 and present it at index 2!
            let forged_at_2 = root_from_opening_n(2, &[(2, unaddr_leaves[0])], &sib_for_0);
            assert_eq!(
                forged_at_2,
                Some(unaddr_tree.root()),
                "control tooth: without node/leaf addresses, index-0 subtree opening forges index 2"
            );
        }

        // 2. Addressed BinMerkleTree: refuses both `(2, leaf_0_digest)` AND `(2, rehashed_leaf_2)` with index-0 siblings!
        {
            let addr_leaves: Vec<BinDigest> = (0..4)
                .map(|i| bin_hash_leaf(0, i as u64, &sym_payloads[i]))
                .collect();
            let addr_tree = BinMerkleTree::new(0, addr_leaves.clone());
            let sib_for_0 = addr_tree.open(&[0]);
            // Even if the prover reuses index 0's leaf digest at index 2: refused at every level.
            assert_ne!(
                bin_root_from_opening(0, 2, &[(2, addr_leaves[0])], &sib_for_0),
                Some(addr_tree.root()),
                "addressed tree must refuse index-0 leaf+siblings relocated to index 2"
            );
            // Even if the prover hashes the payload at index 2 (`addr_leaves[2]`) and reuses index 0's siblings: refused!
            assert_ne!(
                bin_root_from_opening(0, 2, &[(2, addr_leaves[2])], &sib_for_0),
                Some(addr_tree.root()),
                "addressed tree must refuse index-0 siblings paired with index-2 leaf"
            );
            // Even if leaf addresses were omitted and two subtrees had identical leaf digests `D`,
            // level-1 nodes bind `(index = 0)` vs `(index = 1)`, refusing index-0 siblings at index 2!
            let same_leaf_digests = vec![addr_leaves[0]; 4];
            let uniform_digest_tree = BinMerkleTree::new(0, same_leaf_digests.clone());
            let uniform_sib0 = uniform_digest_tree.open(&[0]);
            assert_ne!(
                bin_root_from_opening(0, 2, &[(2, same_leaf_digests[0])], &uniform_sib0),
                Some(uniform_digest_tree.root()),
                "addressed internal nodes alone must refuse subtree relocation across indices"
            );
        }
    }
}
