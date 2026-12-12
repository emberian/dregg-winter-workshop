//! The binary proof system's digests, trees and leaf hashers, over [`dsig_field::merkle`] at
//! [`BIN_DIGEST_BYTES`].

/// The width in bytes of every digest of the binary proof system's Merkle trees: commitment
/// roots, siblings, inner roots, the hiding openings' `Standard128` trees, Twist's memory roots
/// (`notes/wire.md` 4.1, class B). Application digests (`Digest50`) and the prime-field systems
/// keep [`DIGEST_BYTES`].
pub const BIN_DIGEST_BYTES: usize = DIGEST_BYTES;
/// A digest of the binary proof system's Merkle trees.
pub type BinDigest = [u8; BIN_DIGEST_BYTES];
/// The binary proof system's Merkle tree.
pub type BinMerkleTree = dsig_field::merkle::MerkleTreeN<BIN_DIGEST_BYTES>;

/// The binary system's node hash, `TurboSHAKE256(l | r, DOMAIN_NODE)` at [`BIN_DIGEST_BYTES`].
#[inline]
pub fn bin_hash_node(left: &BinDigest, right: &BinDigest) -> BinDigest {
    dsig_field::keccak::hash_node_n(left, right)
}

/// The binary system's leaf hash of a byte string, `TurboSHAKE256(bytes, DOMAIN_LEAF)` at
/// [`BIN_DIGEST_BYTES`].
#[inline]
pub fn bin_hash_leaf(bytes: &[u8]) -> BinDigest {
    dsig_field::keccak::hash_leaf_n(bytes)
}

/// The leaf digests `leaf(0..count)` of a binary-system tree, in parallel
/// ([`dsig_field::merkle::hash_leaves_n`] at [`BIN_DIGEST_BYTES`]).
pub fn bin_hash_leaves(count: usize, leaf: impl Fn(usize) -> BinDigest + Sync) -> Vec<BinDigest> {
    dsig_field::merkle::hash_leaves_n(count, leaf)
}

/// The root a merged opening of the binary system's tree reconstructs
/// ([`dsig_field::merkle::root_from_opening_n`] at [`BIN_DIGEST_BYTES`]).
#[inline]
pub fn bin_root_from_opening(height: usize, leaves: &[(usize, BinDigest)], siblings: &[BinDigest]) -> Option<BinDigest> {
    dsig_field::merkle::root_from_opening_n(height, leaves, siblings)
}

/// The node above leaf `index` that `path` (its siblings from the leaf up) climbs to: at each
/// level the current node is the left child when the index bit is 0. A canopy-path opening
/// compares it with the canopy node at `index >> path.len()` (`notes/wire.md` 3.3).
pub fn bin_climb_path(index: usize, leaf: BinDigest, path: &[BinDigest]) -> BinDigest {
    let mut node = leaf;
    for (level, sibling) in path.iter().enumerate() {
        node = if (index >> level) & 1 == 0 { bin_hash_node(&node, sibling) } else { bin_hash_node(sibling, &node) };
    }
    node
}

use dsig_field::keccak::{
    DIGEST_BYTES, DIGEST32_BYTES, DOMAIN_LEAF, DOMAIN_NODE, Digest32, State,
    hash_nodes32_batch, keccak_p, keccak_p12_batch,
};
use dsig_field::merkle::hash_field_leaf_n;
use dsig_field::par;

use crate::ext::BinExt;
use crate::gf64::GF2_64;

#[inline]
pub fn hash_leaf_gf64(values: &[GF2_64]) -> BinDigest {
    hash_field_leaf_n(values)
}

#[inline]
pub fn hash_leaf_ext(values: &[BinExt]) -> BinDigest {
    hash_field_leaf_n(values)
}

/// The first [`BIN_DIGEST_BYTES`] bytes of a permuted state, little-endian by word: the digest a
/// leaf or node hash squeezes from one block.
#[inline(always)]
pub fn squeeze_bin_digest(s: &State, out: &mut BinDigest) {
    for (chunk, w) in out.chunks_mut(8).zip(s) {
        chunk.copy_from_slice(&w.to_le_bytes()[..chunk.len()]);
    }
}

/// Hash `values.len() / width` contiguous `GF2_64` fibers into 50-byte leaf digests using 8-way
/// SIMD `keccak_p12_batch` (bit-exact to [`hash_leaf_gf64`]).
pub fn hash_leaves_gf64_batch(values: &[GF2_64], width: usize) -> Vec<BinDigest> {
    assert!(width > 0 && values.len().is_multiple_of(width));
    let mut out = vec![[0u8; BIN_DIGEST_BYTES]; values.len() / width];
    hash_leaves_gf64_into(values, width, &mut out);
    out
}

/// [`hash_leaves_gf64_batch`] into `out` (one digest per fiber), such as the leaf half of a
/// [`BinMerkleTree::from_heap_nodes`] buffer.
pub fn hash_leaves_gf64_into(values: &[GF2_64], width: usize, out: &mut [BinDigest]) {
    const RATE_LANES: usize = 17;
    const BATCH: usize = 8;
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

/// Hash `values.len() / width` contiguous `BinExt` fibers into 50-byte leaf digests using 8-way
/// SIMD `keccak_p12_batch` (bit-exact to [`hash_leaf_ext`]).
pub fn hash_leaves_ext_batch(values: &[BinExt], width: usize) -> Vec<BinDigest> {
    assert!(width > 0 && values.len().is_multiple_of(width));
    let mut out = vec![[0u8; BIN_DIGEST_BYTES]; values.len() / width];
    hash_leaves_ext_into(values, width, &mut out);
    out
}

/// [`hash_leaves_ext_batch`] into `out` (one digest per fiber).
pub fn hash_leaves_ext_into(values: &[BinExt], width: usize, out: &mut [BinDigest]) {
    const RATE_LANES: usize = 17;
    const BATCH: usize = 8;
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

/// The Merkle tree over the `GF2_64` fibers of `width` words of `values`, its leaves hashed straight
/// into the tree's buffer.
pub fn tree_of_gf64_fibers(values: &[GF2_64], width: usize) -> BinMerkleTree {
    let count = values.len() / width;
    let mut nodes = vec![[0u8; BIN_DIGEST_BYTES]; 2 * count];
    hash_leaves_gf64_into(values, width, &mut nodes[count..]);
    dsig_field::traffic::stream(core::mem::size_of_val(values) + count * BIN_DIGEST_BYTES, 2 * count * BIN_DIGEST_BYTES);
    BinMerkleTree::from_heap_nodes(nodes)
}

/// [`tree_of_gf64_fibers`] for `BinExt` fibers.
pub fn tree_of_ext_fibers(values: &[BinExt], width: usize) -> BinMerkleTree {
    let count = values.len() / width;
    let mut nodes = vec![[0u8; BIN_DIGEST_BYTES]; 2 * count];
    hash_leaves_ext_into(values, width, &mut nodes[count..]);
    dsig_field::traffic::stream(core::mem::size_of_val(values) + count * BIN_DIGEST_BYTES, 2 * count * BIN_DIGEST_BYTES);
    BinMerkleTree::from_heap_nodes(nodes)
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
    use dsig_field::rng::SplitMix64;

    #[test]
    fn batched_leaf_hashers_match_scalar() {
        let mut rng = SplitMix64::new(0x1EAF_BEEF);
        for width in [1usize, 2, 4, 8, 17, 18] {
            for count in [1usize, 3, 8, 13, 16] {
                let gfs: Vec<GF2_64> = (0..count * width).map(|_| GF2_64(rng.next_u64())).collect();
                let want_gf: Vec<BinDigest> = (0..count)
                    .map(|j| hash_leaf_gf64(&gfs[j * width..(j + 1) * width]))
                    .collect();
                assert_eq!(hash_leaves_gf64_batch(&gfs, width), want_gf, "gf64 w={width} n={count}");

                let exts: Vec<BinExt> = (0..count * width)
                    .map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64()))))
                    .collect();
                let want_ext: Vec<BinDigest> = (0..count)
                    .map(|j| hash_leaf_ext(&exts[j * width..(j + 1) * width]))
                    .collect();
                assert_eq!(hash_leaves_ext_batch(&exts, width), want_ext, "ext w={width} n={count}");
            }
        }
    }
}
