//! WHIR's commitment hashes, as a [`WhirHash`] mode.
//!
//! * [`TurboShake400`] (the default everywhere a type parameter is left out): the shared
//!   [`dsig_field::merkle`] 50-byte (`400`-bit) `TurboSHAKE256` Merkle tree, leaves streamed
//!   straight into a stack [`Sponge`] with zero heap allocation per leaf. 400-bit digests give
//!   `>= 195` bits of `[CDHZ25]` QROM BHT collision security (`6380 t^3 / 2^400`) and `200` bits
//!   of Carolan–Majenz QIPM sponge collision security (`32 T^3 / 2^400`) at `t = 2^64`, while
//!   keeping two children (`100 B < 136 B` rate) inside a single 12-round Keccak permutation.
//! * [`Keccak256`]: Ethereum `KECCAK256` (24-round `Keccak-f[1600]`, `0x01` padding) with 32-byte
//!   digests, so an EVM verifier recomputes every leaf and node with the `KECCAK256` opcode over
//!   bytes it holds as they are. Field elements enter a leaf as 8-byte big-endian words (an `Ext5`
//!   is its five limbs in order), a node is `keccak256(left || right)`. Trees have the fixed height
//!   the schedule gives, so a leaf can never stand in for a node. Collision resistance is that of
//!   Keccak-256: `2^128` classical (birthday), `~2^85` quantum (BHT); the RBR and QROM figures of
//!   [`crate::schedule`] assume 400-bit digests and do not cover this mode's hash term.

use std::fmt::Debug;

pub use dsig_field::keccak::{DIGEST_BYTES, Digest};
pub use dsig_field::merkle::{MerkleTree, hash_leaves, root_from_opening};

use dsig_field::keccak::{DOMAIN_LEAF, Sponge, keccak256};
use dsig_field::merkle::hash_field_leaf;
use dsig_field::{Ext5, Fp, par};

/// How a WHIR commitment hashes its leaves and nodes, and how its digests travel.
pub trait WhirHash: Copy + Clone + Debug + Default + PartialEq + Eq + Send + Sync + 'static {
    type Digest: Copy + Eq + Debug + Send + Sync + AsRef<[u8]> + 'static;
    type Tree: Clone + Send + Sync;
    /// Bytes of a digest on the wire.
    const DIGEST_BYTES: usize;
    /// Appended to the parameter descriptor the transcript absorbs; empty for the default mode, so
    /// its descriptors (and therefore its transcripts) are exactly those before modes existed.
    const DESCRIPTOR_TAG: &'static [u8];
    /// Whether the last round's openings omit one value per leaf that the verifier recovers from
    /// the final polynomial ([`crate::domain::recover_folded_leaf`], one `Ext5` inversion per
    /// leaf). Without it the leaf is sent whole and its fold is checked against the final
    /// polynomial, as in a single-round schedule.
    const COMPRESSED_FINAL_LEAVES: bool;

    /// The digest of `bytes`, which hold exactly [`Self::DIGEST_BYTES`].
    fn digest_from(bytes: &[u8]) -> Self::Digest;
    /// An all-zero digest (a buffer filler, never a valid root claim).
    fn zero() -> Self::Digest;
    /// The initial-round leaf `(tree_nonce | salt | values | mask)` (nonce, salt and mask present in
    /// zero-knowledge mode).
    fn leaf0(nonce: Option<&[u8; 32]>, salt: Option<&[u8; 32]>, values: &[Fp], mask: Option<Ext5>) -> Self::Digest;
    /// A later-round leaf over `count` values `elem(0..count)`.
    fn leaf_ext_iter(count: usize, elem: impl Fn(usize) -> Ext5) -> Self::Digest;
    /// A later-round leaf.
    fn leaf_ext(values: &[Ext5]) -> Self::Digest {
        Self::leaf_ext_iter(values.len(), |i| values[i])
    }
    /// The tree over `leaf_digests` (a power of two of them).
    fn tree(leaf_digests: Vec<Self::Digest>) -> Self::Tree;
    /// The tree over a heap-ordered `2 L` buffer whose upper half holds the `L` leaf digests.
    fn tree_from_heap_nodes(nodes: Vec<Self::Digest>) -> Self::Tree;
    fn root(tree: &Self::Tree) -> Self::Digest;
    /// The deduplicated multi-opening of sorted, strictly increasing `indices`.
    fn open(tree: &Self::Tree, indices: &[usize]) -> Vec<Self::Digest>;
    /// The root a multi-opening reproduces, `None` when it is malformed.
    fn root_from_opening(height: usize, leaves: &[(usize, Self::Digest)], siblings: &[Self::Digest]) -> Option<Self::Digest>;
}

/// The default mode: 50-byte `TurboSHAKE256` trees ([`dsig_field::merkle`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct TurboShake400;

/// Ethereum `KECCAK256` trees with 32-byte digests (see the module docs).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Keccak256;

impl WhirHash for TurboShake400 {
    type Digest = Digest;
    type Tree = MerkleTree;
    const DIGEST_BYTES: usize = DIGEST_BYTES;
    const DESCRIPTOR_TAG: &'static [u8] = b"";
    const COMPRESSED_FINAL_LEAVES: bool = true;

    fn digest_from(bytes: &[u8]) -> Digest {
        bytes.try_into().expect("a 50-byte digest")
    }
    fn zero() -> Digest {
        [0u8; DIGEST_BYTES]
    }
    fn leaf0(nonce: Option<&[u8; 32]>, salt: Option<&[u8; 32]>, values: &[Fp], mask: Option<Ext5>) -> Digest {
        hash_leaf0(nonce, salt, values, mask)
    }
    fn leaf_ext_iter(count: usize, elem: impl Fn(usize) -> Ext5) -> Digest {
        hash_leaf_ext_iter(count, elem)
    }
    fn leaf_ext(values: &[Ext5]) -> Digest {
        hash_leaf_ext(values)
    }
    fn tree(leaf_digests: Vec<Digest>) -> MerkleTree {
        MerkleTree::new(leaf_digests)
    }
    fn tree_from_heap_nodes(nodes: Vec<Digest>) -> MerkleTree {
        MerkleTree::from_heap_nodes(nodes)
    }
    fn root(tree: &MerkleTree) -> Digest {
        tree.root()
    }
    fn open(tree: &MerkleTree, indices: &[usize]) -> Vec<Digest> {
        tree.open(indices)
    }
    fn root_from_opening(height: usize, leaves: &[(usize, Digest)], siblings: &[Digest]) -> Option<Digest> {
        root_from_opening(height, leaves, siblings)
    }
}

/// The initial-round leaf `hash_leaf(tree_nonce | salt | values | mask)` (nonce, salt and mask
/// present in zero-knowledge mode), 50-byte (`400`-bit) digest, zero heap allocations.
pub fn hash_leaf0(
    nonce: Option<&[u8; 32]>,
    salt: Option<&[u8; 32]>,
    values: &[Fp],
    mask: Option<Ext5>,
) -> Digest {
    let mut sponge = Sponge::new(12);
    if let Some(n) = nonce {
        sponge.absorb(n);
    }
    if let Some(s) = salt {
        sponge.absorb(s);
    }
    for v in values {
        sponge.absorb(&v.to_bytes());
    }
    if let Some(m) = mask {
        sponge.absorb(&m.to_bytes());
    }
    let mut out = [0u8; DIGEST_BYTES];
    sponge.finalize_into(DOMAIN_LEAF, &mut out);
    out
}

/// A later-round leaf `hash_leaf(values)`, 50-byte (`400`-bit) digest, zero heap allocations.
#[inline]
pub fn hash_leaf_ext(values: &[Ext5]) -> Digest {
    hash_field_leaf(values)
}

/// Hash `count` `Ext5` elements produced by `elem(x)` directly into a 50-byte (`400`-bit) leaf
/// digest without collecting into a temporary `Vec<Ext5>`.
#[inline]
pub fn hash_leaf_ext_iter(count: usize, elem: impl Fn(usize) -> Ext5) -> Digest {
    let mut sponge = Sponge::new(12);
    for x in 0..count {
        sponge.absorb(&elem(x).to_bytes());
    }
    let mut out = [0u8; DIGEST_BYTES];
    sponge.finalize_into(DOMAIN_LEAF, &mut out);
    out
}

/// A 32-byte Keccak-256 digest.
pub type Digest32 = [u8; 32];

/// `x` as an 8-byte big-endian word.
#[inline]
pub fn fp_be(x: Fp) -> [u8; 8] {
    x.value().to_be_bytes()
}

/// The five limbs of `x` as 8-byte big-endian words (40 bytes).
#[inline]
pub fn ext5_be(x: Ext5) -> [u8; 40] {
    let mut out = [0u8; 40];
    for (o, l) in out.chunks_exact_mut(8).zip(x.0) {
        o.copy_from_slice(&fp_be(l));
    }
    out
}

/// `keccak256(left || right)`.
#[inline]
pub fn keccak_node(left: &Digest32, right: &Digest32) -> Digest32 {
    let mut buf = [0u8; 64];
    buf[..32].copy_from_slice(left);
    buf[32..].copy_from_slice(right);
    keccak256(&buf)
}

/// Heap-ordered Keccak-256 Merkle tree (`nodes[1]` the root, children of `i` at `2i, 2i + 1`),
/// opened with the same level-by-level, left-to-right sibling order as [`MerkleTree::open`].
#[derive(Clone)]
pub struct KeccakTree {
    nodes: Vec<Digest32>,
    leaves: usize,
}

impl KeccakTree {
    fn build(mut nodes: Vec<Digest32>) -> Self {
        let leaves = nodes.len() / 2;
        assert!(leaves.is_power_of_two(), "a power of two of leaves");
        let mut width = leaves;
        while width > 1 {
            let half = width / 2;
            let (upper, lower) = nodes.split_at_mut(width);
            let children = &lower[..width];
            par::for_each_chunk_mut(&mut upper[half..width], 512, |off, chunk| {
                for (k, parent) in chunk.iter_mut().enumerate() {
                    let j = off + k;
                    *parent = keccak_node(&children[2 * j], &children[2 * j + 1]);
                }
            });
            width = half;
        }
        Self { nodes, leaves }
    }

    pub fn root(&self) -> Digest32 {
        self.nodes[1]
    }

    pub fn open(&self, indices: &[usize]) -> Vec<Digest32> {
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

/// The root of a Keccak-256 tree of height `height` from sorted, strictly increasing
/// `(index, leaf digest)` pairs and the siblings [`KeccakTree::open`] gives; `None` on unsorted or
/// out-of-range indices and on missing or surplus siblings.
pub fn keccak_root_from_opening(height: usize, leaves: &[(usize, Digest32)], siblings: &[Digest32]) -> Option<Digest32> {
    if leaves.is_empty() || leaves.windows(2).any(|w| w[0].0 >= w[1].0) {
        return None;
    }
    if height == 0 {
        return (leaves.len() == 1 && leaves[0].0 == 0 && siblings.is_empty()).then_some(leaves[0].1);
    }
    if height >= usize::BITS as usize || leaves.last()?.0 >> height != 0 {
        return None;
    }
    let mut level: Vec<(usize, Digest32)> = leaves.iter().map(|&(i, d)| ((1 << height) + i, d)).collect();
    let mut sib = siblings.iter();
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
                let s = *sib.next()?;
                if node & 1 == 0 { (digest, s) } else { (s, digest) }
            };
            next.push((node / 2, keccak_node(&left, &right)));
        }
        level = next;
    }
    sib.next().is_none().then_some(level[0].1)
}

impl WhirHash for Keccak256 {
    type Digest = Digest32;
    type Tree = KeccakTree;
    const DIGEST_BYTES: usize = 32;
    const DESCRIPTOR_TAG: &'static [u8] = b"whir/hash/keccak256-be";
    const COMPRESSED_FINAL_LEAVES: bool = false;

    fn digest_from(bytes: &[u8]) -> Digest32 {
        bytes.try_into().expect("a 32-byte digest")
    }
    fn zero() -> Digest32 {
        [0u8; 32]
    }
    fn leaf0(nonce: Option<&[u8; 32]>, salt: Option<&[u8; 32]>, values: &[Fp], mask: Option<Ext5>) -> Digest32 {
        let mut h = dsig_field::keccak::Keccak256::new();
        if let Some(n) = nonce {
            h.update(n);
        }
        if let Some(s) = salt {
            h.update(s);
        }
        for v in values {
            h.update(&fp_be(*v));
        }
        if let Some(m) = mask {
            h.update(&ext5_be(m));
        }
        h.finalize()
    }
    fn leaf_ext_iter(count: usize, elem: impl Fn(usize) -> Ext5) -> Digest32 {
        let mut h = dsig_field::keccak::Keccak256::new();
        for x in 0..count {
            h.update(&ext5_be(elem(x)));
        }
        h.finalize()
    }
    fn tree(leaf_digests: Vec<Digest32>) -> KeccakTree {
        let leaves = leaf_digests.len();
        let mut nodes = vec![[0u8; 32]; 2 * leaves];
        nodes[leaves..].copy_from_slice(&leaf_digests);
        KeccakTree::build(nodes)
    }
    fn tree_from_heap_nodes(nodes: Vec<Digest32>) -> KeccakTree {
        KeccakTree::build(nodes)
    }
    fn root(tree: &KeccakTree) -> Digest32 {
        tree.root()
    }
    fn open(tree: &KeccakTree, indices: &[usize]) -> Vec<Digest32> {
        tree.open(indices)
    }
    fn root_from_opening(height: usize, leaves: &[(usize, Digest32)], siblings: &[Digest32]) -> Option<Digest32> {
        keccak_root_from_opening(height, leaves, siblings)
    }
}

/// Leaf digests of `count` leaves `leaf(j)`, in parallel.
pub fn hash_leaves_with<H: WhirHash>(count: usize, leaf: impl Fn(usize) -> H::Digest + Sync) -> Vec<H::Digest> {
    let mut out = vec![H::zero(); count];
    par::for_each_chunk_mut(&mut out, 256, |off, chunk| {
        for (k, d) in chunk.iter_mut().enumerate() {
            *d = leaf(off + k);
        }
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keccak_tree_openings_round_trip_and_reject_tampering() {
        let leaves: Vec<Digest32> = (0..64u64).map(|i| keccak256(&i.to_be_bytes())).collect();
        let tree = <Keccak256 as WhirHash>::tree(leaves.clone());
        for idx in [vec![0usize], vec![3, 4, 5, 63], vec![1, 2, 40, 41, 42, 60]] {
            let sib = tree.open(&idx);
            let opened: Vec<(usize, Digest32)> = idx.iter().map(|&i| (i, leaves[i])).collect();
            assert_eq!(keccak_root_from_opening(6, &opened, &sib), Some(tree.root()));
            let mut bad = sib.clone();
            bad[0][7] ^= 1;
            assert_ne!(keccak_root_from_opening(6, &opened, &bad), Some(tree.root()));
            let mut extra = sib.clone();
            extra.push([0; 32]);
            assert_eq!(keccak_root_from_opening(6, &opened, &extra), None);
            assert_eq!(keccak_root_from_opening(6, &opened, &sib[..sib.len() - 1]), None);
        }
    }

    #[test]
    fn keccak_leaves_are_big_endian_limbs() {
        let x = Ext5([Fp::new(1), Fp::new(2), Fp::new(3), Fp::new(4), Fp::new(5)]);
        let mut bytes = Vec::new();
        for l in 1u64..=5 {
            bytes.extend_from_slice(&l.to_be_bytes());
        }
        assert_eq!(<Keccak256 as WhirHash>::leaf_ext(&[x]), keccak256(&bytes));
        assert_eq!(<Keccak256 as WhirHash>::leaf0(None, None, &[Fp::new(7)], None), keccak256(&7u64.to_be_bytes()));
    }
}
