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

use dsig_field::keccak::{DOMAIN_LEAF, RATE, Sponge, keccak256, keccak256_padded_batch};
use dsig_field::merkle::{hash_field_leaf, octopus_open, octopus_root_from_opening};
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
    /// The digest of a node from its two children's.
    fn node(left: &Self::Digest, right: &Self::Digest) -> Self::Digest;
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
    fn node(left: &Digest, right: &Digest) -> Digest {
        dsig_field::keccak::hash_node(left, right)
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

/// Each parent hashes one 64-byte message with legacy Keccak padding.
/// The last few levels can have fewer parents than a vector batch.
fn keccak_parents(children: &[Digest32], parents: &mut [Digest32]) {
    debug_assert_eq!(children.len(), 2 * parents.len());
    let mut blocks = [[0u8; RATE]; 8];
    for (pairs, dst) in children.chunks(16).zip(parents.chunks_mut(8)) {
        if dst.len() == 1 {
            dst[0] = keccak_node(&pairs[0], &pairs[1]);
            continue;
        }
        for (block, pair) in blocks.iter_mut().zip(pairs.chunks_exact(2)) {
            block[..64].copy_from_slice(pair.as_flattened());
            block[64] = 1;
            block[RATE - 1] = 0x80;
        }
        let hashes = keccak256_padded_batch(blocks[..dst.len()].as_flattened(), RATE);
        for (digest, words) in dst.iter_mut().zip(hashes) {
            for (bytes, word) in digest.as_chunks_mut::<8>().0.iter_mut().zip(words) {
                *bytes = word.to_le_bytes();
            }
        }
    }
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
                keccak_parents(&children[2 * off..2 * (off + chunk.len())], chunk);
            });
            width = half;
        }
        Self { nodes, leaves }
    }

    pub fn root(&self) -> Digest32 {
        self.nodes[1]
    }

    pub fn open(&self, indices: &[usize]) -> Vec<Digest32> {
        octopus_open(self.leaves, &self.nodes, indices)
    }
}

/// The root of a Keccak-256 tree of height `height` from sorted, strictly increasing
/// `(index, leaf digest)` pairs and the siblings [`KeccakTree::open`] gives; `None` on unsorted or
/// out-of-range indices and on missing or surplus siblings.
pub fn keccak_root_from_opening(height: usize, leaves: &[(usize, Digest32)], siblings: &[Digest32]) -> Option<Digest32> {
    octopus_root_from_opening(height, leaves, siblings, |_, _, left, right| keccak_node(left, right))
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
    fn node(left: &Digest32, right: &Digest32) -> Digest32 {
        keccak_node(left, right)
    }
}

/// Leaf digests of `count` leaves `leaf(j)`, in parallel.
pub fn hash_leaves_with<H: WhirHash>(count: usize, leaf: impl Fn(usize) -> H::Digest + Sync) -> Vec<H::Digest> {
    let mut out = vec![H::zero(); count];
    fill_leaves::<H>(&mut out, leaf);
    out
}

/// Hash straight into the leaf half of the final heap, in leaf-index order.
pub(crate) fn tree_from_leaves_with<H: WhirHash>(count: usize, leaf: impl Fn(usize) -> H::Digest + Sync) -> H::Tree {
    assert!(count.is_power_of_two());
    let mut nodes = vec![H::zero(); 2 * count];
    fill_leaves::<H>(&mut nodes[count..], leaf);
    H::tree_from_heap_nodes(nodes)
}

fn fill_leaves<H: WhirHash>(out: &mut [H::Digest], leaf: impl Fn(usize) -> H::Digest + Sync) {
    par::for_each_chunk_mut(out, 256, |off, chunk| {
        for (k, d) in chunk.iter_mut().enumerate() {
            *d = leaf(off + k);
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_heap_matches_scalar_parents_and_openings() {
        fn check<H: WhirHash>(n: usize) {
            let leaf = |i| H::leaf0(None, None, &[Fp::new(i as u64)], None);
            let tree = tree_from_leaves_with::<H>(n, leaf);
            let leaves = hash_leaves_with::<H>(n, leaf);
            let mut reference = leaves.clone();
            while reference.len() > 1 {
                reference = reference.chunks_exact(2).map(|p| H::node(&p[0], &p[1])).collect();
            }
            assert_eq!(H::root(&tree), reference[0]);
            let idx: Vec<_> = (0..n).step_by(3).collect();
            assert_eq!(H::open(&tree, &idx), H::open(&H::tree(leaves), &idx));
        }
        for n in [1, 2, 4, 8, 16, 32, 2048] {
            check::<TurboShake400>(n);
            check::<Keccak256>(n);
        }
    }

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
