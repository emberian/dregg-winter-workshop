//! Binary Merkle trees over `N`-byte `TurboSHAKE256` digests with Steiner/Octopus-deduplicated
//! multi-openings: one implementation generic in the digest width, used at 50 bytes
//! ([`MerkleTree`], [`root_from_opening`]: the prime-field systems and application trees) and at
//! 48 ([`MerkleTree48`]: the binary proof system's word format, `notes/wire.md` 3.1).
//!
//! Nodes are stored heap-ordered (`nodes[1]` is the root, the children of `i` are `2i, 2i + 1`,
//! leaf `j` is `nodes[L + j]`). A multi-opening for a sorted, strictly increasing index set
//! carries, level by level from the leaves up and left to right within a level, only the siblings
//! the verifier cannot recompute from an already-opened partner.

#[cfg(feature = "alloc")]
use alloc::vec;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;
use crate::field::Field;
use crate::keccak::{
    DIGEST_BYTES, DIGEST32_BYTES, DIGEST48_BYTES, DOMAIN_LEAF, DOMAIN_SALTED_LEAF, Digest, Digest32, Sponge,
    hash_node_n, hash_nodes_batch_n, hash_salted_node, hash_salted_nodes_batch,
};
use crate::par;

/// Hash a slice of field elements into an `N`-byte leaf digest (`TurboSHAKE256(bytes, DOMAIN_LEAF,
/// N)`) directly on the stack with zero heap allocation. A shorter leaf digest is a prefix of a
/// longer one.
pub fn hash_field_leaf_n<const N: usize, F: Field>(values: &[F]) -> [u8; N] {
    let mut sponge = Sponge::new(12);
    for v in values {
        v.absorb_bytes(&mut sponge);
    }
    let mut out = [0u8; N];
    sponge.finalize_into(DOMAIN_LEAF, &mut out);
    out
}

/// Hash a slice of field elements into a 50-byte leaf digest (`TurboSHAKE256(bytes, DOMAIN_LEAF)`)
/// directly on the stack with zero heap allocation.
pub fn hash_field_leaf<F: Field>(values: &[F]) -> Digest {
    hash_field_leaf_n::<DIGEST_BYTES, F>(values)
}

/// Compute `count` `N`-byte leaf digests in parallel via `leaf(j)`.
pub fn hash_leaves_n<const N: usize>(count: usize, leaf: impl Fn(usize) -> [u8; N] + Sync) -> Vec<[u8; N]> {
    let mut out = vec![[0u8; N]; count];
    par::for_each_chunk_mut(&mut out, 256, |off, chunk| {
        for (k, d) in chunk.iter_mut().enumerate() {
            *d = leaf(off + k);
        }
    });
    out
}

/// Compute `count` leaf digests in parallel via `leaf(j)`.
pub fn hash_leaves(count: usize, leaf: impl Fn(usize) -> Digest + Sync) -> Vec<Digest> {
    hash_leaves_n::<DIGEST_BYTES>(count, leaf)
}

/// Heap-ordered `TurboSHAKE256` Merkle tree over `N`-byte digests.
#[derive(Clone)]
pub struct MerkleTreeN<const N: usize> {
    nodes: Vec<[u8; N]>,
    leaves: usize,
}

/// The 50-byte tree.
pub type MerkleTree = MerkleTreeN<DIGEST_BYTES>;

/// The 48-byte tree of the binary proof system's word format.
pub type MerkleTree48 = MerkleTreeN<DIGEST48_BYTES>;

impl<const N: usize> MerkleTreeN<N> {
    fn build_internal(mut nodes: Vec<[u8; N]>, leaves: usize) -> Self {
        debug_assert_eq!(nodes.len(), 2 * leaves);
        let mut width = leaves;
        while width > 1 {
            let half = width / 2;
            let (upper, lower) = nodes.split_at_mut(width);
            let children = &lower[..width];
            let parents = &mut upper[half..width];
            par::for_each_chunk_mut(parents, 512, |off, chunk| {
                hash_nodes_batch_n(&children[2 * off..2 * (off + chunk.len())], chunk);
            });
            width = half;
        }
        Self { nodes, leaves }
    }

    /// Build a Merkle tree from `leaf_digests` (`leaf_digests.len()` must be a power of two).
    pub fn new(leaf_digests: Vec<[u8; N]>) -> Self {
        let leaves = leaf_digests.len();
        assert!(leaves.is_power_of_two() && leaves >= 1);
        let mut nodes = vec![[0u8; N]; 2 * leaves];
        nodes[leaves..].copy_from_slice(&leaf_digests);
        Self::build_internal(nodes, leaves)
    }

    /// Build a Merkle tree from an already heap-allocated `2 * leaves` buffer whose second half
    /// (`nodes[leaves..]`) holds the leaf digests. Zero extra copies or allocations.
    pub fn from_heap_nodes(nodes: Vec<[u8; N]>) -> Self {
        assert!(nodes.len() >= 2 && nodes.len().is_power_of_two());
        let leaves = nodes.len() / 2;
        Self::build_internal(nodes, leaves)
    }

    /// Build a Merkle tree over `count` leaves hashed in parallel directly into the tree buffer.
    pub fn from_leaves(count: usize, leaf: impl Fn(usize) -> [u8; N] + Sync) -> Self {
        assert!(count.is_power_of_two() && count >= 1);
        let mut nodes = vec![[0u8; N]; 2 * count];
        par::for_each_chunk_mut(&mut nodes[count..], 256, |off, chunk| {
            for (k, d) in chunk.iter_mut().enumerate() {
                *d = leaf(off + k);
            }
        });
        Self::build_internal(nodes, count)
    }

    #[inline]
    pub fn root(&self) -> [u8; N] {
        self.nodes[1]
    }

    #[inline]
    pub fn num_leaves(&self) -> usize {
        self.leaves
    }

    /// The `2^min(depth, log2 leaves)` nodes `depth` levels below the root, left to right (the
    /// tree's canopy at that depth).
    pub fn level(&self, depth: usize) -> &[[u8; N]] {
        let depth = depth.min(self.leaves.trailing_zeros() as usize);
        &self.nodes[1 << depth..2 << depth]
    }

    /// The siblings of leaf `index` from the leaf up, stopping `depth` levels below the root: the
    /// path of a canopy-path opening (`notes/wire.md` 3.3), `log2 leaves - depth` digests.
    pub fn path(&self, index: usize, depth: usize) -> Vec<[u8; N]> {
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
    pub fn open(&self, indices: &[usize]) -> Vec<[u8; N]> {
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

/// Recompute the root of a tree over `N`-byte digests from sorted, strictly increasing
/// `(index, leaf_digest)` pairs and deduplicated siblings; returns `None` on unsorted indices,
/// out-of-range indices, or under/over-supplied siblings.
pub fn root_from_opening_n<const N: usize>(
    height: usize,
    leaves: &[(usize, [u8; N])],
    siblings: &[[u8; N]],
) -> Option<[u8; N]> {
    if leaves.is_empty() || leaves.windows(2).any(|w| w[0].0 >= w[1].0) {
        return None;
    }
    if height == 0 {
        return (leaves.len() == 1 && leaves[0].0 == 0 && siblings.is_empty()).then_some(leaves[0].1);
    }
    if height >= usize::BITS as usize || leaves.last()?.0 >> height != 0 {
        return None;
    }
    let mut level: Vec<(usize, [u8; N])> = leaves.iter().map(|&(i, d)| ((1 << height) + i, d)).collect();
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
            next.push((node / 2, hash_node_n(&left, &right)));
        }
        level = next;
    }
    sib.next().is_none().then_some(level[0].1)
}

/// [`root_from_opening_n`] over 50-byte digests.
pub fn root_from_opening(height: usize, leaves: &[(usize, Digest)], siblings: &[Digest]) -> Option<Digest> {
    root_from_opening_n::<DIGEST_BYTES>(height, leaves, siblings)
}

/// Hash a slice of field elements into a tree-salted, index-tweaked 32-byte leaf digest
/// (`TurboSHAKE256(tree_salt || leaf_idx_le || bytes, DOMAIN_SALTED_LEAF, 32)`).
pub fn hash_salted_field_leaf<F: Field>(tree_salt: &[u8; 32], leaf_idx: u64, values: &[F]) -> Digest32 {
    let mut sponge = Sponge::new(12);
    sponge.absorb(tree_salt);
    sponge.absorb(&leaf_idx.to_le_bytes());
    for v in values {
        v.absorb_bytes(&mut sponge);
    }
    let mut out = [0u8; DIGEST32_BYTES];
    sponge.finalize_into(DOMAIN_SALTED_LEAF, &mut out);
    out
}

/// Compute `count` 32-byte leaf digests in parallel via `leaf(j)`.
pub fn hash_leaves32(count: usize, leaf: impl Fn(usize) -> Digest32 + Sync) -> Vec<Digest32> {
    let mut out = vec![[0u8; DIGEST32_BYTES]; count];
    par::for_each_chunk_mut(&mut out, 256, |off, chunk| {
        for (k, d) in chunk.iter_mut().enumerate() {
            *d = leaf(off + k);
        }
    });
    out
}

/// Heap-ordered 32-byte tree-salted, index-tweaked `TurboSHAKE256` Merkle tree.
///
/// Every internal node `p` hashes `tree_salt || (p as u64).to_le_bytes() || left || right`
/// under [`DOMAIN_SALTED_NODE`] in a single 12-round permutation (`104 < 136` bytes), cutting
/// Merkle heap RAM and proof sibling bytes by 36% relative to 50-byte digests while domain-separating
/// every tree and node index against multi-target and cross-node attacks.
pub struct SaltedMerkleTree {
    salt: [u8; 32],
    nodes: Vec<Digest32>,
    leaves: usize,
}

impl SaltedMerkleTree {
    fn build_internal(salt: [u8; 32], mut nodes: Vec<Digest32>, leaves: usize) -> Self {
        debug_assert_eq!(nodes.len(), 2 * leaves);
        let mut width = leaves;
        while width > 1 {
            let half = width / 2;
            let (upper, lower) = nodes.split_at_mut(width);
            let children = &lower[..width];
            let parents = &mut upper[half..width];
            par::for_each_chunk_mut(parents, 512, |off, chunk| {
                let first_idx = (half + off) as u64;
                hash_salted_nodes_batch(&salt, first_idx, &children[2 * off..2 * (off + chunk.len())], chunk);
            });
            width = half;
        }
        Self { salt, nodes, leaves }
    }

    /// Build a salted Merkle tree from `leaf_digests` (`leaf_digests.len()` must be a power of two).
    pub fn new(salt: [u8; 32], leaf_digests: Vec<Digest32>) -> Self {
        let leaves = leaf_digests.len();
        assert!(leaves.is_power_of_two() && leaves >= 1);
        let mut nodes = vec![[0u8; DIGEST32_BYTES]; 2 * leaves];
        nodes[leaves..].copy_from_slice(&leaf_digests);
        Self::build_internal(salt, nodes, leaves)
    }

    /// Build a salted Merkle tree from an already heap-allocated `2 * leaves` buffer whose second
    /// half (`nodes[leaves..]`) holds the leaf digests. Zero extra copies or allocations.
    pub fn from_heap_nodes(salt: [u8; 32], nodes: Vec<Digest32>) -> Self {
        assert!(nodes.len() >= 2 && nodes.len().is_power_of_two());
        let leaves = nodes.len() / 2;
        Self::build_internal(salt, nodes, leaves)
    }

    /// Build a salted Merkle tree over `count` leaves hashed in parallel directly into the tree buffer.
    pub fn from_leaves(salt: [u8; 32], count: usize, leaf: impl Fn(usize) -> Digest32 + Sync) -> Self {
        assert!(count.is_power_of_two() && count >= 1);
        let mut nodes = vec![[0u8; DIGEST32_BYTES]; 2 * count];
        par::for_each_chunk_mut(&mut nodes[count..], 256, |off, chunk| {
            for (k, d) in chunk.iter_mut().enumerate() {
                *d = leaf(off + k);
            }
        });
        Self::build_internal(salt, nodes, count)
    }

    #[inline]
    pub fn root(&self) -> Digest32 {
        self.nodes[1]
    }

    #[inline]
    pub fn salt(&self) -> [u8; 32] {
        self.salt
    }

    #[inline]
    pub fn num_leaves(&self) -> usize {
        self.leaves
    }

    /// Minimal Steiner/Octopus-deduplicated sibling frontier for sorted, strictly increasing `indices`.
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

/// Recompute the 32-byte salted Merkle root from sorted, strictly increasing `(index, leaf_digest)`
/// pairs and deduplicated siblings; returns `None` on unsorted/out-of-range indices or
/// under/over-supplied siblings.
pub fn salted_root_from_opening(
    salt: &[u8; 32],
    height: usize,
    leaves: &[(usize, Digest32)],
    siblings: &[Digest32],
) -> Option<Digest32> {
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
            let parent = node / 2;
            next.push((parent, hash_salted_node(salt, parent as u64, &left, &right)));
        }
        level = next;
    }
    sib.next().is_none().then_some(level[0].1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::{Digest48, hash_leaf, hash_leaf_n, hash_node};

    #[test]
    fn multi_opening_round_trips_and_rejects_tampering() {
        for height in [usize::BITS as usize, usize::MAX] {
            assert!(root_from_opening(height, &[(0, [0; 50])], &[]).is_none());
            assert!(salted_root_from_opening(&[0; 32], height, &[(0, [0; 32])], &[]).is_none());
        }
        let one = MerkleTree::from_leaves(1, |_| hash_leaf(b"single"));
        assert!(one.open(&[0]).is_empty());
        assert_eq!(root_from_opening(0, &[(0, hash_leaf(b"single"))], &[]), Some(one.root()));
        assert_eq!(root_from_opening(0, &[(1, hash_leaf(b"single"))], &[]), None);

        let leaves: Vec<Digest> = (0u32..64).map(|i| hash_leaf(&i.to_le_bytes())).collect();
        let tree = MerkleTree::new(leaves.clone());
        let mut expect = leaves.clone();
        while expect.len() > 1 {
            expect = expect.chunks(2).map(|c| hash_node(&c[0], &c[1])).collect();
        }
        assert_eq!(tree.root(), expect[0]);

        for set in [vec![0usize], vec![0, 1], vec![3, 9, 10, 11, 40, 63], (0..64).collect()] {
            let sib = tree.open(&set);
            let opened: Vec<_> = set.iter().map(|&i| (i, leaves[i])).collect();
            assert_eq!(root_from_opening(6, &opened, &sib), Some(tree.root()));
            if set.len() == 64 {
                assert!(sib.is_empty());
            }
            let mut more = sib.clone();
            more.push([0; 50]);
            assert_eq!(root_from_opening(6, &opened, &more), None);
            if !sib.is_empty() {
                assert_eq!(root_from_opening(6, &opened, &sib[1..]), None);
                let mut bad = sib.clone();
                bad[0][7] ^= 1;
                assert_ne!(root_from_opening(6, &opened, &bad), Some(tree.root()));
            }
        }
        assert_eq!(tree.open(&[5]).len(), 6);
    }

    #[test]
    fn salted_merkle_tree_round_trips_and_rejects_salt_index_or_sibling_tampering() {
        let salt = [0x42u8; 32];
        let other_salt = [0x43u8; 32];
        let leaves: Vec<Digest32> = (0u64..64)
            .map(|i| hash_salted_field_leaf(&salt, i, &[crate::Fp::new(i + 1)]))
            .collect();
        let tree = SaltedMerkleTree::new(salt, leaves.clone());
        let tree_from = SaltedMerkleTree::from_leaves(salt, 64, |i| {
            hash_salted_field_leaf(&salt, i as u64, &[crate::Fp::new(i as u64 + 1)])
        });
        assert_eq!(tree.root(), tree_from.root());

        // Verify SIMD batch matches scalar `hash_salted_node` across all internal levels.
        let mut level = leaves.clone();
        let mut base = 32u64;
        while level.len() > 1 {
            level = level
                .chunks(2)
                .enumerate()
                .map(|(j, c)| hash_salted_node(&salt, base + j as u64, &c[0], &c[1]))
                .collect();
            base /= 2;
        }
        assert_eq!(tree.root(), level[0]);

        for set in [vec![0usize], vec![0, 1], vec![3, 9, 10, 11, 40, 63], (0..64).collect()] {
            let sib = tree.open(&set);
            let opened: Vec<_> = set.iter().map(|&i| (i, leaves[i])).collect();
            assert_eq!(salted_root_from_opening(&salt, 6, &opened, &sib), Some(tree.root()));
            // Wrong tree salt must not reproduce root.
            assert_ne!(salted_root_from_opening(&other_salt, 6, &opened, &sib), Some(tree.root()));
            if !sib.is_empty() {
                let mut bad = sib.clone();
                bad[0][0] ^= 1;
                assert_ne!(salted_root_from_opening(&salt, 6, &opened, &bad), Some(tree.root()));
            }
        }
        // Swapping identical digests across sibling subtrees fails because parent heap index is hashed into nodes.
        let dup_leaves = vec![leaves[0]; 4];
        let dup_tree = SaltedMerkleTree::new(salt, dup_leaves.clone());
        let sib0 = dup_tree.open(&[0]);
        assert_ne!(salted_root_from_opening(&salt, 2, &[(2, dup_leaves[0])], &sib0), Some(dup_tree.root()));
        // Identical leaf payloads at different leaf indices produce distinct leaf digests.
        assert_ne!(
            hash_salted_field_leaf(&salt, 0, &[crate::Fp::ONE]),
            hash_salted_field_leaf(&salt, 1, &[crate::Fp::ONE])
        );
    }

    /// The 48-byte tree: its root is the levels of `hash_node_n::<48>` over the leaves; every
    /// opening round-trips; a changed leaf, sibling or index, a missing or an extra sibling is
    /// refused. The 48-byte leaf is the 50-byte leaf's prefix, the nodes above it are not.
    #[test]
    fn tree48_round_trips_and_refuses_a_changed_leaf_sibling_or_index() {
        let leaves: Vec<Digest48> = (0u32..64).map(|i| hash_leaf_n(&i.to_le_bytes())).collect();
        let tree = MerkleTree48::new(leaves.clone());
        assert_eq!(tree.root(), MerkleTree48::from_leaves(64, |i| leaves[i]).root());
        let mut expect = leaves.clone();
        while expect.len() > 1 {
            expect = expect.chunks(2).map(|c| hash_node_n(&c[0], &c[1])).collect();
        }
        assert_eq!(tree.root(), expect[0]);
        assert_eq!(leaves[5][..], hash_leaf(&5u32.to_le_bytes())[..48]);
        let tree50 = MerkleTree::new((0u32..64).map(|i| hash_leaf(&i.to_le_bytes())).collect());
        assert_ne!(tree.root()[..], tree50.root()[..48]);

        for set in [vec![0usize], vec![0, 1], vec![5], vec![3, 9, 10, 11, 40, 63], (0..64).collect()] {
            let sib = tree.open(&set);
            let opened: Vec<_> = set.iter().map(|&i| (i, leaves[i])).collect();
            assert_eq!(root_from_opening_n(6, &opened, &sib), Some(tree.root()));
            let mut more = sib.clone();
            more.push([0; 48]);
            assert_eq!(root_from_opening_n(6, &opened, &more), None, "an extra sibling");
            let mut leaf = opened.clone();
            leaf[0].1[47] ^= 1;
            assert_ne!(root_from_opening_n(6, &leaf, &sib), Some(tree.root()), "a changed leaf");
            if !sib.is_empty() {
                assert_eq!(root_from_opening_n(6, &opened, &sib[1..]), None, "a missing sibling");
                for at in [0, sib.len() - 1] {
                    let mut bad = sib.clone();
                    bad[at][0] ^= 0x80;
                    assert_ne!(root_from_opening_n(6, &opened, &bad), Some(tree.root()), "a changed sibling");
                }
            }
        }
        // The same leaf claimed at another index, at every bit of the path.
        let sib = tree.open(&[37]);
        for bit in 0..6 {
            assert_ne!(root_from_opening_n(6, &[(37 ^ (1 << bit), leaves[37])], &sib), Some(tree.root()));
        }
        assert_eq!(root_from_opening_n(6, &[(64, leaves[0])], &sib), None, "an index past the tree");
        assert_eq!(tree.open(&[5]).len(), 6);
        assert_eq!(tree.level(3).len(), 8);
    }
}
