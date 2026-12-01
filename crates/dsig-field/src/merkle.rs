//! Binary Merkle trees over 50-byte `TurboSHAKE256` digests with Steiner/Octopus-deduplicated
//! multi-openings.
//!
//! Nodes are stored heap-ordered (`nodes[1]` is the root, the children of `i` are `2i, 2i + 1`,
//! leaf `j` is `nodes[L + j]`). A multi-opening for a sorted, strictly increasing index set
//! carries, level by level from the leaves up and left to right within a level, only the siblings
//! the verifier cannot recompute from an already-opened partner.

use crate::field::Field;
use crate::keccak::{DIGEST_BYTES, DOMAIN_LEAF, Digest, Sponge, hash_node, hash_nodes_batch};
use crate::par;

/// Hash a slice of field elements into a 50-byte leaf digest (`TurboSHAKE256(bytes, DOMAIN_LEAF)`)
/// directly on the stack with zero heap allocation.
pub fn hash_field_leaf<F: Field>(values: &[F]) -> Digest {
    let mut sponge = Sponge::new(12);
    for v in values {
        v.absorb_bytes(&mut sponge);
    }
    let mut out = [0u8; DIGEST_BYTES];
    sponge.finalize_into(DOMAIN_LEAF, &mut out);
    out
}

/// Compute `count` leaf digests in parallel via `leaf(j)`.
pub fn hash_leaves(count: usize, leaf: impl Fn(usize) -> Digest + Sync) -> Vec<Digest> {
    let mut out = vec![[0u8; 50]; count];
    par::for_each_chunk_mut(&mut out, 256, |off, chunk| {
        for (k, d) in chunk.iter_mut().enumerate() {
            *d = leaf(off + k);
        }
    });
    out
}

/// Heap-ordered 50-byte `TurboSHAKE256` Merkle tree.
pub struct MerkleTree {
    nodes: Vec<Digest>,
    leaves: usize,
}

impl MerkleTree {
    fn build_internal(mut nodes: Vec<Digest>, leaves: usize) -> Self {
        debug_assert_eq!(nodes.len(), 2 * leaves);
        let mut width = leaves;
        while width > 1 {
            let half = width / 2;
            let (upper, lower) = nodes.split_at_mut(width);
            let children = &lower[..width];
            let parents = &mut upper[half..width];
            par::for_each_chunk_mut(parents, 512, |off, chunk| {
                hash_nodes_batch(&children[2 * off..2 * (off + chunk.len())], chunk);
            });
            width = half;
        }
        Self { nodes, leaves }
    }

    /// Build a Merkle tree from `leaf_digests` (`leaf_digests.len()` must be a power of two).
    pub fn new(leaf_digests: Vec<Digest>) -> Self {
        let leaves = leaf_digests.len();
        assert!(leaves.is_power_of_two() && leaves >= 1);
        let mut nodes = vec![[0u8; 50]; 2 * leaves];
        nodes[leaves..].copy_from_slice(&leaf_digests);
        Self::build_internal(nodes, leaves)
    }

    /// Build a Merkle tree from an already heap-allocated `2 * leaves` buffer whose second half
    /// (`nodes[leaves..]`) holds the leaf digests. Zero extra copies or allocations.
    pub fn from_heap_nodes(nodes: Vec<Digest>) -> Self {
        assert!(nodes.len() >= 2 && nodes.len().is_power_of_two());
        let leaves = nodes.len() / 2;
        Self::build_internal(nodes, leaves)
    }

    /// Build a Merkle tree over `count` leaves hashed in parallel directly into the tree buffer.
    pub fn from_leaves(count: usize, leaf: impl Fn(usize) -> Digest + Sync) -> Self {
        assert!(count.is_power_of_two() && count >= 1);
        let mut nodes = vec![[0u8; 50]; 2 * count];
        par::for_each_chunk_mut(&mut nodes[count..], 256, |off, chunk| {
            for (k, d) in chunk.iter_mut().enumerate() {
                *d = leaf(off + k);
            }
        });
        Self::build_internal(nodes, count)
    }

    #[inline]
    pub fn root(&self) -> Digest {
        self.nodes[1]
    }

    #[inline]
    pub fn num_leaves(&self) -> usize {
        self.leaves
    }

    /// Minimal Steiner/Octopus-deduplicated sibling frontier for sorted, strictly increasing `indices`.
    pub fn open(&self, indices: &[usize]) -> Vec<Digest> {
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

/// Recompute the root from sorted, strictly increasing `(index, leaf_digest)` pairs and
/// deduplicated siblings; returns `None` on unsorted indices, out-of-range indices, or
/// under/over-supplied siblings.
pub fn root_from_opening(height: usize, leaves: &[(usize, Digest)], siblings: &[Digest]) -> Option<Digest> {
    if leaves.is_empty() || leaves.windows(2).any(|w| w[0].0 >= w[1].0) {
        return None;
    }
    if height == 0 {
        return (leaves.len() == 1 && leaves[0].0 == 0 && siblings.is_empty()).then_some(leaves[0].1);
    }
    if leaves.last()?.0 >> height != 0 {
        return None;
    }
    let mut level: Vec<(usize, Digest)> = leaves.iter().map(|&(i, d)| ((1 << height) + i, d)).collect();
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
            next.push((node / 2, hash_node(&left, &right)));
        }
        level = next;
    }
    sib.next().is_none().then_some(level[0].1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::hash_leaf;

    #[test]
    fn multi_opening_round_trips_and_rejects_tampering() {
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
}
