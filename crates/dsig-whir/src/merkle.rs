//! Binary Merkle trees over 50-byte TurboSHAKE256 digests with Steiner-deduplicated
//! multi-openings.
//!
//! Nodes are stored heap-ordered (`nodes[1]` is the root, the children of `i` are `2i, 2i + 1`,
//! leaf `j` is `nodes[L + j]`). A multi-opening for a sorted, deduplicated index set carries,
//! level by level from the leaves up and left to right within a level, exactly the siblings the
//! verifier cannot recompute.

use dsig_field::keccak::{Digest, hash_leaf, hash_node, hash_node_x4};
use dsig_field::{Ext5, Fp, par};

/// The initial-round leaf `hash_leaf(tree_nonce | salt | values | mask)` (nonce, salt and mask
/// present exactly in zero-knowledge mode).
pub fn hash_leaf0(nonce: Option<&[u8; 32]>, salt: Option<&[u8; 32]>, values: &[Fp], mask: Option<Ext5>) -> Digest {
    let mut buf = Vec::with_capacity(64 + 8 * values.len() + 40);
    if let Some(n) = nonce {
        buf.extend_from_slice(n);
    }
    if let Some(s) = salt {
        buf.extend_from_slice(s);
    }
    values.iter().for_each(|v| buf.extend_from_slice(&v.to_bytes()));
    if let Some(m) = mask {
        buf.extend_from_slice(&m.to_bytes());
    }
    hash_leaf(&buf)
}

/// A later-round leaf `hash_leaf(values)`.
pub fn hash_leaf_ext(values: &[Ext5]) -> Digest {
    let buf: Vec<u8> = values.iter().flat_map(|v| v.to_bytes()).collect();
    hash_leaf(&buf)
}

/// Digests of `count` leaves computed by `leaf(j)` in parallel.
pub fn hash_leaves(count: usize, leaf: impl Fn(usize) -> Digest + Sync) -> Vec<Digest> {
    let mut out = vec![[0u8; 50]; count];
    par::for_each_chunk_mut(&mut out, 256, |off, chunk| {
        for (k, d) in chunk.iter_mut().enumerate() {
            *d = leaf(off + k);
        }
    });
    out
}

pub struct MerkleTree {
    nodes: Vec<Digest>,
    leaves: usize,
}

impl MerkleTree {
    /// A tree over leaf digests (a power-of-two count).
    pub fn new(leaf_digests: Vec<Digest>) -> Self {
        let leaves = leaf_digests.len();
        assert!(leaves.is_power_of_two());
        let mut nodes = vec![[0u8; 50]; 2 * leaves];
        nodes[leaves..].copy_from_slice(&leaf_digests);
        let mut width = leaves;
        while width > 1 {
            let half = width / 2;
            let (upper, lower) = nodes.split_at_mut(width);
            let children = &lower[..width];
            let parents = &mut upper[half..width];
            par::for_each_chunk_mut(parents, 512, |off, chunk| {
                let mut quads = chunk.chunks_exact_mut(4);
                let mut base = off;
                for quad in &mut quads {
                    let c = &children[2 * base..2 * base + 8];
                    let out = hash_node_x4([(&c[0], &c[1]), (&c[2], &c[3]), (&c[4], &c[5]), (&c[6], &c[7])]);
                    quad.copy_from_slice(&out);
                    base += 4;
                }
                for (k, p) in quads.into_remainder().iter_mut().enumerate() {
                    let j = base + k;
                    *p = hash_node(&children[2 * j], &children[2 * j + 1]);
                }
            });
            width = half;
        }
        Self { nodes, leaves }
    }

    pub fn root(&self) -> Digest {
        self.nodes[1]
    }

    /// Siblings for the sorted, deduplicated `indices`.
    pub fn open(&self, indices: &[usize]) -> Vec<Digest> {
        debug_assert!(indices.windows(2).all(|w| w[0] < w[1]));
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

/// Recompute the root from sorted, deduplicated `(index, leaf digest)` pairs and the siblings;
/// `None` if the siblings are too few or too many.
pub fn root_from_opening(height: usize, leaves: &[(usize, Digest)], siblings: &[Digest]) -> Option<Digest> {
    if leaves.is_empty() || leaves.windows(2).any(|w| w[0].0 >= w[1].0) || leaves.last()?.0 >> height != 0 {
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

    #[test]
    fn multi_opening_round_trips_and_is_minimal() {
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
            assert!(sib.len() <= crate::schedule::max_siblings(set.len(), 6));
            if set.len() == 64 {
                assert!(sib.is_empty());
            }
            // One sibling too many or too few is rejected.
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
