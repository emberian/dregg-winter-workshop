//! 50-byte `TurboSHAKE256` Merkle trees with Octopus-deduplicated multi-openings.

use dsig_field::keccak::{Digest, hash_leaf, hash_node, hash_node_x4};
use dsig_field::par;

use crate::ext::BinExt;
use crate::gf64::GF2_64;

pub fn hash_leaf_gf64(values: &[GF2_64]) -> Digest {
    let mut buf = Vec::with_capacity(8 * values.len());
    for v in values {
        buf.extend_from_slice(&v.to_bytes());
    }
    hash_leaf(&buf)
}

pub fn hash_leaf_ext(values: &[BinExt]) -> Digest {
    let mut buf = Vec::with_capacity(40 * values.len());
    for v in values {
        buf.extend_from_slice(&v.to_bytes());
    }
    hash_leaf(&buf)
}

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
    pub fn new(leaf_digests: Vec<Digest>) -> Self {
        let leaves = leaf_digests.len();
        assert!(leaves.is_power_of_two() && leaves >= 1);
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

    /// Minimal Octopus-deduplicated sibling frontier for sorted, strictly increasing `indices`.
    pub fn open(&self, indices: &[usize]) -> Vec<Digest> {
        debug_assert!(indices.windows(2).all(|w| w[0] < w[1]));
        if self.leaves == 1 {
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

/// Recompute the root from sorted, deduplicated `(index, leaf_digest)` pairs and Octopus siblings.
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
