//! `TurboSHAKE256` 400-bit Merkle trees on the GPU, bit-identical to [`dsig_field::merkle`]:
//! leaves `hash_field_leaf` over rows of 8-byte little-endian words, internal nodes
//! `hash_node`, heap-ordered (`nodes[1]` the root).

use dsig_field::fp::Fp;
use dsig_field::keccak::{DIGEST_BYTES, DOMAIN_LEAF, DOMAIN_NODE, Digest};

use crate::{Device, Error, Kernel, Step, bytes_to_words, words_to_bytes};

/// Device digest stride: 7 u64 words (bytes 50..56 zero).
const DIGEST_WORDS: usize = 7;

pub(crate) fn check_leaf_shape(words: usize, leaf_words: usize) -> Result<usize, Error> {
    if leaf_words == 0 || !words.is_multiple_of(leaf_words) {
        return Err(Error::Shape(format!("{words} words is not a whole number of {leaf_words}-word leaves")));
    }
    let leaves = words / leaf_words;
    if leaves == 0 || !leaves.is_power_of_two() {
        return Err(Error::Shape(format!("{leaves} leaves is not a power of two")));
    }
    Ok(leaves)
}

/// A heap-ordered Merkle tree computed on the GPU (`nodes[0]` unused).
pub struct GpuMerkle {
    pub nodes: Vec<Digest>,
    pub leaves: usize,
}

impl GpuMerkle {
    pub fn root(&self) -> Digest {
        self.nodes[1]
    }

    /// The deduplicated multi-opening of [`dsig_field::merkle::MerkleTree::open`] (same order),
    /// checkable with [`dsig_field::merkle::root_from_opening`].
    pub fn open(&self, indices: &[usize]) -> Vec<Digest> {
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

impl Device {
    /// Build the tree over rows of `leaf_words` words (any 8-byte LE leaf element).
    pub fn merkle_tree_words(&self, words: &[u64], leaf_words: usize) -> Result<GpuMerkle, Error> {
        let leaves = check_leaf_shape(words.len(), leaf_words)?;
        let in_bytes = words_to_bytes(words);
        let rows = self.buffer(in_bytes.len() as u64)?;
        let node_bytes = (2 * leaves * DIGEST_WORDS * 8) as u64;
        let nodes = self.buffer(node_bytes)?;
        let leaves32 = crate::to_u32(leaves, "leaves")?;
        let mut steps = vec![
            Step::Upload(&rows, &in_bytes),
            Step::Zero(&nodes, node_bytes),
            Step::TimerStart,
            Step::Dispatch(Kernel::MerkleLeaf, vec![&rows, &nodes], [leaves32, crate::to_u32(leaf_words, "leaf_words")?, DOMAIN_LEAF as u32, 0], crate::groups64(leaves)?),
        ];
        let mut width = leaves / 2;
        while width >= 1 {
            let w32 = width as u32;
            steps.push(Step::Dispatch(Kernel::MerkleNode, vec![&nodes], [w32, w32, DOMAIN_NODE as u32, 0], crate::groups64(width)?));
            width /= 2;
        }
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&nodes, 0, node_bytes));
        let dl = self.run(&steps)?;
        let w = bytes_to_words(&dl[0]);
        let nodes = w
            .chunks_exact(DIGEST_WORDS)
            .map(|c| {
                let mut d = [0u8; DIGEST_BYTES];
                let mut bytes = [0u8; 8 * DIGEST_WORDS];
                for (k, x) in c.iter().enumerate() {
                    bytes[8 * k..8 * k + 8].copy_from_slice(&x.to_le_bytes());
                }
                d.copy_from_slice(&bytes[..DIGEST_BYTES]);
                d
            })
            .collect();
        Ok(GpuMerkle { nodes, leaves })
    }

    /// Build the tree over rows of `leaf_len` field elements (`hash_field_leaf::<Fp>`).
    pub fn merkle_tree_fp(&self, rows: &[Fp], leaf_len: usize) -> Result<GpuMerkle, Error> {
        let words: Vec<u64> = rows.iter().map(|f| f.value()).collect();
        self.merkle_tree_words(&words, leaf_len)
    }
}
