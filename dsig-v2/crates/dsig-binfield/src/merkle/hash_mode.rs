use super::*;
use dsig_field::keccak::{DOMAIN_NODE, keccak256};

/// The addressed hash used at every level of a binary Merkle commitment.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum BinMerkleHash {
    #[default]
    TurboShake,
    /// Ethereum Keccak-256 over `domain || be64(tree) || be64(level) || be64(index)
    /// || branch || payload`. Leaves have level zero and field payloads use their
    /// canonical little-endian encodings. Nodes concatenate the left and right digests.
    /// The digest joins all 32 bytes from branch 0 and the first 16 bytes from branch 1.
    Keccak,
}

const HEADER_BYTES: usize = 26;
const BRANCH_OFFSET: usize = HEADER_BYTES - 1;

fn keccak_header(domain: u8, tree: u64, level: u32, index: u64) -> [u8; HEADER_BYTES] {
    let mut header = [0; HEADER_BYTES];
    header[0] = domain;
    header[1..9].copy_from_slice(&tree.to_be_bytes());
    header[9..17].copy_from_slice(&u64::from(level).to_be_bytes());
    header[17..25].copy_from_slice(&index.to_be_bytes());
    header
}

fn keccak_digest(input: &mut [u8]) -> BinDigest {
    input[BRANCH_OFFSET] = 0;
    let first = keccak256(input);
    input[BRANCH_OFFSET] = 1;
    let second = keccak256(input);
    let mut out = [0; BIN_DIGEST_BYTES];
    out[..32].copy_from_slice(&first);
    out[32..].copy_from_slice(&second[..16]);
    out
}

fn keccak_field_leaf<F: Field>(
    input: &mut Vec<u8>,
    tree: u64,
    index: u64,
    values: &[F],
) -> BinDigest {
    input.clear();
    input.extend_from_slice(&keccak_header(DOMAIN_LEAF, tree, 0, index));
    for value in values {
        value.append_bytes(input);
    }
    keccak_digest(input)
}

impl BinMerkleHash {
    /// Hash the supplied bytes as a leaf at `(tree, 0, index)`.
    pub fn hash_leaf(self, tree: u64, index: u64, payload: &[u8]) -> BinDigest {
        match self {
            Self::TurboShake => bin_hash_leaf(tree, index, payload),
            Self::Keccak => {
                let mut input = Vec::with_capacity(HEADER_BYTES + payload.len());
                input.extend_from_slice(&keccak_header(DOMAIN_LEAF, tree, 0, index));
                input.extend_from_slice(payload);
                keccak_digest(&mut input)
            }
        }
    }

    /// Hash the canonical little-endian encodings as a leaf at `(tree, 0, index)`.
    pub fn hash_field_leaf<F: Field>(self, tree: u64, index: u64, values: &[F]) -> BinDigest {
        match self {
            Self::TurboShake => bin_hash_field_leaf(tree, index, values),
            Self::Keccak => keccak_field_leaf(&mut Vec::new(), tree, index, values),
        }
    }

    /// Hash the ordered children as a node at `(tree, level, index)`.
    pub fn hash_node(
        self,
        tree: u64,
        level: u32,
        index: u64,
        left: &BinDigest,
        right: &BinDigest,
    ) -> BinDigest {
        match self {
            Self::TurboShake => bin_hash_node(tree, level, index, left, right),
            Self::Keccak => {
                debug_assert!(level >= 1, "internal Merkle node level must be >= 1");
                let mut input = [0; HEADER_BYTES + 2 * BIN_DIGEST_BYTES];
                input[..HEADER_BYTES].copy_from_slice(&keccak_header(
                    DOMAIN_NODE,
                    tree,
                    level,
                    index,
                ));
                input[HEADER_BYTES..HEADER_BYTES + BIN_DIGEST_BYTES].copy_from_slice(left);
                input[HEADER_BYTES + BIN_DIGEST_BYTES..].copy_from_slice(right);
                keccak_digest(&mut input)
            }
        }
    }

    pub(super) fn hash_nodes_batch(
        self,
        tree: u64,
        level: u32,
        offset: u64,
        children: &[BinDigest],
        parents: &mut [BinDigest],
    ) {
        match self {
            Self::TurboShake => {
                hash_addressed_nodes48_batch(tree, level, offset, children, parents)
            }
            Self::Keccak => {
                debug_assert_eq!(children.len(), parents.len() * 2);
                for (i, (parent, pair)) in
                    parents.iter_mut().zip(children.chunks_exact(2)).enumerate()
                {
                    *parent = self.hash_node(tree, level, offset + i as u64, &pair[0], &pair[1]);
                }
            }
        }
    }

    /// Climb an opening to the root or to a canopy node.
    pub fn climb_path(
        self,
        tree: u64,
        index: usize,
        mut node: BinDigest,
        path: &[BinDigest],
    ) -> BinDigest {
        if self == Self::TurboShake {
            return bin_climb_path(tree, index, node, path);
        }
        for (step, sibling) in path.iter().enumerate() {
            let level = (step + 1) as u32;
            let parent = (index >> (step + 1)) as u64;
            node = if (index >> step) & 1 == 0 {
                self.hash_node(tree, level, parent, &node, sibling)
            } else {
                self.hash_node(tree, level, parent, sibling, &node)
            };
        }
        node
    }

    /// Reconstruct a commitment root from an ordered merged opening.
    pub fn root_from_opening(
        self,
        tree: u64,
        height: usize,
        leaves: &[(usize, BinDigest)],
        siblings: &[BinDigest],
    ) -> Option<BinDigest> {
        root_from_opening_with(height, leaves, siblings, |level, index, left, right| {
            self.hash_node(tree, level, index, left, right)
        })
    }

    /// Reconstruct a commitment root from an entire layer of canopy digests.
    pub fn canopy_root(self, tree: u64, height: usize, canopy: &[BinDigest]) -> Option<BinDigest> {
        canopy_root_with(height, canopy, |level, children, parents| {
            self.hash_nodes_batch(tree, level, 0, children, parents)
        })
    }

    /// Hash consecutive GF64 fibers into the leaf half of a tree buffer.
    pub fn hash_leaves_gf64_into(
        self,
        tree: u64,
        values: &[GF2_64],
        width: usize,
        out: &mut [BinDigest],
    ) {
        match self {
            Self::TurboShake => hash_leaves_gf64_into(tree, values, width, out),
            Self::Keccak => hash_keccak_leaves_into(tree, values, width, out),
        }
    }

    /// Hash consecutive BinExt fibers into the leaf half of a tree buffer.
    pub fn hash_leaves_ext_into(
        self,
        tree: u64,
        values: &[BinExt],
        width: usize,
        out: &mut [BinDigest],
    ) {
        match self {
            Self::TurboShake => hash_leaves_ext_into(tree, values, width, out),
            Self::Keccak => hash_keccak_leaves_into(tree, values, width, out),
        }
    }

    /// Build a tree over consecutive GF64 fibers.
    pub fn tree_of_gf64_fibers(self, tree: u64, values: &[GF2_64], width: usize) -> BinMerkleTree {
        match self {
            Self::TurboShake => tree_of_gf64_fibers(tree, values, width),
            Self::Keccak => tree_of_keccak_fibers(tree, values, width),
        }
    }

    /// Build a tree over consecutive BinExt fibers.
    pub fn tree_of_ext_fibers(self, tree: u64, values: &[BinExt], width: usize) -> BinMerkleTree {
        match self {
            Self::TurboShake => tree_of_ext_fibers(tree, values, width),
            Self::Keccak => tree_of_keccak_fibers(tree, values, width),
        }
    }
}

fn hash_keccak_leaves_into<F: Field>(tree: u64, values: &[F], width: usize, out: &mut [BinDigest]) {
    assert!(width > 0 && values.len() == out.len() * width);
    par::for_each_chunk_mut(out, 256, |offset, chunk| {
        let mut input = Vec::new();
        for (i, digest) in chunk.iter_mut().enumerate() {
            let index = offset + i;
            *digest = keccak_field_leaf(
                &mut input,
                tree,
                index as u64,
                &values[index * width..][..width],
            );
        }
    });
}

fn tree_of_keccak_fibers<F: Field>(tree: u64, values: &[F], width: usize) -> BinMerkleTree {
    assert!(width > 0 && values.len().is_multiple_of(width));
    let count = values.len() / width;
    assert!(count.is_power_of_two());
    let mut nodes = vec![[0; BIN_DIGEST_BYTES]; 2 * count];
    hash_keccak_leaves_into(tree, values, width, &mut nodes[count..]);
    dsig_field::traffic::stream(
        core::mem::size_of_val(values) + count * BIN_DIGEST_BYTES,
        2 * count * BIN_DIGEST_BYTES,
    );
    BinMerkleTree::from_heap_nodes_with_hash(BinMerkleHash::Keccak, tree, nodes)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn digest_fixture(mut message: Vec<u8>) -> BinDigest {
        let mut out = [0; BIN_DIGEST_BYTES];
        out[..32].copy_from_slice(&keccak256(&message));
        message[25] = 1;
        out[32..].copy_from_slice(&keccak256(&message)[..16]);
        out
    }

    #[test]
    fn ethereum_address_and_payload_encoding() {
        let hash = BinMerkleHash::Keccak;
        let tree = 0x0102_0304_0506_0708;
        let index = 0xf1e2_d3c4_b5a6_9788;
        let leaf_message = [
            0x1a, 1, 2, 3, 4, 5, 6, 7, 8, // domain and tree
            0, 0, 0, 0, 0, 0, 0, 0, // level
            0xf1, 0xe2, 0xd3, 0xc4, 0xb5, 0xa6, 0x97, 0x88, // index
            0,    // branch
            0xff, 0xd9, 0x93, 0x71, 0x5b, 0x37, 0x19, 0x02, // GF64 bytes
        ];
        assert_eq!(
            hash.hash_field_leaf(tree, index, &[GF2_64(0x0219_375b_7193_d9ff)]),
            digest_fixture(leaf_message.to_vec())
        );
        assert_eq!(
            hash.hash_leaf(tree, index, &leaf_message[26..]),
            digest_fixture(leaf_message.to_vec())
        );

        // Independent Foundry cast keccak outputs over the two leaf preimages.
        assert_eq!(
            digest_fixture(leaf_message.to_vec()),
            [
                0x33, 0x8d, 0xc6, 0x92, 0xe2, 0xb9, 0xe5, 0xe0, 0x84, 0x12, 0x8d, 0x7c, 0xfc, 0xb2,
                0x00, 0xed, 0x2e, 0x9f, 0x14, 0xfb, 0xa1, 0x32, 0x98, 0xcb, 0x72, 0x14, 0x41, 0xb3,
                0xa1, 0xcb, 0x52, 0x26, 0xf7, 0x25, 0x32, 0xe7, 0x36, 0xe8, 0x34, 0xbd, 0xee, 0xce,
                0x08, 0x16, 0x23, 0xb7, 0x79, 0x8b,
            ]
        );

        let left = [0x09; BIN_DIGEST_BYTES];
        let right = [0x43; BIN_DIGEST_BYTES];
        let mut node_message = leaf_message[..26].to_vec();
        node_message[0] = 0x1b;
        node_message[13..17].copy_from_slice(&[0x21, 0x43, 0x65, 0x87]);
        node_message.extend_from_slice(&left);
        node_message.extend_from_slice(&right);
        assert_eq!(
            hash.hash_node(tree, 0x2143_6587, index, &left, &right),
            digest_fixture(node_message)
        );
    }

    #[test]
    fn ethereum_tree_opens_at_all_canopy_depths() {
        let hash = BinMerkleHash::Keccak;
        let tree_id = 82;
        let height = 11;
        let count = 1 << height;
        let width = 4;
        let values: Vec<_> = (0..count * width)
            .map(|i| BinExt(core::array::from_fn(|j| GF2_64((i * 5 + j) as u64))))
            .collect();
        let tree = hash.tree_of_ext_fibers(tree_id, &values, width);
        let indices = [0, 7, 8, 255, 256, 511, 512, 1024, count - 1];
        let leaves: Vec<_> = indices
            .iter()
            .map(|&i| {
                let payload: Vec<_> = values[i * width..][..width]
                    .iter()
                    .flat_map(|value| value.to_bytes())
                    .collect();
                (i, hash.hash_leaf(tree_id, i as u64, &payload))
            })
            .collect();
        let siblings = tree.open(&indices);
        assert_eq!(
            hash.root_from_opening(tree_id, height, &leaves, &siblings),
            Some(tree.root())
        );
        assert_ne!(
            bin_root_from_opening(tree_id, height, &leaves, &siblings),
            Some(tree.root())
        );
        assert_eq!(
            hash.root_from_opening(tree_id, height, &leaves, &siblings[..siblings.len() - 1]),
            None
        );
        for depth in 0..=height {
            let canopy = tree.level(depth);
            assert_eq!(hash.canopy_root(tree_id, height, canopy), Some(tree.root()));
            for &(index, leaf) in &leaves {
                let expected = canopy[index >> (height - depth)];
                assert_eq!(
                    hash.climb_path(tree_id, index, leaf, &tree.path(index, depth)),
                    expected
                );
            }
        }
    }
}
