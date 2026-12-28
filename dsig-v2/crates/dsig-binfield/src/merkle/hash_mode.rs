use super::*;
use dsig_field::keccak::{DOMAIN_NODE, keccak256, keccak256_padded_batch};
use dsig_field::merkle::octopus_root_from_opening;

/// Which permutation-based hash a binary Merkle commitment uses at every level.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Hash)]
pub enum MerkleKind {
    /// `TurboSHAKE256` with the `(tree, level, index)` address after the data
    /// (`dsig_field::binmerkle`).
    #[default]
    TurboShake,
    /// Ethereum Keccak-256 over `domain || be64(tree) || be64(level) || be64(index) || branch ||
    /// payload`. Leaves have level zero and field payloads use their canonical little-endian
    /// encodings; nodes concatenate the left and right digests (`w` bytes each). A 32-byte digest
    /// is one call (branch 0); a 40- or 48-byte digest joins the 32 bytes of branch 0 with the
    /// first `w - 32` bytes of branch 1.
    Keccak,
}

/// A binary Merkle commitment's hash suite: the hash and the digest width (`w` bytes, held in a
/// [`BinDigest`] whose bytes from `w` on are zero). The security tier fixes the width
/// ([`crate::pcs::BinTarget::digest_width`]).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Hash)]
pub struct BinMerkleHash {
    pub kind: MerkleKind,
    pub width: DigestWidth,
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

fn keccak_digest(width: DigestWidth, input: &mut [u8]) -> BinDigest {
    let w = width.bytes();
    input[BRANCH_OFFSET] = 0;
    let first = keccak256(input);
    let mut out = [0; BIN_DIGEST_BYTES];
    out[..32].copy_from_slice(&first);
    if w > 32 {
        input[BRANCH_OFFSET] = 1;
        let second = keccak256(input);
        out[32..w].copy_from_slice(&second[..w - 32]);
    }
    out
}

/// The bytes of a block of Keccak-256.
const RATE: usize = 136;

/// `out[i] = keccak_digest(width, message i)`: `message(i, input)` appends message `i`, all of one length, to `input`. A batch's
/// permutations are made together: at eight lanes of AVX-512 a permutation costs a tenth of one alone.
fn keccak_digests(width: DigestWidth, message: impl Fn(usize, &mut Vec<u8>), out: &mut [BinDigest]) {
    let w = width.bytes();
    let mut input = Vec::new();
    for (batch, out) in out.chunks_mut(BATCH).enumerate() {
        input.clear();
        let mut size = 0;
        for i in 0..out.len() {
            let start = input.len();
            message(batch * BATCH + i, &mut input);
            let len = input.len() - start;
            // The padding: a one after the message and one at the end of its last block.
            let padded = (len / RATE + 1) * RATE;
            input.resize(start + padded, 0);
            input[start + len] ^= 1;
            input[start + padded - 1] ^= 0x80;
            assert!(i == 0 || padded == size, "messages of one length");
            size = padded;
        }
        for branch in 0..w.div_ceil(32) {
            input.chunks_exact_mut(size).for_each(|m| m[BRANCH_OFFSET] = branch as u8);
            for (digest, words) in out.iter_mut().zip(keccak256_padded_batch(&input, size)) {
                let mut bytes = [0; 32];
                for (b, word) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(words) {
                    *b = word.to_le_bytes();
                }
                if branch == 0 {
                    *digest = [0; BIN_DIGEST_BYTES];
                    digest[..32].copy_from_slice(&bytes);
                } else {
                    digest[32..w].copy_from_slice(&bytes[..w - 32]);
                }
            }
        }
    }
}

fn keccak_field_leaf<F: Field>(
    width: DigestWidth,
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
    keccak_digest(width, input)
}

impl BinMerkleHash {
    /// `TurboSHAKE256` at 48 bytes: the suite of [`BinMerkleTree::new`] and the other free
    /// functions of [`crate::merkle`].
    pub const TURBOSHAKE48: Self = Self::turboshake(DigestWidth::W48);

    pub const fn turboshake(width: DigestWidth) -> Self {
        Self { kind: MerkleKind::TurboShake, width }
    }

    pub const fn keccak(width: DigestWidth) -> Self {
        Self { kind: MerkleKind::Keccak, width }
    }

    /// Bytes of a digest.
    pub const fn digest_bytes(self) -> usize {
        self.width.bytes()
    }

    /// Hash the supplied bytes as a leaf at `(tree, 0, index)`.
    pub fn hash_leaf(self, tree: u64, index: u64, payload: &[u8]) -> BinDigest {
        match self.kind {
            MerkleKind::TurboShake => bin_hash_leaf(self.width, tree, index, payload),
            MerkleKind::Keccak => {
                let mut input = Vec::with_capacity(HEADER_BYTES + payload.len());
                input.extend_from_slice(&keccak_header(DOMAIN_LEAF, tree, 0, index));
                input.extend_from_slice(payload);
                keccak_digest(self.width, &mut input)
            }
        }
    }

    /// Hash the canonical little-endian encodings as a leaf at `(tree, 0, index)`.
    pub fn hash_field_leaf<F: Field>(self, tree: u64, index: u64, values: &[F]) -> BinDigest {
        match self.kind {
            MerkleKind::TurboShake => bin_hash_field_leaf(self.width, tree, index, values),
            MerkleKind::Keccak => keccak_field_leaf(self.width, &mut Vec::new(), tree, index, values),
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
        match self.kind {
            MerkleKind::TurboShake => bin_hash_node(self.width, tree, level, index, left, right),
            MerkleKind::Keccak => {
                debug_assert!(level >= 1, "internal Merkle node level must be >= 1");
                let w = self.width.bytes();
                let mut input = [0; HEADER_BYTES + 2 * BIN_DIGEST_BYTES];
                input[..HEADER_BYTES].copy_from_slice(&keccak_header(
                    DOMAIN_NODE,
                    tree,
                    level,
                    index,
                ));
                input[HEADER_BYTES..HEADER_BYTES + w].copy_from_slice(&left[..w]);
                input[HEADER_BYTES + w..HEADER_BYTES + 2 * w].copy_from_slice(&right[..w]);
                keccak_digest(self.width, &mut input[..HEADER_BYTES + 2 * w])
            }
        }
    }

    pub(crate) fn hash_nodes_batch(
        self,
        tree: u64,
        level: u32,
        offset: u64,
        children: &[BinDigest],
        parents: &mut [BinDigest],
    ) {
        match self.kind {
            MerkleKind::TurboShake => {
                hash_addressed_nodes_batch(self.width, tree, level, offset, children, parents)
            }
            MerkleKind::Keccak => {
                debug_assert_eq!(children.len(), parents.len() * 2);
                let w = self.width.bytes();
                let node = |i: usize, input: &mut Vec<u8>| {
                    input.extend_from_slice(&keccak_header(DOMAIN_NODE, tree, level, offset + i as u64));
                    input.extend_from_slice(&children[2 * i][..w]);
                    input.extend_from_slice(&children[2 * i + 1][..w]);
                };
                keccak_digests(self.width, node, parents);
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
        if self.kind == MerkleKind::TurboShake {
            return bin_climb_path(self.width, tree, index, node, path);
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
        octopus_root_from_opening(height, leaves, siblings, |level, index, left, right| {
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
        self.hash_leaves_gf64_at(tree, 0, values, width, out)
    }

    /// [`Self::hash_leaves_gf64_into`] for the leaves `first ..` of the tree: `out[i]` is leaf
    /// `first + i`, of the fiber `values[i width ..][..width]` (a leaf's address is its index).
    pub fn hash_leaves_gf64_at(self, tree: u64, first: usize, values: &[GF2_64], width: usize, out: &mut [BinDigest]) {
        match self.kind {
            MerkleKind::TurboShake => hash_gf64_columns(self.width, tree, first, width, out, |col, row| values[col * width + row]),
            MerkleKind::Keccak => hash_keccak_leaves_into(self.width, tree, first, values, width, append_gf64, out),
        }
    }

    /// The tree over `nodes`, whose leaf half (`nodes[nodes.len() / 2 ..]`) holds its leaves'
    /// digests ([`Self::hash_leaves_gf64_at`]): the inner nodes are hashed here.
    pub fn tree_of_leaves(self, tree: u64, nodes: Vec<BinDigest>) -> BinMerkleTree {
        BinMerkleTree::from_heap_nodes_with_hash(self, tree, nodes)
    }

    /// Hash consecutive BinExt fibers into the leaf half of a tree buffer.
    pub fn hash_leaves_ext_into<E: ChallengeField>(
        self,
        tree: u64,
        values: &[E],
        width: usize,
        out: &mut [BinDigest],
    ) {
        match self.kind {
            MerkleKind::TurboShake => hash_ext_fibers(self.width, tree, values, width, out),
            MerkleKind::Keccak => hash_keccak_leaves_into(self.width, tree, 0, values, width, append_each, out),
        }
    }

    /// Build a tree over consecutive GF64 fibers.
    pub fn tree_of_gf64_fibers(self, tree: u64, values: &[GF2_64], width: usize) -> BinMerkleTree {
        self.tree_of_fibers(tree, values, width, |out| self.hash_leaves_gf64_into(tree, values, width, out))
    }

    /// Build a tree over consecutive BinExt fibers.
    pub fn tree_of_ext_fibers<E: ChallengeField>(self, tree: u64, values: &[E], width: usize) -> BinMerkleTree {
        self.tree_of_fibers(tree, values, width, |out| self.hash_leaves_ext_into(tree, values, width, out))
    }

    fn tree_of_fibers<T>(self, tree: u64, values: &[T], width: usize, leaves: impl FnOnce(&mut [BinDigest])) -> BinMerkleTree {
        assert!(width > 0 && values.len().is_multiple_of(width));
        let count = values.len() / width;
        assert!(count.is_power_of_two());
        // Zeroed by the workers, on huge pages where the OS gives them (`par::fill_vec`).
        let mut nodes = par::fill_vec(2 * count, [0u8; BIN_DIGEST_BYTES], 1 << 12, |_, _| {});
        leaves(&mut nodes[count..]);
        dsig_field::traffic::stream(
            core::mem::size_of_val(values) + count * self.digest_bytes(),
            2 * count * self.digest_bytes(),
        );
        BinMerkleTree::from_heap_nodes_with_hash(self, tree, nodes)
    }
}

/// The canonical bytes of `values`, all at once: a residue class is its word, and words here lie as their little-endian bytes.
#[cfg(target_endian = "little")]
fn append_gf64(values: &[GF2_64], input: &mut Vec<u8>) {
    const { assert!(size_of::<GF2_64>() == 8) };
    // SAFETY: `GF2_64` is one `u64`, any bytes of which may be read.
    input.extend_from_slice(unsafe { core::slice::from_raw_parts(values.as_ptr().cast(), size_of_val(values)) });
}
#[cfg(not(target_endian = "little"))]
fn append_gf64(values: &[GF2_64], input: &mut Vec<u8>) {
    values.iter().for_each(|value| value.append_bytes(input));
}

fn append_each<F: Field>(values: &[F], input: &mut Vec<u8>) {
    values.iter().for_each(|value| value.append_bytes(input));
}

/// `append(values, input)` appends the canonical bytes of a leaf's values.
fn hash_keccak_leaves_into<F: Field>(
    digest: DigestWidth,
    tree: u64,
    first: usize,
    values: &[F],
    width: usize,
    append: impl Fn(&[F], &mut Vec<u8>) + Sync,
    out: &mut [BinDigest],
) {
    assert!(width > 0 && values.len() == out.len() * width);
    par::for_each_aligned_chunk_mut(out, BATCH, 256 / BATCH, |offset, chunk| {
        let leaf = |i: usize, input: &mut Vec<u8>| {
            let index = offset + i;
            input.extend_from_slice(&keccak_header(DOMAIN_LEAF, tree, 0, (first + index) as u64));
            append(&values[index * width..][..width], input);
        };
        keccak_digests(digest, leaf, chunk);
    });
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
        let hash = BinMerkleHash::keccak(DigestWidth::W48);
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

    /// A Keccak node of 32-byte digests is one `keccak256` of `header | left[..32] | right[..32]`;
    /// at 40 bytes it adds the first 8 bytes of branch 1.
    #[test]
    fn keccak_node_is_one_call_at_32_bytes() {
        let (left, right) = ([0x09u8; BIN_DIGEST_BYTES], [0x43u8; BIN_DIGEST_BYTES]);
        let mut message = keccak_header(DOMAIN_NODE, 7, 3, 11).to_vec();
        message.extend_from_slice(&left[..32]);
        message.extend_from_slice(&right[..32]);
        let mut l32 = left;
        let mut r32 = right;
        l32[32..].fill(0);
        r32[32..].fill(0);
        let mut want = [0u8; BIN_DIGEST_BYTES];
        want[..32].copy_from_slice(&keccak256(&message));
        assert_eq!(BinMerkleHash::keccak(DigestWidth::W32).hash_node(7, 3, 11, &l32, &r32), want);

        let mut message40 = keccak_header(DOMAIN_NODE, 7, 3, 11).to_vec();
        message40.extend_from_slice(&left[..40]);
        message40.extend_from_slice(&right[..40]);
        let mut want40 = [0u8; BIN_DIGEST_BYTES];
        want40[..32].copy_from_slice(&keccak256(&message40));
        message40[25] = 1;
        want40[32..40].copy_from_slice(&keccak256(&message40)[..8]);
        let (mut l40, mut r40) = (left, right);
        l40[40..].fill(0);
        r40[40..].fill(0);
        assert_eq!(BinMerkleHash::keccak(DigestWidth::W40).hash_node(7, 3, 11, &l40, &r40), want40);
    }

    #[test]
    fn ethereum_tree_opens_at_all_canopy_depths() {
        let hash = BinMerkleHash::keccak(DigestWidth::W48);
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
            BinMerkleHash::TURBOSHAKE48.root_from_opening(tree_id, height, &leaves, &siblings),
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

    /// A tree's leaves and nodes hashed side by side are those hashed one at a time, at every width, for whole batches and what is
    /// left of one, and for messages that end just before, at and past the end of a block.
    #[test]
    fn keccak_batches_are_the_single_hashes() {
        // Several worker chunks and one partial batch, at a nonzero starting address.
        let hash = BinMerkleHash::keccak(DigestWidth::W32);
        let input: Vec<_> = (0..8195).map(GF2_64).collect();
        let mut leaves = vec![[0; BIN_DIGEST_BYTES]; input.len()];
        hash.hash_leaves_gf64_at(3, 5, &input, 1, &mut leaves);
        for (i, (leaf, word)) in leaves.iter().zip(&input).enumerate() {
            assert_eq!(*leaf, hash.hash_field_leaf(3, 5 + i as u64, core::slice::from_ref(word)));
        }

        let values: Vec<GF2_64> = (0..40u64 * 21).map(|i| GF2_64(i.wrapping_mul(0x9E37_79B9_7F4A_7C15))).collect();
        for digest in [DigestWidth::W32, DigestWidth::W40, DigestWidth::W48] {
            let hash = BinMerkleHash::keccak(digest);
            for count in [1usize, 7, 8, 21] {
                // 26 bytes of header: 13 words leave six bytes of the first block, 14 do not fit it.
                for width in [1usize, 13, 14, 32, 40] {
                    let mut out = vec![[7u8; BIN_DIGEST_BYTES]; count];
                    hash.hash_leaves_gf64_at(3, 5, &values[..count * width], width, &mut out);
                    for (i, leaf) in out.iter().enumerate() {
                        assert_eq!(*leaf, hash.hash_field_leaf(3, 5 + i as u64, &values[i * width..][..width]), "{digest:?} {count} {width}");
                    }
                }
                let children: Vec<BinDigest> = (0..2 * count).map(|i| hash.hash_leaf(1, i as u64, b"child")).collect();
                let mut parents = vec![[7u8; BIN_DIGEST_BYTES]; count];
                hash.hash_nodes_batch(1, 2, 9, &children, &mut parents);
                for (i, parent) in parents.iter().enumerate() {
                    assert_eq!(*parent, hash.hash_node(1, 2, 9 + i as u64, &children[2 * i], &children[2 * i + 1]), "{digest:?} {count}");
                }
            }
        }
    }
}
