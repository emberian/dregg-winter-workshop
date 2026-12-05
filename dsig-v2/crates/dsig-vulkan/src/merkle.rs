//! `TurboSHAKE256` 400-bit Merkle trees on the GPU, bit-identical to [`dsig_field::merkle`]:
//! leaves `hash_field_leaf` over rows of 8-byte little-endian words, internal nodes
//! `hash_node`, heap-ordered (`nodes[1]` the root).
//!
//! [`GpuMerkleTree`] keeps the node heap resident in VRAM: tree construction downloads only the
//! upper cap (`<= 2048` nodes = `112 KiB`, including `nodes[1]`), and [`GpuMerkleTree::open`]
//! gathers only the deduplicated Octopus sibling frontier over PCIe in a single `vkCmdCopyBuffer`.

use dsig_field::fp::Fp;
use dsig_field::keccak::{
    DIGEST_BYTES, DIGEST32_BYTES, DOMAIN_LEAF, DOMAIN_NODE, DOMAIN_SALTED_LEAF, DOMAIN_SALTED_NODE,
    Digest, Digest32,
};

use crate::{Buffer, Device, Error, Kernel, Step, words_as_bytes};

/// Device digest stride for 50-byte digests: 7 u64 words = 56 bytes (bytes 50..56 zero).
pub(crate) const DIGEST_WORDS: usize = 7;
pub(crate) const DIGEST_STRIDE_BYTES: usize = DIGEST_WORDS * 8;
/// Device digest stride for 32-byte salted digests: 4 u64 words = 32 bytes (zero padding).
pub(crate) const DIGEST32_STRIDE_BYTES: usize = DIGEST32_BYTES;
/// Cached upper-tree cap (112 KiB max): covers the top 10 levels in host RAM without PCIe round-trips.
const CAP_NODES: usize = 2048;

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

#[inline]
pub(crate) fn unpack_digests(bytes: &[u8]) -> Vec<Digest> {
    assert!(bytes.len().is_multiple_of(DIGEST_STRIDE_BYTES));
    bytes
        .chunks_exact(DIGEST_STRIDE_BYTES)
        .map(|chunk| {
            let mut d = [0u8; DIGEST_BYTES];
            d.copy_from_slice(&chunk[..DIGEST_BYTES]);
            d
        })
        .collect()
}

pub(crate) fn check_open_indices(leaves: usize, indices: &[usize]) -> Result<(), Error> {
    if indices.last().is_some_and(|&i| i >= leaves) || indices.windows(2).any(|w| w[0] >= w[1]) {
        return Err(Error::Shape("Merkle indices must be strictly increasing and below the leaf count".into()));
    }
    Ok(())
}

/// Compute the exact Steiner/Octopus sibling node indices required to open `indices` on a tree of
/// `leaves` leaves (same order as [`dsig_field::merkle::MerkleTree::open`]).
pub(crate) fn octopus_sibling_nodes(leaves: usize, indices: &[usize]) -> Vec<usize> {
    debug_assert!(indices.windows(2).all(|w| w[0] < w[1]));
    if leaves <= 1 || indices.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut level: Vec<usize> = indices.iter().map(|&i| leaves + i).collect();
    while level[0] > 1 {
        let mut next = Vec::with_capacity(level.len());
        let mut k = 0;
        while k < level.len() {
            let node = level[k];
            if k + 1 < level.len() && level[k + 1] == node ^ 1 {
                k += 2;
            } else {
                out.push(node ^ 1);
                k += 1;
            }
            next.push(node / 2);
        }
        level = next;
    }
    out
}

/// A downloaded heap-ordered Merkle tree computed on the GPU (`nodes[0]` unused).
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
        octopus_sibling_nodes(self.leaves, indices).into_iter().map(|n| self.nodes[n]).collect()
    }
}

/// A VRAM-resident 50-byte `TurboSHAKE256` Merkle tree.
///
/// The full `2 * leaves` node heap lives in `buffer` on the GPU; only the upper cap (`<= 2048`
/// nodes, including the root `cap[1]`) is transferred to host memory at commit time.
pub struct GpuMerkleTree {
    pub(crate) buffer: Buffer,
    pub(crate) leaves: usize,
    pub(crate) root: Digest,
    pub(crate) cap: Vec<Digest>,
}

impl GpuMerkleTree {
    #[inline]
    pub fn root(&self) -> Digest {
        self.root
    }

    #[inline]
    pub fn num_leaves(&self) -> usize {
        self.leaves
    }

    /// Gather only the Steiner/Octopus-deduplicated sibling digests for sorted, strictly
    /// increasing `indices` (`< 100 KiB` over PCIe instead of the full multi-megabyte heap).
    pub fn open(&self, dev: &Device, indices: &[usize]) -> Result<Vec<Digest>, Error> {
        check_open_indices(self.leaves, indices)?;
        let sib_nodes = octopus_sibling_nodes(self.leaves, indices);
        if sib_nodes.is_empty() {
            return Ok(Vec::new());
        }
        let mut remote_offsets: Vec<u64> = Vec::new();
        for &node in &sib_nodes {
            if node >= self.cap.len() {
                remote_offsets.push((node * DIGEST_STRIDE_BYTES) as u64);
            }
        }
        if remote_offsets.is_empty() {
            return Ok(sib_nodes.into_iter().map(|n| self.cap[n]).collect());
        }
        let remote = dev.run_with(
            &[Step::DownloadGather(&self.buffer, &remote_offsets, DIGEST_STRIDE_BYTES as u64)],
            |slices| unpack_digests(slices[0]),
        )?;
        let mut r_it = remote.into_iter();
        let mut out = Vec::with_capacity(sib_nodes.len());
        for node in sib_nodes {
            if node < self.cap.len() {
                out.push(self.cap[node]);
            } else {
                out.push(r_it.next().expect("gathered sibling"));
            }
        }
        Ok(out)
    }

    /// Download leaf digests at `indices` (for standalone verification when leaves were hashed in VRAM).
    pub fn leaf_digests(&self, dev: &Device, indices: &[usize]) -> Result<Vec<Digest>, Error> {
        let offsets = leaf_offsets(self.leaves, indices, DIGEST_STRIDE_BYTES)?;
        if offsets.is_empty() {
            return Ok(Vec::new());
        }
        if indices.iter().all(|&i| self.leaves + i < self.cap.len()) {
            return Ok(indices.iter().map(|&i| self.cap[self.leaves + i]).collect());
        }
        dev.run_with(
            &[Step::DownloadGather(&self.buffer, &offsets, DIGEST_STRIDE_BYTES as u64)],
            |slices| unpack_digests(slices[0]),
        )
    }

    /// Download the entire `2 * leaves` heap into a host [`GpuMerkle`].
    pub fn download_all(&self, dev: &Device) -> Result<GpuMerkle, Error> {
        let node_bytes = (2 * self.leaves * DIGEST_STRIDE_BYTES) as u64;
        let nodes = dev.run_with(&[Step::Download(&self.buffer, 0, node_bytes)], |slices| unpack_digests(slices[0]))?;
        Ok(GpuMerkle { nodes, leaves: self.leaves })
    }
}

fn leaf_offsets(leaves: usize, indices: &[usize], stride: usize) -> Result<Vec<u64>, Error> {
    if indices.iter().any(|&i| i >= leaves) {
        return Err(Error::Shape("leaf index exceeds the leaf count".into()));
    }
    indices.iter().map(|&i| {
        leaves.checked_add(i).and_then(|node| node.checked_mul(stride))
            .and_then(|offset| u64::try_from(offset).ok())
            .ok_or_else(|| Error::Shape("leaf offset overflow".into()))
    }).collect()
}

#[cfg(test)]
mod leaf_tests {
    use super::*;

    #[test]
    fn leaf_reads_respect_the_tree_shape_and_request_order() {
        for stride in [DIGEST_STRIDE_BYTES, DIGEST32_STRIDE_BYTES] {
            assert_eq!(leaf_offsets(4, &[3, 0, 3], stride).unwrap(), [7, 4, 7].map(|i| (i * stride) as u64));
            assert!(leaf_offsets(4, &[0, 4], stride).is_err());
            assert!(leaf_offsets(4, &[usize::MAX], stride).is_err());
            assert!(leaf_offsets(usize::MAX, &[1], stride).is_err());
        }
    }
}

pub(crate) fn append_merkle_dispatches<'a>(
    steps: &mut Vec<Step<'a>>,
    rows: &'a Buffer,
    nodes: &'a Buffer,
    leaves: usize,
    leaf_words: usize,
) -> Result<(), Error> {
    let leaves32 = crate::to_u32(leaves, "leaves")?;
    steps.push(Step::Dispatch(
        Kernel::MerkleLeaf,
        vec![rows, nodes],
        [leaves32, crate::to_u32(leaf_words, "leaf_words")?, DOMAIN_LEAF as u32, 0],
        crate::groups64(leaves)?,
    ));
    let mut width = leaves / 2;
    while width >= 1 {
        let w32 = width as u32;
        steps.push(Step::Dispatch(
            Kernel::MerkleNode,
            vec![nodes],
            [w32, w32, DOMAIN_NODE as u32, 0],
            crate::groups64(width)?,
        ));
        width /= 2;
    }
    Ok(())
}

impl Device {
    /// Build a VRAM-resident [`GpuMerkleTree`] over rows of `leaf_words` 8-byte LE words,
    /// downloading only the upper cap (`<= 112 KiB`) instead of the entire node heap.
    pub fn merkle_tree_resident_words(&self, words: &[u64], leaf_words: usize) -> Result<GpuMerkleTree, Error> {
        let leaves = check_leaf_shape(words.len(), leaf_words)?;
        let in_bytes = words_as_bytes(words);
        let rows = self.buffer(in_bytes.len() as u64)?;
        let node_bytes = (2 * leaves * DIGEST_STRIDE_BYTES) as u64;
        let nodes = self.buffer(node_bytes)?;
        let cap_count = (2 * leaves).min(CAP_NODES);
        let cap_bytes = (cap_count * DIGEST_STRIDE_BYTES) as u64;
        let mut steps = vec![
            Step::Upload(&rows, in_bytes),
            Step::Zero(&nodes, DIGEST_STRIDE_BYTES as u64),
            Step::TimerStart,
        ];
        append_merkle_dispatches(&mut steps, &rows, &nodes, leaves, leaf_words)?;
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&nodes, 0, cap_bytes));
        let cap = self.run_with(&steps, |slices| unpack_digests(slices[0]))?;
        drop(steps);
        let root = cap[1];
        Ok(GpuMerkleTree { buffer: nodes, leaves, root, cap })
    }

    /// Build a VRAM-resident [`GpuMerkleTree`] over rows of `leaf_len` field elements.
    pub fn merkle_tree_resident_fp(&self, rows: &[Fp], leaf_len: usize) -> Result<GpuMerkleTree, Error> {
        self.with_fp_words(rows, |words| self.merkle_tree_resident_words(words, leaf_len))
    }

    /// Build a VRAM-resident [`GpuMerkleTree`] over rows of `leaf_elems` `Ext5` elements
    /// (`5 * leaf_elems` canonical `u64` words per leaf).
    pub fn merkle_tree_resident_ext5(&self, rows: &[dsig_field::ext5::Ext5], leaf_elems: usize) -> Result<GpuMerkleTree, Error> {
        let mut words = Vec::with_capacity(rows.len() * 5);
        for e in rows {
            words.extend_from_slice(&e.0.map(Fp::value));
        }
        self.merkle_tree_resident_words(&words, leaf_elems * 5)
    }

    /// Build a VRAM-resident [`GpuMerkleTree`] directly over an already device-resident `rows`
    /// buffer (`total_words` `u64` words, `leaf_words` per leaf) with zero PCIe upload.
    pub fn merkle_tree_from_buffer(&self, rows: &Buffer, total_words: usize, leaf_words: usize) -> Result<GpuMerkleTree, Error> {
        let leaves = check_leaf_shape(total_words, leaf_words)?;
        let need_bytes = total_words
            .checked_mul(8)
            .ok_or(Error::Vulkan(crate::VulkanError::OutOfBounds))? as u64;
        if need_bytes > rows.size() {
            return Err(Error::Vulkan(crate::VulkanError::OutOfBounds));
        }
        let node_bytes = (2 * leaves * DIGEST_STRIDE_BYTES) as u64;
        let nodes = self.buffer(node_bytes)?;
        let cap_count = (2 * leaves).min(CAP_NODES);
        let cap_bytes = (cap_count * DIGEST_STRIDE_BYTES) as u64;
        let mut steps = vec![
            Step::Zero(&nodes, DIGEST_STRIDE_BYTES as u64),
            Step::TimerStart,
        ];
        append_merkle_dispatches(&mut steps, rows, &nodes, leaves, leaf_words)?;
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&nodes, 0, cap_bytes));
        let cap = self.run_with(&steps, |slices| unpack_digests(slices[0]))?;
        drop(steps);
        let root = cap[1];
        Ok(GpuMerkleTree { buffer: nodes, leaves, root, cap })
    }

    /// Build the tree over rows of `leaf_words` words and download the full heap into [`GpuMerkle`].
    pub fn merkle_tree_words(&self, words: &[u64], leaf_words: usize) -> Result<GpuMerkle, Error> {
        let leaves = check_leaf_shape(words.len(), leaf_words)?;
        let in_bytes = words_as_bytes(words);
        let rows = self.buffer(in_bytes.len() as u64)?;
        let node_bytes = (2 * leaves * DIGEST_STRIDE_BYTES) as u64;
        let nodes = self.buffer(node_bytes)?;
        let mut steps = vec![
            Step::Upload(&rows, in_bytes),
            Step::Zero(&nodes, DIGEST_STRIDE_BYTES as u64),
            Step::TimerStart,
        ];
        append_merkle_dispatches(&mut steps, &rows, &nodes, leaves, leaf_words)?;
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&nodes, 0, node_bytes));
        let host_nodes = self.run_with(&steps, |slices| unpack_digests(slices[0]))?;
        Ok(GpuMerkle { nodes: host_nodes, leaves })
    }

    /// Build the tree over rows of `leaf_len` field elements (`hash_field_leaf::<Fp>`).
    pub fn merkle_tree_fp(&self, rows: &[Fp], leaf_len: usize) -> Result<GpuMerkle, Error> {
        self.with_fp_words(rows, |words| self.merkle_tree_words(words, leaf_len))
    }

    /// Build a VRAM-resident 32-byte tree-salted, index-tweaked [`GpuSaltedMerkleTree`] over rows
    /// of `leaf_words` 8-byte LE words, bit-identical to [`dsig_field::merkle::SaltedMerkleTree`].
    pub fn merkle_tree_salted_resident_words(
        &self,
        words: &[u64],
        leaf_words: usize,
        tree_salt: Digest32,
    ) -> Result<GpuSaltedMerkleTree, Error> {
        let leaves = check_leaf_shape(words.len(), leaf_words)?;
        let in_bytes = words_as_bytes(words);
        let rows = self.buffer(in_bytes.len() as u64)?;
        let node_bytes = (2 * leaves * DIGEST32_STRIDE_BYTES) as u64;
        let nodes = self.buffer(node_bytes)?;
        let cap_count = (2 * leaves).min(CAP_NODES);
        let cap_bytes = (cap_count * DIGEST32_STRIDE_BYTES) as u64;
        let mut steps = vec![
            Step::Upload(&rows, in_bytes),
            Step::Upload(&nodes, &tree_salt),
            Step::TimerStart,
        ];
        append_salted_merkle_dispatches(&mut steps, &rows, &nodes, leaves, leaf_words)?;
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&nodes, 0, cap_bytes));
        let cap = self.run_with(&steps, |slices| unpack_digests32(slices[0]))?;
        drop(steps);
        let root = cap[1];
        Ok(GpuSaltedMerkleTree { buffer: nodes, leaves, salt: tree_salt, root, cap })
    }

    /// Build a VRAM-resident 32-byte salted [`GpuSaltedMerkleTree`] over rows of `leaf_len` `Fp`s.
    pub fn merkle_tree_salted_resident_fp(
        &self,
        rows: &[Fp],
        leaf_len: usize,
        tree_salt: Digest32,
    ) -> Result<GpuSaltedMerkleTree, Error> {
        self.with_fp_words(rows, |words| self.merkle_tree_salted_resident_words(words, leaf_len, tree_salt))
    }
}

#[inline]
pub(crate) fn unpack_digests32(bytes: &[u8]) -> Vec<Digest32> {
    assert!(bytes.len().is_multiple_of(DIGEST32_STRIDE_BYTES));
    bytes
        .chunks_exact(DIGEST32_STRIDE_BYTES)
        .map(|chunk| chunk.try_into().unwrap())
        .collect()
}

/// A VRAM-resident 32-byte tree-salted, index-tweaked `TurboSHAKE256` Merkle tree
/// (`nodes[0]` stores `tree_salt`, `nodes[1]` is the root).
pub struct GpuSaltedMerkleTree {
    pub(crate) buffer: Buffer,
    pub(crate) leaves: usize,
    pub(crate) salt: Digest32,
    pub(crate) root: Digest32,
    pub(crate) cap: Vec<Digest32>,
}

impl GpuSaltedMerkleTree {
    #[inline]
    pub fn root(&self) -> Digest32 {
        self.root
    }

    #[inline]
    pub fn salt(&self) -> Digest32 {
        self.salt
    }

    #[inline]
    pub fn num_leaves(&self) -> usize {
        self.leaves
    }

    /// Gather only the Steiner/Octopus-deduplicated 32-byte sibling digests for sorted, strictly
    /// increasing `indices`.
    pub fn open(&self, dev: &Device, indices: &[usize]) -> Result<Vec<Digest32>, Error> {
        check_open_indices(self.leaves, indices)?;
        let sib_nodes = octopus_sibling_nodes(self.leaves, indices);
        if sib_nodes.is_empty() {
            return Ok(Vec::new());
        }
        let mut remote_offsets: Vec<u64> = Vec::new();
        for &node in &sib_nodes {
            if node >= self.cap.len() {
                remote_offsets.push((node * DIGEST32_STRIDE_BYTES) as u64);
            }
        }
        if remote_offsets.is_empty() {
            return Ok(sib_nodes.into_iter().map(|n| self.cap[n]).collect());
        }
        let remote = dev.run_with(
            &[Step::DownloadGather(&self.buffer, &remote_offsets, DIGEST32_STRIDE_BYTES as u64)],
            |slices| unpack_digests32(slices[0]),
        )?;
        let mut r_it = remote.into_iter();
        let mut out = Vec::with_capacity(sib_nodes.len());
        for node in sib_nodes {
            if node < self.cap.len() {
                out.push(self.cap[node]);
            } else {
                out.push(r_it.next().expect("gathered sibling"));
            }
        }
        Ok(out)
    }

    /// Download 32-byte leaf digests at `indices`.
    pub fn leaf_digests(&self, dev: &Device, indices: &[usize]) -> Result<Vec<Digest32>, Error> {
        let offsets = leaf_offsets(self.leaves, indices, DIGEST32_STRIDE_BYTES)?;
        if offsets.is_empty() {
            return Ok(Vec::new());
        }
        if indices.iter().all(|&i| self.leaves + i < self.cap.len()) {
            return Ok(indices.iter().map(|&i| self.cap[self.leaves + i]).collect());
        }
        dev.run_with(
            &[Step::DownloadGather(&self.buffer, &offsets, DIGEST32_STRIDE_BYTES as u64)],
            |slices| unpack_digests32(slices[0]),
        )
    }
}

pub(crate) fn append_salted_merkle_dispatches<'a>(
    steps: &mut Vec<Step<'a>>,
    rows: &'a Buffer,
    nodes: &'a Buffer,
    leaves: usize,
    leaf_words: usize,
) -> Result<(), Error> {
    let leaves32 = crate::to_u32(leaves, "leaves")?;
    steps.push(Step::Dispatch(
        Kernel::SaltedMerkleLeaf,
        vec![rows, nodes],
        [leaves32, crate::to_u32(leaf_words, "leaf_words")?, DOMAIN_SALTED_LEAF as u32, 0],
        crate::groups64(leaves)?,
    ));
    let mut width = leaves / 2;
    while width >= 1 {
        let w32 = width as u32;
        steps.push(Step::Dispatch(
            Kernel::SaltedMerkleNode,
            vec![nodes],
            [w32, w32, DOMAIN_SALTED_NODE as u32, 0],
            crate::groups64(width)?,
        ));
        width /= 2;
    }
    Ok(())
}

#[cfg(test)]
mod index_tests {
    use super::*;

    #[test]
    #[ignore = "requires a Vulkan driver with shaderInt64"]
    fn pooled_transfers_and_merkle_gathers_respect_logical_bounds() {
        let device = Device::open().unwrap();
        let large = device.buffer(512).unwrap();
        device.run_with(&[Step::Upload(&large, &[0xa5; 512])], |_| ()).unwrap();
        drop(large);
        let small = device.buffer(32).unwrap();
        device.run_with(&[Step::Upload(&small, &[0x5a; 32]), Step::Download(&small, 0, 32)], |data| {
            assert_eq!(data[0], &[0x5a; 32]);
        }).unwrap();
        let overrun = device.run_with(&[Step::Download(&small, 31, 2)], |_| ());
        assert!(matches!(overrun, Err(Error::Vulkan(crate::VulkanError::OutOfBounds))));
        // `small` came from a pooled >= 512 B bucket, yet `logical_size == 32` (4 words):
        // dispatching `merkle_tree_from_buffer` for 8 words (64 B) must reject with OutOfBounds
        // instead of reading past the SSBO descriptor range.
        assert!(small.capacity() >= 64 && small.size() == 32);
        assert!(matches!(
            device.merkle_tree_from_buffer(&small, 8, 1),
            Err(Error::Vulkan(crate::VulkanError::OutOfBounds))
        ));

        let words = [1, 2, 3, 4];
        let tree = device.merkle_tree_resident_words(&words, 1).unwrap();
        assert_eq!(tree.cap[0], [0u8; 50], "nodes[0] must be zeroed");
        assert_eq!(tree.root(), crate::cpu::merkle_tree_words(&words, 1).unwrap().root());
        let salted = device.merkle_tree_salted_resident_words(&words, 1, [7; 32]).unwrap();
        assert_eq!(tree.leaf_digests(&device, &[0, 3]).unwrap().len(), 2);
        assert_eq!(salted.leaf_digests(&device, &[0, 3]).unwrap().len(), 2);
        assert!(matches!(tree.leaf_digests(&device, &[4]), Err(Error::Shape(_))));
        assert!(matches!(salted.leaf_digests(&device, &[4]), Err(Error::Shape(_))));
    }

    #[test]
    fn gather_indices_must_be_unique_ordered_and_in_bounds() {
        assert!(check_open_indices(4, &[]).is_ok());
        assert!(check_open_indices(4, &[0, 3]).is_ok());
        for indices in [&[4][..], &[usize::MAX], &[2, 1], &[0, 0]] {
            assert!(matches!(check_open_indices(4, indices), Err(Error::Shape(_))));
        }
    }
}
