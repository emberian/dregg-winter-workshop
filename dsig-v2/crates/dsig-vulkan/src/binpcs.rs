//! Phase-F 48-byte addressed `BinMerkleTree`, `GF(2^64)` Möbius + Lin–Chung–Han additive
//! Reed–Solomon coset encoder, and VRAM-resident BaseFold lockstep sumcheck + codeword folding
//! GPU provers for `BinPcs`, `PrefixBinPcs` (transparent, hiding, and split DA/trace), and
//! `UniformPlan` (`ZKU1`).
//!
//! Zero silent CPU fallbacks: every GPU entry point requires a Vulkan device with `shaderInt64`
//! and compute subgroup size 32 (`VK_EXT_subgroup_size_control`), returning a typed [`Error`]
//! otherwise. Commitments, transcripts, and proof bytes are 100% bit-for-bit identical to the
//! CPU reference provers in `dsig-binfield`.
//!
//! A code, a tree or a coefficient table longer than the device's largest storage buffer is held in
//! several ([`crate::tiles`]). What stays one buffer: the opening's folded tables of
//! `2^(word_vars - k0)` elements of the challenge field, `k0` the first fold (a commitment they would
//! not fit is refused), and the coefficients and row weights of a [`PrefixBinPcs`].

use std::cell::Cell;
use std::rc::Rc;

use dsig_binfield::merkle::{BIN_DIGEST_BYTES, BinDigest, BinMerkleHash};
use dsig_binfield::pcs::prefix::{
    AcceleratedPrefixProverState, PrefixBinPcs, PrefixBinPcsAccelerator, PrefixBinPcsProof,
    PrefixHidingError, PrefixOpeningCoins, PrefixProverState, SplitPrefixBinPcsProof,
    SplitPrefixCommitment, TREE_SPLIT_TRACE, bind_split_statement_for_open,
};
use dsig_binfield::pcs::uniform::{UniformError, UniformPlan};
use dsig_binfield::pcs::first_stage::{self, After, ClaimBanks, Column, StageClaim, StageCoeffs, StageColumns, WordStage};
use dsig_binfield::pcs::{
    AcceleratedBinProverState, AcceleratedOpening, BinCommitment, BinPcsAccelerator, BinPcsError, BinPcsParams,
    BinPcsProof, BinProverState, BoundStatement, OpeningCoins, OpeningEncoding, PhiLut, Subspaces,
    TreeOpening, WordClaim, powers_alpha,
};
use dsig_binfield::poly::{StreamingEq, eq_table};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, ChallengeField, GF2_64};

use crate::merkle::{check_open_indices, octopus_sibling_nodes};
use crate::tiles::{self, Coeffs, Encoder, Leaves, Tiled, append_leaves, append_levels, append_mobius, run_in_jobs};
use crate::{Buffer, Device, Error, Kernel, Step, View, Wide, bytes_exts, copy_bytes_to_words, to_u32, u32s_as_bytes, words_as_bytes};

/// Exact byte stride of a Phase-F 48-byte addressed binary Merkle digest (`6` `u64` words, zero padding).
pub(crate) const BIN_DIGEST_STRIDE_BYTES: usize = BIN_DIGEST_BYTES;
/// Cached upper-tree cap (`2048` nodes = `96 KiB`, top 10 levels kept in host RAM).
const CAP_NODES: usize = 2048;
/// Sumcheck GPU-to-CPU handoff threshold (`1024` elements, `40 KiB` per table at `GF(2^320)`).
const GPU_SUMCHECK_TAIL_ELEMS: usize = 1024;
/// Maximum workgroups for atomicXor reduction kernels (balances occupancy vs atomic contention).
const MAX_ATOMIC_GROUPS: usize = 2048;

const MODE_MOBIUS_LDS: u32 = 0;
const MODE_MOBIUS_GLOBAL: u32 = 1;
const MODE_PACK_PREFIX_FIBERS: u32 = 2;
const MODE_INTERLEAVE_EXT: u32 = 3;
const MODE_DEINTERLEAVE_EXT: u32 = 4;

const MODE_LANE_EVALS: u32 = 0;
const MODE_BUILD_W_SINGLE: u32 = 1;
const MODE_ACCUM_U: u32 = 2;
const MODE_APPLY_PHI_INPLACE: u32 = 3;
const MODE_ADD_WORD_DUAL: u32 = 4;

const MODE_SC_MSG_EXT: u32 = 2;
const MODE_SC_FOLD_EXT: u32 = 3;
const MODE_SC_ROW_MSG_GF64: u32 = 4;
const MODE_SC_ROW_FOLD_GF64: u32 = 5;
const MODE_SC_ROW_MSG_EXT: u32 = 6;
const MODE_SC_ROW_FOLD_EXT: u32 = 7;

#[inline(always)]
pub(crate) fn check_sg32(dev: &Device) -> Result<(), Error> {
    if !dev.info().has_subgroup_size_control_32 {
        return Err(Error::Unsupported(
            "VK_EXT_subgroup_size_control (compute subgroup size 32) not supported on this GPU",
        ));
    }
    Ok(())
}

#[inline]
pub(crate) fn groups_capped(dev: &Device, want: usize) -> Result<u32, Error> {
    let cap = (dev.info().max_work_group_count_x as usize).min(65535).max(1);
    to_u32(want.clamp(1, cap), "workgroups")
}

#[inline]
fn atomic_groups(dev: &Device, items: usize, elems_per_wg: usize) -> Result<u32, Error> {
    let cap = (dev.info().max_work_group_count_x as usize).min(MAX_ATOMIC_GROUPS).max(1);
    to_u32(items.div_ceil(elems_per_wg).clamp(1, cap), "atomic workgroups")
}

#[inline]
fn unpack_bin_digests(bytes: &[u8]) -> Vec<BinDigest> {
    assert!(bytes.len().is_multiple_of(BIN_DIGEST_STRIDE_BYTES));
    bytes
        .chunks_exact(BIN_DIGEST_STRIDE_BYTES)
        .map(|chunk| chunk.try_into().unwrap())
        .collect()
}

/// `e`'s limbs as u32 pairs, low half first (the kernels' `BX_U32` words of an element).
#[inline]
fn encode_ext_u32<E: ChallengeField>(e: E, dst: &mut [u32]) {
    for (c, w) in e.words().iter().enumerate() {
        dst[2 * c] = w.0 as u32;
        dst[2 * c + 1] = (w.0 >> 32) as u32;
    }
}

#[inline]
fn pack_exts_u32<E: ChallengeField>(xs: &[E]) -> Vec<u32> {
    let n = 2 * E::WORDS;
    let mut out = vec![0u32; xs.len() * n];
    for (i, &e) in xs.iter().enumerate() {
        encode_ext_u32(e, &mut out[n * i..n * (i + 1)]);
    }
    out
}

#[inline]
fn unpack_exts_bytes<E: ChallengeField>(bytes: &[u8]) -> Vec<E> {
    bytes_exts(bytes)
}

#[inline]
fn pack_gf64_words(xs: &[GF2_64]) -> Vec<u64> {
    xs.iter().map(|x| x.0).collect()
}

/// Pack `Subspaces` bases and coset offsets for `0..steps` into stride-32 `u64` entries:
/// `out[s * 32 + 0] = offsets[s]`, `out[s * 32 + 1 + i] = twiddle_basis[s][i]`.
pub(crate) fn pack_subspaces(subs: &Subspaces, steps: usize) -> Vec<u64> {
    pack_subspaces_from(subs, 0, steps)
}

/// [`pack_subspaces`] of the steps `first .. first + steps`, step `first` at index 0: the
/// twiddles of a transform on the step-`first` domain.
pub(crate) fn pack_subspaces_from(subs: &Subspaces, first: usize, steps: usize) -> Vec<u64> {
    let mut out = vec![0u64; steps.max(1) * 32];
    for s in 0..steps {
        let base = s * 32;
        out[base] = subs.twiddle(first + s, 0).0;
        let basis = subs.step_basis(first + s);
        assert!(basis.len() <= 31, "Subspaces dimension exceeds 31-bit GPU index range");
        for (i, &b) in basis.iter().enumerate() {
            out[base + 1 + i] = b.0;
        }
    }
    out
}

/// Where a stage's folded polynomial (its low novel-basis coefficients) lives.
enum StagePoly<'a, E> {
    Device(&'a Buffer),
    Host(&'a [E]),
}

/// Pack the 4-bit nibble lookup table for `phi_alpha(x)`, `pows` the images of the basis:
/// `BITS / 4 x 16` elements (51.2 KiB at `GF(2^320)`, 18 KiB at `GF(2^192)`).
fn pack_phi_nibble_lut<E: ChallengeField>(pows: &E::Bits<E>) -> Vec<u32> {
    let pows = pows.as_ref();
    let (groups, n) = (E::BITS / 4, 2 * E::WORDS);
    let mut out = vec![0u32; groups * 16 * n];
    for nib_g in 0..groups {
        let base_bit = 4 * nib_g;
        let mut tab = [E::ZERO; 16];
        for v in 1..16usize {
            tab[v] = tab[v & (v - 1)] ^ pows[base_bit + v.trailing_zeros() as usize];
        }
        for (v, &e) in tab.iter().enumerate() {
            let off = (nib_g * 16 + v) * n;
            encode_ext_u32(e, &mut out[off..off + n]);
        }
    }
    out
}

// ------------------------------------------------------------------------------------------------
// Phase-F 48-Byte Addressed GPU Merkle Tree (`BinMerkleTree`, `TREE = 0..S-1`, `0x80`)
// ------------------------------------------------------------------------------------------------

/// A VRAM-resident Phase-F 48-byte addressed `TurboSHAKE256` Merkle tree, bit-identical to
/// `dsig_binfield::merkle::BinMerkleTree`.
pub struct GpuBinMerkleTree {
    nodes: Tiled,
    tree_id: u64,
    leaves: usize,
    root: BinDigest,
    cap: Vec<BinDigest>,
}

impl GpuBinMerkleTree {
    /// The tree of a hashed heap `nodes` and its first nodes `cap` ([`cap_steps`]).
    fn hashed(nodes: Tiled, tree_id: u64, leaves: usize, cap: Vec<BinDigest>) -> Self {
        Self { nodes, tree_id, leaves, root: cap[1], cap }
    }

    #[inline]
    pub fn tree(&self) -> u64 {
        self.tree_id
    }

    #[inline]
    pub fn root(&self) -> BinDigest {
        self.root
    }

    #[inline]
    pub fn num_leaves(&self) -> usize {
        self.leaves
    }

    /// The `2^min(depth, height)` canopy nodes `depth` levels below the root, left to right.
    pub fn level(&self, dev: &Device, depth: usize) -> Result<Vec<BinDigest>, Error> {
        let height = self.leaves.trailing_zeros() as usize;
        let d = depth.min(height);
        let start = 1usize << d;
        let end = 2usize << d;
        if end <= self.cap.len() {
            return Ok(self.cap[start..end].to_vec());
        }
        dev.run_with(&self.nodes.read_steps(start, end - start), tiles::digests)
    }

    /// Gather only the Steiner/Octopus-deduplicated 48-byte sibling digests for sorted, strictly
    /// increasing `indices` (`< 100 KiB` over PCIe instead of downloading the full node heap).
    pub fn open(&self, dev: &Device, indices: &[usize]) -> Result<Vec<BinDigest>, Error> {
        check_open_indices(self.leaves, indices)?;
        let sib_nodes = octopus_sibling_nodes(self.leaves, indices);
        if sib_nodes.is_empty() {
            return Ok(Vec::new());
        }
        self.gather_nodes(dev, &sib_nodes)
    }

    /// Gather per-query canopy-path siblings (for `OpeningEncoding::CanopyPaths`) for `drawn`
    /// indices (preserving drawn order & repeats) stopping `depth` levels below the root, in ONE
    /// batched PCIe gather submission.
    pub fn paths(&self, dev: &Device, drawn: &[usize], depth: usize) -> Result<Vec<BinDigest>, Error> {
        let height = self.leaves.trailing_zeros() as usize;
        let d = depth.min(height);
        let path_len = height - d;
        if path_len == 0 || drawn.is_empty() {
            return Ok(Vec::new());
        }
        let mut nodes = Vec::with_capacity(drawn.len() * path_len);
        for &idx in drawn {
            if idx >= self.leaves {
                return Err(Error::Shape(format!("leaf index {idx} >= {}", self.leaves)));
            }
            let mut node = self.leaves + idx;
            for _ in d..height {
                nodes.push(node ^ 1);
                node /= 2;
            }
        }
        self.gather_nodes(dev, &nodes)
    }

    /// Download leaf digests at arbitrary `indices` (preserving order).
    pub fn leaf_digests(&self, dev: &Device, indices: &[usize]) -> Result<Vec<BinDigest>, Error> {
        if indices.iter().any(|&i| i >= self.leaves) {
            return Err(Error::Shape("leaf index exceeds the leaf count".into()));
        }
        let nodes: Vec<usize> = indices.iter().map(|&i| self.leaves + i).collect();
        self.gather_nodes(dev, &nodes)
    }

    /// Download the full `2 * leaves` heap into host RAM (testing / diagnostics).
    pub fn download_all(&self, dev: &Device) -> Result<Vec<BinDigest>, Error> {
        dev.run_with(&self.nodes.read_steps(0, 2 * self.leaves), tiles::digests)
    }

    fn gather_nodes(&self, dev: &Device, nodes: &[usize]) -> Result<Vec<BinDigest>, Error> {
        let remote: Vec<usize> = nodes.iter().copied().filter(|&n| n >= self.cap.len()).collect();
        let mut r_it = unpack_bin_digests(&self.nodes.gather(dev, &remote, 1)?).into_iter();
        let mut out = Vec::with_capacity(nodes.len());
        for &node in nodes {
            if node < self.cap.len() {
                out.push(self.cap[node]);
            } else {
                out.push(r_it.next().expect("gathered sibling"));
            }
        }
        Ok(out)
    }
}

/// Hash the tree of the `leaves` leaves of `rows` into its heap `nodes` ([`Tiled::heap`]).
#[allow(clippy::too_many_arguments)]
fn append_bin_merkle_dispatches<'a>(
    dev: &Device,
    steps: &mut Vec<Step<'a>>,
    rows: &'a Buffer,
    nodes: &'a Tiled,
    leaves: usize,
    leaf_words: usize,
    tree_id: u64,
    row_stride: usize,
    suite: BinMerkleHash,
) -> Result<(), Error> {
    append_leaves(dev, steps, rows, Leaves { of: leaves, first: 0, count: leaves, leaf_words, row_stride }, nodes, tree_id, suite)?;
    append_levels(dev, steps, nodes, leaves, tree_id, suite)
}

/// The zero fill of the heap's unused entry 0, which the cap's download reads.
fn zero_entry(nodes: &Tiled) -> Step<'_> {
    Step::Zero(&nodes.tiles()[0], BIN_DIGEST_STRIDE_BYTES as u64)
}

/// The download of the upper tree a [`GpuBinMerkleTree`] keeps on the host.
fn cap_steps(nodes: &Tiled, leaves: usize) -> Vec<Step<'_>> {
    nodes.read_steps(0, (2 * leaves).min(CAP_NODES))
}

// ------------------------------------------------------------------------------------------------
// Möbius + LCH Additive-RS Coset Dispatches
// ------------------------------------------------------------------------------------------------

pub(crate) fn append_mobius_dispatches<'a>(
    dev: &Device,
    steps: &mut Vec<Step<'a>>,
    data: &'a Buffer,
    dummy: &'a Buffer,
    num_rows: usize,
    m: usize,
) -> Result<(), Error> {
    if m == 0 || num_rows == 0 {
        return Ok(());
    }
    let blk_bits = m.min(11);
    let total_blocks = num_rows << (m - blk_bits);
    steps.push(Step::Dispatch8(
        Kernel::BinPcsMobius,
        vec![data, dummy, dummy],
        [
            MODE_MOBIUS_LDS,
            to_u32(num_rows, "num_rows")?,
            to_u32(m, "m")?,
            0,
            0,
            0,
            0,
            0,
        ],
        groups_capped(dev, total_blocks)?,
    ));
    let mut b0 = 11usize;
    while b0 < m {
        let k = (m - b0).min(4);
        let total_groups = num_rows << (m - k);
        steps.push(Step::Dispatch8(
            Kernel::BinPcsMobius,
            vec![data, dummy, dummy],
            [
                MODE_MOBIUS_GLOBAL,
                to_u32(num_rows, "num_rows")?,
                to_u32(m, "m")?,
                to_u32(b0, "b0")?,
                to_u32(k, "k_bits")?,
                0,
                0,
                0,
            ],
            groups_capped(dev, total_groups.div_ceil(256))?,
        ));
        b0 += k;
    }
    Ok(())
}

/// Append LCH Additive-RS FFT dispatches over `num_rows` rows (`2^m` novel-basis coeffs -> `2^d`
/// evaluations). Returns `false` if final codeword lands in `buf_a`, `true` if in `buf_b`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn append_lch_fft_dispatches<'a>(
    dev: &Device,
    steps: &mut Vec<Step<'a>>,
    coeffs: &'a Buffer,
    buf_a: &'a Buffer,
    buf_b: Option<&'a Buffer>,
    tw_buf: &'a Buffer,
    num_rows: usize,
    m: usize,
    d: usize,
) -> Result<bool, Error> {
    append_lch_fft_at(dev, steps, coeffs, buf_a, buf_b, tw_buf, num_rows, m, d, 0)
}

/// [`append_lch_fft_dispatches`] onto the evaluations `coset 2^d .. (coset + 1) 2^d` of a longer
/// code, `tw_buf` the longer code's twiddles.
#[allow(clippy::too_many_arguments)]
pub(crate) fn append_lch_fft_at<'a>(
    dev: &Device,
    steps: &mut Vec<Step<'a>>,
    coeffs: &'a Buffer,
    buf_a: &'a Buffer,
    buf_b: Option<&'a Buffer>,
    tw_buf: &'a Buffer,
    num_rows: usize,
    m: usize,
    d: usize,
    coset: usize,
) -> Result<bool, Error> {
    let coset = to_u32(coset, "coset")?;
    let c = d.min(10);
    let s_cache = if d > c { (d - c).min(m) } else { 0 };
    let total_tiles = num_rows << (d - c);
    steps.push(Step::Dispatch8(
        Kernel::BinPcsLchFft,
        vec![coeffs, buf_a, tw_buf],
        [
            0u32,
            to_u32(num_rows, "num_rows")?,
            to_u32(m, "m")?,
            to_u32(d, "d")?,
            to_u32(s_cache, "s_cache")?,
            coset,
            0,
            0,
        ],
        groups_capped(dev, total_tiles)?,
    ));
    let mut s = s_cache;
    let mut flip = false;
    while s > 0 {
        let b_buf = buf_b.expect("ping-pong FFT buffer required when s_cache > 0");
        let g = s.min(3);
        let s_top = s - 1;
        let total_chunks = num_rows << (d - g - 5);
        let (src, dst) = if !flip { (buf_a, b_buf) } else { (b_buf, buf_a) };
        steps.push(Step::Dispatch8(
            Kernel::BinPcsLchFftGlobal,
            vec![src, dst, tw_buf],
            [
                g as u32,
                to_u32(num_rows, "num_rows")?,
                to_u32(m, "m")?,
                to_u32(d, "d")?,
                to_u32(s_top, "s_top")?,
                coset,
                0,
                0,
            ],
            groups_capped(dev, total_chunks.div_ceil(4))?,
        ));
        flip = !flip;
        s -= g;
    }
    Ok(flip)
}

/// The global passes of [`append_lch_fft_dispatches`]: the code lands in `buf_a` after an even number.
pub(crate) fn lch_fft_passes(m: usize, d: usize) -> usize {
    (d - d.min(10)).min(m).div_ceil(3)
}

#[inline]
fn fft_needs_pingpong(m: usize, d: usize) -> bool {
    lch_fft_passes(m, d) > 0
}

// ------------------------------------------------------------------------------------------------
// Direct Device Kernel APIs (BinMerkleTree, Möbius, LCH FFT, BaseFold Code Fold)
// ------------------------------------------------------------------------------------------------

impl Device {
    /// Build a VRAM-resident Phase-F 48-byte addressed [`GpuBinMerkleTree`] directly over an
    /// already device-resident `rows` buffer (`row_stride == 0` for fiber-major, `leaves` for
    /// row-major Prefix codewords).
    pub fn bin_merkle_tree_from_buffer(
        &self,
        tree_id: u64,
        rows: &Buffer,
        leaves: usize,
        leaf_words: usize,
        row_stride: usize,
        suite: BinMerkleHash,
    ) -> Result<GpuBinMerkleTree, Error> {
        if leaves == 0 || !leaves.is_power_of_two() || leaf_words == 0 {
            return Err(Error::Shape(format!(
                "invalid binary Merkle shape: leaves={leaves}, leaf_words={leaf_words}"
            )));
        }
        let need_words: u64 = if row_stride == 0 {
            (leaves as u64)
                .checked_mul(leaf_words as u64)
                .ok_or(Error::Vulkan(crate::VulkanError::OutOfBounds))?
        } else {
            if row_stride < leaves {
                return Err(Error::Shape(format!(
                    "strided binary Merkle row_stride {row_stride} < leaves {leaves}"
                )));
            }
            ((leaf_words - 1) as u64)
                .checked_mul(row_stride as u64)
                .and_then(|base| base.checked_add(leaves as u64))
                .ok_or(Error::Vulkan(crate::VulkanError::OutOfBounds))?
        };
        let need_bytes = need_words
            .checked_mul(8)
            .ok_or(Error::Vulkan(crate::VulkanError::OutOfBounds))?;
        if need_bytes > rows.size() {
            return Err(Error::Vulkan(crate::VulkanError::OutOfBounds));
        }
        let nodes = Tiled::heap(self, leaves, tiles::chunk_bytes(self.info()))?;
        let mut steps = vec![zero_entry(&nodes), Step::TimerStart];
        append_bin_merkle_dispatches(self, &mut steps, rows, &nodes, leaves, leaf_words, tree_id, row_stride, suite)?;
        steps.push(Step::TimerStop);
        steps.extend(cap_steps(&nodes, leaves));
        let cap = self.run_with(&steps, tiles::digests)?;
        drop(steps);
        Ok(GpuBinMerkleTree::hashed(nodes, tree_id, leaves, cap))
    }

    /// Build a VRAM-resident 48-byte addressed [`GpuBinMerkleTree`] over `GF2_64` fibers.
    pub fn bin_merkle_tree_gf64(
        &self,
        tree_id: u64,
        values: &[GF2_64],
        width: usize,
        suite: BinMerkleHash,
    ) -> Result<GpuBinMerkleTree, Error> {
        if width == 0 || !values.len().is_multiple_of(width) {
            return Err(Error::Shape(format!("{} GF2_64s not divisible by width {width}", values.len())));
        }
        let leaves = values.len() / width;
        let raw = pack_gf64_words(values);
        let rows = self.buffer((raw.len() * 8) as u64)?;
        let nodes = Tiled::heap(self, leaves, tiles::chunk_bytes(self.info()))?;
        let mut steps = vec![
            Step::Upload(&rows, words_as_bytes(&raw)),
            zero_entry(&nodes),
            Step::TimerStart,
        ];
        append_bin_merkle_dispatches(self, &mut steps, &rows, &nodes, leaves, width, tree_id, 0, suite)?;
        steps.push(Step::TimerStop);
        steps.extend(cap_steps(&nodes, leaves));
        let cap = self.run_with(&steps, tiles::digests)?;
        drop(steps);
        Ok(GpuBinMerkleTree::hashed(nodes, tree_id, leaves, cap))
    }

    /// Build a VRAM-resident 48-byte addressed [`GpuBinMerkleTree`] over fibers of a challenge field.
    pub fn bin_merkle_tree_ext<E: ChallengeField>(
        &self,
        tree_id: u64,
        values: &[E],
        width: usize,
        suite: BinMerkleHash,
    ) -> Result<GpuBinMerkleTree, Error> {
        if width == 0 || !values.len().is_multiple_of(width) {
            return Err(Error::Shape(format!("{} elements not divisible by width {width}", values.len())));
        }
        let leaves = values.len() / width;
        let raw = pack_exts_u32(values);
        let rows = self.buffer((raw.len() * 4) as u64)?;
        let nodes = Tiled::heap(self, leaves, tiles::chunk_bytes(self.info()))?;
        let mut steps = vec![
            Step::Upload(&rows, u32s_as_bytes(&raw)),
            zero_entry(&nodes),
            Step::TimerStart,
        ];
        append_bin_merkle_dispatches(self, &mut steps, &rows, &nodes, leaves, width * E::WORDS, tree_id, 0, suite)?;
        steps.push(Step::TimerStop);
        steps.extend(cap_steps(&nodes, leaves));
        let cap = self.run_with(&steps, tiles::digests)?;
        drop(steps);
        Ok(GpuBinMerkleTree::hashed(nodes, tree_id, leaves, cap))
    }

    /// Evaluate the `GF(2^64)` binary Möbius transform on `words` (`2^m` words) on the GPU.
    pub fn binpcs_mobius_gf64(&self, words: &[u64]) -> Result<Vec<GF2_64>, Error> {
        if words.is_empty() || !words.len().is_power_of_two() {
            return Err(Error::Shape(format!("mobius length {} must be a power of two", words.len())));
        }
        let m = words.len().trailing_zeros() as usize;
        let bytes = (words.len() * 8) as u64;
        let buf = self.buffer(bytes)?;
        let dummy = self.buffer(16)?;
        let mut steps = vec![Step::Upload(&buf, words_as_bytes(words)), Step::TimerStart];
        append_mobius_dispatches(self, &mut steps, &buf, &dummy, 1, m)?;
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&buf, 0, bytes));
        let out_words = self.run_with(&steps, |slices| copy_bytes_to_words(slices[0]))?;
        Ok(out_words.into_iter().map(GF2_64).collect())
    }

    /// Evaluate the Lin–Chung–Han additive Reed–Solomon coset encoder (`2^m` novel-basis
    /// coefficients -> `2^d` `GF2_64` codeword symbols) on the GPU.
    pub fn binpcs_additive_fft(
        &self,
        coeffs: &[GF2_64],
        d: usize,
        subs: &Subspaces,
    ) -> Result<Vec<GF2_64>, Error> {
        check_sg32(self)?;
        if coeffs.is_empty() || !coeffs.len().is_power_of_two() {
            return Err(Error::Shape("coeffs length must be a power of two".into()));
        }
        let m = coeffs.len().trailing_zeros() as usize;
        if d < m || d > 28 {
            return Err(Error::Shape(format!("invalid FFT shape m={m}, d={d}")));
        }
        let raw = pack_gf64_words(coeffs);
        let tw = pack_subspaces(subs, m);
        let coeffs_buf = self.buffer((raw.len() * 8) as u64)?;
        let tw_buf = self.buffer((tw.len() * 8) as u64)?;
        let code_bytes = (1u64 << d) * 8;
        let buf_a = self.buffer(code_bytes)?;
        let buf_b = if fft_needs_pingpong(m, d) { Some(self.buffer(code_bytes)?) } else { None };
        let mut steps = vec![
            Step::Upload(&coeffs_buf, words_as_bytes(&raw)),
            Step::Upload(&tw_buf, words_as_bytes(&tw)),
            Step::TimerStart,
        ];
        let in_b = append_lch_fft_dispatches(
            self,
            &mut steps,
            &coeffs_buf,
            &buf_a,
            buf_b.as_ref(),
            &tw_buf,
            1,
            m,
            d,
        )?;
        steps.push(Step::TimerStop);
        let final_buf = if in_b { buf_b.as_ref().unwrap() } else { &buf_a };
        steps.push(Step::Download(final_buf, 0, code_bytes));
        let out = self.run_with(&steps, |slices| copy_bytes_to_words(slices[0]))?;
        Ok(out.into_iter().map(GF2_64).collect())
    }

    /// Fold a Stage-0 `GF2_64` codeword by `steps` (`k in 1..=8`) into a codeword over the
    /// challenge field `E` on GPU.
    pub fn binpcs_fold_code_base<E: ChallengeField>(
        &self,
        code0: &[GF2_64],
        first: usize,
        fold_steps: &[(E, E)],
        subs: &Subspaces,
    ) -> Result<Vec<E>, Error> {
        check_sg32(self)?;
        let k = fold_steps.len();
        if !(1..=8).contains(&k) || code0.is_empty() || !code0.len().is_multiple_of(1 << k) {
            return Err(Error::Shape(format!("invalid base code fold: len={}, k={k}", code0.len())));
        }
        let n_out = code0.len() >> k;
        let raw = pack_gf64_words(code0);
        let tw = pack_subspaces(subs, first + k + 1);
        let coins = pack_fold_coins(fold_steps);
        let src_buf = self.buffer((raw.len() * 8) as u64)?;
        let dst_bytes = (n_out * E::BYTES) as u64;
        let dst_buf = self.buffer(dst_bytes)?;
        let tw_buf = self.buffer((tw.len() * 8) as u64)?;
        let coins_buf = self.buffer((coins.len() * 4) as u64)?;
        let fibers_per_wg = 128usize >> (k - 1);
        let groups = groups_capped(self, n_out.div_ceil(fibers_per_wg))?;
        let steps = [
            Step::Upload(&src_buf, words_as_bytes(&raw)),
            Step::Upload(&tw_buf, words_as_bytes(&tw)),
            Step::Upload(&coins_buf, u32s_as_bytes(&coins)),
            Step::TimerStart,
            Step::Dispatch8(
                Wide::BinPcsCodeFold.at::<E>(),
                vec![&src_buf, &dst_buf, &tw_buf, &coins_buf],
                [0u32, to_u32(n_out, "n_out")?, to_u32(first, "first")?, k as u32, 0, 0, 0, 0],
                groups,
            ),
            Step::TimerStop,
            Step::Download(&dst_buf, 0, dst_bytes),
        ];
        self.run_with(&steps, |slices| unpack_exts_bytes(slices[0]))
    }

    /// Fold an inner-stage codeword over the challenge field `E` by `steps` (`k in 1..=8`) on GPU.
    pub fn binpcs_fold_code_ext<E: ChallengeField>(
        &self,
        code: &[E],
        first: usize,
        fold_steps: &[(E, E)],
        subs: &Subspaces,
    ) -> Result<Vec<E>, Error> {
        check_sg32(self)?;
        let k = fold_steps.len();
        if !(1..=8).contains(&k) || code.is_empty() || !code.len().is_multiple_of(1 << k) {
            return Err(Error::Shape(format!("invalid ext code fold: len={}, k={k}", code.len())));
        }
        let n_out = code.len() >> k;
        let raw = pack_exts_u32(code);
        let tw = pack_subspaces(subs, first + k + 1);
        let coins = pack_fold_coins(fold_steps);
        let src_buf = self.buffer((raw.len() * 4) as u64)?;
        let dst_bytes = (n_out * E::BYTES) as u64;
        let dst_buf = self.buffer(dst_bytes)?;
        let tw_buf = self.buffer((tw.len() * 8) as u64)?;
        let coins_buf = self.buffer((coins.len() * 4) as u64)?;
        let fibers_per_wg = 128usize >> (k - 1);
        let groups = groups_capped(self, n_out.div_ceil(fibers_per_wg))?;
        let steps = [
            Step::Upload(&src_buf, u32s_as_bytes(&raw)),
            Step::Upload(&tw_buf, words_as_bytes(&tw)),
            Step::Upload(&coins_buf, u32s_as_bytes(&coins)),
            Step::TimerStart,
            Step::Dispatch8(
                Wide::BinPcsCodeFold.at::<E>(),
                vec![&src_buf, &dst_buf, &tw_buf, &coins_buf],
                [1u32, to_u32(n_out, "n_out")?, to_u32(first, "first")?, k as u32, 0, 0, 0, 0],
                groups,
            ),
            Step::TimerStop,
            Step::Download(&dst_buf, 0, dst_bytes),
        ];
        self.run_with(&steps, |slices| unpack_exts_bytes(slices[0]))
    }
}

fn pack_fold_coins<E: ChallengeField>(fold_steps: &[(E, E)]) -> Vec<u32> {
    let n = 2 * E::WORDS;
    let mut out = vec![0u32; fold_steps.len() * 2 * n];
    for (t, &(alpha, beta)) in fold_steps.iter().enumerate() {
        encode_ext_u32(alpha, &mut out[2 * n * t..2 * n * t + n]);
        encode_ext_u32(beta, &mut out[2 * n * t + n..2 * n * (t + 1)]);
    }
    out
}

/// `binpcs_sumcheck`'s parameters: `alpha`, `beta`, then the `GF(2^64)` scales as u32 pairs.
fn pack_sumcheck_params<E: ChallengeField>(alpha: E, beta: E, scales: &[GF2_64]) -> Vec<u32> {
    let n = 2 * E::WORDS;
    let mut out = vec![0u32; 2 * n + 64 * 2];
    encode_ext_u32(alpha, &mut out[0..n]);
    encode_ext_u32(beta, &mut out[n..2 * n]);
    for (r, &sc) in scales.iter().take(64).enumerate() {
        out[2 * n + 2 * r] = sc.0 as u32;
        out[2 * n + 2 * r + 1] = (sc.0 >> 32) as u32;
    }
    out
}

fn decode_sc_msg<E: ChallengeField>(bytes: &[u8]) -> ([E; 2], [E; 2]) {
    let v: Vec<E> = bytes_exts(bytes);
    ([v[0], v[1]], [v[2], v[3]])
}

// ------------------------------------------------------------------------------------------------
// CPU Tail Helpers (Exact Match to `dsig_binfield::pcs` for `n <= GPU_SUMCHECK_TAIL_ELEMS`)
// ------------------------------------------------------------------------------------------------

#[inline(always)]
fn times_y_odd_ext_cpu<E: ChallengeField>(p: &[E], x: usize, scales: &[GF2_64]) -> E {
    if x == 0 {
        return E::ZERO;
    }
    let r = x.trailing_zeros() as usize;
    let s = p[2 * x - 1] ^ p[2 * (x + (1 << r) - 1) + 1];
    if r == 0 { s } else { s.mul_gf64(scales[r]) }
}

fn cpu_round_msg<E: ChallengeField>(p: &[E], w: &[E], scales: Option<&[GF2_64]>) -> ([E; 2], [E; 2]) {
    let pairs = p.len() / 2;
    let (mut c0, mut c2, mut e0, mut e1) = (E::ZERO, E::ZERO, E::ZERO, E::ZERO);
    for x in 0..pairs {
        let pe = p[2 * x];
        let po = p[2 * x + 1];
        let we = w[2 * x];
        let ws = we ^ w[2 * x + 1];
        c0 ^= pe * ws;
        c2 ^= po * we;
        if let Some(sc) = scales {
            let t = times_y_odd_ext_cpu(p, x, sc);
            e0 ^= t * ws;
            e1 ^= t * we;
        }
    }
    ([c0, c2], [e0, e1])
}

fn cpu_fold_round<E: ChallengeField>(
    p: &[E],
    w: &[E],
    alpha: E,
    fold: Option<(E, &[GF2_64])>,
    next_scales: Option<&[GF2_64]>,
    compute_next: bool,
) -> (Vec<E>, Vec<E>, ([E; 2], [E; 2])) {
    let pairs = p.len() / 2;
    let mut np = vec![E::ZERO; pairs];
    let mut nw = vec![E::ZERO; pairs];
    for x in 0..pairs {
        let mut o = p[2 * x] ^ (alpha * p[2 * x + 1]);
        if let Some((beta, sc)) = fold {
            o ^= beta * times_y_odd_ext_cpu(p, x, sc);
        }
        np[x] = o;
        let we = w[2 * x];
        nw[x] = (we ^ w[2 * x + 1]) ^ (alpha * we);
    }
    let msg = if compute_next {
        cpu_round_msg(&np, &nw, next_scales)
    } else {
        ([E::ZERO; 2], [E::ZERO; 2])
    };
    (np, nw, msg)
}

#[inline]
fn sumcheck_challenge<E: ChallengeField>(t: &mut BinTranscript, claim: &mut E, [c0, c2]: [E; 2]) -> E {
    let c1 = *claim ^ c2;
    t.absorb_ext(b"binpcs/sumcheck", &[c0, c2]);
    let r: E = t.challenge_field();
    *claim = c0 ^ (r * (c1 ^ (r * c2)));
    r
}

#[inline]
fn fold_challenge<E: ChallengeField>(t: &mut BinTranscript, claim: &mut E, [c0, c2]: [E; 2], [e0, e1]: [E; 2]) -> (E, E) {
    let c1 = *claim ^ c2;
    t.absorb_ext(b"binpcs/sumcheck", &[c0, c2]);
    t.absorb_ext(b"binpcs/fold_terms", &[e0, e1]);
    let alpha: E = t.challenge_field();
    let beta: E = t.challenge_field();
    *claim = c0 ^ (alpha * (c1 ^ (alpha * c2))) ^ (beta * (e0 ^ (alpha * e1)));
    (alpha, beta)
}

fn for_each_inner_symbol(
    fibers: &[usize],
    k: usize,
    known: &[usize],
    mut f: impl FnMut(usize, usize, Option<usize>),
) {
    let width = 1usize << k;
    let mut at = 0usize;
    for (idx, &q) in fibers.iter().enumerate() {
        for off in 0..width {
            let pos = (q << k) | off;
            while at < known.len() && known[at] < pos {
                at += 1;
            }
            let elided = at < known.len() && known[at] == pos;
            f(idx, off, elided.then_some(at));
        }
    }
}

// ------------------------------------------------------------------------------------------------
// Telemetry + VRAM-Resident `BinPcs` GPU Prover State & Accelerator
// ------------------------------------------------------------------------------------------------

/// Cumulative GPU telemetry recorded by [`GpuBinPcsAccelerator`].
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct BinPcsGpuStats {
    pub commits: usize,
    pub opens: usize,
    pub prefix_commits: usize,
    pub prefix_opens: usize,
    /// Coefficient bytes downloaded by the host part of hiding prefix openings.
    pub hiding_coeff_bytes: u64,
    pub gpu_kernel_ms: f64,
    pub pow_grinds: usize,
    pub pow_gpu_kernel_ms: f64,
    pub gf64_rank_calls: usize,
    pub gf64_rank_gpu_kernel_ms: f64,
    /// Commitments whose codeword was held in several buffers ([`crate::tiles`]).
    pub tiled_commits: usize,
}

/// `DSIG_PCS_TRACE=1` prints each phase of a GPU opening to stderr: its wall milliseconds and
/// the GPU kernel milliseconds its jobs recorded (the timestamps of [`Device::last_kernel_ms`]).
struct GpuOpenTrace(Option<(std::time::Instant, f64)>);

impl GpuOpenTrace {
    fn start(stats: &Cell<BinPcsGpuStats>) -> Self {
        let on = std::env::var_os("DSIG_PCS_TRACE").is_some_and(|v| v != "0");
        Self(on.then(|| (std::time::Instant::now(), stats.get().gpu_kernel_ms)))
    }

    fn lap(&mut self, stats: &Cell<BinPcsGpuStats>, what: core::fmt::Arguments<'_>) {
        if let Some((t, kern)) = &mut self.0 {
            let now = stats.get().gpu_kernel_ms;
            eprintln!("[gpu-pcs] {:>9.3} ms  (kernels {:>8.3} ms)  {what}", t.elapsed().as_secs_f64() * 1e3, now - *kern);
            *t = std::time::Instant::now();
            *kern = now;
        }
    }
}

/// VRAM-resident prover state for monolithic `BinPcs` / `UniformPlan`: holds `coeffs`, `code0` and
/// `tree0` in device-local VRAM with zero host codeword copies.
pub struct GpuBinProverState {
    dev: Rc<Device>,
    stats: Rc<Cell<BinPcsGpuStats>>,
    params: BinPcsParams,
    commitment: BinCommitment,
    coeffs: Tiled,
    code0: Tiled,
    tree0: GpuBinMerkleTree,
    /// The most bytes of a buffer of a tiled table.
    chunk: u64,
}

impl GpuBinProverState {
    /// Buffers that hold the coefficients, the codeword and the tree.
    pub fn tiles(&self) -> (usize, usize, usize) {
        (self.coeffs.tiles().len(), self.code0.tiles().len(), self.tree0.nodes.tiles().len())
    }

    /// The queried fibers of the codeword.
    fn stage0_fibers(&self, queries: &[usize]) -> Result<Vec<GF2_64>, Error> {
        let f0 = 1usize << self.params.fold_schedule[0];
        let at: Vec<usize> = queries.iter().map(|&q| q * f0).collect();
        Ok(copy_bytes_to_words(&self.code0.gather(&self.dev, &at, f0)?).into_iter().map(GF2_64).collect())
    }

    /// `binpcs_first_stage` mode 1 over the words in VRAM: `out[h]` the dot of block `h`'s positions
    /// `from..` with `row`, plus `add[h]`; a tile of the words is a run of blocks.
    #[allow(clippy::too_many_arguments)]
    fn block_dot_steps<'b, E: ChallengeField>(&'b self, row: &'b Buffer, add: Option<&'b Buffer>, dummy: &'b Buffer, out: &'b Buffer, k: usize, from: usize, steps: &mut Vec<Step<'b>>) -> Result<(), Error> {
        let blocks = 1usize << (self.coeffs.lg() - k);
        let bytes = (blocks * E::BYTES) as u64;
        for (i, words) in self.coeffs.tiles().iter().enumerate() {
            let at = i as u64 * bytes;
            steps.push(Step::DispatchOn(
                Wide::BinPcsFirstStage.at::<E>(),
                vec![words.whole(), row.whole(), add.map_or(dummy.whole(), |a| a.part(at, bytes)), out.part(at, bytes)],
                [MODE_FS_BLOCK_DOT, to_u32(blocks, "blocks")?, to_u32(1 << k, "stride")?, to_u32(from, "from")?, u32::from(add.is_some()), 0, 0, 0],
                groups_capped(&self.dev, blocks.div_ceil(256))?,
            ));
        }
        Ok(())
    }

    #[inline]
    pub fn commitment(&self) -> &BinCommitment {
        &self.commitment
    }

    #[inline]
    pub fn params(&self) -> &BinPcsParams {
        &self.params
    }

    fn record_kernel_ms(&self) {
        self.add_kernel_ms(self.dev.last_kernel_ms().unwrap_or(0.0));
    }

    fn add_kernel_ms(&self, ms: f64) {
        let mut s = self.stats.get();
        s.gpu_kernel_ms += ms;
        self.stats.set(s);
    }

    /// A tile per dispatch (sometimes per claim) can exceed one descriptor pool.
    /// Keep uploads and clears before the first use and reads after the last job.
    fn run_opening<'a, R>(&self, steps: Vec<Step<'a>>, reads: Vec<Step<'a>>, decode: impl FnOnce(&[&[u8]]) -> R) -> Result<R, Error> {
        let (out, ms) = run_in_jobs(&self.dev, steps, reads, decode)?;
        self.add_kernel_ms(ms);
        Ok(out)
    }

    /// The first stage's block lanes of the words in VRAM under each of `his`
    /// ([`StageCoeffs::banks_many`]): one BANKS pass (`binpcs_first_stage` mode 0) for all of them,
    /// downloading `his.len() x 2^k x 64` lanes.
    fn gpu_banks_many<E: ChallengeField>(&self, his: &[&StreamingEq<E>], k: usize) -> Result<Vec<Vec<[E; 64]>>, Error> {
        let kk = 1usize << k;
        let h_len = (1usize << self.params.word_vars) >> k;
        if his.is_empty() {
            return Ok(Vec::new());
        }
        let bw = BanksWeights::new(&self.dev, his, h_len)?;
        let out_bytes = (his.len() * kk * 64 * E::BYTES) as u64;
        let out_buf = self.dev.buffer(out_bytes)?;
        let mut steps = vec![Step::Zero(&out_buf, out_bytes)];
        bw.dispatches_on_tiles(&self.dev, &self.coeffs, &out_buf, kk, &mut steps)?;
        let lanes = self.run_opening(steps, vec![Step::Download(&out_buf, 0, out_bytes)], |slices| unpack_exts_bytes(slices[0]))?;
        Ok(lanes.chunks_exact(kk * 64).map(|c| c.chunks_exact(64).map(|l| l.try_into().expect("64 lanes")).collect()).collect())
    }

    /// The first stage's block dots ([`StageCoeffs::block_dots`]) of the words in VRAM:
    /// `binpcs_first_stage` mode 1, downloading one `BinExt` per block.
    fn gpu_block_dots<E: ChallengeField>(&self, row: &[E], from: usize, k: usize) -> Result<Vec<E>, Error> {
        let kk = 1usize << k;
        let h_len = (1usize << self.params.word_vars) >> k;
        if row.len() != kk || from > kk {
            return Err(Error::Shape(format!("a row of {} entries from {from} for blocks of {kk}", row.len())));
        }
        let tab = pack_exts_u32(row);
        let out_bytes = (h_len * E::BYTES) as u64;
        let tab_buf = self.dev.buffer((tab.len() * 4) as u64)?;
        let out_buf = self.dev.buffer(out_bytes)?;
        let dummy = self.dev.buffer(16)?;
        let mut steps = vec![Step::Upload(&tab_buf, u32s_as_bytes(&tab))];
        self.block_dot_steps::<E>(&tab_buf, None, &dummy, &out_buf, k, from, &mut steps)?;
        self.run_opening(steps, vec![Step::Download(&out_buf, 0, out_bytes)], |slices| unpack_exts_bytes(slices[0]))
    }

    /// The blocks `h <= mask_hi` of the words in VRAM ([`StageCoeffs::gather_blocks`]), gathered
    /// on the device (GATHER, mode 5), one buffer a tile of the words, and downloaded.
    fn gpu_gather_blocks<E: ChallengeField>(&self, mask_hi: usize, k: usize) -> Result<Vec<GF2_64>, Error> {
        // The submasks in increasing order, so those of one tile are consecutive.
        let tile_blocks = self.coeffs.lg() - k;
        let mut of_tile: Vec<Vec<u32>> = vec![Vec::new(); self.coeffs.tiles().len()];
        let mut sub = 0usize;
        loop {
            of_tile[sub >> tile_blocks].push(to_u32(sub & ((1 << tile_blocks) - 1), "block")?);
            if sub == mask_hi {
                break;
            }
            sub = sub.wrapping_sub(mask_hi) & mask_hi;
        }
        let len = 2usize << k;
        let dummy = self.dev.buffer(16)?;
        let mut reads = Vec::with_capacity(of_tile.len());
        for (idx, words) in of_tile.iter().zip(self.coeffs.tiles()).filter(|(idx, _)| !idx.is_empty()) {
            reads.push((idx, words, self.dev.buffer((idx.len() * 4) as u64)?, self.dev.buffer((idx.len() * len * 4) as u64)?));
        }
        let mut steps: Vec<Step<'_>> = reads.iter().map(|(idx, _, idx_buf, _)| Step::Upload(idx_buf, u32s_as_bytes(idx))).collect();
        for (idx, words, idx_buf, out) in &reads {
            steps.push(gather_dispatch::<E>(words, &dummy, idx_buf, out, idx.len(), len, true, &self.dev)?);
        }
        let downloads = reads.iter().map(|(_, _, _, out)| Step::Download(out, 0, out.size())).collect();
        self.run_opening(steps, downloads, |slices| slices.iter().flat_map(|s| copy_bytes_to_words(s)).map(GF2_64).collect())
    }

    /// The code of the stage that starts at fold step `step` and its 48-byte addressed
    /// `GpuBinMerkleTree`, downloading only the upper cap (`<= 96 KiB`).
    ///
    /// The `k` affine folds of the previous stage's code are the code of the polynomial those
    /// folds left (BaseFold: a fold of `Enc(p)` is `Enc` of the folded `p`), so the code is not
    /// folded: the folded polynomial, its `2^m` low novel-basis coefficients and the high one at
    /// index `2^m` (`m = word_vars - step`), is encoded on the step-`step` domain of `2^(m + R)`
    /// points, as [`dsig_binfield::pcs::final_codeword`] encodes the final polynomial: one additive
    /// transform per `GF(2^64)` limb on `2^(m + 1)` coefficients, then the limbs interleaved. A code
    /// in tiles is encoded, interleaved and hashed a span of tiles at a time ([`Encoder`]).
    #[allow(clippy::too_many_arguments)]
    fn gpu_encode_stage_and_commit_tree<E: ChallengeField>(
        &self,
        params: &BinPcsParams,
        subs: &Subspaces,
        p: StagePoly<'_, E>,
        high: E,
        step: usize,
        tree_id: u64,
        next_fold: usize,
    ) -> Result<(Tiled, GpuBinMerkleTree), Error> {
        let m = params.word_vars - step;
        let vars = m + 1;
        let d = m + params.log_inv_rate;
        let n_low = 1usize << m;
        let n_coeffs = 1usize << vars;
        let next_width = 1usize << next_fold;
        let leaves = (1usize << d) / next_width;
        let tw = pack_subspaces_from(subs, step, vars);
        let tw_buf = self.dev.buffer((tw.len() * 8) as u64)?;
        let code = Tiled::new(&self.dev, d, E::BYTES as u64, self.chunk)?;
        let lg = code.lg();
        if next_fold > lg {
            return Err(Error::Shape(format!("fibers of 2^{next_fold} elements in tiles of 2^{lg}")));
        }
        let nodes = Tiled::heap(&self.dev, leaves, self.chunk)?;
        // One row of coefficients a limb.
        let limbs_in = Tiled::new(&self.dev, vars, E::BYTES as u64, self.chunk)?;
        let encoder = Encoder { twiddles: &tw_buf, subs, first: step, rows: E::WORDS, m: vars, lg };
        let limbs = (0..encoder.span()).map(|_| self.dev.buffer((E::BYTES << lg) as u64)).collect::<Result<Vec<_>, _>>()?;
        let spare = if encoder.span() > 1 || fft_needs_pingpong(vars, lg) { Some(self.dev.buffer((E::BYTES << lg) as u64)?) } else { None };
        let dummy = self.dev.buffer(16)?;

        let high_bytes = pack_exts_u32(&[high]);
        let mut steps = vec![Step::Upload(&tw_buf, words_as_bytes(&tw)), zero_entry(&nodes)];
        // The coefficients (low part, high, zeros) as one `GF(2^64)` row per limb.
        let in_lg = limbs_in.lg();
        let padded;
        let host_rows: Vec<Vec<u64>>;
        match p {
            StagePoly::Device(buf) if in_lg == vars => {
                padded = self.dev.buffer((n_coeffs * E::BYTES) as u64)?;
                steps.push(Step::Zero(&padded, (n_coeffs * E::BYTES) as u64));
                steps.push(Step::Copy(buf, 0, &padded, 0, (n_low * E::BYTES) as u64));
                steps.push(Step::UploadAt(&padded, (n_low * E::BYTES) as u64, u32s_as_bytes(&high_bytes)));
                steps.push(self.limbs_step::<E>(MODE_DEINTERLEAVE_EXT, padded.whole(), limbs_in.tiles()[0].whole(), &dummy, n_coeffs)?);
            }
            StagePoly::Device(buf) => {
                // A tile holds at most the low half: tiles of it, then the tile of `high`, then zeros.
                let bytes = (E::BYTES << in_lg) as u64;
                let low_tiles = n_low >> in_lg;
                for (i, tile) in limbs_in.tiles().iter().enumerate() {
                    if i < low_tiles {
                        steps.push(self.limbs_step::<E>(MODE_DEINTERLEAVE_EXT, buf.part(i as u64 * bytes, bytes), tile.whole(), &dummy, 1 << in_lg)?);
                    } else {
                        steps.push(Step::Zero(tile, bytes));
                    }
                }
                for l in 0..E::WORDS {
                    steps.push(Step::UploadAt(&limbs_in.tiles()[low_tiles], (l << in_lg) as u64 * 8, u32s_as_bytes(&high_bytes[2 * l..2 * l + 2])));
                }
            }
            StagePoly::Host(low) => {
                assert_eq!(low.len(), n_low, "the stage's low coefficients");
                let mut rows = vec![vec![0u64; E::WORDS << in_lg]; limbs_in.tiles().len()];
                for (i, x) in low.iter().chain(core::iter::once(&high)).enumerate() {
                    for (l, limb) in x.words().iter().enumerate() {
                        rows[i >> in_lg][(l << in_lg) | (i & ((1 << in_lg) - 1))] = limb.0;
                    }
                }
                host_rows = rows;
                steps.extend(host_rows.iter().zip(limbs_in.tiles()).map(|(rows, tile)| Step::Upload(tile, words_as_bytes(rows))));
            }
        }
        let span: Vec<&Buffer> = limbs.iter().collect();
        for first_tile in (0..code.tiles().len()).step_by(encoder.span()) {
            encoder.append(&self.dev, &mut steps, Coeffs::Tiles(&limbs_in), first_tile, &span, spare.as_ref())?;
            for (i, limbs) in limbs.iter().enumerate() {
                let (at, tile) = (first_tile + i, &code.tiles()[first_tile + i]);
                steps.push(self.limbs_step::<E>(MODE_INTERLEAVE_EXT, limbs.whole(), tile.whole(), &dummy, 1 << lg)?);
                let count = (1usize << lg) / next_width;
                let here = Leaves { of: leaves, first: at * count, count, leaf_words: next_width * E::WORDS, row_stride: 0 };
                append_leaves(&self.dev, &mut steps, tile, here, &nodes, tree_id, params.merkle_hash())?;
            }
        }
        append_levels(&self.dev, &mut steps, &nodes, leaves, tree_id, params.merkle_hash())?;
        let (cap, ms) = run_in_jobs(&self.dev, steps, cap_steps(&nodes, leaves), tiles::digests)?;
        self.add_kernel_ms(ms);
        Ok((code, GpuBinMerkleTree::hashed(nodes, tree_id, leaves, cap)))
    }

    /// `binpcs_mobius` mode 3 or 4: `n` elements between their limbs' rows and one after the other.
    fn limbs_step<'b, E: ChallengeField>(&self, mode: u32, from: View<'b>, to: View<'b>, dummy: &'b Buffer, n: usize) -> Result<Step<'b>, Error> {
        Ok(Step::DispatchOn(
            Wide::BinPcsMobius.at::<E>(),
            vec![from, dummy.whole(), to],
            [mode, to_u32(n, "elements")?, 0, 0, 0, 0, 0, 0],
            groups_capped(&self.dev, n.div_ceil(256))?,
        ))
    }

    fn open_after_bind_impl<E: ChallengeField>(
        &self,
        params: &BinPcsParams,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        canopy_depth: Option<usize>,
        t: &mut BinTranscript,
        apply_pow: &mut dyn FnMut(&mut BinTranscript, u32) -> Result<(u64, Vec<u8>), BinPcsError>,
    ) -> Result<(BinPcsProof<E>, Vec<u8>, Vec<Vec<BinDigest>>, OpeningCoins<E>), Error> {
        let n_words = 1usize << params.word_vars;
        let d0 = params.word_vars + params.log_inv_rate;
        let subs = params.subspaces(params.word_vars + 1);
        let total_folds = params.total_folds();
        let mut trace = GpuOpenTrace::start(&self.stats);

        // 1. The lanes, from block lanes of the words in VRAM ([`first_stage`]): their sum over
        //    the block positions is the lanes the transcript absorbs.
        let k0 = params.fold_schedule[0];
        let zs: Vec<&[E]> = claims.iter().map(|(z, _)| z.as_slice()).collect();
        let banks = ClaimBanks::many(self, &zs, k0);
        let mut lane_evals = Vec::with_capacity(claims.len());
        for bank in &banks {
            let s_vec = bank.lanes();
            t.absorb_ext(b"binpcs/lanes", &s_vec);
            lane_evals.push(s_vec);
        }

        let eta: E = t.challenge_field();
        let alpha: E = t.challenge_field();
        let mut coins = OpeningCoins {
            eta,
            ring_alpha: alpha,
            folds: Vec::with_capacity(total_folds),
            queries: Vec::new(),
        };
        let pows = powers_alpha(alpha);
        let mut eta_pows = Vec::with_capacity(claims.len());
        let mut cur_eta = E::ONE;
        for _ in 0..claims.len() {
            eta_pows.push(cur_eta);
            cur_eta *= eta;
        }
        let mut combined_s = [E::ZERO; 64];
        for (s, &ep) in lane_evals.iter().zip(&eta_pows) {
            for u in 0..64 {
                combined_s[u] ^= ep * s[u];
            }
        }
        let mut sigma = E::ZERO;
        for k in 0..E::BITS {
            let mut ck = 0u64;
            for u in 0..64 {
                ck |= combined_s[u].bit(k) << u;
            }
            sigma ^= pows.as_ref()[k].mul_gf64(GF2_64(ck));
        }
        // A word claim enters at `eta^K`, its weight through the first stage from the blocks its
        // terms reach.
        let word_stage = words.map(|wc| {
            sigma ^= cur_eta * wc.value;
            WordStage::new(wc, cur_eta, k0, <Self as StageCoeffs<E>>::gather_blocks(self, WordStage::block_mask(wc, k0), k0))
        });

        let scales_at = |step: usize| subs.times_y_scales(step + 1, params.word_vars - step - 1);
        trace.lap(&self.stats, format_args!("open: {} claims' lanes", claims.len()));

        let mut claim = sigma;
        let mut sumcheck = Vec::with_capacity(params.word_vars);
        let mut fold_terms = Vec::with_capacity(total_folds);
        let mut inner_roots = Vec::with_capacity(params.fold_schedule.len() - 1);
        let mut inner_stages: Vec<(Tiled, GpuBinMerkleTree, usize)> =
            Vec::with_capacity(params.fold_schedule.len() - 1);
        let mut canopies: Vec<Vec<BinDigest>> =
            Vec::with_capacity(if canopy_depth.is_some() { params.fold_schedule.len() } else { 0 });
        if let Some(depth) = canopy_depth {
            canopies.push(self.tree0.level(&self.dev, depth)?);
        }

        // 2. The first stage: its 2^k-sized algebra on the host, its 2^(n - k)-entry columns and
        //    folded tables in VRAM ([`GpuColumns`]).
        let stage_scales: Vec<Vec<GF2_64>> = (0..k0).map(scales_at).collect();
        let next_scales = (k0 < total_folds).then(|| scales_at(k0));
        let after = match &next_scales {
            Some(next_scales) => After::Fold(next_scales),
            None if params.final_vars > 0 => After::Tail,
            None => After::End,
        };
        let stage_claims: Vec<StageClaim<'_, E>> = banks
            .iter()
            .zip(&eta_pows)
            .map(|(cb, &ep)| StageClaim { banks: core::slice::from_ref(cb), ep, outside: E::ONE })
            .collect();
        let out = first_stage::run(
            GpuColumns::new(self, k0)?,
            &stage_claims,
            &pows,
            word_stage.as_ref(),
            &stage_scales,
            after,
            t,
            &mut claim,
            &mut sumcheck,
            &mut fold_terms,
            &mut coins,
        );
        let (p0, w0, mut top_elem) = out.tables;
        let (mut msg, mut high) = (out.msg, out.high);
        let mut scales = next_scales.unwrap_or_default();
        let mut step = k0;

        // Track VRAM-resident `(p, w)` until size drops to `<= GPU_SUMCHECK_TAIL_ELEMS`, then
        // hand off to the CPU for the tail.
        let mut cur_n = n_words >> k0;
        let mut p_vram: Option<Buffer> = None;
        let mut w_vram: Option<Buffer> = None;
        let mut p_cpu: Vec<E> = Vec::new();
        let mut w_cpu: Vec<E> = Vec::new();
        let mut on_cpu = false;
        if cur_n <= GPU_SUMCHECK_TAIL_ELEMS {
            let bytes = (cur_n * E::BYTES) as u64;
            (p_cpu, w_cpu) = self.dev.run_with(&[Step::Download(&p0, 0, bytes), Step::Download(&w0, 0, bytes)], |slices| {
                (unpack_exts_bytes(slices[0]), unpack_exts_bytes(slices[1]))
            })?;
            on_cpu = true;
            top_elem = p_cpu[cur_n - 1];
        } else {
            (p_vram, w_vram) = (Some(p0), Some(w0));
        }

        let dummy = self.dev.buffer(16)?;
        let out_msg_buf = self.dev.buffer((4 * E::BYTES) as u64)?;

        for (stage_idx, &k_fold) in params.fold_schedule.iter().enumerate() {
            let rounds = if stage_idx == 0 { 0 } else { k_fold };
            for _ in 0..rounds {
                let m = params.word_vars - step - 1;
                let (c, e) = msg;
                sumcheck.push(c);
                fold_terms.push(e);
                let (a_fold, b_fold) = fold_challenge(t, &mut claim, c, e);
                coins.folds.push((a_fold, b_fold));
                let top = if on_cpu { p_cpu[p_cpu.len() - 1] } else { top_elem };
                high ^= b_fold * top.mul_gf64(scales[m]);

                let next_scales = (step + 1 < total_folds).then(|| scales_at(step + 1));
                let next_is_fold = next_scales.is_some();
                let compute_next = next_is_fold || params.final_vars > 0;
                let half = cur_n / 2;

                if !on_cpu {
                    let fold_params = pack_sumcheck_params(a_fold, b_fold, &scales);
                    let fparams_buf = self.dev.buffer((fold_params.len() * 4) as u64)?;
                    let next_bytes = (half * E::BYTES) as u64;
                    let p_next = self.dev.buffer(next_bytes)?;
                    let w_next = self.dev.buffer(next_bytes)?;
                    let p_src = p_vram.as_ref().expect("p_vram live");
                    let w_src = w_vram.as_ref().expect("w_vram live");
                    let fold_mode = MODE_SC_FOLD_EXT;
                    let fold_groups = groups_capped(&self.dev, half.div_ceil(128))?;

                    if half <= GPU_SUMCHECK_TAIL_ELEMS || !compute_next {
                        // Fold on GPU and download the tiny `<= 40 KiB` tail to CPU!
                        let steps = [
                            Step::Upload(&fparams_buf, u32s_as_bytes(&fold_params)),
                            Step::TimerStart,
                            Step::Dispatch8(
                                Wide::BinPcsSumcheck.at::<E>(),
                                vec![p_src, w_src, &p_next, &w_next, &fparams_buf, &dummy],
                                [fold_mode, to_u32(half, "half")?, 1u32, 0, 0, 0, 0, 0],
                                fold_groups,
                            ),
                            Step::TimerStop,
                            Step::Download(&p_next, 0, next_bytes),
                            Step::Download(&w_next, 0, next_bytes),
                        ];
                        (p_cpu, w_cpu) = self.dev.run_with(&steps, |slices| {
                            (unpack_exts_bytes(slices[0]), unpack_exts_bytes(slices[1]))
                        })?;
                        self.record_kernel_ms();
                        p_vram = None;
                        w_vram = None;
                        on_cpu = true;
                        msg = if compute_next {
                            cpu_round_msg(&p_cpu, &w_cpu, next_scales.as_deref())
                        } else {
                            ([E::ZERO; 2], [E::ZERO; 2])
                        };
                    } else {
                        // Stay 100% VRAM-resident: FOLD + NEXT MSG in ONE command buffer,
                        // downloading ONLY `160 B + 40 B = 200 B`!
                        let msg_scales = next_scales.as_deref().unwrap_or(&[]);
                        let msg_params = pack_sumcheck_params(E::ZERO, E::ZERO, msg_scales);
                        let mparams_buf = self.dev.buffer((msg_params.len() * 4) as u64)?;
                        let next_pairs = half / 2;
                        let steps = [
                            Step::Upload(&fparams_buf, u32s_as_bytes(&fold_params)),
                            Step::Upload(&mparams_buf, u32s_as_bytes(&msg_params)),
                            Step::Zero(&out_msg_buf, (4 * E::BYTES) as u64),
                            Step::TimerStart,
                            Step::Dispatch8(
                                Wide::BinPcsSumcheck.at::<E>(),
                                vec![p_src, w_src, &p_next, &w_next, &fparams_buf, &dummy],
                                [fold_mode, to_u32(half, "half")?, 1u32, 0, 0, 0, 0, 0],
                                fold_groups,
                            ),
                            Step::Dispatch8(
                                Wide::BinPcsSumcheck.at::<E>(),
                                vec![&p_next, &w_next, &dummy, &dummy, &mparams_buf, &out_msg_buf],
                                [
                                    MODE_SC_MSG_EXT,
                                    to_u32(next_pairs, "next_pairs")?,
                                    u32::from(next_is_fold),
                                    0,
                                    0,
                                    0,
                                    0,
                                    0,
                                ],
                                atomic_groups(&self.dev, next_pairs, 128)?,
                            ),
                            Step::TimerStop,
                            Step::Download(&out_msg_buf, 0, (4 * E::BYTES) as u64),
                            Step::Download(&p_next, ((half - 1) * E::BYTES) as u64, E::BYTES as u64),
                        ];
                        (msg, top_elem) = self.dev.run_with(&steps, |slices| {
                            (decode_sc_msg(slices[0]), unpack_exts_bytes(slices[1])[0])
                        })?;
                        self.record_kernel_ms();
                        p_vram = Some(p_next);
                        w_vram = Some(w_next);
                    }
                } else {
                    (p_cpu, w_cpu, msg) = cpu_fold_round(
                        &p_cpu,
                        &w_cpu,
                        a_fold,
                        Some((b_fold, &scales)),
                        next_scales.as_deref(),
                        compute_next,
                    );
                }

                if let Some(ns) = next_scales {
                    scales = ns;
                }
                cur_n = half;
                step += 1;
            }

            trace.lap(&self.stats, format_args!("open: stage {stage_idx}, {k_fold} rounds"));
            // The next stage's code, encoded from the polynomial this stage folded to, and its tree.
            if stage_idx + 1 < params.fold_schedule.len() {
                let next_fold = params.fold_schedule[stage_idx + 1];
                let poly = if on_cpu { StagePoly::Host(&p_cpu) } else { StagePoly::Device(p_vram.as_ref().expect("p_vram live")) };
                let (code_next, tree_next) = self.gpu_encode_stage_and_commit_tree(
                    params,
                    &subs,
                    poly,
                    high,
                    step,
                    (stage_idx + 1) as u64,
                    next_fold,
                )?;
                if let Some(depth) = canopy_depth {
                    canopies.push(tree_next.level(&self.dev, depth)?);
                }
                let root = tree_next.root();
                t.absorb_digest_at(b"binpcs/inner_root", &root, params.digest_width());
                inner_roots.push(root);
                inner_stages.push((code_next, tree_next, next_fold));
                trace.lap(&self.stats, format_args!("open: stage {stage_idx}, {k_fold} code folds and tree {}", stage_idx + 1));
            }
        }

        // Download `(p, w)` if final_vars > 10 kept them in VRAM (e.g. final_vars = 11 or 12).
        if !on_cpu {
            let rem_bytes = (cur_n * E::BYTES) as u64;
            let p_src = p_vram.as_ref().expect("p_vram live");
            let w_src = w_vram.as_ref().expect("w_vram live");
            (p_cpu, w_cpu) = self.dev.run_with(
                &[Step::Download(p_src, 0, rem_bytes), Step::Download(w_src, 0, rem_bytes)],
                |slices| (unpack_exts_bytes(slices[0]), unpack_exts_bytes(slices[1])),
            )?;
            drop((p_vram, w_vram));
        }

        let mut final_coeffs = p_cpu.clone();
        final_coeffs.push(high);
        t.absorb_ext(b"binpcs/final", &final_coeffs);
        for i in 0..params.final_vars {
            let (c, _) = msg;
            sumcheck.push(c);
            let r = sumcheck_challenge(t, &mut claim, c);
            (p_cpu, w_cpu, msg) = cpu_fold_round(&p_cpu, &w_cpu, r, None, None, i + 1 < params.final_vars);
        }
        debug_assert!(words.is_some() || claim == p_cpu[0] * w_cpu[0], "GPU sumcheck final check");

        // PoW grinding (identical closure to `dsig-binfield::pcs::open_pre_and_post`, accelerated on GPU).
        let pow_accel = Rc::new(GpuBinPcsAccelerator {
            dev: self.dev.clone(),
            stats: self.stats.clone(),
            chunk: self.chunk,
        });
        let (pow_nonce, ext_pow) = dsig_field::duplex::with_pow_accelerator(pow_accel, || {
            apply_pow(t, params.pow_bits)
        })
        .map_err(|e| Error::Shape(format!("pow failed: {e:?}")))?;
        trace.lap(&self.stats, format_args!("open: final rounds and grinding ({} bits)", params.pow_bits));

        // 4. Query phase: gather ONLY queried fibers & Merkle siblings from VRAM!
        let top_fiber_bits = d0 - params.fold_schedule[0];
        let drawn: Vec<usize> = (0..params.queries).map(|_| t.challenge_index(top_fiber_bits)).collect();
        let mut queries = drawn.clone();
        queries.sort_unstable();
        queries.dedup();
        coins.queries.clone_from(&queries);

        if params.encoding == OpeningEncoding::CanopyPaths {
            let (openings, path_canopies) = self.gather_canopy_paths(params, &inner_stages, &drawn)?;
            let mut s = self.stats.get();
            s.opens += 1;
            self.stats.set(s);
            return Ok((
                BinPcsProof {
                    lane_evals,
                    sumcheck,
                    fold_terms,
                    inner_roots,
                    final_coeffs,
                    openings,
                    pow_nonce,
                    canopies: path_canopies,
                    digest_width: params.digest_width(),
                },
                ext_pow,
                canopies,
                coins,
            ));
        }

        let mut openings = Vec::with_capacity(params.fold_schedule.len());
        // Stage 0: gather queried `GF2_64` fibers + Octopus siblings from VRAM.
        {
            let base_fibers = self.stage0_fibers(&queries)?;
            let siblings = self.tree0.open(&self.dev, &queries)?;
            openings.push(TreeOpening { base_fibers, ext_fibers: Vec::new(), siblings });
        }
        // Inner stages `1..S-1`: gather ONLY non-elided `BinExt` symbols + Octopus siblings from VRAM!
        let mut stage_queries = queries;
        for (code, tree, k_fold) in &inner_stages {
            let mut next_q: Vec<usize> = stage_queries.iter().map(|&q| q >> *k_fold).collect();
            next_q.dedup();
            let width = 1usize << *k_fold;
            let mut symbols = Vec::with_capacity(next_q.len() * width - stage_queries.len());
            for_each_inner_symbol(&next_q, *k_fold, &stage_queries, |idx, off, elided| {
                if elided.is_none() {
                    symbols.push(next_q[idx] * width + off);
                }
            });
            let ext_fibers = unpack_exts_bytes(&code.gather(&self.dev, &symbols, 1)?);
            let siblings = tree.open(&self.dev, &next_q)?;
            openings.push(TreeOpening { base_fibers: Vec::new(), ext_fibers, siblings });
            stage_queries = next_q;
        }

        let mut s = self.stats.get();
        s.opens += 1;
        self.stats.set(s);
        trace.lap(&self.stats, format_args!("open: queries"));

        Ok((
            BinPcsProof {
                lane_evals,
                sumcheck,
                fold_terms,
                inner_roots,
                final_coeffs,
                openings,
                pow_nonce,
                canopies: Vec::new(),
                digest_width: params.digest_width(),
            },
            ext_pow,
            canopies,
            coins,
        ))
    }

    fn gather_canopy_paths<E: ChallengeField>(
        &self,
        params: &BinPcsParams,
        inner_stages: &[(Tiled, GpuBinMerkleTree, usize)],
        drawn: &[usize],
    ) -> Result<(Vec<TreeOpening<E>>, Vec<Vec<BinDigest>>), Error> {
        let mut openings = Vec::with_capacity(params.fold_schedule.len());
        let mut canopies = Vec::with_capacity(params.fold_schedule.len());

        let c0 = params.canopy_depth(self.tree0.num_leaves().trailing_zeros() as usize);
        let base_fibers = self.stage0_fibers(drawn)?;
        let siblings0 = self.tree0.paths(&self.dev, drawn, c0)?;
        openings.push(TreeOpening { base_fibers, ext_fibers: Vec::new(), siblings: siblings0 });
        canopies.push(self.tree0.level(&self.dev, c0)?);

        let mut prev: Vec<usize> = drawn.to_vec();
        for (code, tree, k) in inner_stages {
            let width = 1usize << *k;
            let c = params.canopy_depth(tree.num_leaves().trailing_zeros() as usize);
            let mut symbols = Vec::with_capacity(drawn.len() * (width - 1));
            let mut next_drawn = Vec::with_capacity(drawn.len());
            for &q in &prev {
                let fiber = q >> *k;
                let folded = q & (width - 1);
                for off in 0..width {
                    if off != folded {
                        symbols.push(fiber * width + off);
                    }
                }
                next_drawn.push(fiber);
            }
            let ext_fibers = unpack_exts_bytes(&code.gather(&self.dev, &symbols, 1)?);
            let siblings = tree.paths(&self.dev, &next_drawn, c)?;
            openings.push(TreeOpening { base_fibers: Vec::new(), ext_fibers, siblings });
            canopies.push(tree.level(&self.dev, c)?);
            prev = next_drawn;
        }
        Ok((openings, canopies))
    }
}

/// The first stage's work on its `2^(n - k)`-entry tables for one GPU table, all of it in VRAM
/// ([`StageColumns`]): each round is one submission (the pending fold of `delta`, the block
/// column, `tau`, `tau`'s limb lanes over each claim's block weights and their contractions by
/// the claim's scalars) downloading only the contractions, one entry of the column and `tau` at
/// the requested blocks; the folded tables, the word claim's
/// weight and the next message are one more. The folded coefficients and weight stay in VRAM.
struct GpuColumns<'a, E: ChallengeField> {
    st: &'a GpuBinProverState,
    k: usize,
    h_len: usize,
    factors: [E; 1],
    l: Buffer,
    tau: Buffer,
    delta: Buffer,
    pending: Option<E>,
    /// phi's 4-bit table, uploaded at the first contraction.
    phi_lut: std::cell::RefCell<Option<Buffer>>,
    /// The blocks a word claim reads `tau` at, as uploaded for the GATHER kernel.
    at_idx: Option<(Vec<usize>, Buffer)>,
    /// The claims' block weights, uploaded at the first column.
    banks: Option<BanksWeights<E>>,
}

const MODE_FS_BANKS: u32 = 0;
/// Workgroups of BANKS a group of four block positions: each takes every this-many-th block of
/// the weight (the slot's 2^21-block columns ran 64 workgroups of 64 blocks each at 32).
const BANKS_BLOCK_GROUPS: usize = 256;
const MODE_FS_BLOCK_DOT: u32 = 1;
const MODE_FS_TAU: u32 = 2;
const MODE_FS_DELTA: u32 = 3;
const MODE_FS_CONTRACT: u32 = 4;
const MODE_FS_GATHER: u32 = 5;
const MODE_FS_FOLDED_W: u32 = 6;
/// Values `h` a FOLDED_W workgroup takes (four an invocation), fewer when a block is shorter.
const FOLDED_W_SPAN: usize = 1024;

/// `binpcs_first_stage` mode 5: `out[i]` the `len` u32 of entry `idx[i]` of `tab` (BinExt
/// entries, `len = 10`) or of `words` read as u32 pairs (`from_words`, blocks of `len / 2` words).
#[allow(clippy::too_many_arguments)]
fn gather_dispatch<'b, E: ChallengeField>(words: &'b Buffer, tab: &'b Buffer, idx: &'b Buffer, out: &'b Buffer, n: usize, len: usize, from_words: bool, dev: &Device) -> Result<Step<'b>, Error> {
    Ok(Step::Dispatch8(
        Wide::BinPcsFirstStage.at::<E>(),
        vec![words, tab, idx, out],
        [MODE_FS_GATHER, to_u32(n, "entries")?, to_u32(len, "entry length")?, u32::from(from_words), 0, 0, 0, 0],
        groups_capped(dev, (n * len).div_ceil(256))?,
    ))
}

/// `binpcs_first_stage` mode 4: `out[a n_b + b] = contract(lanes[a], e[a / per][b])` for `n_a` lanes
/// of 64 BinExt each (every `per` of them one claim's, with its own `n_b` scalars), one workgroup
/// per lane and 32 scalars.
fn contract_dispatch<'b, E: ChallengeField>(lut: &'b Buffer, lanes: &'b Buffer, e: &'b Buffer, out: &'b Buffer, n_a: usize, n_b: usize, per: usize) -> Result<Step<'b>, Error> {
    Ok(Step::Dispatch8(
        Wide::BinPcsFirstStage.at::<E>(),
        vec![lut, lanes, e, out],
        [MODE_FS_CONTRACT, to_u32(n_a, "lanes")?, to_u32(n_b, "scalars")?, to_u32(per.max(1), "lanes a claim")?, 0, 0, 0, 0],
        to_u32(n_a * n_b.div_ceil(32), "groups")?,
    ))
}

/// Claims' block weights in VRAM for the BANKS kernel (`binpcs_first_stage` mode 0): claim `c`'s
/// `hi_c(h) = eq[c][h mod lo_len] scales[c][h / lo_len]`, the tables' own split (their low tables,
/// one length for all claims: a claim's subset table, 160 B a row, stays in the L2 cache across
/// its blocks; blocks eight times longer made the slot's lanes pass 40 -> 58 ms). BANKS reads
/// `subsets`, each four rows' sums over the subsets of their eq entries; FOLDED_W reads `eq`.
struct BanksWeights<E> {
    eq: Buffer,
    subsets: Buffer,
    scales: Buffer,
    lo_len: usize,
    n_blocks: usize,
    claims: usize,
    /// The tables these are, by address and length (a stage passes the same ones every round).
    of: Vec<(usize, usize)>,
    field: core::marker::PhantomData<E>,
}

impl<E: ChallengeField> BanksWeights<E> {
    fn new(dev: &Device, his: &[&StreamingEq<E>], h_len: usize) -> Result<Self, Error> {
        let lo0 = his.first().map_or(1, |hi| hi.lo_len());
        if his.iter().any(|hi| hi.total_len() != h_len || hi.lo_len() != lo0) {
            return Err(Error::Shape(format!("block weights of one split over {h_len} blocks")));
        }
        let lo_len = lo0;
        let n_blocks = h_len / lo_len;
        let eq: Vec<E> = his.iter().flat_map(|hi| hi.lo_table().iter().copied()).collect();
        let scales: Vec<E> = dsig_field::par::map_range(his.len() * n_blocks, 1 << 8, |i| his[i / n_blocks].block_scale(i % n_blocks));
        // subsets[c][(g 16 + x) 5 + l]: limb l of the sum of eq[c][4 g + i] over the bits i of x
        // (lo_len a power of two; the u64 as two u32).
        let groups = lo_len.div_ceil(4);
        let subset_words: Vec<u32> = dsig_field::par::map_range(his.len() * groups, 1 << 8, |cg| {
            let (c, g) = (cg / groups, cg % groups);
            let row = |i: usize| if 4 * g + i < lo_len { eq[c * lo_len + 4 * g + i] } else { E::ZERO };
            let mut sums = [E::ZERO; 16];
            for x in 1..16usize {
                sums[x] = sums[x & (x - 1)] ^ row(x.trailing_zeros() as usize);
            }
            pack_exts_u32(&sums)
        })
        .concat();
        let (eq_words, sc_words) = (pack_exts_u32(&eq), pack_exts_u32(&scales));
        let (eq_buf, sc_buf) = (dev.buffer((eq_words.len() * 4) as u64)?, dev.buffer((sc_words.len() * 4) as u64)?);
        let sub_buf = dev.buffer((subset_words.len() * 4) as u64)?;
        dev.run_with(
            &[
                Step::Upload(&eq_buf, u32s_as_bytes(&eq_words)),
                Step::Upload(&sub_buf, u32s_as_bytes(&subset_words)),
                Step::Upload(&sc_buf, u32s_as_bytes(&sc_words)),
            ],
            |_| (),
        )?;
        let of = his.iter().map(|hi| (*hi as *const StreamingEq<E> as usize, hi.total_len())).collect();
        Ok(Self { eq: eq_buf, subsets: sub_buf, scales: sc_buf, lo_len, n_blocks, claims: his.len(), of, field: core::marker::PhantomData })
    }

    fn is_of(&self, his: &[&StreamingEq<E>]) -> bool {
        his.len() == self.of.len() && his.iter().zip(&self.of).all(|(hi, &(at, len))| (*hi as *const StreamingEq<E> as usize, hi.total_len()) == (at, len))
    }

    /// The BANKS dispatches of every claim over `words` (`n_blocks lo_len` rows of `stride`
    /// u64), adding into `out` (`claims x stride x 64` BinExt, zeroed by the caller): as many
    /// claims a dispatch as the device's workgroup count allows.
    fn dispatches<'b>(&'b self, dev: &Device, words: &'b Buffer, out: &'b Buffer, stride: usize, steps: &mut Vec<Step<'b>>) -> Result<(), Error> {
        let q_groups = stride.div_ceil(4);
        let n_bgroups = self.n_blocks.min(BANKS_BLOCK_GROUPS);
        let per_claim = q_groups * n_bgroups;
        let max_groups = dev.info().max_work_group_count_x as usize;
        let chunk = (max_groups / per_claim).max(1);
        let mut c0 = 0;
        while c0 < self.claims {
            let n = chunk.min(self.claims - c0);
            steps.push(Step::Dispatch8(
                Wide::BinPcsFirstStage.at::<E>(),
                vec![words, &self.subsets, &self.scales, out],
                [
                    MODE_FS_BANKS,
                    to_u32(self.n_blocks, "n_blocks")?,
                    to_u32(stride, "stride")?,
                    to_u32(self.lo_len, "lo_len")?,
                    to_u32(q_groups, "q_groups")?,
                    to_u32(n_bgroups, "n_bgroups")?,
                    to_u32(c0, "first claim")?,
                    0,
                ],
                to_u32(n * per_claim, "groups")?,
            ));
            c0 += n;
        }
        Ok(())
    }
}

impl<E: ChallengeField> BanksWeights<E> {
    /// [`Self::dispatches`] over words in tiles, one a claim and tile. A tile is a run of whole
    /// blocks, or, when a block is longer, a part of one: then the block's part of the low table.
    fn dispatches_on_tiles<'b>(&'b self, dev: &Device, words: &'b Tiled, out: &'b Buffer, stride: usize, steps: &mut Vec<Step<'b>>) -> Result<(), Error> {
        if let Some(words) = words.single() {
            return self.dispatches(dev, words, out, stride, steps);
        }
        let rows = (1usize << words.lg()) / stride;
        let lo_len = self.lo_len.min(rows);
        let blocks = rows / lo_len;
        let (sums, lanes) = ((16 * E::BYTES) as u64, (stride * 64 * E::BYTES) as u64);
        let (groups, tile_groups) = (self.lo_len.div_ceil(4), lo_len.div_ceil(4));
        let q_groups = stride.div_ceil(4);
        let n_bgroups = blocks.min(BANKS_BLOCK_GROUPS);
        for (i, tile) in words.tiles().iter().enumerate() {
            let (block, row) = (i * rows / self.lo_len, i * rows % self.lo_len);
            for c in 0..self.claims {
                steps.push(Step::DispatchOn(
                    Wide::BinPcsFirstStage.at::<E>(),
                    vec![
                        tile.whole(),
                        self.subsets.part((c * groups + row / 4) as u64 * sums, tile_groups as u64 * sums),
                        self.scales.whole(),
                        out.part(c as u64 * lanes, lanes),
                    ],
                    [
                        MODE_FS_BANKS,
                        to_u32(blocks, "n_blocks")?,
                        to_u32(stride, "stride")?,
                        to_u32(lo_len, "lo_len")?,
                        to_u32(q_groups, "q_groups")?,
                        to_u32(n_bgroups, "n_bgroups")?,
                        0,
                        to_u32(c * self.n_blocks + block, "first block")?,
                    ],
                    to_u32(q_groups * n_bgroups, "groups")?,
                ));
            }
        }
        Ok(())
    }
}

impl<'a, E: ChallengeField> GpuColumns<'a, E> {
    fn new(st: &'a GpuBinProverState, k: usize) -> Result<Self, Error> {
        let h_len = (1usize << st.params.word_vars) >> k;
        let bytes = (h_len * E::BYTES) as u64;
        let (l, tau, delta) = (st.dev.buffer(bytes)?, st.dev.buffer(bytes)?, st.dev.buffer(bytes)?);
        st.dev.run_with(&[Step::Zero(&delta, bytes)], |_| ())?;
        Ok(Self { st, k, h_len, factors: [E::ONE], l, tau, delta, pending: None, phi_lut: std::cell::RefCell::new(None), at_idx: None, banks: None })
    }

    fn fail(e: Error) -> ! {
        panic!("Vulkan first stage failed inside explicit GPU accelerator (no silent CPU fallback): {e}")
    }

    /// phi's 4-bit table, uploaded at its first use.
    fn phi_lut(&self, pows: &E::Bits<E>) -> Result<std::cell::Ref<'_, Buffer>, Error> {
        if self.phi_lut.borrow().is_none() {
            let dev = &self.st.dev;
            let lut = pack_phi_nibble_lut::<E>(pows);
            let buf = dev.buffer((lut.len() * 4) as u64)?;
            dev.run_with(&[Step::Upload(&buf, u32s_as_bytes(&lut))], |_| ())?;
            *self.phi_lut.borrow_mut() = Some(buf);
        }
        Ok(std::cell::Ref::map(self.phi_lut.borrow(), |b| b.as_ref().expect("phi table uploaded")))
    }

    #[allow(clippy::too_many_arguments)]
    fn column_on_device(
        &mut self,
        last: &[E],
        from: usize,
        sc: &[GF2_64],
        lg_pairs: usize,
        his: &[&StreamingEq<E>],
        es: &[&[E]],
        pows: &E::Bits<E>,
        at: &[usize],
    ) -> Result<Column<E>, Error> {
        if es.len() != his.len() {
            return Err(Error::Shape(format!("{} claims' scalars for {} block weights", es.len(), his.len())));
        }
        let beta = self.pending.take().map(|b| pack_exts_u32(&[b]));
        // The blocks a word claim reads: their indices uploaded once, `tau` there gathered into one
        // buffer on the device and downloaded whole.
        let new_idx: Option<Vec<u32>> = (!at.is_empty() && self.at_idx.as_ref().is_none_or(|(v, _)| v != at))
            .then(|| at.iter().map(|&b| to_u32(b, "block")).collect::<Result<_, _>>())
            .transpose()?;
        if let Some(idx) = &new_idx {
            let buf = self.st.dev.buffer((idx.len() * 4) as u64)?;
            self.at_idx = Some((at.to_vec(), buf));
        }
        if self.banks.as_ref().is_none_or(|bw| !bw.is_of(his)) {
            self.banks = if his.is_empty() { None } else { Some(BanksWeights::new(&self.st.dev, his, self.h_len)?) };
        }
        let lut = self.phi_lut(pows)?;
        let dev = &self.st.dev;
        let h = to_u32(self.h_len, "blocks")?;
        let row = pack_exts_u32(last);
        let sc_words: Vec<u32> = sc.iter().flat_map(|x| [x.0 as u32, (x.0 >> 32) as u32]).collect();
        let row_buf = dev.buffer((row.len() * 4) as u64)?;
        let sc_buf = dev.buffer((sc_words.len().max(1) * 4) as u64)?;
        let beta_buf = dev.buffer(E::BYTES as u64)?;
        let dummy = dev.buffer(16)?;
        let kk = 1usize << self.k;
        if es.iter().any(|e| e.len() != kk) {
            return Err(Error::Shape(format!("a claim's scalars for {kk} block positions")));
        }
        let e_words = pack_exts_u32(&es.iter().flat_map(|e| e.iter().copied()).collect::<Vec<_>>());
        let lanes_bytes = (his.len() * E::WORDS * 64 * E::BYTES) as u64;
        let (lanes, e_buf) = (dev.buffer(lanes_bytes.max(16))?, dev.buffer((e_words.len().max(1) * 4) as u64)?);
        let limbs_out = dev.buffer((his.len() * E::WORDS * kk * E::BYTES).max(16) as u64)?;
        let groups = groups_capped(dev, self.h_len.div_ceil(256))?;
        let mut steps = vec![Step::Upload(&row_buf, u32s_as_bytes(&row))];
        if !sc_words.is_empty() {
            steps.push(Step::Upload(&sc_buf, u32s_as_bytes(&sc_words)));
        }
        if let Some(beta) = &beta {
            steps.push(Step::Upload(&beta_buf, u32s_as_bytes(beta)));
        }
        let at_out = if at.is_empty() { None } else { Some(dev.buffer((at.len() * E::BYTES) as u64)?) };
        let at_idx = self.at_idx.as_ref().map(|(_, b)| b);
        if let (Some(idx), Some(buf)) = (&new_idx, at_idx) {
            steps.push(Step::Upload(buf, u32s_as_bytes(idx)));
        }
        if !his.is_empty() {
            steps.push(Step::Upload(&e_buf, u32s_as_bytes(&e_words)));
            steps.push(Step::Zero(&lanes, lanes_bytes));
        }
        if beta.is_some() {
            steps.push(Step::Dispatch8(Wide::BinPcsFirstStage.at::<E>(), vec![&dummy, &self.tau, &beta_buf, &self.delta], [MODE_FS_DELTA, h, 0, 0, 0, 0, 0, 0], groups));
        }
        self.st.block_dot_steps::<E>(&row_buf, None, &dummy, &self.l, self.k, from, &mut steps)?;
        steps.push(Step::Dispatch8(
            Wide::BinPcsFirstStage.at::<E>(),
            vec![&dummy, &self.l, &sc_buf, &self.tau],
            [MODE_FS_TAU, h, 0, to_u32(lg_pairs, "lg_pairs")?, 0, 0, 0, 0],
            groups,
        ));
        if let Some(bw) = &self.banks {
            bw.dispatches(dev, &self.tau, &lanes, E::WORDS, &mut steps)?;
            steps.push(contract_dispatch::<E>(&lut, &lanes, &e_buf, &limbs_out, his.len() * E::WORDS, kk, E::WORDS)?);
        }
        if let (Some(out), Some(idx)) = (&at_out, at_idx) {
            steps.push(gather_dispatch::<E>(&dummy, &self.tau, idx, out, at.len(), 2 * E::WORDS, false, dev)?);
        }
        let mut reads = Vec::new();
        reads.push(Step::Download(&self.l, ((self.h_len - 1) * E::BYTES) as u64, E::BYTES as u64));
        reads.push(Step::Download(&limbs_out, 0, (his.len() * E::WORDS * kk * E::BYTES) as u64));
        if let Some(out) = &at_out {
            reads.push(Step::Download(out, 0, out.size()));
        }
        let claims = his.len();
        self.st.run_opening(steps, reads, |slices| {
            let last = unpack_exts_bytes(slices[0])[0];
            let limbs = unpack_exts_bytes(slices[1]).chunks_exact(E::WORDS * kk).take(claims).map(<[E]>::to_vec).collect();
            let at = if at_out.is_none() { Vec::new() } else { unpack_exts_bytes(slices[2]) };
            Column { last, limbs, at }
        })
    }

    /// `contract(lanes[a], es[b])` of each `(lanes, es)` item (one claim's lanes and scalars), all
    /// items one CONTRACT dispatch when they have one shape.
    fn contracts_on_device(&self, items: &[(&[[E; 64]], &[E])], pows: &E::Bits<E>) -> Result<Vec<Vec<E>>, Error> {
        let Some(&(l0, e0)) = items.first() else { return Ok(Vec::new()) };
        let (n_a, n_b) = (l0.len(), e0.len());
        if items.iter().any(|(l, e)| l.len() != n_a || e.len() != n_b) {
            return items.iter().map(|&item| Ok(self.contracts_on_device(&[item], pows)?.remove(0))).collect();
        }
        if n_a == 0 || n_b == 0 {
            return Ok(vec![Vec::new(); items.len()]);
        }
        let lut = self.phi_lut(pows)?;
        let dev = &self.st.dev;
        let flat: Vec<E> = items.iter().flat_map(|(l, _)| l.iter().flatten().copied()).collect();
        let es: Vec<E> = items.iter().flat_map(|(_, e)| e.iter().copied()).collect();
        let (l_words, e_words) = (pack_exts_u32(&flat), pack_exts_u32(&es));
        let out_bytes = (items.len() * n_a * n_b * E::BYTES) as u64;
        let (l_buf, e_buf, out) = (dev.buffer((l_words.len() * 4) as u64)?, dev.buffer((e_words.len() * 4) as u64)?, dev.buffer(out_bytes)?);
        let steps = [
            Step::Upload(&l_buf, u32s_as_bytes(&l_words)),
            Step::Upload(&e_buf, u32s_as_bytes(&e_words)),
            Step::TimerStart,
            contract_dispatch::<E>(&lut, &l_buf, &e_buf, &out, items.len() * n_a, n_b, n_a)?,
            Step::TimerStop,
            Step::Download(&out, 0, out_bytes),
        ];
        let v = dev.run_with(&steps, |slices| unpack_exts_bytes(slices[0]))?;
        self.st.record_kernel_ms();
        Ok(v.chunks_exact(n_a * n_b).map(<[E]>::to_vec).collect())
    }

    #[allow(clippy::type_complexity)]
    fn finish_on_device(
        self,
        fk: &[E],
        psis: &[(E::Bits<E>, &StreamingEq<E>)],
        adds: &[(usize, E)],
        after: After<'_>,
    ) -> Result<(([E; 2], [E; 2]), (Buffer, Buffer, E)), Error> {
        let dev = &self.st.dev;
        let h = to_u32(self.h_len, "blocks")?;
        let bytes = (self.h_len * E::BYTES) as u64;
        let (p, w) = (dev.buffer(bytes)?, dev.buffer(bytes)?);
        let row = pack_exts_u32(fk);
        let row_buf = dev.buffer((row.len() * 4) as u64)?;
        let beta = self.pending.map(|b| pack_exts_u32(&[b]));
        let beta_buf = dev.buffer(E::BYTES as u64)?;
        let dummy = dev.buffer(16)?;
        let groups = groups_capped(dev, self.h_len.div_ceil(256))?;
        // The folded weight's claims: their block weights (the stage's, when these are its claims'),
        // their psi tables in one buffer.
        let his: Vec<&StreamingEq<E>> = psis.iter().map(|(_, hi)| *hi).collect();
        let fresh = match &self.banks {
            Some(bw) if bw.is_of(&his) => None,
            _ if his.is_empty() => None,
            _ => Some(BanksWeights::new(dev, &his, self.h_len)?),
        };
        let weights = fresh.as_ref().or(self.banks.as_ref()).filter(|_| !his.is_empty());
        let luts: Vec<u32> = psis.iter().flat_map(|(images, _)| pack_phi_nibble_lut::<E>(images)).collect();
        let lut_buf = dev.buffer((luts.len().max(1) * 4) as u64)?;
        // A word claim's weight: its values at the submasks of the union of their blocks, in
        // increasing order (WordStage::weight), added by deposit.
        let mask = adds.iter().fold(0usize, |m, &(b, _)| m | b);
        let add_vals: Vec<E> = adds.iter().map(|&(_, v)| v).collect();
        if !adds.is_empty() && adds.len() != 1usize << mask.count_ones() {
            return Err(Error::Shape(format!("{} weight additions for a mask of {} bits", adds.len(), mask.count_ones())));
        }
        let add_words = pack_exts_u32(&add_vals);
        let add_buf = dev.buffer((add_words.len().max(1) * 4) as u64)?;
        let msg_scales: &[GF2_64] = match &after {
            After::Fold(next) => next,
            _ => &[],
        };
        let mparams = pack_sumcheck_params(E::ZERO, E::ZERO, msg_scales);
        let mparams_buf = dev.buffer((mparams.len() * 4) as u64)?;
        let out_msg = dev.buffer((4 * E::BYTES) as u64)?;

        let mut steps = vec![Step::Upload(&row_buf, u32s_as_bytes(&row)), Step::Upload(&mparams_buf, u32s_as_bytes(&mparams))];
        if let Some(beta) = &beta {
            steps.push(Step::Upload(&beta_buf, u32s_as_bytes(beta)));
        }
        if !luts.is_empty() {
            steps.push(Step::Upload(&lut_buf, u32s_as_bytes(&luts)));
        }
        if !adds.is_empty() {
            steps.push(Step::Upload(&add_buf, u32s_as_bytes(&add_words)));
        }
        if weights.is_none() {
            steps.push(Step::Zero(&w, bytes));
        }
        steps.push(Step::Zero(&out_msg, (4 * E::BYTES) as u64));
        if beta.is_some() {
            steps.push(Step::Dispatch8(Wide::BinPcsFirstStage.at::<E>(), vec![&dummy, &self.tau, &beta_buf, &self.delta], [MODE_FS_DELTA, h, 0, 0, 0, 0, 0, 0], groups));
        }
        self.st.block_dot_steps::<E>(&row_buf, Some(&self.delta), &dummy, &p, self.k, 0, &mut steps)?;
        if let Some(bw) = weights {
            let span = bw.lo_len.min(FOLDED_W_SPAN);
            steps.push(Step::Dispatch8(
                Wide::BinPcsFirstStage.at::<E>(),
                vec![&lut_buf, &bw.eq, &bw.scales, &w],
                [MODE_FS_FOLDED_W, h, 0, to_u32(bw.lo_len, "lo_len")?, to_u32(bw.n_blocks, "n_blocks")?, to_u32(bw.claims, "claims")?, 0, 0],
                to_u32(self.h_len.div_ceil(span), "groups")?,
            ));
        }
        if !adds.is_empty() {
            steps.push(Step::Dispatch8(
                Wide::BinPcsLaneW.at::<E>(),
                vec![&dummy, &dummy, &dummy, &w, &add_buf],
                [MODE_ADD_WORD_DUAL, to_u32(adds.len(), "adds")?, to_u32(mask, "mask")?, 0, 0, 0, 0, 0],
                groups_capped(dev, adds.len().div_ceil(64))?,
            ));
        }
        let with_msg = !matches!(after, After::End);
        if with_msg {
            let pairs = self.h_len / 2;
            steps.push(Step::Dispatch8(
                Wide::BinPcsSumcheck.at::<E>(),
                vec![&p, &w, &dummy, &dummy, &mparams_buf, &out_msg],
                [MODE_SC_MSG_EXT, to_u32(pairs, "pairs")?, u32::from(!msg_scales.is_empty()), 0, 0, 0, 0, 0],
                atomic_groups(dev, pairs, 128)?,
            ));
        }
        let reads = vec![
            Step::Download(&out_msg, 0, (4 * E::BYTES) as u64),
            Step::Download(&p, bytes - E::BYTES as u64, E::BYTES as u64),
        ];
        let (msg, top) = self.st.run_opening(steps, reads, |slices| (decode_sc_msg(slices[0]), unpack_exts_bytes(slices[1])[0]))?;
        let msg = if with_msg { msg } else { ([E::ZERO; 2], [E::ZERO; 2]) };
        Ok((msg, (p, w, top)))
    }
}

impl<E: ChallengeField> StageColumns<E> for GpuColumns<'_, E> {
    type Tables = (Buffer, Buffer, E);

    fn factors(&self) -> &[E] {
        &self.factors
    }

    fn column(
        &mut self,
        last: &[E],
        from: usize,
        sc: &[GF2_64],
        lg_pairs: usize,
        his: &[&StreamingEq<E>],
        es: &[&[E]],
        _phi: &PhiLut<E>,
        pows: &E::Bits<E>,
        at: &[usize],
    ) -> Column<E> {
        self.column_on_device(last, from, sc, lg_pairs, his, es, pows, at).unwrap_or_else(|e| Self::fail(e))
    }

    fn fold(&mut self, beta: E) {
        assert!(self.pending.replace(beta).is_none(), "one fold a column");
    }

    fn finish(self, fk: &[E], psis: &[(E::Bits<E>, &StreamingEq<E>)], adds: &[(usize, E)], after: After<'_>) -> (([E; 2], [E; 2]), Self::Tables) {
        self.finish_on_device(fk, psis, adds, after).unwrap_or_else(|e| Self::fail(e))
    }

    fn contracts(&self, lanes: &[[E; 64]], es: &[E], _phi: &PhiLut<E>, pows: &E::Bits<E>) -> Vec<E> {
        self.contracts_on_device(&[(lanes, es)], pows).unwrap_or_else(|e| Self::fail(e)).pop().expect("one item")
    }

    fn contracts_many(&self, items: &[(&[[E; 64]], &[E])], _phi: &PhiLut<E>, pows: &E::Bits<E>) -> Vec<Vec<E>> {
        self.contracts_on_device(items, pows).unwrap_or_else(|e| Self::fail(e))
    }
}

impl<E: ChallengeField> StageCoeffs<E> for GpuBinProverState {
    fn words(&self) -> usize {
        1usize << self.params.word_vars
    }

    fn banks(&self, hi: &StreamingEq<E>, k: usize) -> Vec<[E; 64]> {
        self.banks_many(&[hi], k).pop().expect("one claim's lanes")
    }

    fn banks_many(&self, his: &[&StreamingEq<E>], k: usize) -> Vec<Vec<[E; 64]>> {
        self.gpu_banks_many(his, k)
            .unwrap_or_else(|e| panic!("Vulkan first-stage block lanes failed inside explicit GPU accelerator (no silent CPU fallback): {e}"))
    }

    fn block_dots(&self, row: &[E], from: usize, k: usize) -> Vec<E> {
        self.gpu_block_dots(row, from, k)
            .unwrap_or_else(|e| panic!("Vulkan first-stage block dots failed inside explicit GPU accelerator (no silent CPU fallback): {e}"))
    }

    fn gather_blocks(&self, mask_hi: usize, k: usize) -> Vec<GF2_64> {
        self.gpu_gather_blocks::<E>(mask_hi, k)
            .unwrap_or_else(|e| panic!("Vulkan first-stage block gather failed inside explicit GPU accelerator (no silent CPU fallback): {e}"))
    }
}

impl AcceleratedBinProverState for GpuBinProverState {
    fn stage0_canopy(&self, depth: usize) -> Vec<BinDigest> {
        self.tree0.level(&self.dev, depth).expect("Vulkan stage0_canopy failed")
    }

    fn open_stage0(&self, queries: &[usize]) -> TreeOpening {
        let open = || -> Result<TreeOpening, Error> {
            Ok(TreeOpening { base_fibers: self.stage0_fibers(queries)?, ext_fibers: Vec::new(), siblings: self.tree0.open(&self.dev, queries)? })
        };
        open().unwrap_or_else(|e| panic!("Vulkan stage-0 opening failed inside explicit GPU accelerator (no silent CPU fallback): {e}"))
    }
}

impl<E: ChallengeField> AcceleratedOpening<E> for GpuBinProverState {
    fn open_after_bind(
        &self,
        params: &BinPcsParams,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        canopy_depth: Option<usize>,
        t: &mut BinTranscript,
        apply_pow: &mut dyn FnMut(&mut BinTranscript, u32) -> Result<(u64, Vec<u8>), BinPcsError>,
    ) -> Result<(BinPcsProof<E>, Vec<u8>, Vec<Vec<BinDigest>>, OpeningCoins<E>), BinPcsError> {
        match self.open_after_bind_impl(params, claims, words, canopy_depth, t, apply_pow) {
            Ok(out) => Ok(out),
            Err(e) => panic!("Vulkan BinPcs opening failed inside explicit GPU accelerator (no silent CPU fallback): {e}"),
        }
    }
}

/// Device bytes of a GPU commitment with `params` on a device of `info`
/// ([`GpuBinPcsAccelerator::commit_checked`]): while it runs (the coefficients, the codeword and
/// its ping-pong partner, or one spare tile of a codeword in tiles, the tree, the subspace twiddles)
/// and resident after it ([`GpuBinProverState`]: coefficients, codeword, tree).
pub fn commit_state_bytes(info: &crate::DeviceInfo, params: &BinPcsParams) -> Result<(u64, u64), Error> {
    let b = |n: u64| crate::buffer_bytes(info, n);
    let chunk = tiles::chunk_bytes(info);
    let table = |bits: usize, entry: u64| tiles::table_bytes(info, bits, entry, chunk);
    let fold0 = *params.fold_schedule.first().ok_or_else(|| Error::Shape("BinPcsParams fold_schedule is empty".into()))?;
    let m = params.word_vars;
    let d0 = m + params.log_inv_rate;
    let resident = table(m, 8) + table(d0, 8) + table(d0 - fold0 + 1, BIN_DIGEST_STRIDE_BYTES as u64);
    let tw = pack_subspaces(&params.subspaces(m + 1), m + 1).len() as u64;
    let spare = if 8u64 << d0 > chunk || fft_needs_pingpong(m, d0) { b((8u64 << d0).min(chunk)) } else { 0 };
    Ok((resident + spare + b(tw * 8) + b(16), resident))
}

/// Explicit Vulkan GPU accelerator implementing both [`BinPcsAccelerator`] and
/// [`PrefixBinPcsAccelerator`] with cumulative kernel telemetry and zero silent CPU fallback.
#[derive(Clone)]
pub struct GpuBinPcsAccelerator {
    dev: Rc<Device>,
    stats: Rc<Cell<BinPcsGpuStats>>,
    /// The most bytes of a buffer of a tiled table ([`crate::tiles`]).
    chunk: u64,
}

impl GpuBinPcsAccelerator {
    /// Construct an explicit GPU accelerator bound to `dev`. Returns `Err(Error::Unsupported)`
    /// if the device lacks compute subgroup size 32 (`VK_EXT_subgroup_size_control`).
    pub fn new(dev: Rc<Device>) -> Result<Self, Error> {
        let chunk = tiles::chunk_bytes(dev.info());
        Self::with_max_chunk_bytes(dev, chunk)
    }

    /// [`Self::new`] with codes, trees and coefficients in buffers of at most `chunk` bytes, a power
    /// of two from [`tiles::MIN_CHUNK_BYTES`] to the device's own ([`tiles::chunk_bytes`]).
    pub fn with_max_chunk_bytes(dev: Rc<Device>, chunk: u64) -> Result<Self, Error> {
        check_sg32(&dev)?;
        let most = tiles::chunk_bytes(dev.info());
        if !chunk.is_power_of_two() || !(tiles::MIN_CHUNK_BYTES..=most).contains(&chunk) {
            return Err(Error::Shape(format!("a chunk of {chunk} bytes: a power of two from {} to {most}", tiles::MIN_CHUNK_BYTES)));
        }
        Ok(Self { dev, stats: Rc::new(Cell::new(BinPcsGpuStats::default())), chunk })
    }

    #[inline]
    pub fn device(&self) -> &Rc<Device> {
        &self.dev
    }

    #[inline]
    pub fn stats(&self) -> BinPcsGpuStats {
        self.stats.get()
    }

    /// Commit `bit_words` on the GPU, returning a typed `Result` (zero panic, zero fallback).
    pub fn commit_checked(
        &self,
        params: &BinPcsParams,
        bit_words: &[u64],
    ) -> Result<(BinCommitment, GpuBinProverState), Error> {
        self.commit_from(params, TableWords::Host(bit_words))
    }

    /// Commit the table words `words` already in VRAM (a slab prover's resident table,
    /// [`crate::service::ServiceTable`]): they are copied on the device and transformed there, so
    /// the table crosses the bus once for the whole proof.
    pub(crate) fn commit_resident(&self, params: &BinPcsParams, words: &Buffer, order: TableOrder) -> Result<(BinCommitment, GpuBinProverState), Error> {
        self.commit_from(params, TableWords::Device(words, order))
    }

    fn commit_from(&self, params: &BinPcsParams, table_words: TableWords<'_>) -> Result<(BinCommitment, GpuBinProverState), Error> {
        check_sg32(&self.dev)?;
        let Some(&fold0) = params.fold_schedule.first() else {
            return Err(Error::Shape("BinPcsParams fold_schedule is empty".into()));
        };
        let d0 = params
            .word_vars
            .checked_add(params.log_inv_rate)
            .filter(|&d| d < 32)
            .ok_or_else(|| Error::Shape(format!("BinPcsParams codeword exponent out of GPU range: word_vars={}, log_inv_rate={}", params.word_vars, params.log_inv_rate)))?;
        if fold0 > params.word_vars {
            return Err(Error::Shape(format!("fold_schedule[0]={fold0} exceeds word_vars={}", params.word_vars)));
        }
        let expected_words = 1usize
            .checked_shl(params.word_vars as u32)
            .ok_or_else(|| Error::Shape(format!("word_vars={} overflows usize", params.word_vars)))?;
        let given = match table_words {
            TableWords::Host(w) => w.len(),
            TableWords::Device(b, _) => (b.size() / 8) as usize,
        };
        if given != expected_words {
            return Err(Error::Shape(format!("bit_words length {given} != 2^{} = {expected_words}", params.word_vars)));
        }
        let m = params.word_vars;
        let f0 = 1usize << fold0;
        let leaves = (1usize << d0) / f0;
        let subs = params.subspaces(params.word_vars + 1);
        let tw = pack_subspaces(&subs, params.word_vars + 1);

        // The opening's folded tables are one buffer each: a commitment that could not be opened is refused.
        let table = (BIN_EXT_BYTES as u64) << m.saturating_sub(fold0);
        let limit = self.dev.info().max_storage_buffer_range as u64;
        if table > limit {
            return Err(Error::Vulkan(crate::VulkanError::TooLarge { bytes: table, limit }));
        }
        let coeffs = Tiled::new(&self.dev, m, 8, self.chunk)?;
        let code = Tiled::new(&self.dev, d0, 8, self.chunk)?;
        let nodes = Tiled::heap(&self.dev, leaves, self.chunk)?;
        let lg = code.lg();
        if fold0 > lg || fold0 > coeffs.lg() {
            return Err(Error::Shape(format!("fibers of 2^{fold0} words in tiles of 2^{lg}, 2^{} coefficients", coeffs.lg())));
        }
        let tw_buf = self.dev.buffer((tw.len() * 8) as u64)?;
        let dummy = self.dev.buffer(16)?;
        // The code's ping-pong partner, or the spare tile of a code in tiles.
        let encoder = Encoder { twiddles: &tw_buf, subs: &subs, first: 0, rows: 1, m, lg };
        let spare = if encoder.span() > 1 || fft_needs_pingpong(m, lg) { Some(self.dev.buffer(8 << lg)?) } else { None };

        let tile_words = 1usize << coeffs.lg();
        let mut steps = Vec::new();
        for (i, tile) in coeffs.tiles().iter().enumerate() {
            let at = i * tile_words;
            steps.push(match table_words {
                TableWords::Host(w) => Step::Upload(tile, words_as_bytes(&w[at..at + tile_words])),
                TableWords::Device(b, TableOrder::Code) => Step::Copy(b, (at * 8) as u64, tile, 0, (tile_words * 8) as u64),
                TableWords::Device(b, TableOrder::Rows) => Step::Dispatch(
                    Kernel::BinPcsCodeOrder,
                    vec![b, tile],
                    [to_u32(tile_words, "words")?, to_u32(fold0, "fold")?, to_u32(m - fold0, "row bits")?, to_u32(at, "first word")?],
                    to_u32(tile_words.div_ceil(2048), "workgroups")?,
                ),
            });
        }
        steps.push(Step::Upload(&tw_buf, words_as_bytes(&tw)));
        steps.push(zero_entry(&nodes));
        append_mobius(&self.dev, &mut steps, &coeffs, &dummy, m)?;
        for (span, tiles) in code.tiles().chunks(encoder.span()).enumerate() {
            let first_tile = span * encoder.span();
            encoder.append(&self.dev, &mut steps, Coeffs::Tiles(&coeffs), first_tile, &tiles.iter().collect::<Vec<_>>(), spare.as_ref())?;
            for (i, tile) in tiles.iter().enumerate() {
                let count = 1usize << (lg - fold0);
                let here = Leaves { of: leaves, first: (first_tile + i) * count, count, leaf_words: f0, row_stride: 0 };
                append_leaves(&self.dev, &mut steps, tile, here, &nodes, 0, params.merkle_hash())?;
            }
        }
        append_levels(&self.dev, &mut steps, &nodes, leaves, 0, params.merkle_hash())?;
        let (cap, kernel_ms) = run_in_jobs(&self.dev, steps, cap_steps(&nodes, leaves), tiles::digests)?;
        let mut s = self.stats.get();
        s.commits += 1;
        s.tiled_commits += usize::from(code.single().is_none());
        s.gpu_kernel_ms += kernel_ms;
        self.stats.set(s);

        let tree0 = GpuBinMerkleTree::hashed(nodes, 0, leaves, cap);
        let commitment = BinCommitment { root: tree0.root() };
        let state = GpuBinProverState {
            dev: self.dev.clone(),
            stats: self.stats.clone(),
            params: params.clone(),
            commitment: commitment.clone(),
            coeffs,
            code0: code,
            tree0,
            chunk: self.chunk,
        };
        Ok((commitment, state))
    }

    /// Commit `bit_words` on the GPU and wrap directly as a [`BinProverState`].
    pub fn commit_binpcs(
        &self,
        params: &BinPcsParams,
        bit_words: &[u64],
    ) -> Result<(BinCommitment, BinProverState), Error> {
        let (com, st) = self.commit_checked(params, bit_words)?;
        Ok((com.clone(), BinProverState::from_accelerated(params.clone(), com, Box::new(st))))
    }

    /// Commit a `UniformPlan` (`J = 16` coset hiding) table on the GPU, returning a typed `Result`.
    pub fn commit_uniform(
        &self,
        plan: &UniformPlan,
        table: &[u64],
        mut uniform: impl FnMut() -> u64,
    ) -> Result<(BinCommitment, BinProverState), Error> {
        let Some(&fold0) = plan.params.fold_schedule.first() else {
            return Err(Error::Shape("UniformPlan fold_schedule is empty".into()));
        };
        if plan.params.word_vars >= 32 || fold0 > plan.params.word_vars {
            return Err(Error::Shape(format!(
                "invalid UniformPlan shape: word_vars={}, f0={fold0}",
                plan.params.word_vars
            )));
        }
        let expected = 1usize << plan.params.word_vars;
        if table.len() != expected {
            return Err(Error::Shape(format!("uniform table length {} != {expected}", table.len())));
        }
        let mut code_order = vec![0u64; table.len()];
        for (i, &w) in table.iter().enumerate() {
            code_order[plan.code_index(i)] = if plan.is_uniform(i) { uniform() } else { w };
        }
        self.commit_binpcs(&plan.params, &code_order)
    }
}

impl dsig_field::duplex::PowGrindAccelerator for GpuBinPcsAccelerator {
    fn find_pow_nonce(&self, base: &dsig_field::keccak::State, nonce_word: usize, rounds: usize, bits: u32) -> u64 {
        match self.dev.keccak_pow_grind(base, nonce_word, rounds, bits) {
            Ok((nonce, ms)) => {
                let mut s = self.stats.get();
                s.pow_grinds += 1;
                s.pow_gpu_kernel_ms += ms;
                self.stats.set(s);
                nonce
            }
            Err(e) => panic!(
                "Vulkan proof-of-work grinding failed inside explicit GPU accelerator (no silent CPU fallback): {e}"
            ),
        }
    }
}

/// The words a commitment transforms: lent by the host, or already in a device buffer.
#[derive(Clone, Copy)]
enum TableWords<'a> {
    Host(&'a [u64]),
    Device(&'a Buffer, TableOrder),
}

/// The order a table on the device holds the words of a commitment in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TableOrder {
    /// The committed order.
    Code,
    /// A [`UniformPlan`]'s table order ([`UniformPlan::code_index`]): `2^f0` rows of consecutive
    /// words, `f0` the first fold; `binpcs_code_order.comp` puts it in code order.
    Rows,
}

impl BinPcsAccelerator for GpuBinPcsAccelerator {
    fn commit(
        &self,
        params: &BinPcsParams,
        bit_words: &[u64],
    ) -> (BinCommitment, Box<dyn AcceleratedBinProverState>) {
        match self.commit_checked(params, bit_words) {
            Ok((com, state)) => (com, Box::new(state)),
            Err(e) => panic!("Vulkan BinPcs commit failed inside explicit GPU accelerator (no silent CPU fallback): {e}"),
        }
    }

    fn forward_rank_gf64(&self, data: &[GF2_64], rows: usize, cols: usize, n: usize) -> Option<usize> {
        match self.dev.gf64_forward_rank(data, rows, cols, n) {
            Ok((rk, ms)) => {
                let mut s = self.stats.get();
                s.gf64_rank_calls += 1;
                s.gf64_rank_gpu_kernel_ms += ms;
                self.stats.set(s);
                Some(rk)
            }
            Err(e) => panic!(
                "Vulkan GF(2^64) panel elimination failed inside explicit GPU accelerator (no silent CPU fallback): {e}"
            ),
        }
    }
}

// ------------------------------------------------------------------------------------------------
// VRAM-Resident `PrefixBinPcs` (Transparent, Hiding, and Split-DA/Trace with `TREE_SPLIT_TRACE`)
// ------------------------------------------------------------------------------------------------

/// VRAM-resident prover state for Row-Interleaved [`PrefixBinPcs`]: stores ONLY the `L` active
/// rows' coefficients (`L * 2^m` u64s) and row-major codewords (`L * 2^{d_row}` u64s) plus the
/// 48-byte addressed Stage-0 Merkle tree in device VRAM.
pub struct GpuPrefixProverState {
    dev: Rc<Device>,
    stats: Rc<Cell<BinPcsGpuStats>>,
    plan: PrefixBinPcs,
    commitment: BinCommitment,
    row_coeffs_buf: Buffer,
    /// Tiles of columns, each row-major.
    row_codes: Tiled,
    tree0: GpuBinMerkleTree,
    tw_stage1_buf: Buffer,
}

impl GpuPrefixProverState {
    #[inline]
    pub fn plan(&self) -> &PrefixBinPcs {
        &self.plan
    }

    #[inline]
    pub fn commitment(&self) -> &BinCommitment {
        &self.commitment
    }
}

/// Early-frozen VRAM-resident DA half of a split-commitment [`PrefixBinPcs`] (`tree_id = 0`).
pub struct GpuSplitDaState {
    dev: Rc<Device>,
    stats: Rc<Cell<BinPcsGpuStats>>,
    plan: PrefixBinPcs,
    da_rows: usize,
    da_root: BinDigest,
    da_coeffs_buf: Buffer,
    da_codes: Tiled,
    da_tree: GpuBinMerkleTree,
    tw_stage1_buf: Buffer,
}

impl GpuSplitDaState {
    #[inline]
    pub fn da_root(&self) -> BinDigest {
        self.da_root
    }

    #[inline]
    pub fn da_rows(&self) -> usize {
        self.da_rows
    }
}

/// Combined VRAM-resident split-commitment [`PrefixBinPcs`] prover state (`tree_id = 0` for DA,
/// `TREE_SPLIT_TRACE = 0x80` for trace).
pub struct GpuSplitPrefixProverState {
    dev: Rc<Device>,
    stats: Rc<Cell<BinPcsGpuStats>>,
    plan: PrefixBinPcs,
    da_rows: usize,
    trace_rows: usize,
    commitment: SplitPrefixCommitment,
    row_coeffs_buf: Buffer,
    da_codes: Tiled,
    trace_codes: Tiled,
    da_tree: GpuBinMerkleTree,
    trace_tree: GpuBinMerkleTree,
    tw_stage1_buf: Buffer,
}

impl GpuSplitPrefixProverState {
    #[inline]
    pub fn commitment(&self) -> SplitPrefixCommitment {
        self.commitment
    }
}

/// Encode `num_rows` rows (`num_rows * 2^m` u64s) in VRAM into `(coeffs_buf, row_codes, tree, tw_buf)`
/// under `tree_id` (`0` or `TREE_SPLIT_TRACE = 0x80`). The code's tiles are runs of columns, so that a
/// tile holds whole leaves (a leaf is one column).
fn commit_prefix_rows_gpu(
    accel: &GpuBinPcsAccelerator,
    plan: &PrefixBinPcs,
    tree_id: u64,
    num_rows: usize,
    row_words_flat: &[u64],
) -> Result<(Buffer, Tiled, GpuBinMerkleTree, Buffer), Error> {
    let GpuBinPcsAccelerator { dev, stats, chunk } = accel;
    let dev: &Device = dev;
    check_sg32(dev)?;
    let m = plan.row_word_vars();
    let rw = plan.row_words();
    if row_words_flat.len() != num_rows * rw || num_rows == 0 {
        return Err(Error::Shape(format!(
            "prefix row words length {} != {num_rows} * {rw}",
            row_words_flat.len()
        )));
    }
    let d_row = plan.row_code_bits();
    let n_leaves = 1usize << d_row;
    let subs = plan.stage1_subspaces();
    let tw = pack_subspaces(&subs, m + 1);

    let coeffs_bytes = (num_rows * rw * 8) as u64;
    let column = (num_rows * 8) as u64;

    let row_coeffs_buf = dev.buffer(coeffs_bytes)?;
    let codes = Tiled::new(dev, d_row, column, *chunk)?;
    let nodes = Tiled::heap(dev, n_leaves, *chunk)?;
    let tw_buf = dev.buffer((tw.len() * 8) as u64)?;
    let dummy = dev.buffer(16)?;
    let lg = codes.lg();
    let encoder = Encoder { twiddles: &tw_buf, subs: &subs, first: 0, rows: num_rows, m, lg };
    let spare = if encoder.span() > 1 || fft_needs_pingpong(m, lg) { Some(dev.buffer(column << lg)?) } else { None };

    let mut steps = vec![
        Step::Upload(&row_coeffs_buf, words_as_bytes(row_words_flat)),
        Step::Upload(&tw_buf, words_as_bytes(&tw)),
        zero_entry(&nodes),
    ];
    append_mobius_dispatches(dev, &mut steps, &row_coeffs_buf, &dummy, num_rows, m)?;
    for (span, tiles) in codes.tiles().chunks(encoder.span()).enumerate() {
        let first_tile = span * encoder.span();
        encoder.append(dev, &mut steps, Coeffs::Rows(&row_coeffs_buf), first_tile, &tiles.iter().collect::<Vec<_>>(), spare.as_ref())?;
        for (i, tile) in tiles.iter().enumerate() {
            // Row-major hashing directly over the tile, ZERO transpose!
            let here = Leaves { of: n_leaves, first: (first_tile + i) << lg, count: 1 << lg, leaf_words: num_rows, row_stride: 1 << lg };
            append_leaves(dev, &mut steps, tile, here, &nodes, tree_id, plan.params().merkle_hash())?;
        }
    }
    append_levels(dev, &mut steps, &nodes, n_leaves, tree_id, plan.params().merkle_hash())?;
    let (cap, kernel_ms) = run_in_jobs(dev, steps, cap_steps(&nodes, n_leaves), tiles::digests)?;
    let mut s = stats.get();
    s.prefix_commits += 1;
    s.tiled_commits += usize::from(codes.single().is_none());
    s.gpu_kernel_ms += kernel_ms;
    stats.set(s);
    Ok((row_coeffs_buf, codes, GpuBinMerkleTree::hashed(nodes, tree_id, n_leaves, cap), tw_buf))
}

/// Pack queried `L`-symbol fibers (columns) of the row-major tiles `codes` on the device
/// (`BinPcsMobius` Mode 2), one contiguous DMA a tile, in the order of `queries`.
fn gather_prefix_fibers_gpu(dev: &Device, codes: &Tiled, num_rows: usize, queries: &[usize]) -> Result<Vec<GF2_64>, Error> {
    if queries.is_empty() {
        return Ok(Vec::new());
    }
    let columns = 1usize << codes.lg();
    let mut of_tile: Vec<(Vec<u64>, Vec<usize>)> = vec![Default::default(); codes.tiles().len()];
    for (i, &q) in queries.iter().enumerate() {
        let (at, places) = of_tile.get_mut(q >> codes.lg()).ok_or(Error::Vulkan(crate::VulkanError::OutOfBounds))?;
        at.push((q & (columns - 1)) as u64);
        places.push(i);
    }
    let mut reads = Vec::new();
    for ((at, places), tile) in of_tile.iter().zip(codes.tiles()).filter(|((at, _), _)| !at.is_empty()) {
        reads.push((at, places, tile, dev.buffer((at.len() * 8) as u64)?, dev.buffer((at.len() * num_rows * 8) as u64)?));
    }
    let mut steps: Vec<Step<'_>> = reads.iter().map(|(at, _, _, q_buf, _)| Step::Upload(q_buf, words_as_bytes(at))).collect();
    for (at, _, tile, q_buf, out) in &reads {
        steps.push(Step::Dispatch8(
            Kernel::BinPcsMobius,
            vec![tile, q_buf, out],
            [
                MODE_PACK_PREFIX_FIBERS,
                to_u32(num_rows, "num_rows")?,
                to_u32(columns, "columns")?,
                to_u32(at.len(), "num_q")?,
                0,
                0,
                0,
                0,
            ],
            groups_capped(dev, (at.len() * num_rows).div_ceil(256))?,
        ));
    }
    let downloads = reads.iter().map(|(_, _, _, _, out)| Step::Download(out, 0, out.size())).collect();
    let (fibers, _) = run_in_jobs(dev, steps, downloads, |slices| {
        let mut fibers = vec![GF2_64::ZERO; queries.len() * num_rows];
        for (slice, (_, places, _, _, _)) in slices.iter().zip(&reads) {
            for (words, &i) in copy_bytes_to_words(slice).chunks_exact(num_rows).zip(places.iter()) {
                for (to, &w) in fibers[i * num_rows..(i + 1) * num_rows].iter_mut().zip(words) {
                    *to = GF2_64(w);
                }
            }
        }
        fibers
    })?;
    Ok(fibers)
}

#[allow(clippy::too_many_arguments)]
fn open_prefix_core_gpu(
    dev: &Rc<Device>,
    stats: &Rc<Cell<BinPcsGpuStats>>,
    plan: &PrefixBinPcs,
    row_coeffs_buf: &Buffer,
    tw_stage1_buf: &Buffer,
    mut gather_stage0: impl FnMut(&[usize]) -> Result<(Vec<GF2_64>, Vec<BinDigest>), Error>,
    claims: &[(Vec<BinExt>, BinExt)],
    words: Option<&WordClaim>,
    t: &mut BinTranscript,
) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), Error> {
    let params = plan.params();
    let f0 = plan.f0();
    let m = plan.row_word_vars();
    let rw = plan.row_words();
    let total_rows = plan.total_rows();
    let d_row = plan.row_code_bits();
    let l = plan.active_row_count();
    let dummy = dev.buffer(16)?;
    let out_msg_buf = dev.buffer((4 * BIN_EXT_BYTES) as u64)?;

    let add_ms = |dev: &Device| {
        if let Some(ms) = dev.last_kernel_ms() {
            let mut s = stats.get();
            s.gpu_kernel_ms += ms;
            stats.set(s);
        }
    };

    // 1. Ring-switching lane evaluations directly from VRAM `row_coeffs_buf` (active rows ONLY!).
    let mut lane_evals = Vec::with_capacity(claims.len());
    for (z, _) in claims {
        let eq_row = eq_table(&z[6 + m..]);
        let mono_col = StreamingEq::new_monomial(&z[6..6 + m]);
        let lo_len = mono_col.lo_len();
        let blocks_per_row = rw / lo_len;
        let eq_lo_u32 = pack_exts_u32(mono_col.lo_table());
        let mut scales = Vec::with_capacity(l * blocks_per_row);
        for &u in plan.active_rows() {
            let rs = eq_row[u];
            for b in 0..blocks_per_row {
                scales.push(rs * mono_col.block_scale(b));
            }
        }
        let sc_u32 = pack_exts_u32(&scales);
        let eq_buf = dev.buffer((eq_lo_u32.len() * 4) as u64)?;
        let sc_buf = dev.buffer((sc_u32.len() * 4) as u64)?;
        let out_lanes = dev.buffer((64 * BIN_EXT_BYTES) as u64)?;
        let n_blocks = l * blocks_per_row;
        let steps = [
            Step::Upload(&eq_buf, u32s_as_bytes(&eq_lo_u32)),
            Step::Upload(&sc_buf, u32s_as_bytes(&sc_u32)),
            Step::Zero(&out_lanes, (64 * BIN_EXT_BYTES) as u64),
            Step::TimerStart,
            Step::Dispatch8(
                Kernel::BinPcsLaneW,
                vec![row_coeffs_buf, &eq_buf, &sc_buf, &out_lanes, &dummy],
                [MODE_LANE_EVALS, to_u32(n_blocks, "n_blocks")?, to_u32(lo_len, "lo_len")?, 0, 0, 0, 0, 0],
                atomic_groups(dev, n_blocks, 1)?,
            ),
            Step::TimerStop,
            Step::Download(&out_lanes, 0, (64 * BIN_EXT_BYTES) as u64),
        ];
        let s_vec: [BinExt; 64] = dev
            .run_with(&steps, |slices| unpack_exts_bytes(slices[0]))?
            .try_into()
            .expect("64 lane evals");
        add_ms(dev);
        t.absorb_ext(b"prfpcs/lanes", &s_vec);
        lane_evals.push(s_vec);
    }

    let eta = t.challenge_ext();
    let alpha = t.challenge_ext();
    let pows = powers_alpha(alpha);
    let mut eta_pows = Vec::with_capacity(claims.len());
    let mut cur_eta = BinExt::ONE;
    for _ in 0..claims.len() {
        eta_pows.push(cur_eta);
        cur_eta *= eta;
    }
    let mut combined_s = [BinExt::ZERO; 64];
    for (s, &ep) in lane_evals.iter().zip(&eta_pows) {
        for u in 0..64 {
            combined_s[u] ^= ep * s[u];
        }
    }
    let mut sigma = BinExt::ZERO;
    for k in 0..320 {
        let mut ck = 0u64;
        for u in 0..64 {
            ck |= combined_s[u].bit(k) << u;
        }
        sigma ^= pows[k].mul_gf64(GF2_64(ck));
    }
    if let Some(wc) = words {
        sigma ^= cur_eta * wc.value;
    }

    // 2. Build all `total_rows * rw` Stage-0 dual weights directly in VRAM!
    let total_words = total_rows * rw;
    let w_bytes = (total_words * BIN_EXT_BYTES) as u64;
    let w_rows_buf = dev.buffer(w_bytes)?;
    let phi_lut = pack_phi_nibble_lut::<BinExt>(&pows);
    let phi_buf = dev.buffer((phi_lut.len() * 4) as u64)?;
    let mut eq_bufs = Vec::with_capacity(claims.len());
    let mut sc_bufs = Vec::with_capacity(claims.len());
    let mut eq_data = Vec::with_capacity(claims.len());
    let mut sc_data = Vec::with_capacity(claims.len());
    let mut lo_vars_list = Vec::with_capacity(claims.len());
    for ((z, _), &ep) in claims.iter().zip(&eta_pows) {
        let eq_row = eq_table(&z[6 + m..]);
        let mono_col = StreamingEq::new_monomial(&z[6..6 + m]);
        let lo_vars = mono_col.lo_vars();
        let blocks_per_row = rw / mono_col.lo_len();
        let eq_u32 = pack_exts_u32(mono_col.lo_table());
        let mut scales = Vec::with_capacity(total_rows * blocks_per_row);
        for &er in &eq_row {
            let rs = ep * er;
            for b in 0..blocks_per_row {
                scales.push(rs * mono_col.block_scale(b));
            }
        }
        let sc_u32 = pack_exts_u32(&scales);
        eq_bufs.push(dev.buffer((eq_u32.len() * 4) as u64)?);
        sc_bufs.push(dev.buffer((sc_u32.len() * 4) as u64)?);
        eq_data.push(eq_u32);
        sc_data.push(sc_u32);
        lo_vars_list.push(lo_vars);
    }

    // Split optional `WordClaim` by row index `u = idx >> m`.
    let mut row_wd_uploads: Vec<(usize, usize, Vec<u32>, Buffer)> = Vec::new();
    if let Some(wc) = words {
        let mut by_row: Vec<Vec<(usize, BinExt)>> = vec![Vec::new(); total_rows];
        let col_mask = rw - 1;
        for &(idx, w) in &wc.terms {
            by_row[idx >> m].push((idx & col_mask, w));
        }
        for (u, terms) in by_row.into_iter().enumerate() {
            if !terms.is_empty() {
                let (mask, vals) = WordClaim { terms, value: BinExt::ZERO }.dual_components(cur_eta);
                let u32s = pack_exts_u32(&vals);
                let buf = dev.buffer((u32s.len() * 4) as u64)?;
                row_wd_uploads.push((u, mask, u32s, buf));
            }
        }
    }

    // Build `row_slot[0..total_rows]` (`0xFFFFFFFFu` for dead rows) for Stage-0 Round 0.
    let mut row_slot_params = vec![0u32; 20 + total_rows];
    for slot in &mut row_slot_params[20..] {
        *slot = u32::MAX;
    }
    for (r_idx, &u) in plan.active_rows().iter().enumerate() {
        row_slot_params[20 + u] = r_idx as u32;
    }
    let row_slot_buf = dev.buffer((row_slot_params.len() * 4) as u64)?;

    let mut steps: Vec<Step<'_>> = Vec::new();
    steps.push(Step::Upload(&phi_buf, u32s_as_bytes(&phi_lut)));
    for i in 0..claims.len() {
        steps.push(Step::Upload(&eq_bufs[i], u32s_as_bytes(&eq_data[i])));
        steps.push(Step::Upload(&sc_bufs[i], u32s_as_bytes(&sc_data[i])));
    }
    for (_, _, u32s, buf) in &row_wd_uploads {
        steps.push(Step::Upload(buf, u32s_as_bytes(u32s)));
    }
    steps.push(Step::Upload(&row_slot_buf, u32s_as_bytes(&row_slot_params)));
    steps.push(Step::Zero(&out_msg_buf, (4 * BIN_EXT_BYTES) as u64));
    if claims.len() > 1 {
        steps.push(Step::Zero(&w_rows_buf, w_bytes));
    }
    steps.push(Step::TimerStart);

    let w_groups = groups_capped(dev, total_words.div_ceil(64))?;
    if claims.len() == 1 {
        steps.push(Step::Dispatch8(
            Kernel::BinPcsLaneW,
            vec![&dummy, &eq_bufs[0], &sc_bufs[0], &w_rows_buf, &phi_buf],
            [MODE_BUILD_W_SINGLE, to_u32(total_words, "total_words")?, lo_vars_list[0] as u32, 0, 0, 0, 0, 0],
            w_groups,
        ));
    } else {
        for i in 0..claims.len() {
            steps.push(Step::Dispatch8(
                Kernel::BinPcsLaneW,
                vec![&dummy, &eq_bufs[i], &sc_bufs[i], &w_rows_buf, &phi_buf],
                [MODE_ACCUM_U, to_u32(total_words, "total_words")?, lo_vars_list[i] as u32, 0, 0, 0, 0, 0],
                w_groups,
            ));
        }
        steps.push(Step::Dispatch8(
            Kernel::BinPcsLaneW,
            vec![&dummy, &dummy, &dummy, &w_rows_buf, &phi_buf],
            [MODE_APPLY_PHI_INPLACE, to_u32(total_words, "total_words")?, 0, 0, 0, 0, 0, 0],
            w_groups,
        ));
    }
    for (u, mask, u32s, buf) in &row_wd_uploads {
        let wd_len = u32s.len() / 10;
        steps.push(Step::Dispatch8(
            Kernel::BinPcsLaneW,
            vec![&dummy, &dummy, &dummy, &w_rows_buf, buf],
            [
                MODE_ADD_WORD_DUAL,
                to_u32(wd_len, "wd_len")?,
                to_u32(*mask, "wd_mask")?,
                to_u32(u * rw, "row_off")?,
                0,
                0,
                0,
                0,
            ],
            groups_capped(dev, wd_len.div_ceil(64))?,
        ));
    }
    // Stage-0 Round 0 row-binding message (`[c0, c2]`).
    let pairs0 = (total_rows / 2) * rw;
    steps.push(Step::Dispatch8(
        Kernel::BinPcsSumcheck,
        vec![row_coeffs_buf, &w_rows_buf, &dummy, &dummy, &row_slot_buf, &out_msg_buf],
        [MODE_SC_ROW_MSG_GF64, to_u32(pairs0, "pairs0")?, to_u32(rw, "rw")?, 0, 0, 0, 0, 0],
        atomic_groups(dev, pairs0, 128)?,
    ));
    steps.push(Step::TimerStop);
    steps.push(Step::Download(&out_msg_buf, 0, (4 * BIN_EXT_BYTES) as u64));

    let mut row_msg = dev.run_with(&steps, |slices| decode_sc_msg(slices[0]).0)?;
    add_ms(dev);
    drop(steps);
    drop((eq_bufs, sc_bufs, row_wd_uploads, phi_buf));

    // Run `f0` Stage-0 pure multilinear row-binding rounds in VRAM!
    let mut claim = sigma;
    let mut stage0_sumcheck = Vec::with_capacity(f0);
    let mut r_row = Vec::with_capacity(f0);
    let mut p_rows_vram: Option<Buffer> = None;
    let mut w_rows_vram: Buffer = w_rows_buf;

    for round in 0..f0 {
        stage0_sumcheck.push(row_msg);
        let r = sumcheck_challenge(t, &mut claim, row_msg);
        r_row.push(r);

        let row_pairs = 1usize << (f0 - 1 - round);
        let elems_out = row_pairs * rw;
        let out_bytes = (elems_out * BIN_EXT_BYTES) as u64;
        let p_next = dev.buffer(out_bytes)?;
        let w_next = dev.buffer(out_bytes)?;

        let mut fparams = if round == 0 {
            row_slot_params.clone()
        } else {
            vec![0u32; 20]
        };
        encode_ext_u32(r, &mut fparams[0..10]);
        let fparams_buf = dev.buffer((fparams.len() * 4) as u64)?;
        let fold_mode = if round == 0 { MODE_SC_ROW_FOLD_GF64 } else { MODE_SC_ROW_FOLD_EXT };
        let p_src = p_rows_vram.as_ref().unwrap_or(row_coeffs_buf);

        let mut rsteps = vec![
            Step::Upload(&fparams_buf, u32s_as_bytes(&fparams)),
            Step::TimerStart,
            Step::Dispatch8(
                Kernel::BinPcsSumcheck,
                vec![p_src, &w_rows_vram, &p_next, &w_next, &fparams_buf, &dummy],
                [fold_mode, to_u32(elems_out, "elems_out")?, to_u32(rw, "rw")?, 0, 0, 0, 0, 0],
                groups_capped(dev, elems_out.div_ceil(128))?,
            ),
        ];
        if round + 1 < f0 {
            let next_pairs = (row_pairs / 2) * rw;
            rsteps.insert(1, Step::Zero(&out_msg_buf, (4 * BIN_EXT_BYTES) as u64));
            rsteps.push(Step::Dispatch8(
                Kernel::BinPcsSumcheck,
                vec![&p_next, &w_next, &dummy, &dummy, &fparams_buf, &out_msg_buf],
                [MODE_SC_ROW_MSG_EXT, to_u32(next_pairs, "next_pairs")?, to_u32(rw, "rw")?, 0, 0, 0, 0, 0],
                atomic_groups(dev, next_pairs, 128)?,
            ));
            rsteps.push(Step::TimerStop);
            rsteps.push(Step::Download(&out_msg_buf, 0, (4 * BIN_EXT_BYTES) as u64));
            row_msg = dev.run_with(&rsteps, |slices| decode_sc_msg(slices[0]).0)?;
        } else {
            rsteps.push(Step::TimerStop);
            dev.run_with(&rsteps, |_| ())?;
        }
        add_ms(dev);
        p_rows_vram = Some(p_next);
        w_rows_vram = w_next;
    }

    // 3. Stage 1..S-1 BaseFold over the `m = word_vars - f0` column variables in VRAM!
    let subs_stage1 = plan.stage1_subspaces();
    let tail_schedule = &params.fold_schedule[1..];
    let col_folds: usize = tail_schedule.iter().sum();

    let mut inner_roots = Vec::with_capacity(tail_schedule.len());
    let mut inner_stages: Vec<(Tiled, GpuBinMerkleTree, usize)> =
        Vec::with_capacity(tail_schedule.len());
    let mut stage_folds = Vec::with_capacity(col_folds);
    let mut col_sumcheck = Vec::with_capacity(m);
    let mut fold_terms = Vec::with_capacity(col_folds);
    let mut high = BinExt::ZERO;

    let p_stage1_vram = p_rows_vram.expect("folded p_cur in VRAM");
    let w_stage1_vram = w_rows_vram;

    // Encode Stage-1 `code1` (`2^{d_row}` BinExts) directly from VRAM `p_stage1_vram` via 5-limb
    // `BinPcsLchFft` + interleave + 48B `BinMerkleTree` (`tree_id = 1`) in ONE submission!
    if let Some(&first_inner_fold) = tail_schedule.first() {
        let n_code1 = 1usize << d_row;
        let leaves1 = n_code1 >> first_inner_fold;
        let width1 = 1usize << first_inner_fold;
        let limbs_in = dev.buffer((5 * rw * 8) as u64)?;
        let limbs_a = dev.buffer((5 * n_code1 * 8) as u64)?;
        let limbs_b = if fft_needs_pingpong(m, d_row) {
            Some(dev.buffer((5 * n_code1 * 8) as u64)?)
        } else {
            None
        };
        let code1_buf = dev.buffer((n_code1 * BIN_EXT_BYTES) as u64)?;
        let nodes1 = Tiled::heap(dev, leaves1, tiles::chunk_bytes(dev.info()))?;

        let mut csteps = vec![
            zero_entry(&nodes1),
            Step::TimerStart,
            Step::Dispatch8(
                Kernel::BinPcsMobius,
                vec![&p_stage1_vram, &dummy, &limbs_in],
                [MODE_DEINTERLEAVE_EXT, to_u32(rw, "rw")?, 0, 0, 0, 0, 0, 0],
                groups_capped(dev, rw.div_ceil(256))?,
            ),
        ];
        let in_b = append_lch_fft_dispatches(
            dev,
            &mut csteps,
            &limbs_in,
            &limbs_a,
            limbs_b.as_ref(),
            tw_stage1_buf,
            5,
            m,
            d_row,
        )?;
        let limbs_final = if in_b { limbs_b.as_ref().unwrap() } else { &limbs_a };
        csteps.push(Step::Dispatch8(
            Kernel::BinPcsMobius,
            vec![limbs_final, &dummy, &code1_buf],
            [MODE_INTERLEAVE_EXT, to_u32(n_code1, "n_code1")?, 0, 0, 0, 0, 0, 0],
            groups_capped(dev, n_code1.div_ceil(256))?,
        ));
        append_bin_merkle_dispatches(
            dev,
            &mut csteps,
            &code1_buf,
            &nodes1,
            leaves1,
            width1 * 5,
            1,
            0,
            params.merkle_hash(),
        )?;
        csteps.push(Step::TimerStop);
        csteps.extend(cap_steps(&nodes1, leaves1));

        let cap1 = dev.run_with(&csteps, tiles::digests)?;
        add_ms(dev);
        drop(csteps);
        let tree1 = GpuBinMerkleTree::hashed(nodes1, 1, leaves1, cap1);
        t.absorb_digest(b"prfpcs/inner_root", &tree1.root());
        inner_roots.push(tree1.root());
        inner_stages.push((Tiled::one(code1_buf, d_row, BIN_EXT_BYTES as u64), tree1, first_inner_fold));
    }

    // Column BaseFold lockstep sumcheck over `(p_stage1_vram, w_stage1_vram)`!
    let scales_at = |step: usize| subs_stage1.times_y_scales(step + 1, m - step - 1);
    let mut scales = if col_folds > 0 { scales_at(0) } else { Vec::new() };
    let mut cur_n = rw;
    let mut p_vram: Option<Buffer> = Some(p_stage1_vram);
    let mut w_vram: Option<Buffer> = Some(w_stage1_vram);
    let mut p_cpu: Vec<BinExt> = Vec::new();
    let mut w_cpu: Vec<BinExt> = Vec::new();
    let mut on_cpu = false;
    let mut top_elem = BinExt::ZERO;
    let mut msg: ([BinExt; 2], [BinExt; 2]);

    if cur_n <= GPU_SUMCHECK_TAIL_ELEMS {
        let bytes = (cur_n * BIN_EXT_BYTES) as u64;
        (p_cpu, w_cpu) = dev.run_with(
            &[
                Step::Download(p_vram.as_ref().unwrap(), 0, bytes),
                Step::Download(w_vram.as_ref().unwrap(), 0, bytes),
            ],
            |slices| (unpack_exts_bytes(slices[0]), unpack_exts_bytes(slices[1])),
        )?;
        p_vram = None;
        w_vram = None;
        on_cpu = true;
        msg = cpu_round_msg(&p_cpu, &w_cpu, if col_folds > 0 { Some(scales.as_slice()) } else { None });
    } else {
        let mparams = pack_sumcheck_params(BinExt::ZERO, BinExt::ZERO, &scales);
        let mparams_buf = dev.buffer((mparams.len() * 4) as u64)?;
        let pairs = cur_n / 2;
        let steps = [
            Step::Upload(&mparams_buf, u32s_as_bytes(&mparams)),
            Step::Zero(&out_msg_buf, (4 * BIN_EXT_BYTES) as u64),
            Step::TimerStart,
            Step::Dispatch8(
                Kernel::BinPcsSumcheck,
                vec![
                    p_vram.as_ref().unwrap(),
                    w_vram.as_ref().unwrap(),
                    &dummy,
                    &dummy,
                    &mparams_buf,
                    &out_msg_buf,
                ],
                [MODE_SC_MSG_EXT, to_u32(pairs, "pairs")?, u32::from(col_folds > 0), 0, 0, 0, 0, 0],
                atomic_groups(dev, pairs, 128)?,
            ),
            Step::TimerStop,
            Step::Download(&out_msg_buf, 0, (4 * BIN_EXT_BYTES) as u64),
            Step::Download(
                p_vram.as_ref().unwrap(),
                ((cur_n - 1) * BIN_EXT_BYTES) as u64,
                BIN_EXT_BYTES as u64,
            ),
        ];
        (msg, top_elem) = dev.run_with(&steps, |slices| {
            (decode_sc_msg(slices[0]), unpack_exts_bytes(slices[1])[0])
        })?;
        add_ms(dev);
    }

    let mut step = 0usize;
    let mut cur_code_len = 1usize << d_row;
    for (inner_idx, &k_fold) in tail_schedule.iter().enumerate() {
        let stage_first = step;
        let mut stage_coins = Vec::with_capacity(k_fold);
        for _ in 0..k_fold {
            let cur_m = m - step - 1;
            let (c, e) = msg;
            col_sumcheck.push(c);
            fold_terms.push(e);
            let (a_fold, b_fold) = fold_challenge(t, &mut claim, c, e);
            stage_coins.push((a_fold, b_fold));
            stage_folds.push((a_fold, b_fold));
            let top = if on_cpu { p_cpu[p_cpu.len() - 1] } else { top_elem };
            high ^= b_fold * top.mul_gf64(scales[cur_m]);
            let next_scales = (step + 1 < col_folds).then(|| scales_at(step + 1));
            let next_is_fold = next_scales.is_some();
            let compute_next = next_is_fold || params.final_vars > 0;
            let half = cur_n / 2;

            if !on_cpu {
                let fparams = pack_sumcheck_params(a_fold, b_fold, &scales);
                let fparams_buf = dev.buffer((fparams.len() * 4) as u64)?;
                let next_bytes = (half * BIN_EXT_BYTES) as u64;
                let p_next = dev.buffer(next_bytes)?;
                let w_next = dev.buffer(next_bytes)?;
                let fold_groups = groups_capped(dev, half.div_ceil(128))?;

                if half <= GPU_SUMCHECK_TAIL_ELEMS || !compute_next {
                    let steps = [
                        Step::Upload(&fparams_buf, u32s_as_bytes(&fparams)),
                        Step::TimerStart,
                        Step::Dispatch8(
                            Kernel::BinPcsSumcheck,
                            vec![
                                p_vram.as_ref().unwrap(),
                                w_vram.as_ref().unwrap(),
                                &p_next,
                                &w_next,
                                &fparams_buf,
                                &dummy,
                            ],
                            [MODE_SC_FOLD_EXT, to_u32(half, "half")?, 1u32, 0, 0, 0, 0, 0],
                            fold_groups,
                        ),
                        Step::TimerStop,
                        Step::Download(&p_next, 0, next_bytes),
                        Step::Download(&w_next, 0, next_bytes),
                    ];
                    (p_cpu, w_cpu) = dev.run_with(&steps, |slices| {
                        (unpack_exts_bytes(slices[0]), unpack_exts_bytes(slices[1]))
                    })?;
                    add_ms(dev);
                    p_vram = None;
                    w_vram = None;
                    on_cpu = true;
                    msg = if compute_next {
                        cpu_round_msg(&p_cpu, &w_cpu, next_scales.as_deref())
                    } else {
                        ([BinExt::ZERO; 2], [BinExt::ZERO; 2])
                    };
                } else {
                    let mparams = pack_sumcheck_params(BinExt::ZERO, BinExt::ZERO, next_scales.as_deref().unwrap_or(&[]));
                    let mparams_buf = dev.buffer((mparams.len() * 4) as u64)?;
                    let next_pairs = half / 2;
                    let steps = [
                        Step::Upload(&fparams_buf, u32s_as_bytes(&fparams)),
                        Step::Upload(&mparams_buf, u32s_as_bytes(&mparams)),
                        Step::Zero(&out_msg_buf, (4 * BIN_EXT_BYTES) as u64),
                        Step::TimerStart,
                        Step::Dispatch8(
                            Kernel::BinPcsSumcheck,
                            vec![
                                p_vram.as_ref().unwrap(),
                                w_vram.as_ref().unwrap(),
                                &p_next,
                                &w_next,
                                &fparams_buf,
                                &dummy,
                            ],
                            [MODE_SC_FOLD_EXT, to_u32(half, "half")?, 1u32, 0, 0, 0, 0, 0],
                            fold_groups,
                        ),
                        Step::Dispatch8(
                            Kernel::BinPcsSumcheck,
                            vec![&p_next, &w_next, &dummy, &dummy, &mparams_buf, &out_msg_buf],
                            [MODE_SC_MSG_EXT, to_u32(next_pairs, "next_pairs")?, u32::from(next_is_fold), 0, 0, 0, 0, 0],
                            atomic_groups(dev, next_pairs, 128)?,
                        ),
                        Step::TimerStop,
                        Step::Download(&out_msg_buf, 0, (4 * BIN_EXT_BYTES) as u64),
                        Step::Download(&p_next, ((half - 1) * BIN_EXT_BYTES) as u64, BIN_EXT_BYTES as u64),
                    ];
                    (msg, top_elem) = dev.run_with(&steps, |slices| {
                        (decode_sc_msg(slices[0]), unpack_exts_bytes(slices[1])[0])
                    })?;
                    add_ms(dev);
                    p_vram = Some(p_next);
                    w_vram = Some(w_next);
                }
            } else {
                (p_cpu, w_cpu, msg) = cpu_fold_round(
                    &p_cpu,
                    &w_cpu,
                    a_fold,
                    Some((b_fold, &scales)),
                    next_scales.as_deref(),
                    compute_next,
                );
            }
            if let Some(ns) = next_scales {
                scales = ns;
            }
            cur_n = half;
            step += 1;
        }

        if inner_idx + 1 < tail_schedule.len() {
            let next_fold = tail_schedule[inner_idx + 1];
            let tree_id = (inner_idx + 2) as u64;
            let src_buf = inner_stages.last().and_then(|stage| stage.0.single()).expect("the previous stage's code, one buffer");
            let n_out = cur_code_len >> k_fold;
            let next_width = 1usize << next_fold;
            let leaves = n_out / next_width;
            let dst_code = dev.buffer((n_out * BIN_EXT_BYTES) as u64)?;
            let nodes = Tiled::heap(dev, leaves, tiles::chunk_bytes(dev.info()))?;
            let coins = pack_fold_coins(&stage_coins);
            let coins_buf = dev.buffer((coins.len() * 4) as u64)?;
            let fibers_per_wg = 128usize >> (k_fold - 1);

            let mut fsteps = vec![
                Step::Upload(&coins_buf, u32s_as_bytes(&coins)),
                zero_entry(&nodes),
                Step::TimerStart,
                Step::Dispatch8(
                    Kernel::BinPcsCodeFold,
                    vec![src_buf, &dst_code, tw_stage1_buf, &coins_buf],
                    [1u32, to_u32(n_out, "n_out")?, to_u32(stage_first, "stage_first")?, k_fold as u32, 0, 0, 0, 0],
                    groups_capped(dev, n_out.div_ceil(fibers_per_wg))?,
                ),
            ];
            append_bin_merkle_dispatches(dev, &mut fsteps, &dst_code, &nodes, leaves, next_width * 5, tree_id, 0, params.merkle_hash())?;
            fsteps.push(Step::TimerStop);
            fsteps.extend(cap_steps(&nodes, leaves));
            let cap = dev.run_with(&fsteps, tiles::digests)?;
            add_ms(dev);
            drop(fsteps);
            let tree = GpuBinMerkleTree::hashed(nodes, tree_id, leaves, cap);
            t.absorb_digest(b"prfpcs/inner_root", &tree.root());
            inner_roots.push(tree.root());
            inner_stages.push((Tiled::one(dst_code, n_out.ilog2() as usize, BIN_EXT_BYTES as u64), tree, next_fold));
            cur_code_len = n_out;
        }
    }

    if !on_cpu {
        let bytes = (cur_n * BIN_EXT_BYTES) as u64;
        (p_cpu, w_cpu) = dev.run_with(
            &[
                Step::Download(p_vram.as_ref().unwrap(), 0, bytes),
                Step::Download(w_vram.as_ref().unwrap(), 0, bytes),
            ],
            |slices| (unpack_exts_bytes(slices[0]), unpack_exts_bytes(slices[1])),
        )?;
        drop((p_vram, w_vram));
    }

    let mut final_coeffs = p_cpu.clone();
    final_coeffs.push(high);
    t.absorb_ext(b"prfpcs/final", &final_coeffs);
    for i in 0..params.final_vars {
        let (c, _) = msg;
        col_sumcheck.push(c);
        let r = sumcheck_challenge(t, &mut claim, c);
        (p_cpu, w_cpu, msg) = cpu_fold_round(&p_cpu, &w_cpu, r, None, None, i + 1 < params.final_vars);
    }
    debug_assert_eq!(claim, p_cpu[0] * w_cpu[0], "GPU prefix sumcheck final check");

    let pow_nonce = if params.pow_bits > 0 {
        let accel = Rc::new(GpuBinPcsAccelerator { dev: dev.clone(), stats: stats.clone(), chunk: tiles::chunk_bytes(dev.info()) });
        let nonce = dsig_field::duplex::with_pow_accelerator(accel, || t.find_pow_nonce(b"prfpcs/pow", params.pow_bits, None));
        t.absorb_word(b"prfpcs/pow", nonce);
        let w = t.draw_word();
        if (w & ((1u64 << params.pow_bits) - 1)) != 0 {
            return Err(Error::Shape("prefix PoW check failed".into()));
        }
        nonce
    } else {
        t.absorb_word(b"prfpcs/pow", 0);
        let _ = t.draw_word();
        0
    };

    let mut queries: Vec<usize> = (0..params.queries).map(|_| t.challenge_index(d_row)).collect();
    queries.sort_unstable();
    queries.dedup();

    let mut openings = Vec::with_capacity(params.fold_schedule.len());
    let (base_fibers, siblings0) = gather_stage0(&queries)?;
    openings.push(TreeOpening { base_fibers, ext_fibers: Vec::new(), siblings: siblings0 });

    let mut stage_queries = queries.clone();
    for (code, tree, k_fold) in &inner_stages {
        let mut next_q: Vec<usize> = stage_queries.iter().map(|&q| q >> *k_fold).collect();
        next_q.dedup();
        let width = 1usize << *k_fold;
        let mut symbols = Vec::with_capacity(next_q.len() * width - stage_queries.len());
        for_each_inner_symbol(&next_q, *k_fold, &stage_queries, |idx, off, elided| {
            if elided.is_none() {
                symbols.push(next_q[idx] * width + off);
            }
        });
        let ext_fibers = unpack_exts_bytes(&code.gather(dev, &symbols, 1)?);
        let siblings = tree.open(dev, &next_q)?;
        openings.push(TreeOpening { base_fibers: Vec::new(), ext_fibers, siblings });
        stage_queries = next_q;
    }

    let mut s = stats.get();
    s.prefix_opens += 1;
    stats.set(s);

    Ok((
        PrefixBinPcsProof {
            lane_evals,
            stage0_sumcheck,
            col_sumcheck,
            fold_terms,
            inner_roots,
            final_coeffs,
            openings,
            pow_nonce,
            zk_blind: None,
        },
        PrefixOpeningCoins { eta, ring_alpha: alpha, r_row, stage_folds, queries },
    ))
}

impl AcceleratedPrefixProverState for GpuPrefixProverState {
    fn open_after_bind(
        &self,
        plan: &PrefixBinPcs,
        claims: &[(Vec<BinExt>, BinExt)],
        words: Option<&WordClaim>,
        t: &mut BinTranscript,
    ) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), BinPcsError> {
        let l = plan.active_row_count();
        match open_prefix_core_gpu(
            &self.dev,
            &self.stats,
            plan,
            &self.row_coeffs_buf,
            &self.tw_stage1_buf,
            |queries| {
                let fibers = gather_prefix_fibers_gpu(&self.dev, &self.row_codes, l, queries)?;
                let sibs = self.tree0.open(&self.dev, queries)?;
                Ok((fibers, sibs))
            },
            claims,
            words,
            t,
        ) {
            Ok(out) => Ok(out),
            Err(e) => panic!("Vulkan PrefixBinPcs opening failed inside explicit GPU accelerator (no silent CPU fallback): {e}"),
        }
    }

    fn open_hiding_after_bind(
        &self,
        plan: &PrefixBinPcs,
        claims: &[(Vec<BinExt>, BinExt)],
        words: Option<&WordClaim>,
        t: &mut BinTranscript,
    ) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), BinPcsError> {
        let l = plan.active_row_count();
        let rw = plan.row_words();
        let coeffs_bytes = (l * rw * 8) as u64;
        // Decode straight from staging into the rows consumed by the host core.
        // The staging borrow ends here, before the core asks for device gathers.
        let row_coeffs: Vec<Vec<GF2_64>> = self
            .dev
            .run_with(&[Step::Download(&self.row_coeffs_buf, 0, coeffs_bytes)], |slices| {
                let bytes = slices[0];
                dsig_field::par::map_range(l, 1, |i| {
                    bytes[i * rw * 8..(i + 1) * rw * 8]
                        .chunks_exact(8)
                        .map(|b| GF2_64(u64::from_le_bytes(b.try_into().unwrap())))
                        .collect()
                })
            })
            .unwrap_or_else(|e| {
                panic!("Vulkan PrefixBinPcs hiding coefficient download failed inside explicit GPU accelerator: {e}")
            });
        let mut stats = self.stats.get();
        stats.hiding_coeff_bytes += coeffs_bytes;
        self.stats.set(stats);
        let out = dsig_binfield::pcs::prefix::open_prefix_hiding_from_accelerated_coeffs(
            plan,
            &row_coeffs,
            |queries| {
                let fibers = gather_prefix_fibers_gpu(&self.dev, &self.row_codes, l, queries)
                    .unwrap_or_else(|e| panic!("Vulkan PrefixBinPcs hiding fiber gather failed: {e}"));
                let sibs = self
                    .tree0
                    .open(&self.dev, queries)
                    .unwrap_or_else(|e| panic!("Vulkan PrefixBinPcs hiding tree open failed: {e}"));
                Ok((fibers, sibs))
            },
            claims,
            words,
            t,
        )?;
        let mut s = self.stats.get();
        s.prefix_opens += 1;
        self.stats.set(s);
        Ok(out)
    }
}

impl PrefixBinPcsAccelerator for GpuBinPcsAccelerator {
    fn commit_active_rows(
        &self,
        plan: &PrefixBinPcs,
        active_words: &[u64],
    ) -> Result<(BinCommitment, Box<dyn AcceleratedPrefixProverState>), BinPcsError> {
        let l = plan.active_row_count();
        let (row_coeffs_buf, row_codes, tree0, tw_stage1_buf) =
            match commit_prefix_rows_gpu(self, plan, 0, l, active_words) {
                Ok(v) => v,
                Err(e) => panic!("Vulkan PrefixBinPcs commit failed inside explicit GPU accelerator (no silent CPU fallback): {e}"),
            };
        let commitment = BinCommitment { root: tree0.root() };
        Ok((
            commitment.clone(),
            Box::new(GpuPrefixProverState {
                dev: self.dev.clone(),
                stats: self.stats.clone(),
                plan: plan.clone(),
                commitment,
                row_coeffs_buf,
                row_codes,
                tree0,
                tw_stage1_buf,
            }),
        ))
    }
}

impl GpuBinPcsAccelerator {
    /// Commit a transparent [`PrefixBinPcs`] on the GPU with typed `Result` (zero panic, zero fallback).
    pub fn prefix_commit(
        &self,
        plan: &PrefixBinPcs,
        live_words: &[u64],
    ) -> Result<(BinCommitment, PrefixProverState), Error> {
        if plan.uniform_rows() != 0 {
            return Err(Error::Shape("prefix_commit requires transparent plan (uniform_rows == 0)".into()));
        }
        let l = plan.active_row_count();
        let (row_coeffs_buf, row_codes, tree0, tw_stage1_buf) =
            commit_prefix_rows_gpu(self, plan, 0, l, live_words)?;
        let commitment = BinCommitment { root: tree0.root() };
        let state = GpuPrefixProverState {
            dev: self.dev.clone(),
            stats: self.stats.clone(),
            plan: plan.clone(),
            commitment: commitment.clone(),
            row_coeffs_buf,
            row_codes,
            tree0,
            tw_stage1_buf,
        };
        Ok((commitment.clone(), PrefixProverState::from_accelerated(plan.clone(), commitment, Box::new(state))))
    }

    /// Commit a `UniformPlan`-compatible hiding [`PrefixBinPcs`] on the GPU with typed `Result`.
    pub fn prefix_commit_hiding(
        &self,
        plan: &PrefixBinPcs,
        live_data_words: &[u64],
        mut uniform: impl FnMut() -> u64,
    ) -> Result<(BinCommitment, PrefixProverState), Error> {
        if plan.uniform_rows() == 0 {
            return Err(Error::Shape("prefix_commit_hiding requires uniform_rows > 0".into()));
        }
        let rw = plan.row_words();
        let pad_words = 1usize << plan.pad_bits();
        if live_data_words.len() != plan.live_data_rows() * rw {
            return Err(Error::Shape("live_data_words length mismatch".into()));
        }
        let l = plan.active_row_count();
        let mut flat = Vec::with_capacity(l * rw);
        let mut data_cursor = 0usize;
        for &u in plan.active_rows() {
            if plan.uniform_row_indices().binary_search(&u).is_ok() {
                for _ in 0..rw {
                    flat.push(uniform());
                }
            } else {
                let start = flat.len();
                flat.extend_from_slice(&live_data_words[data_cursor * rw..(data_cursor + 1) * rw]);
                data_cursor += 1;
                for slot in &mut flat[start..start + pad_words] {
                    *slot = uniform();
                }
            }
        }
        let (row_coeffs_buf, row_codes, tree0, tw_stage1_buf) =
            commit_prefix_rows_gpu(self, plan, 0, l, &flat)?;
        let commitment = BinCommitment { root: tree0.root() };
        let state = GpuPrefixProverState {
            dev: self.dev.clone(),
            stats: self.stats.clone(),
            plan: plan.clone(),
            commitment: commitment.clone(),
            row_coeffs_buf,
            row_codes,
            tree0,
            tw_stage1_buf,
        };
        Ok((commitment.clone(), PrefixProverState::from_accelerated(plan.clone(), commitment, Box::new(state))))
    }

    /// Split-commitment Phase 1 (early-freeze DA tree, `tree_id = 0`) on the GPU.
    pub fn prefix_commit_split_da(
        &self,
        plan: &PrefixBinPcs,
        da_rows: usize,
        da_words: &[u64],
    ) -> Result<(BinDigest, GpuSplitDaState), Error> {
        if plan.uniform_rows() != 0 || da_rows == 0 || da_rows >= plan.live_data_rows() {
            return Err(Error::Shape("invalid split DA shape".into()));
        }
        let (da_coeffs_buf, da_codes, da_tree, tw_stage1_buf) =
            commit_prefix_rows_gpu(self, plan, 0, da_rows, da_words)?;
        let da_root = da_tree.root();
        Ok((
            da_root,
            GpuSplitDaState {
                dev: self.dev.clone(),
                stats: self.stats.clone(),
                plan: plan.clone(),
                da_rows,
                da_root,
                da_coeffs_buf,
                da_codes,
                da_tree,
                tw_stage1_buf,
            },
        ))
    }

    /// Split-commitment Phase 2 (trace tree, `TREE_SPLIT_TRACE = 0x80`) on the GPU, joining
    /// VRAM-resident DA and trace coefficients with zero PCIe bounce.
    pub fn prefix_commit_split_trace(
        &self,
        da: GpuSplitDaState,
        trace_words: &[u64],
    ) -> Result<(SplitPrefixCommitment, GpuSplitPrefixProverState), Error> {
        let trace_rows = da.plan.live_data_rows() - da.da_rows;
        let (trace_coeffs_buf, trace_codes, trace_tree, _) = commit_prefix_rows_gpu(
            &Self { dev: da.dev.clone(), stats: da.stats.clone(), chunk: self.chunk },
            &da.plan,
            TREE_SPLIT_TRACE,
            trace_rows,
            trace_words,
        )?;
        let rw_bytes = (da.plan.row_words() * 8) as u64;
        let da_bytes = (da.da_rows as u64) * rw_bytes;
        let tr_bytes = (trace_rows as u64) * rw_bytes;
        let row_coeffs_buf = da.dev.buffer(da_bytes + tr_bytes)?;
        da.dev.run_with(
            &[
                Step::Copy(&da.da_coeffs_buf, 0, &row_coeffs_buf, 0, da_bytes),
                Step::Copy(&trace_coeffs_buf, 0, &row_coeffs_buf, da_bytes, tr_bytes),
            ],
            |_| (),
        )?;
        let commitment = SplitPrefixCommitment { da_root: da.da_root, trace_root: trace_tree.root() };
        Ok((
            commitment,
            GpuSplitPrefixProverState {
                dev: da.dev,
                stats: da.stats,
                plan: da.plan,
                da_rows: da.da_rows,
                trace_rows,
                commitment,
                row_coeffs_buf,
                da_codes: da.da_codes,
                trace_codes,
                da_tree: da.da_tree,
                trace_tree,
                tw_stage1_buf: da.tw_stage1_buf,
            },
        ))
    }

    /// Open a split-commitment `(da_root, trace_root)` VRAM-resident state in ONE shared Stage-1..S-1
    /// `Qrom128` BaseFold opening.
    pub fn prefix_open_split(
        &self,
        state: &GpuSplitPrefixProverState,
        claims: &[(Vec<BinExt>, BinExt)],
        t: &mut BinTranscript,
    ) -> Result<SplitPrefixBinPcsProof, Error> {
        bind_split_statement_for_open(&state.plan, state.da_rows, &state.commitment, claims, t)
            .map_err(|e| Error::Shape(format!("split statement bind failed: {e:?}")))?;
        let da_l = state.da_rows;
        let tr_l = state.trace_rows;
        let mut trace_siblings = Vec::new();
        let (inner, _) = open_prefix_core_gpu(
            &state.dev,
            &state.stats,
            &state.plan,
            &state.row_coeffs_buf,
            &state.tw_stage1_buf,
            |queries| {
                let da_f = gather_prefix_fibers_gpu(&state.dev, &state.da_codes, da_l, queries)?;
                let tr_f = gather_prefix_fibers_gpu(&state.dev, &state.trace_codes, tr_l, queries)?;
                let mut combined = Vec::with_capacity(queries.len() * (da_l + tr_l));
                for qi in 0..queries.len() {
                    combined.extend_from_slice(&da_f[qi * da_l..(qi + 1) * da_l]);
                    combined.extend_from_slice(&tr_f[qi * tr_l..(qi + 1) * tr_l]);
                }
                trace_siblings = state.trace_tree.open(&state.dev, queries)?;
                let da_sibs = state.da_tree.open(&state.dev, queries)?;
                Ok((combined, da_sibs))
            },
            claims,
            None,
            t,
        )?;
        Ok(SplitPrefixBinPcsProof { inner, trace_siblings })
    }

    /// Open a hiding [`PrefixProverState`] on the GPU via straightline pad coupling.
    pub fn prefix_open_hiding(
        &self,
        state: &PrefixProverState,
        claims: &[(Vec<BinExt>, BinExt)],
        words: Option<&WordClaim>,
        t: &mut BinTranscript,
    ) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), PrefixHidingError> {
        dsig_binfield::pcs::prefix::open_prefix_hiding(state, claims, words, t)
    }

    /// Open a `UniformPlan` (`J = 16` coset hiding) GPU-committed state (bare or bound).
    pub fn uniform_open_bound(
        &self,
        plan: &UniformPlan,
        bound: &BoundStatement,
        state: &BinProverState,
        claims: &[(Vec<BinExt>, BinExt)],
        words: Option<&WordClaim>,
        t: &mut BinTranscript,
    ) -> Result<BinPcsProof, UniformError> {
        plan.open_bound(bound, state, claims, words, t)
    }
}
