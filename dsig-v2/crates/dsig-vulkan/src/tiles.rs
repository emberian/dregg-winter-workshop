//! Tables longer than the largest storage buffer of the device, held in several.
//!
//! One descriptor binds at most `maxStorageBufferRange` bytes and one allocation holds at most
//! `maxMemoryAllocationSize`, each 4 GiB or less on cards with many times that much memory. A
//! `Tiled` table of `2^bits` entries is `2^(bits - lg)` buffers of `2^lg` entries, entry `i` in tile
//! `i >> lg`; one that fits a chunk is one buffer, and the passes over it are those of
//! [`crate::binpcs`] unchanged. The commitment's tables divide so that nearly every pass reads and
//! writes one tile:
//!
//! * **The code.** Its evaluation points are an affine space and entry `i` the value at the point
//!   of `i`, so the entries of one tile are the values on a coset, and the additive transform of the
//!   coefficients on that coset is the transform of one buffer with other offsets in its twiddles
//!   (`coset` in `binpcs_lch_fft.comp`). A code in tiles therefore needs one spare tile beside it,
//!   where the transform in one buffer needs a second code.
//! * **The coefficients**, when they are in tiles themselves: an index bit above the tile pairs
//!   whole tiles, for the Möbius transform and for the layers of the additive one
//!   (`binpcs_tile_pair.comp`). Those layers go first, in place on the tiles of one coset of
//!   `2^m` evaluations, and leave in each tile the coefficients of its own coset's transform.
//! * **The leaves** of one tile of the code are hashed from that tile, and the parents of one tile
//!   of the tree's heap are half of another, so a hash reads one buffer and writes one.
//!
//! Nothing a verifier sees depends on the tiles: commitments and proofs are those of one buffer.

use dsig_binfield::merkle::{BIN_DIGEST_BYTES, BinDigest, BinMerkleHash, MerkleKind};
use dsig_binfield::pcs::Subspaces;

use crate::binpcs::{append_lch_fft_at, append_mobius_dispatches, groups_capped, lch_fft_passes};
use crate::{Buffer, Device, DeviceInfo, Error, Kernel, Step, VulkanError, to_u32};

/// The least chunk a table may be divided by. Every tile then holds at least 32 entries of every
/// table, so that parts of a tile start where a binding may ([`crate::Buffer::part`]).
pub const MIN_CHUNK_BYTES: u64 = 1 << 16;
const MIN_TILE_BITS: usize = 5;

/// The chunk of a device: the greatest power of two that one of its storage buffers holds.
pub fn chunk_bytes(info: &DeviceInfo) -> u64 {
    1 << info.max_storage_buffer_range.max(1).ilog2()
}

/// `log2` of the entries in a tile of a table of `2^bits` entries of `entry` bytes.
fn tile_bits(bits: usize, entry: u64, chunk: u64) -> usize {
    bits.min((chunk / entry).max(1).ilog2() as usize)
}

/// Device bytes of a table of `2^bits` entries of `entry` bytes in chunks of `chunk` bytes.
pub(crate) fn table_bytes(info: &DeviceInfo, bits: usize, entry: u64, chunk: u64) -> u64 {
    let lg = tile_bits(bits, entry, chunk);
    crate::buffer_bytes(info, entry << lg) << (bits - lg)
}

/// A device table of `2^bits` entries of `entry` bytes in buffers of `2^lg` entries.
pub(crate) struct Tiled {
    tiles: Vec<Buffer>,
    lg: usize,
    entry: u64,
}

impl Tiled {
    /// A table of `2^bits` entries, each buffer of it at most `chunk` bytes.
    #[track_caller]
    pub(crate) fn new(dev: &Device, bits: usize, entry: u64, chunk: u64) -> Result<Self, Error> {
        let lg = tile_bits(bits, entry, chunk);
        if lg < bits && lg < MIN_TILE_BITS {
            return Err(Error::Shape(format!("a table of 2^{bits} entries of {entry} bytes in chunks of {chunk} bytes")));
        }
        let mut tiles = Vec::with_capacity(1 << (bits - lg));
        for _ in 0..1usize << (bits - lg) {
            tiles.push(dev.buffer(entry << lg)?);
        }
        Ok(Self { tiles, lg, entry })
    }

    /// The nodes of a tree of `leaves` leaves, heap-ordered (the root is entry 1).
    #[track_caller]
    pub(crate) fn heap(dev: &Device, leaves: usize, chunk: u64) -> Result<Self, Error> {
        Self::new(dev, leaves.ilog2() as usize + 1, BIN_DIGEST_BYTES as u64, chunk)
    }

    /// A table that is one buffer already.
    pub(crate) fn one(buffer: Buffer, bits: usize, entry: u64) -> Self {
        debug_assert_eq!(buffer.size(), entry << bits, "a buffer of the table's size");
        Self { tiles: vec![buffer], lg: bits, entry }
    }

    pub(crate) fn tiles(&self) -> &[Buffer] {
        &self.tiles
    }

    /// `log2` of the entries in a tile.
    pub(crate) fn lg(&self) -> usize {
        self.lg
    }

    /// The table's buffer when it is one.
    pub(crate) fn single(&self) -> Option<&Buffer> {
        match &self.tiles[..] {
            [b] => Some(b),
            _ => None,
        }
    }

    /// The downloads of entries `first .. first + count`, in order.
    pub(crate) fn read_steps(&self, first: usize, count: usize) -> Vec<Step<'_>> {
        let (mut at, end) = (first, first + count);
        let mut steps = Vec::new();
        while at < end {
            let (tile, off) = (at >> self.lg, at & ((1 << self.lg) - 1));
            let n = ((1usize << self.lg) - off).min(end - at);
            steps.push(Step::Download(&self.tiles[tile], off as u64 * self.entry, n as u64 * self.entry));
            at += n;
        }
        steps
    }

    /// The runs of `run` entries that start at each of `at`, in that order; none may cross a tile.
    #[track_caller]
    pub(crate) fn gather(&self, dev: &Device, at: &[usize], run: usize) -> Result<Vec<u8>, Error> {
        if at.is_empty() {
            return Ok(Vec::new());
        }
        let mut of_tile: Vec<(Vec<u64>, Vec<usize>)> = vec![Default::default(); self.tiles.len()];
        for (i, &a) in at.iter().enumerate() {
            let (tile, off) = (a >> self.lg, a & ((1 << self.lg) - 1));
            if tile >= self.tiles.len() || off + run > 1 << self.lg {
                return Err(Error::Vulkan(VulkanError::OutOfBounds));
            }
            of_tile[tile].0.push(off as u64 * self.entry);
            of_tile[tile].1.push(i);
        }
        let elem = run * self.entry as usize;
        let steps: Vec<Step<'_>> = of_tile
            .iter()
            .zip(&self.tiles)
            .filter(|((offsets, _), _)| !offsets.is_empty())
            .map(|((offsets, _), tile)| Step::DownloadGather(tile, offsets, elem as u64))
            .collect();
        dev.run_with(&steps, |slices| {
            if let [all] = slices {
                return all.to_vec();
            }
            let mut out = vec![0u8; at.len() * elem];
            for (slice, (_, places)) in slices.iter().zip(of_tile.iter().filter(|(offsets, _)| !offsets.is_empty())) {
                for (bytes, &i) in slice.chunks_exact(elem).zip(places) {
                    out[i * elem..(i + 1) * elem].copy_from_slice(bytes);
                }
            }
            out
        })
    }
}

/// Dispatches one submission takes, and the workgroups after which the next dispatch opens a new
/// one: a code of many gigabytes is minutes of descriptors and seconds of work, and a submission
/// that runs too long is taken for a hang.
const JOB_DISPATCHES: usize = 512;
const JOB_GROUPS: u64 = 1 << 21;

/// Run `steps` (no timer marks among them) in as many submissions as they need and then `reads`, whose
/// bytes go to `f`; also the kernels' milliseconds.
#[track_caller]
pub(crate) fn run_in_jobs<'a, R>(dev: &Device, steps: Vec<Step<'a>>, reads: Vec<Step<'a>>, f: impl FnOnce(&[&[u8]]) -> R) -> Result<(R, f64), Error> {
    let mut ms = 0.0;
    let mut job: Vec<Step<'a>> = Vec::with_capacity(steps.len() + reads.len() + 2);
    let (mut dispatches, mut groups) = (0usize, 0u64);
    for step in steps {
        if let Step::Dispatch(_, _, _, g) | Step::Dispatch8(_, _, _, g) | Step::DispatchOn(_, _, _, g) = &step {
            let g = u64::from(*g);
            if dispatches == JOB_DISPATCHES || (dispatches > 0 && groups + g > JOB_GROUPS) {
                job.push(Step::TimerStop);
                dev.run_with(&job, |_| ())?;
                ms += dev.last_kernel_ms().unwrap_or(0.0);
                job.clear();
                (dispatches, groups) = (0, 0);
            }
            if dispatches == 0 {
                job.push(Step::TimerStart);
            }
            dispatches += 1;
            groups += g;
        }
        job.push(step);
    }
    if dispatches > 0 {
        job.push(Step::TimerStop);
    }
    job.extend(reads);
    let out = dev.run_with(&job, f)?;
    if dispatches > 0 {
        ms += dev.last_kernel_ms().unwrap_or(0.0);
    }
    Ok((out, ms))
}

/// One pass between two tiles of `words` words: `binpcs_tile_pair.comp`, a Möbius bit without a
/// twiddle and a layer of the additive transform with one.
fn pair_step<'a>(dev: &Device, lo: &'a Buffer, hi: &'a Buffer, words: usize, twiddle: Option<u64>) -> Result<Step<'a>, Error> {
    let w = twiddle.unwrap_or(0);
    Ok(Step::Dispatch(
        Kernel::BinPcsTilePair,
        vec![lo, hi],
        [u32::from(twiddle.is_some()), to_u32(words, "words of a tile")?, w as u32, (w >> 32) as u32],
        groups_capped(dev, words.div_ceil(256))?,
    ))
}

/// The binary Möbius transform of a table of `2^m` words, in place.
pub(crate) fn append_mobius<'a>(dev: &Device, steps: &mut Vec<Step<'a>>, table: &'a Tiled, dummy: &'a Buffer, m: usize) -> Result<(), Error> {
    for tile in table.tiles() {
        append_mobius_dispatches(dev, steps, tile, dummy, 1, table.lg())?;
    }
    for bit in 0..m - table.lg() {
        for lo in (0..table.tiles().len()).filter(|i| i >> bit & 1 == 0) {
            steps.push(pair_step(dev, &table.tiles()[lo], &table.tiles()[lo | 1 << bit], 1 << table.lg(), None)?);
        }
    }
    Ok(())
}

/// The coefficients an [`Encoder`] reads: `rows` rows of `2^m` words.
#[derive(Clone, Copy)]
pub(crate) enum Coeffs<'a> {
    /// Tiles of `2^lg` columns, each tile row-major, the encoder's `lg`; or one tile of all columns.
    Tiles(&'a Tiled),
    /// One row-major buffer.
    Rows(&'a Buffer),
}

/// The additive Reed-Solomon encoder of `rows` rows of `2^m` coefficients onto a code in tiles of
/// `2^lg` columns (each tile row-major), a span of tiles at a time: the tiles of one coset of `2^m`
/// evaluations, or one tile when that holds several cosets.
#[derive(Clone, Copy)]
pub(crate) struct Encoder<'a> {
    /// The packed subspaces ([`crate::binpcs::pack_subspaces_from`]) of `subs` from step `first`.
    pub(crate) twiddles: &'a Buffer,
    pub(crate) subs: &'a Subspaces,
    pub(crate) first: usize,
    pub(crate) rows: usize,
    pub(crate) m: usize,
    pub(crate) lg: usize,
}

impl Encoder<'_> {
    /// Tiles of a span.
    pub(crate) fn span(&self) -> usize {
        1 << self.m.saturating_sub(self.lg)
    }
}

impl<'a> Encoder<'a> {
    /// Write the span of tiles that starts at tile `first_tile` of the code into `out`. `spare` is
    /// one more tile, needed by a span of several and by a transform with passes over the whole tile.
    pub(crate) fn append(
        &self,
        dev: &Device,
        steps: &mut Vec<Step<'a>>,
        coeffs: Coeffs<'a>,
        first_tile: usize,
        out: &[&'a Buffer],
        spare: Option<&'a Buffer>,
    ) -> Result<(), Error> {
        let Self { twiddles, subs, first, rows, m, lg } = *self;
        assert_eq!(out.len(), self.span(), "the tiles of a span");
        if m <= lg {
            let src = match coeffs {
                Coeffs::Tiles(t) => t.single().ok_or_else(|| Error::Shape("coefficients shorter than a tile in several".into()))?,
                Coeffs::Rows(b) => b,
            };
            // The passes alternate between two buffers: the last one writes the tile.
            let (a, b) = if lch_fft_passes(m, lg).is_multiple_of(2) { (out[0], spare) } else { (spare.expect("a spare tile"), Some(out[0])) };
            append_lch_fft_at(dev, steps, src, a, b, twiddles, rows, m, lg, first_tile)?;
            return Ok(());
        }
        let spare = spare.expect("a spare tile");
        let words = rows << lg;
        for (i, &tile) in out.iter().enumerate() {
            match coeffs {
                Coeffs::Tiles(t) => steps.push(Step::Copy(&t.tiles()[i], 0, tile, 0, (words * 8) as u64)),
                Coeffs::Rows(b) => {
                    for r in 0..rows {
                        steps.push(Step::Copy(b, (((r << m) + (i << lg)) * 8) as u64, tile, ((r << lg) * 8) as u64, 8 << lg));
                    }
                }
            }
        }
        // Layer `s` in natural order pairs indices `2^s` apart, all pairs of a block of `2^(s + 1)`
        // with the twiddle of the block's number.
        for s in (lg..m).rev() {
            let apart = 1usize << (s - lg);
            for lo in (0..out.len()).filter(|i| i & apart == 0) {
                let w = subs.twiddle(first + s, (first_tile + lo) >> (s - lg + 1)).0;
                steps.push(pair_step(dev, out[lo], out[lo | apart], words, Some(w))?);
            }
        }
        for (i, &tile) in out.iter().enumerate() {
            let (src, a, b) = if lch_fft_passes(lg, lg).is_multiple_of(2) {
                steps.push(Step::Copy(tile, 0, spare, 0, (words * 8) as u64));
                (spare, tile, spare)
            } else {
                (tile, spare, tile)
            };
            append_lch_fft_at(dev, steps, src, a, Some(b), twiddles, rows, lg, lg, first_tile + i)?;
        }
        Ok(())
    }
}

/// Which leaves of a tree a buffer holds, and how.
#[derive(Clone, Copy)]
pub(crate) struct Leaves {
    /// Leaves of the tree.
    pub(crate) of: usize,
    /// The first leaf of the buffer, and its leaves.
    pub(crate) first: usize,
    pub(crate) count: usize,
    pub(crate) leaf_words: usize,
    /// 0: the words of a leaf are consecutive; else word `k` of the buffer's leaf `j` is at `k row_stride + j`.
    pub(crate) row_stride: usize,
}

/// Hash the leaves that `rows` holds into the tree's heap `nodes`.
pub(crate) fn append_leaves<'a>(
    dev: &Device,
    steps: &mut Vec<Step<'a>>,
    rows: &'a Buffer,
    leaves: Leaves,
    nodes: &'a Tiled,
    tree_id: u64,
    suite: BinMerkleHash,
) -> Result<(), Error> {
    let Leaves { of, first, count, leaf_words, row_stride } = leaves;
    if tree_id >= 256 {
        return Err(Error::Shape(format!("binary Merkle tree_id {tree_id} >= 256")));
    }
    if !of.is_power_of_two() || !count.is_power_of_two() || leaf_words == 0 {
        return Err(Error::Shape(format!("invalid binary Merkle shape: leaves={of}, of them {count} here, leaf_words={leaf_words}")));
    }
    let kernel = match suite.kind {
        MerkleKind::TurboShake => Kernel::BinMerkleLeaf,
        MerkleKind::Keccak => Kernel::BinMerkleLeafKeccak,
    };
    // Both are powers of two, so a run of the smaller stays in one buffer of each.
    let run = count.min(1 << nodes.lg());
    for at in (0..count).step_by(run) {
        let node = of + first + at;
        let from = (at * if row_stride == 0 { leaf_words } else { 1 } * 8) as u64;
        steps.push(Step::DispatchOn(
            kernel,
            vec![rows.part(from, rows.size() - from), nodes.tiles()[node >> nodes.lg()].whole()],
            [
                to_u32(run, "leaves")?,
                to_u32(leaf_words, "leaf_words")?,
                tree_id as u32,
                to_u32(row_stride, "row_stride")?,
                suite.width.words() as u32,
                to_u32(first + at, "first leaf")?,
                to_u32(node & ((1 << nodes.lg()) - 1), "first entry")?,
                0,
            ],
            groups_capped(dev, run.div_ceil(64))?,
        ));
    }
    Ok(())
}

/// The levels above the leaves of a heap of `leaves` leaves.
pub(crate) fn append_levels<'a>(dev: &Device, steps: &mut Vec<Step<'a>>, nodes: &'a Tiled, leaves: usize, tree_id: u64, suite: BinMerkleHash) -> Result<(), Error> {
    let kernel = match suite.kind {
        MerkleKind::TurboShake => Kernel::BinMerkleNode,
        MerkleKind::Keccak => Kernel::BinMerkleNodeKeccak,
    };
    let tile_len = 1usize << nodes.lg();
    let (mut width, mut level) = (leaves / 2, 1u32);
    while width >= 1 {
        // Nodes `2 width .. 4 width` are the children: whole tiles of them, or a part of tile 0.
        let runs: Vec<usize> = if 2 * width >= tile_len { (2 * width..4 * width).step_by(tile_len).collect() } else { vec![2 * width] };
        for &child in &runs {
            let run = width / runs.len();
            let node = child / 2;
            let (from, to) = (&nodes.tiles()[child >> nodes.lg()], &nodes.tiles()[node >> nodes.lg()]);
            steps.push(Step::Dispatch8(
                kernel,
                vec![from, to],
                [
                    to_u32(node & (tile_len - 1), "first node")?,
                    to_u32(run, "merkle width")?,
                    tree_id as u32,
                    level,
                    suite.width.words() as u32,
                    to_u32(child & (tile_len - 1), "first child")?,
                    to_u32(node - width, "node of its level")?,
                    0,
                ],
                groups_capped(dev, run.div_ceil(64))?,
            ));
        }
        width /= 2;
        level += 1;
    }
    Ok(())
}

/// The digests of downloads in order.
pub(crate) fn digests(slices: &[&[u8]]) -> Vec<BinDigest> {
    slices.iter().flat_map(|s| s.chunks_exact(BIN_DIGEST_BYTES)).map(|c| c.try_into().expect("a digest")).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_tile_is_a_power_of_two_of_entries_within_the_chunk() {
        for (bits, entry, chunk, lg) in [(16, 8u64, 1u64 << 16, 13), (13, 8, 1 << 16, 13), (12, 48, 1 << 16, 10), (12, 40, 1 << 16, 10), (29, 8, 1 << 31, 28)] {
            assert_eq!(tile_bits(bits, entry, chunk), lg, "2^{bits} entries of {entry} bytes in {chunk}");
            assert!(entry << lg <= chunk);
            assert!(lg == bits || entry << (lg + 1) > chunk);
        }
    }

    /// A table already on the device, in either order, commits into tiles of 64 KiB as the host's words do.
    #[test]
    fn a_resident_table_commits_into_tiles() {
        use crate::binpcs::{GpuBinPcsAccelerator, TableOrder};
        use dsig_binfield::pcs::{BinPcsParams, BinTarget};

        let dev = match Device::open() {
            Ok(dev) if dev.info().has_subgroup_size_control_32 => std::rc::Rc::new(dev),
            other => {
                assert!(std::env::var_os("DSIG_VULKAN_REQUIRE_GPU").is_none(), "no Vulkan GPU with subgroups of 32: {:?}", other.err());
                return;
            }
        };
        let accel = GpuBinPcsAccelerator::with_max_chunk_bytes(dev.clone(), MIN_CHUNK_BYTES).unwrap();
        for (bit_vars, folds) in [(19, vec![5, 2]), (21, vec![5, 4])] {
            let params = BinPcsParams::new_with_schedule(bit_vars, 2, folds, 6, BinTarget::Everyday80, 0).unwrap();
            let (m, f0) = (params.word_vars, params.fold_schedule[0]);
            let rows: Vec<u64> = (0..1u64 << m).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ i >> 3).collect();
            let code: Vec<u64> = (0..1usize << m).map(|c| rows[(c & ((1 << f0) - 1)) << (m - f0) | c >> f0]).collect();
            let root = dsig_binfield::pcs::commit(&params, &code).0;
            for (words, order) in [(&rows, TableOrder::Rows), (&code, TableOrder::Code)] {
                let table = dev.buffer((words.len() * 8) as u64).unwrap();
                dev.run_with(&[Step::Upload(&table, crate::words_as_bytes(words))], |_| ()).unwrap();
                let (com, state) = accel.commit_resident(&params, &table, order).unwrap();
                assert!(state.tiles().1 > 1);
                assert_eq!(com, root, "2^{bit_vars} bits in {order:?} order");
            }
        }
    }
}
