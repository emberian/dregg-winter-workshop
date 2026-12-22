//! `Chimera` GPU-resident degree-2 product sumcheck kernels over `BinExt` and `SumCATS` (`BDT-2`).
//! `slab_sumcheck.comp` takes one element (or pair) an invocation and multiplies two table entries
//! through per-invocation LDS window tables (`include/binext_tab.glsl`) and by a round's challenge
//! through the workgroup's table of it (`include/binext_ctab.glsl`); `slab_sumcats_bitsliced.comp`
//! uses the 32-invocation subgroup-bitsliced product (`include/binext_bitsliced.glsl`).
//!
//! * [`Device::binext_mul_batch`]: direct `GF(2^320)` batch multiply, bit-identical to
//!   `dsig_binfield::BinExt` multiplication.
//! * [`Device::binext_pair_products`] & [`Device::binext_fold`]: single-round GPU `pair_products`
//!   and `fold` primitives.
//! * [`GpuDenseSumcheck`]: `Chimera`-style GPU-resident sumcheck keeping folded `(w, m)` tables in
//!   ping-pong VRAM buffers across rounds `0 .. n - 10`, fusing `fold(r_{k-1})` with round `k`'s
//!   `pair_products`, downloading only `120 B` (`[c0, c1, c2]`) per GPU round, and handing off
//!   the `<= 1,024`-element (`40 KiB`) tail to CPU.
//! * [`GpuBitSumcheck`]: `SumCATS` (`BDT-2` -> `BDT-1`) + `Chimera` sumcheck over a 1-bit-packed
//!   witness table `m_bits` and dense `BinExt` weights `w`: executes rounds `0..k_sw` with zero
//!   `pair_products` extension-field multiplications and zero `m` expansion, materializes `m` at
//!   `1 / 2^k_sw` size on GPU at round `k_sw`, then continues in `Chimera` VRAM residency.
//!
//! No silent CPU fallbacks: requires `DeviceInfo::has_subgroup_size_control_32`; returns
//! [`Error::Unsupported`] otherwise.

use core::ops::Deref;

use dsig_binfield::poly::{eq_table, fold};
use dsig_binfield::zk_sumcheck::RoundOracle;
use dsig_binfield::{BIN_EXT_BYTES, BinExt, ChallengeField, GF2_64};

use crate::wiring::BlockWords;
use crate::{
    Buffer, Device, Error, Kernel, Step, Wide, binexts_as_bytes, copy_bytes_to_binexts, copy_bytes_to_exts, copy_bytes_to_u32s,
    exts_as_bytes, to_u32, u32s_as_bytes, words_as_bytes,
};

/// Chimera GPU-to-CPU handoff threshold (`1,024` `BinExt` elements = `40 KiB` per table).
pub const CHIMERA_CPU_TAIL_ELEMS: usize = 1024;

/// Default `SumCATS` `BDT-2 -> BDT-1` switchover round (`0, 1, 2` zero-mul on packed bits;
/// round `3` materializes `m` at `1/8` size and enters `Chimera` fused folding).
pub const SUMCATS_SWITCH_ROUND: usize = 3;

const MODE_MUL_BATCH: u32 = 0;
const MODE_PAIR_PRODUCTS: u32 = 1;
const MODE_CHIMERA_FOLD_AND_PAIR: u32 = 2;
const MODE_CHIMERA_FOLD_ONLY: u32 = 3;

const MODE_SUMCATS_ROUND0: u32 = 0;
const MODE_SUMCATS_FOLD_W_BIT_K: u32 = 1;
const MODE_SUMCATS_SWITCHOVER: u32 = 2;

const FLAG_SKIP_C1: u32 = 2;

const MAX_ATOMIC_GROUPS: usize = 2048;

/// Execution telemetry recorded by a [`GpuDenseSumcheck`] or [`GpuBitSumcheck`] session.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct SumcheckStats {
    /// Number of rounds evaluated on the Vulkan GPU.
    pub gpu_rounds: usize,
    /// Number of rounds evaluated on the CPU tail (or small inputs `<= CHIMERA_CPU_TAIL_ELEMS`).
    pub cpu_rounds: usize,
    /// Cumulative GPU kernel timestamp milliseconds across all dispatches of this session.
    pub gpu_kernel_ms: f64,
    /// Cumulative bytes downloaded from GPU VRAM across this session (including tail handoff).
    pub bytes_downloaded: u64,
}

#[inline(always)]
pub(crate) fn check_sg32(dev: &Device) -> Result<(), Error> {
    if !dev.info().has_subgroup_size_control_32 {
        return Err(Error::Unsupported(
            "VK_EXT_subgroup_size_control (compute subgroup size 32) not supported on this GPU",
        ));
    }
    Ok(())
}

/// Convert `[c0, c1, c2]` from `pair_products` into `[g(0), g(1), g(X)]`, bit-identical to
/// `dsig_slab::bit_stream::dense_round`.
#[inline]
pub fn pair_products_to_round_evals<E: ChallengeField>([c0, c1, c2]: [E; 3]) -> Vec<E> {
    vec![c0, c1, c0 + (c0 + c1 + c2).mul_node(2) + c2.mul_node(4)]
}

/// `u32` words an element of `E` in a kernel's `aux` buffer (its limbs, low half first).
pub(crate) const fn ext_u32s<E: ChallengeField>() -> usize {
    2 * E::WORDS
}

#[inline]
pub(crate) fn decode_ext_u32s<E: ChallengeField>(words: &[u32], idx: usize) -> E {
    let base = ext_u32s::<E>() * idx;
    let limbs: Vec<GF2_64> = (0..E::WORDS)
        .map(|c| {
            let lo = words[base + 2 * c] as u64;
            let hi = words[base + 2 * c + 1] as u64;
            GF2_64(lo | (hi << 32))
        })
        .collect();
    E::from_words(&limbs)
}

#[inline]
pub(crate) fn encode_ext_u32s<E: ChallengeField>(e: E, dst: &mut [u32]) {
    for (c, w) in e.words().iter().enumerate() {
        dst[2 * c] = w.0 as u32;
        dst[2 * c + 1] = (w.0 >> 32) as u32;
    }
}

#[inline]
fn decode_triple_bytes<E: ChallengeField>(bytes: &[u8]) -> [E; 3] {
    let w = copy_bytes_to_u32s(bytes);
    [decode_ext_u32s(&w, 0), decode_ext_u32s(&w, 1), decode_ext_u32s(&w, 2)]
}

#[inline]
fn sg_groups(items: usize, cap: usize) -> Result<u32, Error> {
    let total_sg = items.div_ceil(32);
    let wg = total_sg.div_ceil(4).clamp(1, cap);
    to_u32(wg, "sumcheck workgroups")
}

impl Device {
    /// Multiply `a[i] * b[i]` in the challenge field `E` on the GPU (`slab_sumcheck.comp`, Mode 0).
    pub fn binext_mul_batch<E: ChallengeField>(&self, a: &[E], b: &[E]) -> Result<Vec<E>, Error> {
        check_sg32(self)?;
        if a.len() != b.len() {
            return Err(Error::Shape(format!("binext_mul_batch length mismatch: {} vs {}", a.len(), b.len())));
        }
        if a.is_empty() {
            return Ok(Vec::new());
        }
        let n = a.len();
        let bytes = (n as u64)
            .checked_mul(E::BYTES as u64)
            .ok_or_else(|| Error::Shape("binext_mul_batch byte size overflow".into()))?;
        let buf_a = self.buffer(bytes)?;
        let buf_b = self.buffer(bytes)?;
        let buf_out = self.buffer(bytes)?;
        let dummy = self.buffer(16)?;
        let groups = sg_groups(n, 65535)?;
        let push = [to_u32(n, "count")?, MODE_MUL_BATCH, 0, 0];
        let steps = [
            Step::Upload(&buf_a, exts_as_bytes(a)),
            Step::Upload(&buf_b, exts_as_bytes(b)),
            Step::TimerStart,
            Step::Dispatch(
                Wide::SlabSumcheck.at::<E>(),
                vec![&buf_a, &buf_b, &buf_out, &dummy, &dummy],
                push,
                groups,
            ),
            Step::TimerStop,
            Step::Download(&buf_out, 0, bytes),
        ];
        self.run_with(&steps, |slices| copy_bytes_to_exts(slices[0]))
    }

    /// Compute one round's `pair_products` `[c0, c1, c2]` over dense tables `(w, m)` of the challenge
    /// field `E` on the GPU (`slab_sumcheck.comp`, Mode 1).
    pub fn binext_pair_products<E: ChallengeField>(&self, w: &[E], m: &[E]) -> Result<[E; 3], Error> {
        check_sg32(self)?;
        if w.len() != m.len() || w.is_empty() || !w.len().is_multiple_of(2) {
            return Err(Error::Shape(format!(
                "binext_pair_products requires equal non-empty even lengths, got {} and {}",
                w.len(),
                m.len()
            )));
        }
        let pairs = w.len() / 2;
        let bytes = (w.len() as u64) * (E::BYTES as u64);
        let buf_w = self.buffer(bytes)?;
        let buf_m = self.buffer(bytes)?;
        let dummy = self.buffer(16)?;
        let aux = self.buffer(3 * E::BYTES as u64)?;
        let groups = sg_groups(pairs, MAX_ATOMIC_GROUPS)?;
        let push = [to_u32(pairs, "pairs")?, MODE_PAIR_PRODUCTS, 0, 0];
        let steps = [
            Step::Upload(&buf_w, exts_as_bytes(w)),
            Step::Upload(&buf_m, exts_as_bytes(m)),
            Step::Zero(&aux, 3 * E::BYTES as u64),
            Step::TimerStart,
            Step::Dispatch(
                Wide::SlabSumcheck.at::<E>(),
                vec![&buf_w, &buf_m, &dummy, &dummy, &aux],
                push,
                groups,
            ),
            Step::TimerStop,
            Step::Download(&aux, 0, 3 * E::BYTES as u64),
        ];
        self.run_with(&steps, |slices| decode_triple_bytes(slices[0]))
    }

    /// Fold dense `BinExt` tables `(w, m)` by scalar challenge `r` on the GPU
    /// (`slab_sumcheck.comp`, Mode 3).
    pub fn binext_fold(&self, w: &[BinExt], m: &[BinExt], r: BinExt) -> Result<(Vec<BinExt>, Vec<BinExt>), Error> {
        check_sg32(self)?;
        if w.len() != m.len() || w.is_empty() || !w.len().is_multiple_of(2) {
            return Err(Error::Shape(format!(
                "binext_fold requires equal non-empty even lengths, got {} and {}",
                w.len(),
                m.len()
            )));
        }
        let pairs = w.len() / 2;
        let in_bytes = (w.len() as u64) * (BIN_EXT_BYTES as u64);
        let out_bytes = (pairs as u64) * (BIN_EXT_BYTES as u64);
        let mut r_u32 = [0u32; 10];
        encode_ext_u32s(r, &mut r_u32);

        let buf_wi = self.buffer(in_bytes)?;
        let buf_mi = self.buffer(in_bytes)?;
        let buf_wo = self.buffer(out_bytes)?;
        let buf_mo = self.buffer(out_bytes)?;
        let aux = self.buffer(40)?;
        let groups = sg_groups(pairs, 65535)?;
        let push = [to_u32(pairs, "pairs")?, MODE_CHIMERA_FOLD_ONLY, 0, 0];
        let steps = [
            Step::Upload(&buf_wi, binexts_as_bytes(w)),
            Step::Upload(&buf_mi, binexts_as_bytes(m)),
            Step::Upload(&aux, u32s_as_bytes(&r_u32)),
            Step::TimerStart,
            Step::Dispatch(
                Kernel::SlabSumcheck,
                vec![&buf_wi, &buf_mi, &buf_wo, &buf_mo, &aux],
                push,
                groups,
            ),
            Step::TimerStop,
            Step::Download(&buf_wo, 0, out_bytes),
            Step::Download(&buf_mo, 0, out_bytes),
        ];
        self.run_with(&steps, |slices| {
            (copy_bytes_to_binexts(slices[0]), copy_bytes_to_binexts(slices[1]))
        })
    }

    /// Start a `Chimera` GPU-resident multi-round degree-2 product sumcheck session over dense
    /// `BinExt` tables `(w, m)` (keeps tables in VRAM across rounds until `<= 1,024` elements).
    pub fn start_dense_sumcheck<'a>(
        &'a self,
        w: &[BinExt],
        m: &[BinExt],
    ) -> Result<GpuDenseSumcheck<&'a Device>, Error> {
        GpuDenseSumcheck::start(self, w, m)
    }

    /// Start a `SumCATS` (`BDT-2`) + `Chimera` GPU-resident multi-round sumcheck session over
    /// dense `BinExt` weights `w` and a 1-bit-packed witness table `m_bits`.
    pub fn start_bit_sumcheck<'a>(
        &'a self,
        w: &[BinExt],
        m_bits: &[u64],
    ) -> Result<GpuBitSumcheck<&'a Device>, Error> {
        GpuBitSumcheck::start(self, w, m_bits)
    }
}

/// A table sum-check's weights `w` as streams and points (`dsig_slab::quad::SparseWeights`: the
/// claim batch's `K'`, `UnifiedStepCo`'s table weights): stream `t` covers
/// `[base_t, base_t + count_t)` and adds `s_t[j] lo_t[i]` at `base_t + (j << step_log_t) + i`;
/// point `k` adds `point_values[k]` at `points[k]` (repeated indices add up).
/// `desc` holds six words a stream (`base, count, step_log, lo_at, s_at, 0`; the last two index
/// `tables`); `routes` holds `blocks + 1` offsets, then for each block of `2^block_log` entries
/// the ids of the streams that meet it. Blocks hold at least 32 entries.
pub struct WeightStreams<E: ChallengeField = BinExt> {
    pub desc: Vec<u32>,
    pub routes: Vec<u32>,
    pub tables: Vec<E>,
    pub block_log: u32,
    pub blocks: u32,
    pub points: Vec<u32>,
    pub point_values: Vec<E>,
}

impl<E: ChallengeField> WeightStreams<E> {
    /// `w` on the host, `n` entries.
    pub fn to_vec(&self, n: usize) -> Vec<E> {
        let mut w = vec![E::ZERO; n];
        for d in self.desc.chunks_exact(6) {
            let (base, count, step_log, lo_at, s_at) = (d[0] as usize, d[1] as usize, d[2], d[3] as usize, d[4] as usize);
            for rel in 0..count {
                w[base + rel] += self.tables[s_at + (rel >> step_log)] * self.tables[lo_at + (rel & ((1 << step_log) - 1))];
            }
        }
        for (&i, &v) in self.points.iter().zip(&self.point_values) {
            w[i as usize] += v;
        }
        w
    }
}

/// Where a dense session's `w` comes from.
#[derive(Clone, Copy)]
enum WSource<'a, E: ChallengeField> {
    Table(&'a [E]),
    Streams(&'a WeightStreams<E>),
}

/// Where a dense session's `m` comes from.
#[derive(Clone, Copy)]
enum MSource<'a, E: ChallengeField> {
    Table(&'a [E]),
    Words(BlockWords<'a>, &'a [E; 64]),
}

impl<E: ChallengeField> MSource<'_, E> {
    fn len(&self) -> usize {
        match self {
            Self::Table(m) => m.len(),
            Self::Words(words, _) => words.len(),
        }
    }

    fn to_vec(&self, dev: &Device) -> Result<Vec<E>, Error> {
        match self {
            Self::Table(m) => Ok(m.to_vec()),
            Self::Words(words, eq6) => {
                let map = dsig_binfield::poly::WordBitMap::new(eq6);
                let expand = |words: &[u64]| words.iter().map(|&x| map.eval(x)).collect();
                match *words {
                    BlockWords::Host(w) => Ok(expand(w)),
                    BlockWords::Device(b, at, len) => {
                        dev.run_with(&[Step::Download(b, (at * 8) as u64, (len * 8) as u64)], |s| expand(&crate::copy_bytes_to_words(s[0])))
                    }
                }
            }
        }
    }
}

enum DenseState<E: ChallengeField> {
    Gpu {
        w_cur: Buffer,
        m_cur: Buffer,
        w_next: Buffer,
        m_next: Buffer,
        aux: Buffer,
        len: usize,
        skip_c1: bool,
        pending_c012: Option<[E; 3]>,
    },
    Cpu {
        w: Vec<E>,
        m: Vec<E>,
    },
}

/// GPU-resident `Chimera` degree-2 product sumcheck session over dense `E` tables `(w, m)`.
///
/// Generic over `D: Deref<Target = Device>` so callers can borrow `&Device` or share `Rc<Device>`.
pub struct GpuDenseSumcheck<D: Deref<Target = Device>, E: ChallengeField = BinExt> {
    dev: D,
    state: DenseState<E>,
    tail_threshold: usize,
    stats: SumcheckStats,
}

impl<D: Deref<Target = Device>, E: ChallengeField> GpuDenseSumcheck<D, E> {
    /// Upload `(w, m)` once to VRAM and start a `Chimera` session with the default `1,024`-element
    /// (`40 KiB`) CPU handoff threshold.
    pub fn start(dev: D, w: &[E], m: &[E]) -> Result<Self, Error> {
        Self::start_with_threshold(dev, w, m, CHIMERA_CPU_TAIL_ELEMS)
    }

    /// Start a `Chimera` session with a custom power-of-two CPU handoff threshold (`>= 2`).
    pub fn start_with_threshold(
        dev: D,
        w: &[E],
        m: &[E],
        tail_threshold: usize,
    ) -> Result<Self, Error> {
        Self::start_inner(dev, WSource::Table(w), MSource::Table(m), tail_threshold, false)
    }

    /// Start a `Chimera` session that computes `[c0, 0, c2]` only (`-33%` GPU multiplies; for
    /// callers such as `claim_batch` that derive `c1 = claim ^ c0`).
    pub fn start_c02_with_threshold(
        dev: D,
        w: &[E],
        m: &[E],
        tail_threshold: usize,
    ) -> Result<Self, Error> {
        Self::start_inner(dev, WSource::Table(w), MSource::Table(m), tail_threshold, true)
    }

    /// Start a `[c0, 0, c2]` session whose `m` is the 64-bit `words` at a bound point of their bit
    /// variables, `m[i] = sum_b bit_b(words[i]) eq6[b]` (`dsig_binfield::poly::WordBitMap`):
    /// `8 B` a word cross the bus instead of `40 B`, and `slab_word_values.comp` expands them in
    /// VRAM by 4-bit split tables of `eq6` in shared memory.
    pub fn start_c02_on_words_with_threshold(
        dev: D,
        w: &[E],
        words: &[u64],
        eq6: &[E; 64],
        tail_threshold: usize,
    ) -> Result<Self, Error> {
        Self::start_inner(dev, WSource::Table(w), MSource::Words(BlockWords::Host(words), eq6), tail_threshold, true)
    }

    /// Start a `[c0, 0, c2]` session whose `w` is built on the device from `streams` (streams and
    /// points, [`WeightStreams`]) and whose `m` is `words` at `eq6`: only the streams' tables, the
    /// points and the words cross the bus.
    pub fn start_c02_streams_with_threshold(
        dev: D,
        streams: &WeightStreams<E>,
        words: BlockWords<'_>,
        eq6: &[E; 64],
        tail_threshold: usize,
    ) -> Result<Self, Error> {
        Self::start_inner(dev, WSource::Streams(streams), MSource::Words(words, eq6), tail_threshold, true)
    }

    fn start_inner(
        dev: D,
        w: WSource<'_, E>,
        m: MSource<'_, E>,
        tail_threshold: usize,
        skip_c1: bool,
    ) -> Result<Self, Error> {
        check_sg32(&dev)?;
        let n = m.len();
        if let WSource::Table(w) = w
            && w.len() != n
        {
            return Err(Error::Shape(format!("GpuDenseSumcheck requires equal lengths, got {} and {n}", w.len())));
        }
        if n < 2 || !n.is_power_of_two() {
            return Err(Error::Shape(format!("GpuDenseSumcheck requires a power-of-two length >= 2, got {n}")));
        }
        let threshold = tail_threshold.max(2);
        if n <= threshold {
            let w = match w {
                WSource::Table(w) => w.to_vec(),
                WSource::Streams(st) => st.to_vec(n),
            };
            let m = m.to_vec(&dev)?;
            return Ok(Self {
                dev,
                state: DenseState::Cpu { w, m },
                tail_threshold: threshold,
                stats: SumcheckStats::default(),
            });
        }
        let bytes = (n as u64) * (E::BYTES as u64);
        let half_bytes = ((n / 2) as u64) * (E::BYTES as u64);
        let w_cur = dev.buffer(bytes)?;
        let m_cur = dev.buffer(bytes)?;
        let w_next = dev.buffer(half_bytes)?;
        let m_next = dev.buffer(half_bytes)?;
        let aux = dev.buffer(4 * E::BYTES as u64)?;
        let mut stats = SumcheckStats::default();
        // Buffers the device reads the sources from: words and eq6, then the streams' descriptors,
        // routes and tables.
        let mut scratch: Vec<Buffer> = Vec::new();
        if let MSource::Words(..) = m {
            scratch.push(dev.buffer((n as u64) * 8)?);
            scratch.push(dev.buffer(64 * E::BYTES as u64)?);
        }
        if let WSource::Streams(st) = w {
            assert_eq!(st.points.len(), st.point_values.len());
            scratch.push(dev.buffer((st.desc.len().max(1) * 4) as u64)?);
            scratch.push(dev.buffer((st.routes.len().max(1) * 4) as u64)?);
            scratch.push(dev.buffer((st.tables.len().max(1) * E::BYTES) as u64)?);
            if !st.points.is_empty() {
                scratch.push(dev.buffer((st.points.len() * 4) as u64)?);
                scratch.push(dev.buffer((st.point_values.len() * E::BYTES) as u64)?);
            }
        }
        let mut steps = Vec::new();
        match &m {
            MSource::Table(m) => steps.push(Step::Upload(&m_cur, exts_as_bytes(m))),
            MSource::Words(words, eq6) => {
                steps.push(words.write_to(&scratch[0], 0));
                steps.push(Step::Upload(&scratch[1], exts_as_bytes(*eq6)));
            }
        }
        let st_at = if matches!(m, MSource::Words(..)) { 2 } else { 0 };
        match w {
            WSource::Table(w) => steps.push(Step::Upload(&w_cur, exts_as_bytes(w))),
            WSource::Streams(st) => {
                steps.push(Step::Upload(&scratch[st_at], u32s_as_bytes(&st.desc)));
                steps.push(Step::Upload(&scratch[st_at + 1], u32s_as_bytes(&st.routes)));
                steps.push(Step::Upload(&scratch[st_at + 2], exts_as_bytes(&st.tables)));
                if !st.points.is_empty() {
                    steps.push(Step::Upload(&scratch[st_at + 3], u32s_as_bytes(&st.points)));
                    steps.push(Step::Upload(&scratch[st_at + 4], exts_as_bytes(&st.point_values)));
                }
            }
        }
        let timed = !scratch.is_empty();
        if timed {
            steps.push(Step::TimerStart);
        }
        if let MSource::Words(..) = m {
            let groups = n.div_ceil(256).min(4096) as u32;
            steps.push(Step::Dispatch(Wide::SlabWordValues.at::<E>(), vec![&scratch[0], &scratch[1], &m_cur], [to_u32(n, "words")?, 0, 0, 0], groups));
        }
        if let WSource::Streams(st) = w {
            let groups = n.div_ceil(128).min(4096) as u32;
            let push = [to_u32(n, "entries")?, st.block_log, st.blocks, 0];
            steps.push(Step::Dispatch(
                Wide::SlabClaimWeights.at::<E>(),
                vec![&scratch[st_at], &scratch[st_at + 1], &scratch[st_at + 2], &w_cur],
                push,
                groups,
            ));
            if !st.points.is_empty() {
                // Mode 1: XOR every point into `w`, one 32-bit limb an invocation.
                let limbs = to_u32(st.points.len() * ext_u32s::<E>(), "point limbs")?;
                let groups = (limbs as usize).div_ceil(128).min(4096) as u32;
                steps.push(Step::Dispatch(
                    Wide::SlabClaimWeights.at::<E>(),
                    vec![&scratch[st_at + 3], &scratch[st_at + 1], &scratch[st_at + 4], &w_cur],
                    [limbs, 0, 0, 1],
                    groups,
                ));
            }
        }
        if timed {
            steps.push(Step::TimerStop);
        }
        dev.run_with(&steps, |_| ())?;
        if timed {
            stats.gpu_kernel_ms += dev.last_kernel_ms().unwrap_or(0.0);
        }
        Ok(Self {
            dev,
            state: DenseState::Gpu {
                w_cur,
                m_cur,
                w_next,
                m_next,
                aux,
                len: n,
                skip_c1,
                pending_c012: None,
            },
            tail_threshold: threshold,
            stats,
        })
    }

    /// A `[c0, 0, c2]` session on `n`-entry tables `w`, `m` already in VRAM (`kernel_ms` the device
    /// time that built them).
    pub(crate) fn on_device(dev: D, w_cur: Buffer, m_cur: Buffer, n: usize, tail_threshold: usize, kernel_ms: f64) -> Result<Self, Error> {
        let half_bytes = ((n / 2) as u64) * (E::BYTES as u64);
        let (w_next, m_next, aux) = (dev.buffer(half_bytes)?, dev.buffer(half_bytes)?, dev.buffer(4 * E::BYTES as u64)?);
        Ok(Self {
            dev,
            state: DenseState::Gpu { w_cur, m_cur, w_next, m_next, aux, len: n, skip_c1: true, pending_c012: None },
            tail_threshold: tail_threshold.max(2),
            stats: SumcheckStats { gpu_kernel_ms: kernel_ms, ..SumcheckStats::default() },
        })
    }

    /// A session whose tables are small enough to run every round on the host.
    pub(crate) fn on_host(dev: D, w: Vec<E>, m: Vec<E>, tail_threshold: usize) -> Self {
        Self { dev, state: DenseState::Cpu { w, m }, tail_threshold: tail_threshold.max(2), stats: SumcheckStats::default() }
    }

    /// Upload `(w, m)` zero-copy to VRAM AND fuse round 0's `pair_products` (`[c0, 0, c2]`,
    /// skipping `c1` for `-33%` multiplies) into ONE Vulkan submission.
    pub fn start_fused_round0_with_threshold(
        dev: D,
        w: &[E],
        m: &[E],
        tail_threshold: usize,
    ) -> Result<Self, Error> {
        check_sg32(&dev)?;
        if w.len() != m.len() || w.len() < 2 || !w.len().is_power_of_two() {
            return Err(Error::Shape(format!(
                "GpuDenseSumcheck requires equal power-of-two lengths >= 2, got {} and {}",
                w.len(),
                m.len()
            )));
        }
        let threshold = tail_threshold.max(2);
        if w.len() <= threshold {
            return Ok(Self {
                dev,
                state: DenseState::Cpu { w: w.to_vec(), m: m.to_vec() },
                tail_threshold: threshold,
                stats: SumcheckStats::default(),
            });
        }
        let n = w.len();
        let pairs = n / 2;
        let bytes = (n as u64) * (E::BYTES as u64);
        let half_bytes = (pairs as u64) * (E::BYTES as u64);
        let w_cur = dev.buffer(bytes)?;
        let m_cur = dev.buffer(bytes)?;
        let w_next = dev.buffer(half_bytes)?;
        let m_next = dev.buffer(half_bytes)?;
        let aux = dev.buffer(4 * E::BYTES as u64)?;
        let groups = sg_groups(pairs, MAX_ATOMIC_GROUPS)?;
        let push = [to_u32(pairs, "pairs")?, MODE_PAIR_PRODUCTS, 0, FLAG_SKIP_C1];
        let c012 = dev.run_with(
            &[
                Step::Upload(&w_cur, exts_as_bytes(w)),
                Step::Upload(&m_cur, exts_as_bytes(m)),
                Step::Zero(&aux, 3 * E::BYTES as u64),
                Step::TimerStart,
                Step::Dispatch(
                    Wide::SlabSumcheck.at::<E>(),
                    vec![&w_cur, &m_cur, &w_next, &m_next, &aux],
                    push,
                    groups,
                ),
                Step::TimerStop,
                Step::Download(&aux, 0, 3 * E::BYTES as u64),
            ],
            |slices| decode_triple_bytes(slices[0]),
        )?;
        let stats = SumcheckStats {
            gpu_rounds: 1,
            cpu_rounds: 0,
            gpu_kernel_ms: dev.last_kernel_ms().unwrap_or(0.0),
            bytes_downloaded: 3 * E::BYTES as u64,
        };
        Ok(Self {
            dev,
            state: DenseState::Gpu {
                w_cur,
                m_cur,
                w_next,
                m_next,
                aux,
                len: n,
                skip_c1: true,
                pending_c012: Some(c012),
            },
            tail_threshold: threshold,
            stats,
        })
    }

    /// Current table length (number of remaining hypercube points).
    pub fn len(&self) -> usize {
        match &self.state {
            DenseState::Gpu { len, .. } => *len,
            DenseState::Cpu { w, .. } => w.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Cumulative GPU/CPU round and timing statistics for this session.
    pub fn stats(&self) -> SumcheckStats {
        self.stats
    }

    /// Compute the current round's `[c0, c1, c2]` evaluations. On GPU rounds past the first, this
    /// returns the cached result already computed by the previous fused `bind` dispatch.
    pub fn round_pair_products(&mut self) -> Result<[E; 3], Error> {
        match &mut self.state {
            DenseState::Gpu { w_cur, m_cur, w_next, m_next, aux, len, skip_c1, pending_c012 } => {
                if let Some(c) = *pending_c012 {
                    return Ok(c);
                }
                let pairs = *len / 2;
                let groups = sg_groups(pairs, MAX_ATOMIC_GROUPS)?;
                let flags = if *skip_c1 { FLAG_SKIP_C1 } else { 0 };
                let push = [to_u32(pairs, "pairs")?, MODE_PAIR_PRODUCTS, 0, flags];
                let steps = [
                    Step::Zero(aux, 3 * E::BYTES as u64),
                    Step::TimerStart,
                    Step::Dispatch(
                        Wide::SlabSumcheck.at::<E>(),
                        vec![w_cur, m_cur, w_next, m_next, aux],
                        push,
                        groups,
                    ),
                    Step::TimerStop,
                    Step::Download(aux, 0, 3 * E::BYTES as u64),
                ];
                let c = self.dev.run_with(&steps, |slices| decode_triple_bytes(slices[0]))?;
                self.stats.gpu_rounds += 1;
                self.stats.gpu_kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
                self.stats.bytes_downloaded += 3 * E::BYTES as u64;
                *pending_c012 = Some(c);
                Ok(c)
            }
            DenseState::Cpu { w, m } => {
                self.stats.cpu_rounds += 1;
                Ok(dsig_field::sumcheck::pair_products(w, m))
            }
        }
    }

    /// Current round evaluations `[g(0), g(1), g(X)]`, bit-identical to `dense_round`.
    pub fn round_evals_checked(&mut self) -> Result<Vec<E>, Error> {
        Ok(pair_products_to_round_evals(self.round_pair_products()?))
    }

    /// Bind the current round variable to `r`.
    ///
    /// On GPU, when the halved table still exceeds `tail_threshold`, this runs a single fused
    /// `chimera_fold_and_pair_products` dispatch that writes the halved ping-pong tables in VRAM
    /// AND returns the next round's `120 B` `[c0, c1, c2]`. When the halved table reaches
    /// `<= tail_threshold`, it folds once more on GPU and downloads the tiny tail to CPU.
    pub fn bind_checked(&mut self, r: E) -> Result<(), Error> {
        let handoff = match &mut self.state {
            DenseState::Gpu { w_cur, m_cur, w_next, m_next, aux, len, skip_c1, pending_c012 } => {
                let next_len = *len / 2;
                if next_len > self.tail_threshold {
                    let next_pairs = next_len / 2;
                    let mut aux_in = vec![0u32; 4 * ext_u32s::<E>()];
                    encode_ext_u32s(r, &mut aux_in);
                    let groups = sg_groups(next_pairs, MAX_ATOMIC_GROUPS)?;
                    let flags = if *skip_c1 { FLAG_SKIP_C1 } else { 0 };
                    let push = [to_u32(next_pairs, "next_pairs")?, MODE_CHIMERA_FOLD_AND_PAIR, 0, flags];
                    let steps = [
                        Step::Upload(aux, u32s_as_bytes(&aux_in)),
                        Step::TimerStart,
                        Step::Dispatch(
                            Wide::SlabSumcheck.at::<E>(),
                            vec![w_cur, m_cur, w_next, m_next, aux],
                            push,
                            groups,
                        ),
                        Step::TimerStop,
                        Step::Download(aux, E::BYTES as u64, 3 * E::BYTES as u64),
                    ];
                    let next_c = self.dev.run_with(&steps, |slices| decode_triple_bytes(slices[0]))?;
                    self.stats.gpu_rounds += 1;
                    self.stats.gpu_kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
                    self.stats.bytes_downloaded += 3 * E::BYTES as u64;
                    core::mem::swap(w_cur, w_next);
                    core::mem::swap(m_cur, m_next);
                    *len = next_len;
                    *pending_c012 = Some(next_c);
                    None
                } else {
                    let mut r_u32 = vec![0u32; ext_u32s::<E>()];
                    encode_ext_u32s(r, &mut r_u32);
                    let tail_bytes = (next_len as u64) * (E::BYTES as u64);
                    let groups = sg_groups(next_len, 65535)?;
                    let push = [to_u32(next_len, "next_len")?, MODE_CHIMERA_FOLD_ONLY, 0, 0];
                    let steps = [
                        Step::Upload(aux, u32s_as_bytes(&r_u32)),
                        Step::TimerStart,
                        Step::Dispatch(
                            Wide::SlabSumcheck.at::<E>(),
                            vec![w_cur, m_cur, w_next, m_next, aux],
                            push,
                            groups,
                        ),
                        Step::TimerStop,
                        Step::Download(w_next, 0, tail_bytes),
                        Step::Download(m_next, 0, tail_bytes),
                    ];
                    let (w_tail, m_tail) = self.dev.run_with(&steps, |slices| {
                        (copy_bytes_to_exts(slices[0]), copy_bytes_to_exts(slices[1]))
                    })?;
                    self.stats.gpu_kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
                    self.stats.bytes_downloaded += 2 * tail_bytes;
                    Some((w_tail, m_tail))
                }
            }
            DenseState::Cpu { w, m } => {
                *w = fold(w, r);
                *m = fold(m, r);
                None
            }
        };
        if let Some((w_tail, m_tail)) = handoff {
            self.state = DenseState::Cpu { w: w_tail, m: m_tail };
        }
        Ok(())
    }

    /// Final folded `m` value once every variable has been bound (`len == 1`).
    pub fn final_m(&self) -> Option<E> {
        match &self.state {
            DenseState::Cpu { m, .. } if m.len() == 1 => Some(m[0]),
            _ => None,
        }
    }

    /// Final folded `(w, m)` once every variable has been bound (`len == 1`).
    pub fn final_wm(&self) -> Option<(E, E)> {
        match &self.state {
            DenseState::Cpu { w, m } if w.len() == 1 && m.len() == 1 => Some((w[0], m[0])),
            _ => None,
        }
    }
}

/// Where the challenges of a dense session's device rounds come from ([`GpuDenseSumcheck::run_rounds`]).
#[derive(Clone)]
pub enum RoundChallenges<E: ChallengeField = BinExt> {
    /// Drawn on the device from the transcript the host's rounds would write: the word duplex as
    /// the host holds it ([`dsig_field::Duplex::export`]), and the pads the channel adds to each
    /// sent element, two a round (`c0`'s, then `c2`'s) from the session's next round on, or none
    /// when the messages are sent as computed. A round absorbs `[c0 + p, c2 + p']` (ten words) and
    /// draws its challenge (five words), as `Tx::send_pair` then `Tx::draw_challenge` do.
    Duplex { duplex: [u64; 44], pads: Vec<E> },
    /// Given in advance, one a round from the session's next round on (rounds replayed at a
    /// known point).
    Given(Vec<E>),
}

/// The rounds [`GpuDenseSumcheck::run_rounds`] ran: each round's message `[c0, c2]` as computed
/// (before pads), the challenge the device took after it, the duplex after the last round (as it
/// was, for given challenges), and the tables at the challenges (at most the session's tail
/// threshold of entries) for the host to finish.
pub struct DeviceRounds<E: ChallengeField = BinExt> {
    pub messages: Vec<[E; 2]>,
    pub challenges: Vec<E>,
    pub duplex: [u64; 44],
    pub tail: (Vec<E>, Vec<E>),
    /// The session's statistics after the rounds.
    pub stats: SumcheckStats,
}

/// The round-sums layout of `aux` in [`GpuDenseSumcheck::run_rounds`]: the challenge in u32 words
/// `0..W`, the folding dispatch's `[c0, c1, c2]` in `W..4 W`, `W` the u32 words an element.
const RUN_R: u32 = 0;
const fn run_sums<E: ChallengeField>() -> u32 {
    ext_u32s::<E>() as u32
}

impl<D: Deref<Target = Device>, E: ChallengeField> GpuDenseSumcheck<D, E> {
    /// Every round left on the device in ONE submission, each round's challenge taken there
    /// (`duplex_round.comp`, from the transcript or the given list `t`): the round's sums, the
    /// challenge, the fold by it fused with the next round's sums, and after the last device round
    /// the fold to the tail and the tail's download. The host then replays the rounds on its
    /// transcript from [`DeviceRounds::messages`] (its challenges must equal
    /// [`DeviceRounds::challenges`]) and finishes on [`DeviceRounds::tail`]. The session is spent.
    /// A session already on the host returns no rounds and its tables.
    pub fn run_rounds(&mut self, t: &RoundChallenges<E>) -> Result<DeviceRounds<E>, Error> {
        let (duplex, pads, given) = match t {
            RoundChallenges::Duplex { duplex, pads } => (*duplex, pads.as_slice(), false),
            RoundChallenges::Given(rs) => ([0u64; 44], rs.as_slice(), true),
        };
        let state = core::mem::replace(&mut self.state, DenseState::Cpu { w: Vec::new(), m: Vec::new() });
        let DenseState::Gpu { w_cur, m_cur, w_next, m_next, aux, len, skip_c1, pending_c012 } = state else {
            let DenseState::Cpu { w, m } = state else { unreachable!() };
            return Ok(DeviceRounds { messages: Vec::new(), challenges: Vec::new(), duplex, tail: (w, m), stats: self.stats });
        };
        let thr = self.tail_threshold;
        let (mut rounds, mut tail_len) = (0usize, len);
        while tail_len > thr {
            tail_len /= 2;
            rounds += 1;
        }
        let per_round = if given { 1 } else { 2 };
        if (given || !pads.is_empty()) && pads.len() < per_round * rounds {
            return Err(Error::Shape(format!("device rounds: {} pads or challenges for {rounds} rounds", pads.len())));
        }
        let elem = E::BYTES as u64;
        let dx = self.dev.buffer(44 * 8)?;
        let pad_buf = self.dev.buffer((per_round * rounds).max(1) as u64 * elem)?;
        let log = self.dev.buffer((3 * rounds) as u64 * elem)?;
        let flags = if skip_c1 { FLAG_SKIP_C1 } else { 0 };
        let (u, run_sums) = (ext_u32s::<E>(), run_sums::<E>());
        let mut cached = vec![0u32; 4 * u];
        if let Some(c) = pending_c012 {
            for (i, &e) in c.iter().enumerate() {
                encode_ext_u32s(e, &mut cached[u * (i + 1)..u * (i + 2)]);
            }
        }
        let mut steps = vec![Step::Upload(&dx, words_as_bytes(&duplex))];
        if !pads.is_empty() {
            steps.push(Step::Upload(&pad_buf, exts_as_bytes(&pads[..per_round * rounds])));
        }
        if pending_c012.is_some() {
            steps.push(Step::Upload(&aux, u32s_as_bytes(&cached)));
        } else {
            steps.push(Step::Zero(&aux, 4 * E::BYTES as u64));
        }
        steps.push(Step::TimerStart);
        // Round 0's sums, unless a fused start or an earlier call left them on the host: mode 1
        // writes them at the front of `aux`.
        let mut sums_at = run_sums;
        if pending_c012.is_none() {
            let pairs = len / 2;
            steps.push(Step::Dispatch(
                Wide::SlabSumcheck.at::<E>(),
                vec![&w_cur, &m_cur, &w_next, &m_next, &aux],
                [to_u32(pairs, "pairs")?, MODE_PAIR_PRODUCTS, 0, flags],
                sg_groups(pairs, MAX_ATOMIC_GROUPS)?,
            ));
            sums_at = 0;
        }
        let source = if given { 2 } else { u32::from(!pads.is_empty()) };
        let (mut src, mut dst) = ((&w_cur, &m_cur), (&w_next, &m_next));
        let mut cur = len;
        for round in 0..rounds {
            steps.push(Step::Dispatch8(
                Wide::DuplexRound.at::<E>(),
                vec![&dx, &aux, &pad_buf, &log],
                [to_u32(round, "round")?, sums_at, 2 * u as u32, 2, RUN_R, run_sums, 3 * u as u32, source],
                1,
            ));
            let next = cur / 2;
            if next > thr {
                let next_pairs = next / 2;
                steps.push(Step::Dispatch(
                    Wide::SlabSumcheck.at::<E>(),
                    vec![src.0, src.1, dst.0, dst.1, &aux],
                    [to_u32(next_pairs, "next_pairs")?, MODE_CHIMERA_FOLD_AND_PAIR, 0, flags],
                    sg_groups(next_pairs, MAX_ATOMIC_GROUPS)?,
                ));
                core::mem::swap(&mut src, &mut dst);
                sums_at = run_sums;
            } else {
                steps.push(Step::Dispatch(
                    Wide::SlabSumcheck.at::<E>(),
                    vec![src.0, src.1, dst.0, dst.1, &aux],
                    [to_u32(next, "next_len")?, MODE_CHIMERA_FOLD_ONLY, 0, 0],
                    sg_groups(next, 65535)?,
                ));
            }
            cur = next;
        }
        debug_assert_eq!(cur, tail_len);
        let tail_bytes = tail_len as u64 * elem;
        let log_bytes = (3 * rounds) as u64 * elem;
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&log, 0, log_bytes));
        steps.push(Step::Download(&dx, 0, 44 * 8));
        steps.push(Step::Download(dst.0, 0, tail_bytes));
        steps.push(Step::Download(dst.1, 0, tail_bytes));
        let (logged, duplex, w, m) = self.dev.run_with(&steps, |slices| {
            let words = crate::copy_bytes_to_words(slices[1]);
            (copy_bytes_to_exts(slices[0]), words, copy_bytes_to_exts(slices[2]), copy_bytes_to_exts(slices[3]))
        })?;
        drop(steps);
        self.stats.gpu_rounds += rounds;
        self.stats.gpu_kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
        self.stats.bytes_downloaded += log_bytes + 44 * 8 + 2 * tail_bytes;
        let messages = logged.chunks_exact(3).map(|c| [c[0], c[1]]).collect();
        let challenges = logged.chunks_exact(3).map(|c| c[2]).collect();
        Ok(DeviceRounds { messages, challenges, duplex: duplex.try_into().expect("44 duplex words"), tail: (w, m), stats: self.stats })
    }
}

impl<D: Deref<Target = Device>> RoundOracle for GpuDenseSumcheck<D, BinExt> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        assert_eq!(degree, 2);
        self.round_evals_checked().expect("Vulkan dense sumcheck round failed")
    }

    fn bind(&mut self, r: BinExt) {
        self.bind_checked(r).expect("Vulkan dense sumcheck bind failed");
    }
}

enum BitState {
    /// Early `SumCATS` `BDT-2` rounds `0 .. k_sw` keeping `m` 1-bit packed in VRAM (`320x` smaller).
    SumCats {
        w_cur: Buffer,
        w_next: Buffer,
        m_bits_buf: Buffer,
        m_bits_host: Vec<u64>,
        aux: Buffer,
        len: usize,
        round: usize,
        k_sw: usize,
        rho: Vec<BinExt>,
        pending_c012: Option<[BinExt; 3]>,
    },
    /// Post-switchover `Chimera` GPU-resident folding of dense `(w, m)`.
    Chimera {
        w_cur: Buffer,
        m_cur: Buffer,
        w_next: Buffer,
        m_next: Buffer,
        aux: Buffer,
        len: usize,
        pending_c012: Option<[BinExt; 3]>,
    },
    /// Final CPU tail (`<= tail_threshold` elements).
    Cpu {
        w: Vec<BinExt>,
        m: Vec<BinExt>,
    },
}

/// GPU-resident `SumCATS` (`BDT-2 -> BDT-1`) + `Chimera` degree-2 product sumcheck session
/// over dense `BinExt` weights `w` and a 1-bit-packed binary witness `m_bits`.
pub struct GpuBitSumcheck<D: Deref<Target = Device>> {
    dev: D,
    state: BitState,
    tail_threshold: usize,
    stats: SumcheckStats,
}

impl<D: Deref<Target = Device>> GpuBitSumcheck<D> {
    /// Start a `SumCATS` + `Chimera` session over `w` (`2^n` `BinExt`s) and `m_bits` (`2^n` bits
    /// packed little-endian into `u64` words).
    pub fn start(dev: D, w: &[BinExt], m_bits: &[u64]) -> Result<Self, Error> {
        Self::start_with_params(dev, w, m_bits, SUMCATS_SWITCH_ROUND, CHIMERA_CPU_TAIL_ELEMS)
    }

    /// Start a `SumCATS` + `Chimera` session with explicit switchover round (`1..=3`) and CPU
    /// tail handoff threshold (`>= 2`).
    pub fn start_with_params(
        dev: D,
        w: &[BinExt],
        m_bits: &[u64],
        switch_round: usize,
        tail_threshold: usize,
    ) -> Result<Self, Error> {
        check_sg32(&dev)?;
        let n = w.len();
        if n < 2 || !n.is_power_of_two() {
            return Err(Error::Shape(format!("GpuBitSumcheck requires power-of-two len >= 2, got {n}")));
        }
        let need_u64 = n.div_ceil(64);
        if m_bits.len() != need_u64 {
            return Err(Error::Shape(format!(
                "m_bits has {} u64 words, expected {need_u64} for {n} bits",
                m_bits.len()
            )));
        }
        let threshold = tail_threshold.max(2);
        if n <= threshold {
            let m: Vec<BinExt> = (0..n)
                .map(|i| BinExt::from_bit(((m_bits[i >> 6] >> (i & 63)) & 1) == 1))
                .collect();
            return Ok(Self {
                dev,
                state: BitState::Cpu { w: w.to_vec(), m },
                tail_threshold: threshold,
                stats: SumcheckStats::default(),
            });
        }
        let log_n = n.trailing_zeros() as usize;
        let log_thresh = threshold.next_power_of_two().trailing_zeros() as usize;
        let max_sw = log_n.saturating_sub(log_thresh).clamp(1, 3);
        let k_sw = switch_round.clamp(1, max_sw);

        let w_bytes = (n as u64) * (BIN_EXT_BYTES as u64);
        let half_w_bytes = ((n / 2) as u64) * (BIN_EXT_BYTES as u64);
        let m_bytes = (need_u64 as u64 * 8).max(16);

        let w_cur = dev.buffer(w_bytes)?;
        let w_next = dev.buffer(half_w_bytes)?;
        let m_bits_buf = dev.buffer(m_bytes)?;
        // 1,024 B covers both Mode 5 (10 + 120 = 130 u32 = 520 B) and Mode 6 (40 + 320 = 360 u32 -> 1,440 B).
        let aux = dev.buffer(1536)?;
        dev.run_with(
            &[
                Step::Upload(&w_cur, binexts_as_bytes(w)),
                Step::Upload(&m_bits_buf, words_as_bytes(m_bits)),
            ],
            |_| (),
        )?;
        Ok(Self {
            dev,
            state: BitState::SumCats {
                w_cur,
                w_next,
                m_bits_buf,
                m_bits_host: m_bits.to_vec(),
                aux,
                len: n,
                round: 0,
                k_sw,
                rho: Vec::with_capacity(k_sw),
                pending_c012: None,
            },
            tail_threshold: threshold,
            stats: SumcheckStats::default(),
        })
    }

    pub fn len(&self) -> usize {
        match &self.state {
            BitState::SumCats { len, .. } | BitState::Chimera { len, .. } => *len,
            BitState::Cpu { w, .. } => w.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn stats(&self) -> SumcheckStats {
        self.stats
    }

    /// Current round's `[c0, c1, c2]` evaluations.
    pub fn round_pair_products(&mut self) -> Result<[BinExt; 3], Error> {
        match &mut self.state {
            BitState::SumCats { w_cur, w_next, m_bits_buf, aux, len, round, pending_c012, .. } => {
                if let Some(c) = *pending_c012 {
                    return Ok(c);
                }
                debug_assert_eq!(*round, 0);
                let pairs = *len / 2;
                let groups = sg_groups(pairs, MAX_ATOMIC_GROUPS)?;
                let push = [to_u32(pairs, "pairs")?, MODE_SUMCATS_ROUND0, 0, 0];
                let steps = [
                    Step::Zero(aux, 120),
                    Step::TimerStart,
                    Step::Dispatch(
                        Kernel::SlabSumcatsBitsliced,
                        vec![w_cur, m_bits_buf, w_next, w_next, aux],
                        push,
                        groups,
                    ),
                    Step::TimerStop,
                    Step::Download(aux, 0, 120),
                ];
                let c = self.dev.run_with(&steps, |slices| decode_triple_bytes(slices[0]))?;
                self.stats.gpu_rounds += 1;
                self.stats.gpu_kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
                self.stats.bytes_downloaded += 120;
                *pending_c012 = Some(c);
                Ok(c)
            }
            BitState::Chimera { w_cur, m_cur, w_next, m_next, aux, len, pending_c012 } => {
                if let Some(c) = *pending_c012 {
                    return Ok(c);
                }
                let pairs = *len / 2;
                let groups = sg_groups(pairs, MAX_ATOMIC_GROUPS)?;
                let push = [to_u32(pairs, "pairs")?, MODE_PAIR_PRODUCTS, 0, 0];
                let steps = [
                    Step::Zero(aux, 120),
                    Step::TimerStart,
                    Step::Dispatch(
                        Kernel::SlabSumcheck,
                        vec![w_cur, m_cur, w_next, m_next, aux],
                        push,
                        groups,
                    ),
                    Step::TimerStop,
                    Step::Download(aux, 0, 120),
                ];
                let c = self.dev.run_with(&steps, |slices| decode_triple_bytes(slices[0]))?;
                self.stats.gpu_rounds += 1;
                self.stats.gpu_kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
                self.stats.bytes_downloaded += 120;
                *pending_c012 = Some(c);
                Ok(c)
            }
            BitState::Cpu { w, m } => {
                self.stats.cpu_rounds += 1;
                Ok(dsig_field::sumcheck::pair_products(w, m))
            }
        }
    }

    pub fn round_evals_checked(&mut self) -> Result<Vec<BinExt>, Error> {
        Ok(pair_products_to_round_evals(self.round_pair_products()?))
    }

    /// Bind the current round variable to `r`.
    pub fn bind_checked(&mut self, r: BinExt) -> Result<(), Error> {
        enum Transition {
            None,
            ToChimera {
                w_cur: Buffer,
                m_cur: Buffer,
                w_next: Buffer,
                m_next: Buffer,
                aux: Buffer,
                len: usize,
                pending_c012: [BinExt; 3],
            },
            ToCpu {
                w: Vec<BinExt>,
                m: Vec<BinExt>,
            },
        }
        let mut transition = Transition::None;

        match &mut self.state {
            BitState::SumCats { w_cur, w_next, m_bits_buf, m_bits_host, aux, len, round, k_sw, rho, pending_c012 } => {
                let next_len = *len / 2;
                let next_round = *round + 1;
                rho.push(r);

                if next_len <= self.tail_threshold {
                    // Fold `w` only on GPU, download tail `w`, materialize tail `m` on CPU.
                    let mut r_u32 = [0u32; 10];
                    encode_ext_u32s(r, &mut r_u32);
                    let tail_bytes = (next_len as u64) * (BIN_EXT_BYTES as u64);
                    let groups = sg_groups(next_len, 65535)?;
                    let push = [to_u32(next_len, "next_len")?, MODE_CHIMERA_FOLD_ONLY, 0, 1];
                    let steps = [
                        Step::Upload(aux, u32s_as_bytes(&r_u32)),
                        Step::TimerStart,
                        Step::Dispatch(
                            Kernel::SlabSumcheck,
                            vec![w_cur, m_bits_buf, w_next, w_next, aux],
                            push,
                            groups,
                        ),
                        Step::TimerStop,
                        Step::Download(w_next, 0, tail_bytes),
                    ];
                    let w_tail = self.dev.run_with(&steps, |slices| copy_bytes_to_binexts(slices[0]))?;
                    self.stats.gpu_kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
                    self.stats.bytes_downloaded += tail_bytes;

                    let eq_r = eq_table(rho);
                    let stride = 1usize << next_round;
                    let mut m_tail = vec![BinExt::ZERO; next_len];
                    for (i, slot) in m_tail.iter_mut().enumerate() {
                        let base_bit = i * stride;
                        let mut acc = BinExt::ZERO;
                        for (u, &eu) in eq_r.iter().enumerate() {
                            let bit_idx = base_bit + u;
                            if ((m_bits_host[bit_idx >> 6] >> (bit_idx & 63)) & 1) == 1 {
                                acc ^= eu;
                            }
                        }
                        *slot = acc;
                    }
                    transition = Transition::ToCpu { w: w_tail, m: m_tail };
                } else if next_round < *k_sw {
                    // Zero-mul BDT-2 round `k in {1, 2}`: fold `w` only, accumulate 2^k partial sums!
                    let stride = 1usize << next_round;
                    let partial_u32s = 30 * stride;
                    let partial_bytes = (partial_u32s * 4) as u64;
                    let mut aux_in = vec![0u32; 10 + partial_u32s];
                    encode_ext_u32s(r, &mut aux_in[0..10]);
                    let next_pairs = next_len / 2;
                    let groups = sg_groups(next_pairs, MAX_ATOMIC_GROUPS)?;
                    let push = [
                        to_u32(next_pairs, "next_pairs")?,
                        MODE_SUMCATS_FOLD_W_BIT_K,
                        next_round as u32,
                        0,
                    ];
                    let steps = [
                        Step::Upload(aux, u32s_as_bytes(&aux_in)),
                        Step::TimerStart,
                        Step::Dispatch(
                            Kernel::SlabSumcatsBitsliced,
                            vec![w_cur, m_bits_buf, w_next, w_next, aux],
                            push,
                            groups,
                        ),
                        Step::TimerStop,
                        Step::Download(aux, 40, partial_bytes),
                    ];
                    let partials = self.dev.run_with(&steps, |slices| copy_bytes_to_u32s(slices[0]))?;
                    self.stats.gpu_rounds += 1;
                    self.stats.gpu_kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
                    self.stats.bytes_downloaded += partial_bytes;

                    // Contract `c_t = sum_{u < 2^k} eq(rho, u) * acc_t[u]` on host (~10 ns).
                    let eq_r = eq_table(rho);
                    let mut c = [BinExt::ZERO; 3];
                    for t in 0..3 {
                        for (u, &eu) in eq_r.iter().enumerate() {
                            c[t] ^= eu * decode_ext_u32s(&partials, t * stride + u);
                        }
                    }
                    core::mem::swap(w_cur, w_next);
                    *len = next_len;
                    *round = next_round;
                    *pending_c012 = Some(c);
                } else {
                    // Switchover round `k == k_sw`: fold `w`, materialize `m` at `1/2^k_sw` size,
                    // and compute round-`k_sw` `[c0, c1, c2]` in ONE dispatch!
                    let stride = 1usize << next_round;
                    let eq_r = eq_table(rho);
                    let mut aux_in = vec![0u32; 40 + 10 * stride];
                    encode_ext_u32s(r, &mut aux_in[0..10]);
                    for (u, &eu) in eq_r.iter().enumerate() {
                        encode_ext_u32s(eu, &mut aux_in[40 + 10 * u..40 + 10 * (u + 1)]);
                    }
                    let m_bytes = (next_len as u64) * (BIN_EXT_BYTES as u64);
                    let m_half_bytes = ((next_len / 2) as u64) * (BIN_EXT_BYTES as u64);
                    let m_mat = self.dev.buffer(m_bytes)?;
                    let m_scratch = self.dev.buffer(m_half_bytes)?;
                    let next_pairs = next_len / 2;
                    let groups = sg_groups(next_pairs, MAX_ATOMIC_GROUPS)?;
                    let push = [
                        to_u32(next_pairs, "next_pairs")?,
                        MODE_SUMCATS_SWITCHOVER,
                        next_round as u32,
                        0,
                    ];
                    let steps = [
                        Step::Upload(aux, u32s_as_bytes(&aux_in)),
                        Step::TimerStart,
                        Step::Dispatch(
                            Kernel::SlabSumcatsBitsliced,
                            vec![w_cur, m_bits_buf, w_next, &m_mat, aux],
                            push,
                            groups,
                        ),
                        Step::TimerStop,
                        Step::Download(aux, 40, 120),
                    ];
                    let next_c = self.dev.run_with(&steps, |slices| decode_triple_bytes(slices[0]))?;
                    self.stats.gpu_rounds += 1;
                    self.stats.gpu_kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
                    self.stats.bytes_downloaded += 120;

                    // Swap `w_cur` and `w_next` so `w_cur` holds the newly folded `w` (`next_len`),
                    // and reuse the old `w_cur` buffer as `w_next` scratch for Chimera!
                    let dummy_a = self.dev.buffer(16)?;
                    let dummy_b = self.dev.buffer(16)?;
                    let dummy_aux = self.dev.buffer(16)?;
                    let new_w_cur = core::mem::replace(w_next, dummy_a);
                    let new_w_next = core::mem::replace(w_cur, dummy_b);
                    let new_aux = core::mem::replace(aux, dummy_aux);
                    transition = Transition::ToChimera {
                        w_cur: new_w_cur,
                        m_cur: m_mat,
                        w_next: new_w_next,
                        m_next: m_scratch,
                        aux: new_aux,
                        len: next_len,
                        pending_c012: next_c,
                    };
                }
            }
            BitState::Chimera { w_cur, m_cur, w_next, m_next, aux, len, pending_c012 } => {
                let next_len = *len / 2;
                if next_len > self.tail_threshold {
                    let next_pairs = next_len / 2;
                    let mut aux_in = [0u32; 40];
                    encode_ext_u32s(r, &mut aux_in[0..10]);
                    let groups = sg_groups(next_pairs, MAX_ATOMIC_GROUPS)?;
                    let push = [to_u32(next_pairs, "next_pairs")?, MODE_CHIMERA_FOLD_AND_PAIR, 0, 0];
                    let steps = [
                        Step::Upload(aux, u32s_as_bytes(&aux_in)),
                        Step::TimerStart,
                        Step::Dispatch(
                            Kernel::SlabSumcheck,
                            vec![w_cur, m_cur, w_next, m_next, aux],
                            push,
                            groups,
                        ),
                        Step::TimerStop,
                        Step::Download(aux, 40, 120),
                    ];
                    let next_c = self.dev.run_with(&steps, |slices| decode_triple_bytes(slices[0]))?;
                    self.stats.gpu_rounds += 1;
                    self.stats.gpu_kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
                    self.stats.bytes_downloaded += 120;
                    core::mem::swap(w_cur, w_next);
                    core::mem::swap(m_cur, m_next);
                    *len = next_len;
                    *pending_c012 = Some(next_c);
                } else {
                    let mut r_u32 = [0u32; 10];
                    encode_ext_u32s(r, &mut r_u32);
                    let tail_bytes = (next_len as u64) * (BIN_EXT_BYTES as u64);
                    let groups = sg_groups(next_len, 65535)?;
                    let push = [to_u32(next_len, "next_len")?, MODE_CHIMERA_FOLD_ONLY, 0, 0];
                    let steps = [
                        Step::Upload(aux, u32s_as_bytes(&r_u32)),
                        Step::TimerStart,
                        Step::Dispatch(
                            Kernel::SlabSumcheck,
                            vec![w_cur, m_cur, w_next, m_next, aux],
                            push,
                            groups,
                        ),
                        Step::TimerStop,
                        Step::Download(w_next, 0, tail_bytes),
                        Step::Download(m_next, 0, tail_bytes),
                    ];
                    let (w_tail, m_tail) = self.dev.run_with(&steps, |slices| {
                        (copy_bytes_to_binexts(slices[0]), copy_bytes_to_binexts(slices[1]))
                    })?;
                    self.stats.gpu_kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
                    self.stats.bytes_downloaded += 2 * tail_bytes;
                    transition = Transition::ToCpu { w: w_tail, m: m_tail };
                }
            }
            BitState::Cpu { w, m } => {
                *w = fold(w, r);
                *m = fold(m, r);
            }
        }

        match transition {
            Transition::None => {}
            Transition::ToChimera { w_cur, m_cur, w_next, m_next, aux, len, pending_c012 } => {
                self.state = BitState::Chimera {
                    w_cur,
                    m_cur,
                    w_next,
                    m_next,
                    aux,
                    len,
                    pending_c012: Some(pending_c012),
                };
            }
            Transition::ToCpu { w, m } => {
                self.state = BitState::Cpu { w, m };
            }
        }
        Ok(())
    }

    pub fn final_m(&self) -> Option<BinExt> {
        match &self.state {
            BitState::Cpu { m, .. } if m.len() == 1 => Some(m[0]),
            _ => None,
        }
    }

    pub fn final_wm(&self) -> Option<(BinExt, BinExt)> {
        match &self.state {
            BitState::Cpu { w, m } if w.len() == 1 && m.len() == 1 => Some((w[0], m[0])),
            _ => None,
        }
    }
}

impl<D: Deref<Target = Device>> RoundOracle for GpuBitSumcheck<D> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        assert_eq!(degree, 2);
        self.round_evals_checked().expect("Vulkan bit sumcheck round failed")
    }

    fn bind(&mut self, r: BinExt) {
        self.bind_checked(r).expect("Vulkan bit sumcheck bind failed");
    }
}
