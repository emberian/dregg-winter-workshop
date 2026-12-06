// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Vulkan compute path for the server work of [`crate::stream_reinspire`], bit-exact against the CPU code.
//!
//! * [`GpuStream::scan`]: `Y5 = B_in * W` as an exact integer GEMM. The activations are split into balanced
//!   base-256 digit planes and every (plane, 4 contraction steps) is one packed int8 dot product when the device
//!   has `shaderIntegerDotProduct` (four multiply-adds otherwise); per-plane `i32` sums are exact.
//! * [`GpuStream::mask_spectra`], [`GpuStream::chain_inputs_hat`], [`GpuStream::block_chain_inputs_hat`]: the
//!   block engine in the slot domain of the CPU `NttQ`, over `Q_STREAM` alone (one 58-bit modulus, no limbs).
//!   `q_mask.comp` is one workgroup per column (weight-polynomial NTTs accumulated against the `A`-block slots,
//!   written transposed); `q_rows.comp` is one workgroup per slot (the negacyclic transform over the column index,
//!   gathered straight into the chain-input slots `W^±_k^`). No inverse transform runs: the chain inputs are what
//!   the CPU Horner chains add before their single inverse per step. A block's device scratch is two `n x n` word
//!   arrays (`V`, `O`).
//!
//! The device runs only the arithmetic: weights and `A` slots are uploaded once per layer
//! ([`GpuStream::upload_layer`]), a block is `n` workgroups per kernel; [`GpuStream::blocks_chain_inputs_hat`]
//! records several blocks into one submission.

use crate::bonsai_ternary_pouw::IntWeight;
use crate::stream_reinspire::{expand_a_block, inv5_powers, powq, NttQ, StreamParams, Q_STREAM};
use crate::vulkan_ffi::{GpuBuffer, PipeId, VkCompute};
use crate::xof::Digest;
use std::collections::HashMap;
use std::time::Instant;

fn spv_words(bytes: &[u8]) -> Vec<u32> {
    assert_eq!(bytes.len() % 4, 0);
    bytes.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect()
}

fn as_bytes(v: &[u64]) -> &[u8] {
    // SAFETY: `u64` has no padding and any alignment suits `u8`; the device is little-endian like the host.
    unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, std::mem::size_of_val(v)) }
}

fn as_bytes_mut(v: &mut [u64]) -> &mut [u8] {
    // SAFETY: as above; every bit pattern is a valid `u64`.
    unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, std::mem::size_of_val(v)) }
}

const SPV_MASK: [(usize, &[u8]); 3] = [
    (256, include_bytes!("../shaders/stream/q_mask_n256.spv")),
    (2048, include_bytes!("../shaders/stream/q_mask_n2048.spv")),
    (4096, include_bytes!("../shaders/stream/q_mask_n4096.spv")),
];
const SPV_ROWS: [(usize, &[u8]); 3] = [
    (256, include_bytes!("../shaders/stream/q_rows_n256.spv")),
    (2048, include_bytes!("../shaders/stream/q_rows_n2048.spv")),
    (4096, include_bytes!("../shaders/stream/q_rows_n4096.spv")),
];
const SPV_SCAN_DOT: &[u8] = include_bytes!("../shaders/stream/scan_dot.spv");
const SPV_SCAN_MAD: &[u8] = include_bytes!("../shaders/stream/scan_mad.spv");

/// Largest `|a|` the digit-plane scan represents (eight balanced base-256 digits).
const SCAN_PLANES_MAX: usize = 8;

/// Ring degrees the shipped SPIR-V is specialised for (`256` is for fast tests).
pub const GPU_RING_DEGREES: [usize; 3] = [256, 2048, 4096];

fn push4(v: [u32; 4]) -> [u8; 16] {
    let mut out = [0u8; 16];
    for (i, x) in v.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&x.to_le_bytes());
    }
    out
}

/// `(w, floor(w 2^64 / q))`, the constant of a Shoup product.
fn shoup_pair(w: u64) -> [u64; 2] {
    [w, (((w as u128) << 64) / Q_STREAM as u128) as u64]
}

/// Table buffer of `ntt_q.glsl` for ring degree `n`, from the CPU transform itself: `psi` is slot 0 of `NTT(X)`,
/// so the device twiddles are the CPU's.
fn build_tab(ntt: &NttQ, n: usize) -> Vec<u64> {
    let mut x = vec![0u64; n];
    x[1] = 1;
    ntt.fwd(&mut x);
    let psi = x[0];
    let bits = n.trailing_zeros();
    let mut tab = Vec::with_capacity(2 * n + n / 2 + 2);
    for i in 0..n {
        let brv = i.reverse_bits() >> (usize::BITS - bits);
        tab.extend(shoup_pair(powq(psi, brv as u64)));
    }
    tab.extend(inv5_powers(n, n / 2).into_iter().map(|h| h as u64));
    tab.extend(shoup_pair(powq(n as u64, Q_STREAM - 2)));
    tab
}

/// Weights resident on the device: `wp[k / 4][col]` packs bytes `k % 4` of each column (little endian).
pub struct DevWeights {
    wp: GpuBuffer,
    pub k: usize,
    pub ncols: usize,
}

/// One layer on the device: the weights, the Shoup pairs of the `A`-block slots and the table buffer.
pub struct DevLayer {
    pub weights: DevWeights,
    n: usize,
    tab: GpuBuffer,
    ahat: GpuBuffer,
}

#[derive(Clone, Copy)]
struct NPipes {
    mask: PipeId,
    rows: PipeId,
}

/// Device milliseconds per kernel group (submit to fence of each dispatch; for a recorded batch, the batch's GPU
/// time), accumulated until [`GpuStream::take_phases`].
#[derive(Clone, Copy, Debug, Default)]
pub struct GpuPhaseMs {
    pub scan: f64,
    /// `q_mask.comp`: the mask spectra.
    pub mask: f64,
    /// `q_rows.comp`: the column-index transforms and the chain-input gather.
    pub rows: f64,
    /// Recorded multi-block batches (both kernels).
    pub batch: f64,
}

/// One block's device scratch: transposed mask spectra `V` and chain-input slots `O`, `n x n` words each.
struct BlockScratch {
    v: GpuBuffer,
    o: GpuBuffer,
    words: usize,
}

/// The device wrapper. Open once; layers are uploaded with [`Self::upload_layer`].
pub struct GpuStream {
    vk: VkCompute,
    has_dot: bool,
    scan_pipe: PipeId,
    pipes: HashMap<usize, NPipes>,
    scratch: Vec<BlockScratch>,
    phases: GpuPhaseMs,
    device_name: String,
    peak_scratch: u64,
}

impl GpuStream {
    /// Open a Vulkan device. `Err` (with the reason) when there is no loader or device.
    pub fn open() -> Result<Self, String> {
        let (mut vk, has_dot) = match VkCompute::open(true) {
            Ok(vk) => (vk, true),
            Err(_) => (VkCompute::open(false)?, false),
        };
        let scan_pipe = vk.add_pipeline(&spv_words(if has_dot { SPV_SCAN_DOT } else { SPV_SCAN_MAD }), 3, 16)?;
        let device_name = crate::vulkan_ffi::list_devices().ok().and_then(|d| d.first().map(|i| i.to_string())).unwrap_or_default();
        Ok(Self { vk, has_dot, scan_pipe, pipes: HashMap::new(), scratch: Vec::new(), phases: GpuPhaseMs::default(), device_name, peak_scratch: 0 })
    }

    /// Whether the scan runs through packed int8 dot products.
    pub fn has_int_dot(&self) -> bool {
        self.has_dot
    }

    pub fn device_name(&self) -> &str {
        &self.device_name
    }

    /// Phase times accumulated since the last call.
    pub fn take_phases(&mut self) -> GpuPhaseMs {
        std::mem::take(&mut self.phases)
    }

    /// Bytes of block scratch currently allocated.
    pub fn scratch_bytes(&self) -> u64 {
        self.scratch.iter().map(|s| s.v.size() + s.o.size()).sum()
    }

    /// The maximum of [`Self::scratch_bytes`] over the session.
    pub fn peak_scratch_bytes(&self) -> u64 {
        self.peak_scratch
    }

    /// Driver statistics (registers, spills, occupancy) of the kernels for ring degree `n`, when the process
    /// has `DPW_VK_PIPELINE_STATS=1`.
    pub fn kernel_stats(&mut self, n: usize) -> Result<Vec<(&'static str, Vec<(String, String)>)>, String> {
        let p = self.pipes_for(n)?;
        Ok(vec![
            ("q_mask", self.vk.pipeline_stats(p.mask)?),
            ("q_rows", self.vk.pipeline_stats(p.rows)?),
            ("scan", self.vk.pipeline_stats(self.scan_pipe)?),
        ])
    }

    fn pipes_for(&mut self, n: usize) -> Result<NPipes, String> {
        if !self.pipes.contains_key(&n) {
            let find = |t: &[(usize, &'static [u8])]| {
                t.iter().find(|(d, _)| *d == n).map(|(_, b)| *b).ok_or_else(|| format!("no shader built for ring degree {n} (have {GPU_RING_DEGREES:?})"))
            };
            let (m, r) = (find(&SPV_MASK)?, find(&SPV_ROWS)?);
            let mask = self.vk.add_pipeline(&spv_words(m), 4, 16)?;
            let rows = self.vk.add_pipeline(&spv_words(r), 3, 16)?;
            self.pipes.insert(n, NPipes { mask, rows });
        }
        Ok(self.pipes[&n])
    }

    fn upload_words(&mut self, words: &[u64]) -> Result<GpuBuffer, String> {
        let b = self.vk.alloc(8 * words.len() as u64)?;
        self.vk.upload(&b, as_bytes(words))?;
        Ok(b)
    }

    /// Upload a layer's weights (for [`Self::scan_mod_q`] and the mask kernel).
    pub fn upload_weights(&mut self, w: &IntWeight) -> Result<DevWeights, String> {
        let (k, ncols) = (w.k, w.n);
        let k4 = k.div_ceil(4);
        let mut packed = vec![0u32; k4 * ncols];
        for kk in 0..k {
            let (row, sh) = (kk / 4, 8 * (kk % 4));
            for (col, &v) in w.w[kk * ncols..(kk + 1) * ncols].iter().enumerate() {
                packed[row * ncols + col] |= (v as u8 as u32) << sh;
            }
        }
        let wp = self.vk.alloc(4 * packed.len() as u64)?;
        // SAFETY: `u32` has no padding and the device is little-endian like the host.
        self.vk.upload(&wp, unsafe { std::slice::from_raw_parts(packed.as_ptr() as *const u8, 4 * packed.len()) })?;
        Ok(DevWeights { wp, k, ncols })
    }

    /// Upload the weights of `layer`, the Shoup pairs of its `A`-block slots and the transform tables.
    pub fn upload_layer(&mut self, p: &StreamParams, seed: &Digest, layer: u64, w: &IntWeight) -> Result<DevLayer, String> {
        let n = p.n;
        self.pipes_for(n)?;
        let ntt = NttQ::for_degree(n);
        let weights = self.upload_weights(w)?;
        let tab = self.upload_words(&build_tab(&ntt, n))?;
        let mut ahat = Vec::with_capacity(2 * n * w.k.div_ceil(n));
        for b in 0..w.k.div_ceil(n) {
            let mut a = expand_a_block(seed, p, layer, b);
            ntt.fwd(&mut a);
            ahat.extend(a.into_iter().flat_map(shoup_pair));
        }
        let ahat = self.upload_words(&ahat)?;
        Ok(DevLayer { weights, n, tab, ahat })
    }

    pub fn free_layer(&mut self, l: DevLayer) {
        self.vk.free(l.tab);
        self.vk.free(l.ahat);
        self.vk.free(l.weights.wp);
    }

    /// At least `count` block scratch pairs of `n x n` words.
    fn ensure_scratch(&mut self, count: usize, n: usize) -> Result<(), String> {
        let words = n * n;
        for i in 0..count {
            if self.scratch.get(i).is_some_and(|s| s.words >= words) {
                continue;
            }
            let s = BlockScratch { v: self.vk.alloc(8 * words as u64)?, o: self.vk.alloc(8 * words as u64)?, words };
            if i < self.scratch.len() {
                let old = std::mem::replace(&mut self.scratch[i], s);
                self.vk.free(old.v);
                self.vk.free(old.o);
            } else {
                self.scratch.push(s);
            }
        }
        self.peak_scratch = self.peak_scratch.max(self.scratch_bytes());
        Ok(())
    }

    /// Release the block scratch (it is kept between calls otherwise).
    pub fn free_scratch(&mut self) {
        for s in std::mem::take(&mut self.scratch) {
            self.vk.free(s.v);
            self.vk.free(s.o);
        }
    }

    fn mask_pass(&mut self, l: &DevLayer, jb: usize, slot: usize) -> Result<f64, String> {
        let n = l.n;
        let pipe = self.pipes[&n].mask;
        let push = push4([jb as u32, l.weights.ncols as u32, l.weights.k as u32, 0]);
        let v = &self.scratch[slot].v;
        self.vk.run_rw(pipe, &[&l.tab, v, &l.weights.wp, &l.ahat], 1 << 1, &push, [n as u32, 1, 1])
    }

    fn rows_pass(&mut self, l: &DevLayer, slot: usize) -> Result<f64, String> {
        let n = l.n;
        let pipe = self.pipes[&n].rows;
        let s = &self.scratch[slot];
        self.vk.run_rw(pipe, &[&l.tab, &s.v, &s.o], 1 << 2, &push4([0; 4]), [n as u32, 1, 1])
    }

    fn download(&mut self, buf: usize, slot: usize, n: usize) -> Result<Vec<u64>, String> {
        let mut flat = vec![0u64; n * n];
        let s = &self.scratch[slot];
        self.vk.download(if buf == 0 { &s.v } else { &s.o }, as_bytes_mut(&mut flat))?;
        Ok(flat)
    }

    /// `[W^+_k^, W^-_k^]` (`k * n + r`) from the chain-input scratch of `slot`.
    fn take_chain_inputs(&mut self, slot: usize, n: usize) -> Result<[Vec<u64>; 2], String> {
        let mut plus = self.download(1, slot, n)?;
        let minus = plus.split_off(n * n / 2);
        Ok([plus, minus])
    }

    /// The slot spectra of block `jb`'s mask polynomials, one vector per column (zero past the last column): the
    /// device counterpart of `Engine::mask_spectra`.
    pub fn mask_spectra(&mut self, l: &DevLayer, jb: usize) -> Result<Vec<Vec<u64>>, String> {
        let n = l.n;
        self.ensure_scratch(1, n)?;
        let ms = self.mask_pass(l, jb, 0)?;
        self.phases.mask += ms;
        let v = self.download(0, 0, n)?;
        Ok((0..n).map(|i| (0..n).map(|r| v[r * n + i]).collect()).collect())
    }

    /// Chain-input slots `[W^+_k^, W^-_k^]` from host mask spectra `f` (one vector per column): the device
    /// counterpart of `Engine::chain_inputs_hat`.
    pub fn chain_inputs_hat(&mut self, l: &DevLayer, f: &[Vec<u64>]) -> Result<[Vec<u64>; 2], String> {
        let n = l.n;
        if f.len() != n || f.iter().any(|p| p.len() != n) {
            return Err(format!("chain_inputs_hat wants {n} spectra of {n} slots"));
        }
        self.ensure_scratch(1, n)?;
        let mut v = vec![0u64; n * n];
        for (i, fi) in f.iter().enumerate() {
            for (r, &x) in fi.iter().enumerate() {
                v[r * n + i] = x;
            }
        }
        self.vk.upload(&self.scratch[0].v, as_bytes(&v))?;
        let ms = self.rows_pass(l, 0)?;
        self.phases.rows += ms;
        self.take_chain_inputs(0, n)
    }

    /// Block `jb`'s chain-input slots from the weights alone; the mask spectra never leave the device.
    pub fn block_chain_inputs_hat(&mut self, l: &DevLayer, jb: usize) -> Result<[Vec<u64>; 2], String> {
        let n = l.n;
        self.ensure_scratch(1, n)?;
        let ms = self.mask_pass(l, jb, 0)?;
        self.phases.mask += ms;
        let ms = self.rows_pass(l, 0)?;
        self.phases.rows += ms;
        self.take_chain_inputs(0, n)
    }

    /// The chain-input slots of several blocks, recorded into one submission with a scratch pair per block, so
    /// independent blocks overlap on the device.
    pub fn blocks_chain_inputs_hat(&mut self, l: &DevLayer, jbs: &[usize]) -> Result<Vec<[Vec<u64>; 2]>, String> {
        let n = l.n;
        self.ensure_scratch(jbs.len(), n)?;
        self.vk.begin_batch()?;
        let recorded = jbs.iter().enumerate().try_for_each(|(slot, &jb)| {
            self.mask_pass(l, jb, slot)?;
            self.rows_pass(l, slot).map(|_| ())
        });
        let times = self.vk.end_batch()?;
        recorded?;
        self.phases.batch += times.gpu_ms;
        (0..jbs.len()).map(|slot| self.take_chain_inputs(slot, n)).collect()
    }

    /// `Y = B W mod q` for `rows` rows of `b` (`rows x K`, entries in `[-q/2, q/2]`), canonical residues: the
    /// device counterpart of `scan_mod_q` of the CPU path.
    pub fn scan_mod_q(&mut self, w: &DevWeights, b: &[i64], rows: usize) -> Result<Vec<u64>, String> {
        let (k, ncols) = (w.k, w.ncols);
        if b.len() != rows * k {
            return Err("scan: activation shape".into());
        }
        if (k as u64) * 128 * 127 >= 1 << 31 {
            return Err(format!("scan: K = {k} overflows the int32 plane sums"));
        }
        if b.iter().any(|&v| v.unsigned_abs() > Q_STREAM / 2) {
            return Err("scan: entry outside [-q/2, q/2]".into());
        }
        let k4 = k.div_ceil(4);
        // Balanced base-256 digit planes, packed four contraction steps to a word.
        let mut planes = 0usize;
        let mut digits: Vec<Vec<i8>> = Vec::new();
        let mut rem: Vec<i64> = b.to_vec();
        while rem.iter().any(|&v| v != 0) {
            if planes == SCAN_PLANES_MAX {
                return Err("scan: |a| needs more than eight digit planes".into());
            }
            let mut d = vec![0i8; rem.len()];
            for (x, di) in rem.iter_mut().zip(&mut d) {
                let dig = ((*x + 128) & 255) - 128;
                *di = dig as i8;
                *x = (*x - dig) >> 8;
            }
            digits.push(d);
            planes += 1;
        }
        let planes_used = planes.max(1);
        if digits.is_empty() {
            digits.push(vec![0i8; b.len()]);
        }
        let mut bp = vec![0u32; planes_used * rows * k4];
        for (u, d) in digits.iter().enumerate() {
            for r in 0..rows {
                for kk in 0..k {
                    bp[(u * rows + r) * k4 + kk / 4] |= (d[r * k + kk] as u8 as u32) << (8 * (kk % 4));
                }
            }
        }
        let bbuf = self.vk.alloc(4 * bp.len() as u64)?;
        // SAFETY: `u32` has no padding and the device is little-endian like the host.
        self.vk.upload(&bbuf, unsafe { std::slice::from_raw_parts(bp.as_ptr() as *const u8, 4 * bp.len()) })?;
        let obuf = self.vk.alloc(8 * (rows * ncols) as u64)?;
        let push = push4([rows as u32, k4 as u32, ncols as u32, planes_used as u32]);
        let groups = [ncols.div_ceil(64) as u32, rows.div_ceil(4) as u32, 1];
        let ms = self.vk.run(self.scan_pipe, &[&w.wp, &bbuf, &obuf], &push, groups)?;
        self.phases.scan += ms;
        let mut y = vec![0u64; rows * ncols];
        self.vk.download(&obuf, as_bytes_mut(&mut y))?;
        self.vk.free(bbuf);
        self.vk.free(obuf);
        Ok(y)
    }
}

/// Wall-clock milliseconds of `f`.
#[doc(hidden)]
pub fn time_ms<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let t = Instant::now();
    let v = f();
    (v, t.elapsed().as_secs_f64() * 1e3)
}

/// Options of [`bench_profile_json`].
#[doc(hidden)]
pub struct BenchOpts {
    pub k: usize,
    pub cols: usize,
    pub rows: Vec<usize>,
    pub reps: usize,
    pub hardware: String,
}

fn median(v: &mut [f64]) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

fn load_avg() -> Vec<f64> {
    std::fs::read_to_string("/proc/loadavg").map(|s| s.split_whitespace().take(3).filter_map(|x| x.parse().ok()).collect()).unwrap_or_default()
}

/// Blocks per recorded submission in the multi-block entry of [`bench_profile_json`].
const BENCH_BATCH_BLOCKS: usize = 4;

/// CPU against GPU, phase by phase, on one profile with a synthetic `K x cols` weight of entries in `[-12, 12]`
/// (`2/3` nonzero): scan, mask spectra, chain-input slots, the fused block, and [`BENCH_BATCH_BLOCKS`] blocks in one
/// submission. Every `cpu_ms` times the production slot engine (`Engine::mask_spectra` / `chain_inputs_hat`);
/// equality is element for element.
#[doc(hidden)]
pub fn bench_profile_json(profile: crate::stream_reinspire::StreamReinsPireProfile, o: &BenchOpts) -> Result<String, String> {
    use crate::stream_reinspire::{scan_mod_q, Engine};
    use hfhss_benches::SplitMix64;
    let p = profile.params();
    let n = p.n;
    let mut g = GpuStream::open()?;
    let mut rng = SplitMix64::new(0xB0A5 ^ n as u64);
    let cols = o.cols.max(BENCH_BATCH_BLOCKS * n);
    let w: Vec<i8> = (0..o.k * cols).map(|_| if rng.next_u64() % 3 == 0 { 0 } else { ((rng.next_u64() % 25) as i64 - 12) as i8 }).collect();
    let w = IntWeight::from_integers(o.k, cols, w).ok_or("weight shape")?;
    let seed = [9u8; 32];
    let (eng, eng_ms) = time_ms(|| Engine::new(&p, &seed, 5, &w));
    let (layer, upload_ms) = time_ms(|| g.upload_layer(&p, &seed, 5, &w));
    let layer = layer?;
    let load_before = load_avg();
    let reps = o.reps.max(1);
    let mut out = serde_json::Map::new();
    out.insert("profile".into(), profile.name().into());
    out.insert("ring_degree".into(), n.into());
    out.insert("k".into(), o.k.into());
    out.insert("columns".into(), cols.into());
    out.insert("hardware".into(), o.hardware.clone().into());
    out.insert("gpu_int8_dot_product".into(), g.has_int_dot().into());
    out.insert("cpu_threads".into(), crate::par::num_threads().into());
    out.insert("gpu_reps_median_of".into(), reps.into());
    out.insert("cpu_engine_setup_ms".into(), eng_ms.into());
    out.insert("gpu_layer_upload_ms".into(), upload_ms.into());

    // scan
    let dw = &layer.weights;
    let half = (Q_STREAM / 2) as i64;
    let mut scans = Vec::new();
    for &rows in &o.rows {
        let b: Vec<i64> = (0..rows * o.k).map(|_| (rng.next_u64() % (2 * half as u64 + 1)) as i64 - half).collect();
        let (cpu, cpu_ms) = time_ms(|| scan_mod_q(&b, &w, rows));
        let (mut wall, mut kern) = (Vec::new(), Vec::new());
        let mut equal = true;
        for _ in 0..reps {
            g.take_phases();
            let (gpu, ms) = time_ms(|| g.scan_mod_q(dw, &b, rows));
            equal &= gpu? == cpu;
            wall.push(ms);
            kern.push(g.take_phases().scan);
        }
        scans.push(serde_json::json!({
            "rows": rows, "cpu_ms": cpu_ms, "gpu_wall_ms": median(&mut wall), "gpu_kernel_ms": median(&mut kern), "equal": equal,
        }));
    }
    out.insert("scan".into(), scans.into());

    // block engine, block 0; CPU timings are medians over the same reps
    let jb = 0usize;
    let (mut mc, mut cc, mut fc) = (Vec::new(), Vec::new(), Vec::new());
    let (mut cpu_f, mut cpu_hat) = (Vec::new(), [Vec::new(), Vec::new()]);
    for _ in 0..reps {
        let (f, ms) = time_ms(|| eng.mask_spectra(jb));
        mc.push(ms);
        let (h, ms2) = time_ms(|| eng.chain_inputs_hat(&f));
        cc.push(ms2);
        fc.push(ms + ms2);
        (cpu_f, cpu_hat) = (f, h);
    }
    let (mut mw, mut mk, mut eq_mask) = (Vec::new(), Vec::new(), true);
    for _ in 0..reps {
        g.take_phases();
        let (f, ms) = time_ms(|| g.mask_spectra(&layer, jb));
        eq_mask &= f? == cpu_f;
        mw.push(ms);
        mk.push(g.take_phases().mask);
    }
    let (mut cw, mut ck, mut eq_chain) = (Vec::new(), Vec::new(), true);
    for _ in 0..reps {
        g.take_phases();
        let (r, ms) = time_ms(|| g.chain_inputs_hat(&layer, &cpu_f));
        eq_chain &= r? == cpu_hat;
        cw.push(ms);
        ck.push(g.take_phases().rows);
    }
    let (mut fw, mut fk, mut eq_fused, mut last) = (Vec::new(), Vec::new(), true, GpuPhaseMs::default());
    for _ in 0..reps {
        g.take_phases();
        let (r, ms) = time_ms(|| g.block_chain_inputs_hat(&layer, jb));
        eq_fused &= r? == cpu_hat;
        fw.push(ms);
        last = g.take_phases();
        fk.push(last.mask + last.rows);
    }
    // several blocks: one recorded submission on the device against the CPU engine block after block
    let jbs: Vec<usize> = (0..BENCH_BATCH_BLOCKS).collect();
    let (cpu_many, cpu_many_ms) = time_ms(|| jbs.iter().map(|&jb| eng.chain_inputs_hat(&eng.mask_spectra(jb))).collect::<Vec<_>>());
    let (mut bw, mut bk, mut eq_batch) = (Vec::new(), Vec::new(), true);
    for _ in 0..reps {
        g.take_phases();
        let (r, ms) = time_ms(|| g.blocks_chain_inputs_hat(&layer, &jbs));
        eq_batch &= r? == cpu_many;
        bw.push(ms);
        bk.push(g.take_phases().batch);
    }
    out.insert("mask_spectra".into(), serde_json::json!({"cpu_ms": median(&mut mc), "gpu_wall_ms": median(&mut mw), "gpu_kernel_ms": median(&mut mk), "equal": eq_mask}));
    out.insert("chain_inputs_hat".into(), serde_json::json!({"cpu_ms": median(&mut cc), "gpu_wall_ms": median(&mut cw), "gpu_kernel_ms": median(&mut ck), "equal": eq_chain}));
    out.insert(
        "block_chain_inputs_fused".into(),
        serde_json::json!({
            "cpu_ms": median(&mut fc), "gpu_wall_ms": median(&mut fw), "gpu_kernel_ms": median(&mut fk), "equal": eq_fused,
            "gpu_kernel_ms_breakdown_last_rep": {"mask_spectra": last.mask, "column_ntt_and_gather": last.rows},
        }),
    );
    out.insert(
        "blocks_chain_inputs_batched".into(),
        serde_json::json!({
            "blocks": BENCH_BATCH_BLOCKS, "cpu_ms": cpu_many_ms, "gpu_wall_ms": median(&mut bw), "gpu_kernel_ms": median(&mut bk), "equal": eq_batch,
        }),
    );
    let words = (n * n * 8) as u64;
    out.insert(
        "scratch_bytes".into(),
        serde_json::json!({
            "gpu_block_resident": 2 * words,
            "gpu_peak_allocated_all_entry_points": g.peak_scratch_bytes(),
            "cpu_block_scratch_bytes": p.block_scratch_bytes(),
        }),
    );
    out.insert("load_average_before_cpu_timings".into(), load_before.into());
    out.insert("load_average_after".into(), load_avg().into());
    if let Ok(stats) = g.kernel_stats(n) {
        out.insert("kernel_stats".into(), stats.into_iter().map(|(k, v)| (k.to_string(), serde_json::Value::from(v.into_iter().map(|(a, b)| format!("{a}: {b}")).collect::<Vec<_>>()))).collect::<serde_json::Map<_, _>>().into());
    }
    g.free_layer(layer);
    g.free_scratch();
    serde_json::to_string_pretty(&serde_json::Value::Object(out)).map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bonsai_ternary_pouw::IntWeight;
    use crate::stream_reinspire::{scan_mod_q, Engine, StreamParams, StreamReinsPireProfile};
    use hfhss_benches::SplitMix64;

    const CRS: [u8; 32] = [9u8; 32];

    fn open_or_skip(test: &str) -> Option<GpuStream> {
        match GpuStream::open() {
            Ok(g) => Some(g),
            Err(e) => {
                eprintln!("SKIP {test}: no Vulkan compute device ({e})");
                None
            }
        }
    }

    /// Ternary-ish weight with entries in `[-wmax, wmax]`, mostly zero.
    fn weight(k: usize, n: usize, wmax: i64, rng: &mut SplitMix64) -> IntWeight {
        let w: Vec<i8> = (0..k * n)
            .map(|_| {
                if rng.next_u64() % 3 == 0 {
                    0
                } else {
                    ((rng.next_u64() % (2 * wmax as u64 + 1)) as i64 - wmax) as i8
                }
            })
            .collect();
        IntWeight::from_integers(k, n, w).expect("weight shape")
    }

    /// Every device entry point against the CPU slot engine, element for element, on the blocks `jbs`.
    fn check_block_engine(p: StreamParams, k: usize, cols: usize, wmax: i64, jbs: &[usize], test: &str) {
        let Some(mut g) = open_or_skip(test) else { return };
        let mut rng = SplitMix64::new(0x57AE ^ p.n as u64);
        let w = weight(k, cols, wmax, &mut rng);
        let eng = Engine::new(&p, &CRS, 5, &w);
        let layer = g.upload_layer(&p, &CRS, 5, &w).expect("upload");
        let mut cpu = Vec::new();
        for &jb in jbs {
            let cpu_f = eng.mask_spectra(jb);
            assert!(g.mask_spectra(&layer, jb).expect("gpu mask_spectra") == cpu_f, "mask spectra differ (n = {}, block {jb})", p.n);
            let cpu_hat = eng.chain_inputs_hat(&cpu_f);
            assert!(g.chain_inputs_hat(&layer, &cpu_f).expect("gpu chain_inputs_hat") == cpu_hat, "chain inputs differ (n = {}, block {jb})", p.n);
            assert!(g.block_chain_inputs_hat(&layer, jb).expect("fused block") == cpu_hat, "fused block differs (n = {}, block {jb})", p.n);
            cpu.push(cpu_hat);
        }
        assert!(g.blocks_chain_inputs_hat(&layer, jbs).expect("batched blocks") == cpu, "batched blocks differ (n = {})", p.n);
        g.free_layer(layer);
    }

    #[test]
    fn gpu_block_engine_matches_cpu_small_ring() {
        // 600 columns over a 256-ring: three blocks, the last ragged; K not a multiple of n; full int8 range.
        let p = StreamParams::insecure_test(256);
        check_block_engine(p, 700, 600, 127, &[0, 1, 2], "small ring");
    }

    #[test]
    fn gpu_block_engine_matches_cpu_everyday80() {
        let p = StreamReinsPireProfile::Everyday80.params();
        check_block_engine(p, 5120, 300, 12, &[0], "Everyday80");
    }

    #[test]
    fn gpu_block_engine_matches_cpu_standard128() {
        let p = StreamReinsPireProfile::Standard128.params();
        check_block_engine(p, 5120, 300, 12, &[0], "Standard128");
    }

    #[test]
    fn gpu_scan_matches_cpu_scan_mod_q() {
        let Some(mut g) = open_or_skip("scan") else { return };
        let mut rng = SplitMix64::new(0x5CA7);
        let half = Q_STREAM / 2;
        for (k, cols, rows, wmax) in [(5120usize, 333usize, 3usize, 12i64), (130, 70, 5, 127), (4, 1, 1, 1)] {
            let w = weight(k, cols, wmax, &mut rng);
            let dw = g.upload_weights(&w).expect("upload");
            let mut b: Vec<i64> = (0..rows * k).map(|_| (rng.next_u64() % (2 * half + 1)) as i64 - half as i64).collect();
            b[0] = half as i64;
            let last = b.len() - 1;
            b[last] = -(half as i64);
            let cpu = scan_mod_q(&b, &w, rows);
            let gpu = g.scan_mod_q(&dw, &b, rows).expect("gpu scan");
            assert!(gpu == cpu, "scan differs (k={k}, cols={cols}, rows={rows}, dot={})", g.has_int_dot());
            // Small activations: fewer digit planes.
            let small: Vec<i64> = (0..rows * k).map(|_| (rng.next_u64() % 2001) as i64 - 1000).collect();
            assert!(g.scan_mod_q(&dw, &small, rows).expect("gpu scan") == scan_mod_q(&small, &w, rows), "small-activation scan differs");
            g.vk.free(dw.wp);
        }
    }
}
