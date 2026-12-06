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
use crate::par::par_map;
use crate::stream_reinspire::{
    advise_hugepages, expand_a_block, inv5_powers, powq, KskUpload, NttQ, PrestagedMask, StreamError, StreamMaskPublic, StreamParams,
    StreamServerLayer, Q_STREAM,
};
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
const SPV_TRANSPOSE: &[u8] = include_bytes!("../shaders/stream/q_transpose.spv");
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

/// One layer on the device: the weights (row-major for `scan`, column-major for `q_mask`), the Shoup pairs of
/// its `A`-block slots, and the transform table buffer.
pub struct DevLayer {
    pub weights: DevWeights,
    wp_col: GpuBuffer,
    k4n: usize,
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
    transpose_pipe: PipeId,
    pipes: HashMap<usize, NPipes>,
    scratch: Vec<BlockScratch>,
    scan_b: Option<GpuBuffer>,
    scan_out: Option<GpuBuffer>,
    phases: GpuPhaseMs,
    device_name: String,
    peak_scratch: u64,
}

impl Drop for GpuStream {
    fn drop(&mut self) {
        self.free_scratch();
        if let Some(b) = self.scan_b.take() {
            self.vk.free(b);
        }
        if let Some(b) = self.scan_out.take() {
            self.vk.free(b);
        }
    }
}

struct PipeErr(String);
impl From<StreamError> for PipeErr {
    fn from(e: StreamError) -> Self {
        Self(format!("{e:?}"))
    }
}
impl From<String> for PipeErr {
    fn from(s: String) -> Self {
        Self(s)
    }
}

fn pack_weights_row_major(w: &IntWeight) -> (Vec<u32>, usize) {
    let (k, ncols) = (w.k, w.n);
    let k4 = k.div_ceil(4);
    let mut packed = Vec::<u32>::with_capacity(k4 * ncols);
    // SAFETY: every thread writes its disjoint row range of `packed` completely before `set_len`.
    let threads = crate::par::num_threads().min(k4.max(1));
    let rows_per = k4.div_ceil(threads);
    unsafe {
        packed.set_len(k4 * ncols);
    }
    std::thread::scope(|s| {
        for (tid, dst_chunk) in packed.chunks_mut(rows_per * ncols).enumerate() {
            let r0 = tid * rows_per;
            let r_cnt = dst_chunk.len() / ncols;
            s.spawn(move || {
                for dr in 0..r_cnt {
                    let row = r0 + dr;
                    let kk0 = row * 4;
                    let out = &mut dst_chunk[dr * ncols..(dr + 1) * ncols];
                    let s0 = &w.w[kk0 * ncols..(kk0 + 1) * ncols];
                    if kk0 + 3 < k {
                        let s1 = &w.w[(kk0 + 1) * ncols..(kk0 + 2) * ncols];
                        let s2 = &w.w[(kk0 + 2) * ncols..(kk0 + 3) * ncols];
                        let s3 = &w.w[(kk0 + 3) * ncols..(kk0 + 4) * ncols];
                        for c in 0..ncols {
                            out[c] = (s0[c] as u8 as u32)
                                | ((s1[c] as u8 as u32) << 8)
                                | ((s2[c] as u8 as u32) << 16)
                                | ((s3[c] as u8 as u32) << 24);
                        }
                    } else {
                        for c in 0..ncols {
                            let mut v = s0[c] as u8 as u32;
                            if kk0 + 1 < k {
                                v |= (w.w[(kk0 + 1) * ncols + c] as u8 as u32) << 8;
                            }
                            if kk0 + 2 < k {
                                v |= (w.w[(kk0 + 2) * ncols + c] as u8 as u32) << 16;
                            }
                            out[c] = v;
                        }
                    }
                }
            });
        }
    });
    (packed, k4)
}

fn pack_weights_col_major(w: &IntWeight) -> (Vec<u32>, usize) {
    let (k, ncols) = (w.k, w.n);
    let k4n = k.div_ceil(4);
    let mut packed = Vec::<u32>::with_capacity(ncols * k4n);
    // SAFETY: every thread writes its disjoint column range of `packed` completely before returning.
    unsafe {
        packed.set_len(ncols * k4n);
    }
    const TILE: usize = 32;
    let threads = crate::par::num_threads().min(ncols.div_ceil(TILE).max(1));
    let cols_per = (ncols.div_ceil(threads).div_ceil(TILE)) * TILE;
    std::thread::scope(|s| {
        for (tid, dst_chunk) in packed.chunks_mut(cols_per * k4n).enumerate() {
            let c_start = tid * cols_per;
            let c_cnt = dst_chunk.len() / k4n;
            s.spawn(move || {
                let mut tmp = [0u32; TILE];
                for ct in (0..c_cnt).step_by(TILE) {
                    let cols = TILE.min(c_cnt - ct);
                    let c0 = c_start + ct;
                    for row4 in 0..k4n {
                        let kk0 = row4 * 4;
                        let s0 = &w.w[kk0 * ncols + c0..kk0 * ncols + c0 + cols];
                        if kk0 + 3 < k {
                            let s1 = &w.w[(kk0 + 1) * ncols + c0..(kk0 + 1) * ncols + c0 + cols];
                            let s2 = &w.w[(kk0 + 2) * ncols + c0..(kk0 + 2) * ncols + c0 + cols];
                            let s3 = &w.w[(kk0 + 3) * ncols + c0..(kk0 + 3) * ncols + c0 + cols];
                            for i in 0..cols {
                                tmp[i] = (s0[i] as u8 as u32)
                                    | ((s1[i] as u8 as u32) << 8)
                                    | ((s2[i] as u8 as u32) << 16)
                                    | ((s3[i] as u8 as u32) << 24);
                            }
                        } else {
                            for i in 0..cols {
                                let mut v = s0[i] as u8 as u32;
                                if kk0 + 1 < k {
                                    v |= (w.w[(kk0 + 1) * ncols + c0 + i] as u8 as u32) << 8;
                                }
                                if kk0 + 2 < k {
                                    v |= (w.w[(kk0 + 2) * ncols + c0 + i] as u8 as u32) << 16;
                                }
                                tmp[i] = v;
                            }
                        }
                        for i in 0..cols {
                            dst_chunk[(ct + i) * k4n + row4] = tmp[i];
                        }
                    }
                }
            });
        }
    });
    (packed, k4n)
}

impl GpuStream {
    /// Open a Vulkan device. `Err` (with the reason) when there is no loader or device.
    pub fn open() -> Result<Self, String> {
        let (mut vk, has_dot) = match VkCompute::open(true) {
            Ok(vk) => (vk, true),
            Err(_) => (VkCompute::open(false)?, false),
        };
        let scan_pipe = vk.add_pipeline(&spv_words(if has_dot { SPV_SCAN_DOT } else { SPV_SCAN_MAD }), 3, 16)?;
        let transpose_pipe = vk.add_pipeline(&spv_words(SPV_TRANSPOSE), 2, 16)?;
        let device_name = crate::vulkan_ffi::list_devices().ok().and_then(|d| d.first().map(|i| i.to_string())).unwrap_or_default();
        Ok(Self {
            vk,
            has_dot,
            scan_pipe,
            transpose_pipe,
            pipes: HashMap::new(),
            scratch: Vec::new(),
            scan_b: None,
            scan_out: None,
            phases: GpuPhaseMs::default(),
            device_name,
            peak_scratch: 0,
        })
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
            ("q_transpose", self.vk.pipeline_stats(self.transpose_pipe)?),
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

    /// Upload a layer's weights (row-major packed for [`Self::scan_mod_q`]).
    pub fn upload_weights(&mut self, w: &IntWeight) -> Result<DevWeights, String> {
        let (packed, _) = pack_weights_row_major(w);
        let wp = self.vk.alloc(4 * packed.len() as u64)?;
        // SAFETY: `u32` has no padding and the device is little-endian like the host.
        self.vk.upload(&wp, unsafe { std::slice::from_raw_parts(packed.as_ptr() as *const u8, 4 * packed.len()) })?;
        Ok(DevWeights { wp, k: w.k, ncols: w.n })
    }

    /// Upload the weights of `layer` (row-major for `scan` and column-major for `q_mask`), the Shoup pairs of its
    /// `A`-block slots, and the transform tables.
    pub fn upload_layer(&mut self, p: &StreamParams, seed: &Digest, layer: u64, w: &IntWeight) -> Result<DevLayer, String> {
        let n = p.n;
        self.pipes_for(n)?;
        let ntt = NttQ::for_degree(n);
        let weights = self.upload_weights(w)?;
        let (packed_col, k4n) = pack_weights_col_major(w);
        let wp_col = self.vk.alloc(4 * packed_col.len() as u64)?;
        // SAFETY: `u32` has no padding and the device is little-endian like the host.
        self.vk.upload(&wp_col, unsafe { std::slice::from_raw_parts(packed_col.as_ptr() as *const u8, 4 * packed_col.len()) })?;
        let tab = self.upload_words(&build_tab(&ntt, n))?;
        let nb = w.k.div_ceil(n);
        let a_blocks: Vec<Vec<u64>> = par_map(nb, |b| {
            let mut a = expand_a_block(seed, p, layer, b);
            ntt.fwd(&mut a);
            let mut pairs = Vec::with_capacity(2 * n);
            for x in a {
                pairs.extend(shoup_pair(x));
            }
            pairs
        });
        let mut ahat = Vec::with_capacity(2 * n * nb);
        for blk in a_blocks {
            ahat.extend_from_slice(&blk);
        }
        let ahat = self.upload_words(&ahat)?;
        Ok(DevLayer { weights, wp_col, k4n, n, tab, ahat })
    }

    pub fn free_layer(&mut self, l: DevLayer) {
        self.vk.free(l.tab);
        self.vk.free(l.ahat);
        self.vk.free(l.wp_col);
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

    fn ensure_scan_bufs(&mut self, b_bytes: u64, o_bytes: u64) -> Result<(), String> {
        let b_need = b_bytes.max(4);
        if !self.scan_b.as_ref().is_some_and(|b| b.size() >= b_need) {
            let new_b = self.vk.alloc(b_need)?;
            if let Some(old) = self.scan_b.replace(new_b) {
                self.vk.free(old);
            }
        }
        let o_need = o_bytes.max(8);
        if !self.scan_out.as_ref().is_some_and(|b| b.size() >= o_need) {
            let new_o = self.vk.alloc(o_need)?;
            if let Some(old) = self.scan_out.replace(new_o) {
                self.vk.free(old);
            }
        }
        Ok(())
    }

    fn mask_pass(&mut self, l: &DevLayer, jb: usize, slot: usize) -> Result<f64, String> {
        let n = l.n;
        let pipe = self.pipes[&n].mask;
        let push = push4([jb as u32, l.weights.ncols as u32, l.weights.k as u32, l.k4n as u32]);
        let o = &self.scratch[slot].o;
        self.vk.run_rw(pipe, &[&l.tab, o, &l.wp_col, &l.ahat], 1 << 1, &push, [n as u32, 1, 1])
    }

    fn transpose_o_to_v(&mut self, slot: usize, n: usize, mode: u32) -> Result<f64, String> {
        debug_assert_eq!(n % 16, 0);
        let tiles = (n / 16) as u32;
        let s = &self.scratch[slot];
        self.vk.run_rw(self.transpose_pipe, &[&s.o, &s.v], 1 << 1, &push4([n as u32, mode, 0, 0]), [tiles, tiles, 1])
    }

    fn rows_pass(&mut self, l: &DevLayer, slot: usize) -> Result<f64, String> {
        let n = l.n;
        let pipe = self.pipes[&n].rows;
        let s = &self.scratch[slot];
        self.vk.run_rw(pipe, &[&l.tab, &s.v, &s.o], 1 << 2, &push4([0; 4]), [n as u32, 1, 1])
    }

    fn download(&mut self, buf: usize, slot: usize, n: usize) -> Result<Vec<u64>, String> {
        let len = n * n;
        let mut flat = Vec::<u64>::with_capacity(len);
        advise_hugepages(flat.as_mut_ptr() as *mut u8, 8 * len);
        let s = &self.scratch[slot];
        let src = if buf == 0 { &s.v } else { &s.o };
        // SAFETY: `download` writes every byte of `0..8 * len` before returning `Ok(())`; `u64` has no invalid
        // bit patterns, and we only `set_len(len)` on `Ok(())`.
        unsafe {
            let bytes = std::slice::from_raw_parts_mut(flat.as_mut_ptr() as *mut u8, 8 * len);
            self.vk.download(src, bytes)?;
            flat.set_len(len);
        }
        Ok(flat)
    }

    /// `[W^+_k^, W^-_k^]` (`k * n + r`) from the chain-input scratch `v` of `slot`.
    fn take_chain_inputs(&mut self, slot: usize, n: usize) -> Result<[Vec<u64>; 2], String> {
        let mut plus = self.download(0, slot, n)?;
        let half = n * n / 2;
        let mut minus = Vec::<u64>::with_capacity(half);
        advise_hugepages(minus.as_mut_ptr() as *mut u8, 8 * half);
        // SAFETY: `plus.len() == 2 * half`; copies `half` elements into `minus` before `set_len(half)`.
        unsafe {
            std::ptr::copy_nonoverlapping(plus.as_ptr().add(half), minus.as_mut_ptr(), half);
            minus.set_len(half);
        }
        plus.truncate(half);
        Ok([plus, minus])
    }

    /// The slot spectra of block `jb`'s mask polynomials, one vector per column (zero past the last column): the
    /// device counterpart of `Engine::mask_spectra`.
    pub fn mask_spectra(&mut self, l: &DevLayer, jb: usize) -> Result<Vec<Vec<u64>>, String> {
        let n = l.n;
        self.ensure_scratch(1, n)?;
        let ms = self.mask_pass(l, jb, 0)?;
        self.phases.mask += ms;
        let o = self.download(1, 0, n)?;
        Ok(o.chunks_exact(n).map(|row| row.to_vec()).collect())
    }

    /// Chain-input slots `[W^+_k^, W^-_k^]` from host mask spectra `f` (one vector per column): the device
    /// counterpart of `Engine::chain_inputs_hat`.
    pub fn chain_inputs_hat(&mut self, l: &DevLayer, f: &[Vec<u64>]) -> Result<[Vec<u64>; 2], String> {
        let n = l.n;
        if f.len() != n || f.iter().any(|p| p.len() != n) {
            return Err(format!("chain_inputs_hat wants {n} spectra of {n} slots"));
        }
        self.ensure_scratch(1, n)?;
        let mut flat = Vec::with_capacity(n * n);
        for fi in f {
            flat.extend_from_slice(fi);
        }
        self.vk.upload(&self.scratch[0].o, as_bytes(&flat))?;
        self.vk.begin_batch()?;
        let recorded = (|| -> Result<(), String> {
            self.transpose_o_to_v(0, n, 0)?;
            self.rows_pass(l, 0)?;
            self.transpose_o_to_v(0, n, 1)?;
            Ok(())
        })();
        let times = self.vk.end_batch()?;
        recorded?;
        self.phases.rows += times.gpu_ms;
        self.take_chain_inputs(0, n)
    }

    /// Block `jb`'s chain-input slots from the weights alone; the mask spectra never leave the device.
    pub fn block_chain_inputs_hat(&mut self, l: &DevLayer, jb: usize) -> Result<[Vec<u64>; 2], String> {
        let n = l.n;
        self.ensure_scratch(1, n)?;
        self.vk.begin_batch()?;
        let rec_mask = (|| -> Result<(), String> {
            self.mask_pass(l, jb, 0)?;
            self.transpose_o_to_v(0, n, 0)?;
            Ok(())
        })();
        let t_mask = self.vk.end_batch()?;
        rec_mask?;
        self.phases.mask += t_mask.gpu_ms;

        self.vk.begin_batch()?;
        let rec_rows = (|| -> Result<(), String> {
            self.rows_pass(l, 0)?;
            self.transpose_o_to_v(0, n, 1)?;
            Ok(())
        })();
        let t_rows = self.vk.end_batch()?;
        rec_rows?;
        self.phases.rows += t_rows.gpu_ms;
        self.take_chain_inputs(0, n)
    }

    /// The chain-input slots of several `(layer_idx, jb)` units across one or more uploaded layers, recorded into
    /// one submission grouped by stage (`q_mask` -> `q_transpose(0)` -> `q_rows` -> `q_transpose(1)`) so all
    /// independent blocks overlap across compute units with only three compute barriers total.
    pub fn blocks_chain_inputs_hat_multi(&mut self, layers: &[&DevLayer], units: &[(usize, usize)]) -> Result<Vec<[Vec<u64>; 2]>, String> {
        let Some(&(first_li, _)) = units.first() else { return Ok(Vec::new()) };
        let n = layers.get(first_li).ok_or("layer index out of range")?.n;
        for &(li, _) in units {
            if layers.get(li).ok_or("layer index out of range")?.n != n {
                return Err("all layers in a multi-layer batch must share ring degree n".into());
            }
        }
        self.ensure_scratch(units.len(), n)?;
        self.vk.begin_batch()?;
        let recorded = (|| -> Result<(), String> {
            for (slot, &(li, jb)) in units.iter().enumerate() {
                self.mask_pass(layers[li], jb, slot)?;
            }
            for slot in 0..units.len() {
                self.transpose_o_to_v(slot, n, 0)?;
            }
            for (slot, &(li, _)) in units.iter().enumerate() {
                self.rows_pass(layers[li], slot)?;
            }
            for slot in 0..units.len() {
                self.transpose_o_to_v(slot, n, 1)?;
            }
            Ok(())
        })();
        let times = self.vk.end_batch()?;
        recorded?;
        self.phases.batch += times.gpu_ms;
        (0..units.len()).map(|slot| self.take_chain_inputs(slot, n)).collect()
    }

    /// The chain-input slots of several blocks of one layer, recorded into one submission with a scratch pair per
    /// block, so independent blocks overlap on the device.
    pub fn blocks_chain_inputs_hat(&mut self, l: &DevLayer, jbs: &[usize]) -> Result<Vec<[Vec<u64>; 2]>, String> {
        let units: Vec<(usize, usize)> = jbs.iter().map(|&jb| (0, jb)).collect();
        self.blocks_chain_inputs_hat_multi(&[l], &units)
    }

    /// GPU-pipelined [`StreamServerLayer::setup_layers`] over pre-uploaded layers: the GPU produces batch `k + 1`'s
    /// chain-input slots on the caller thread while the CPU runs the Horner chains of batch `k` in parallel.
    pub fn setup_layers_uploaded(
        &mut self,
        params: &StreamParams,
        seed: &Digest,
        layers: &[(u64, &IntWeight, &DevLayer)],
        max_rows: usize,
    ) -> Result<Vec<(StreamServerLayer, StreamMaskPublic)>, String> {
        let cpu_layers: Vec<(u64, &IntWeight)> = layers.iter().map(|&(id, w, _)| (id, w)).collect();
        let dev_layers: Vec<&DevLayer> = layers.iter().map(|&(_, _, d)| d).collect();
        let max_batch = 4;
        StreamServerLayer::setup_layers_pipelined(params, seed, &cpu_layers, max_rows, max_batch, |units| {
            self.blocks_chain_inputs_hat_multi(&dev_layers, units).map_err(PipeErr)
        })
        .map_err(|e| e.0)
    }

    /// GPU-pipelined [`StreamServerLayer::setup_layers`], uploading and releasing temporary device layers.
    pub fn setup_layers(
        &mut self,
        params: &StreamParams,
        seed: &Digest,
        layers: &[(u64, &IntWeight)],
        max_rows: usize,
    ) -> Result<Vec<(StreamServerLayer, StreamMaskPublic)>, String> {
        let mut uploaded = Vec::with_capacity(layers.len());
        for &(id, w) in layers {
            match self.upload_layer(params, seed, id, w) {
                Ok(d) => uploaded.push(d),
                Err(e) => {
                    for d in uploaded {
                        self.free_layer(d);
                    }
                    return Err(e);
                }
            }
        }
        let spec: Vec<(u64, &IntWeight, &DevLayer)> =
            layers.iter().zip(&uploaded).map(|(&(id, w), d)| (id, w, d)).collect();
        let res = self.setup_layers_uploaded(params, seed, &spec, max_rows);
        for d in uploaded {
            self.free_layer(d);
        }
        res
    }

    /// GPU-pipelined [`StreamServerLayer::prestage_masks`] over pre-uploaded layers: overlaps device block-input
    /// batches with CPU Horner chains and row packing.
    pub fn prestage_masks_uploaded(
        &mut self,
        layers: &[(&StreamServerLayer, &IntWeight, &DevLayer)],
        upload: &[KskUpload],
    ) -> Result<Vec<PrestagedMask>, String> {
        let Some(&(first, _, _)) = layers.first() else { return Ok(Vec::new()) };
        let cpu_layers: Vec<(&StreamServerLayer, &IntWeight)> = layers.iter().map(|&(l, w, _)| (l, w)).collect();
        let dev_layers: Vec<&DevLayer> = layers.iter().map(|&(_, _, d)| d).collect();
        let max_batch = if first.public.params.n >= 4096 { 1 } else { 2 };
        StreamServerLayer::prestage_masks_pipelined(&cpu_layers, upload, max_batch, |units| {
            self.blocks_chain_inputs_hat_multi(&dev_layers, units).map_err(PipeErr)
        })
        .map_err(|e| e.0)
    }

    /// GPU-pipelined [`StreamServerLayer::prestage_masks`], uploading and releasing temporary device layers.
    pub fn prestage_masks(
        &mut self,
        layers: &[(&StreamServerLayer, &IntWeight)],
        upload: &[KskUpload],
    ) -> Result<Vec<PrestagedMask>, String> {
        let mut uploaded = Vec::with_capacity(layers.len());
        for &(l, w) in layers {
            let pub_l = &l.public;
            match self.upload_layer(&pub_l.params, &pub_l.seed, pub_l.layer, w) {
                Ok(d) => uploaded.push(d),
                Err(e) => {
                    for d in uploaded {
                        self.free_layer(d);
                    }
                    return Err(e);
                }
            }
        }
        let spec: Vec<(&StreamServerLayer, &IntWeight, &DevLayer)> =
            layers.iter().zip(&uploaded).map(|(&(l, w), d)| (l, w, d)).collect();
        let res = self.prestage_masks_uploaded(&spec, upload);
        for d in uploaded {
            self.free_layer(d);
        }
        res
    }

    /// GPU-pipelined single-layer prestage over a pre-uploaded [`DevLayer`].
    pub fn prestage_mask(
        &mut self,
        layer: &StreamServerLayer,
        w: &IntWeight,
        dev: &DevLayer,
        upload: &[KskUpload],
    ) -> Result<PrestagedMask, String> {
        Ok(self.prestage_masks_uploaded(&[(layer, w, dev)], upload)?.pop().expect("one layer"))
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
        let half_q = Q_STREAM / 2;
        let (mut min_v, mut max_v) = (0i64, 0i64);
        for &v in b {
            if v.unsigned_abs() > half_q {
                return Err("scan: entry outside [-q/2, q/2]".into());
            }
            if v < min_v {
                min_v = v;
            }
            if v > max_v {
                max_v = v;
            }
        }
        // `step(x) = (x - (((x + 128) & 255) - 128)) >> 8` is monotonically non-decreasing in `x`, so all entries
        // reach zero once both `min_v` and `max_v` reach zero.
        let mut planes = 0usize;
        let (mut lo, mut hi) = (min_v, max_v);
        while lo != 0 || hi != 0 {
            if planes == SCAN_PLANES_MAX {
                return Err("scan: |a| needs more than eight digit planes".into());
            }
            let d_lo = ((lo.wrapping_add(128)) & 255) - 128;
            let d_hi = ((hi.wrapping_add(128)) & 255) - 128;
            lo = (lo - d_lo) >> 8;
            hi = (hi - d_hi) >> 8;
            planes += 1;
        }
        let planes_used = planes.max(1);
        let k4 = k.div_ceil(4);
        let plane_stride = rows * k4;
        let mut bp = vec![0u32; planes_used * plane_stride];
        for r in 0..rows {
            let row_in = &b[r * k..(r + 1) * k];
            let row_out_base = r * k4;
            for kk4 in 0..k4 {
                let base = kk4 * 4;
                let mut x0 = row_in[base];
                let mut x1 = if base + 1 < k { row_in[base + 1] } else { 0 };
                let mut x2 = if base + 2 < k { row_in[base + 2] } else { 0 };
                let mut x3 = if base + 3 < k { row_in[base + 3] } else { 0 };
                for u in 0..planes_used {
                    let d0 = ((x0.wrapping_add(128)) & 255) - 128;
                    let d1 = ((x1.wrapping_add(128)) & 255) - 128;
                    let d2 = ((x2.wrapping_add(128)) & 255) - 128;
                    let d3 = ((x3.wrapping_add(128)) & 255) - 128;
                    x0 = (x0 - d0) >> 8;
                    x1 = (x1 - d1) >> 8;
                    x2 = (x2 - d2) >> 8;
                    x3 = (x3 - d3) >> 8;
                    bp[u * plane_stride + row_out_base + kk4] = (d0 as i8 as u8 as u32)
                        | ((d1 as i8 as u8 as u32) << 8)
                        | ((d2 as i8 as u8 as u32) << 16)
                        | ((d3 as i8 as u8 as u32) << 24);
                }
            }
        }
        let b_bytes = 4 * bp.len() as u64;
        let o_bytes = 8 * (rows * ncols) as u64;
        self.ensure_scan_bufs(b_bytes, o_bytes)?;
        let bbuf = self.scan_b.as_ref().unwrap();
        // SAFETY: `u32` has no padding and the device is little-endian like the host.
        self.vk.upload(bbuf, unsafe { std::slice::from_raw_parts(bp.as_ptr() as *const u8, b_bytes as usize) })?;
        let push = push4([rows as u32, k4 as u32, ncols as u32, planes_used as u32]);
        let groups = [ncols.div_ceil(64) as u32, rows.div_ceil(4) as u32, 1];
        let bbuf = self.scan_b.as_ref().unwrap();
        let obuf = self.scan_out.as_ref().unwrap();
        let ms = self.vk.run_rw(self.scan_pipe, &[&w.wp, bbuf, obuf], 1 << 2, &push, groups)?;
        self.phases.scan += ms;
        let out_len = rows * ncols;
        let mut y = Vec::<u64>::with_capacity(out_len);
        // SAFETY: `download` writes every byte of `0..8 * out_len` before returning `Ok(())`.
        unsafe {
            let obuf = self.scan_out.as_ref().unwrap();
            let bytes = std::slice::from_raw_parts_mut(y.as_mut_ptr() as *mut u8, o_bytes as usize);
            self.vk.download(obuf, bytes)?;
            y.set_len(out_len);
        }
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
    // End-to-end GPU->CPU pipelined setup_layers & prestage_masks (rows = 1) vs CPU-only on the same multi-block layer.
    {
        use crate::stream_reinspire::StreamSession;
        use crate::xof::SeedSource;
        let (cpu_setup, cpu_setup_ms) = time_ms(|| StreamServerLayer::setup_layers(&p, &seed, &[(5, &w)], 1));
        let cpu_setup = cpu_setup.map_err(|e| format!("{e:?}"))?;
        let (gpu_setup, gpu_setup_ms) = time_ms(|| g.setup_layers_uploaded(&p, &seed, &[(5, &w, &layer)], 1));
        let gpu_setup = gpu_setup?;
        let setup_eq = cpu_setup[0].0.public.mask_digest == gpu_setup[0].0.public.mask_digest
            && cpu_setup[0].1.a1 == gpu_setup[0].1.a1
            && cpu_setup[0].1.a2 == gpu_setup[0].1.a2;
        let entropy = SeedSource::FixedForBenchmark(b"gpu-bench-prestage");
        let sess = StreamSession::new(&p, &seed, 1, &entropy).map_err(|e| format!("{e:?}"))?;
        let (cpu_pre, cpu_pre_ms) = time_ms(|| StreamServerLayer::prestage_masks(&[(&cpu_setup[0].0, &w)], sess.upload()));
        let cpu_pre = cpu_pre.map_err(|e| format!("{e:?}"))?;
        let (gpu_pre, gpu_pre_ms) = time_ms(|| g.prestage_masks_uploaded(&[(&cpu_setup[0].0, &w, &layer)], sess.upload()));
        let gpu_pre = gpu_pre?;
        let pre_eq = cpu_pre[0].live_mask(cols, n) == gpu_pre[0].live_mask(cols, n)
            && cpu_pre[0].public.a1 == gpu_pre[0].public.a1
            && cpu_pre[0].public.a2 == gpu_pre[0].public.a2;
        out.insert(
            "pipelined_end_to_end".into(),
            serde_json::json!({
                "blocks": p.blocks(cols),
                "setup_cpu_ms": cpu_setup_ms,
                "setup_gpu_pipelined_ms": gpu_setup_ms,
                "setup_equal": setup_eq,
                "prestage_rows1_cpu_ms": cpu_pre_ms,
                "prestage_rows1_gpu_pipelined_ms": gpu_pre_ms,
                "prestage_equal": pre_eq,
            }),
        );
    }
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

    #[test]
    fn gpu_pipelined_setup_and_prestage_match_cpu_bit_for_bit() {
        use crate::stream_reinspire::{StreamServerLayer, StreamSession};
        use crate::xof::SeedSource;
        let Some(mut g) = open_or_skip("pipelined setup/prestage") else { return };
        let p = StreamParams::insecure_test(256);
        let mut rng = SplitMix64::new(0x919E_114E);
        // Two layers (one ragged, 600 cols = 3 blocks; one exact, 512 cols = 2 blocks) -> 5 blocks across 2 layers.
        let w0 = weight(700, 600, 12, &mut rng);
        let w1 = weight(512, 512, 12, &mut rng);
        let layers_in = [(7u64, &w0), (8u64, &w1)];

        let cpu_setup = StreamServerLayer::setup_layers(&p, &CRS, &layers_in, 2).expect("cpu setup");
        let gpu_setup = g.setup_layers(&p, &CRS, &layers_in, 2).expect("gpu setup");
        assert_eq!(cpu_setup.len(), gpu_setup.len());
        for ((cs, cm), (gs, gm)) in cpu_setup.iter().zip(&gpu_setup) {
            assert_eq!(cs.public.mask_digest, gs.public.mask_digest, "mask_digest mismatch");
            assert_eq!(cm.a1, gm.a1, "a1 mismatch");
            assert_eq!(cm.a2, gm.a2, "a2 mismatch");
        }

        let entropy = SeedSource::FixedForBenchmark(&[0x5A; 32]);
        let session = StreamSession::new(&p, &CRS, 2, &entropy).expect("session");
        let upload = session.upload();
        let pre_in = [(&cpu_setup[0].0, &w0), (&cpu_setup[1].0, &w1)];
        let cpu_pre = StreamServerLayer::prestage_masks(&pre_in, upload).expect("cpu prestage");
        let gpu_pre = g.prestage_masks(&pre_in, upload).expect("gpu prestage");
        assert_eq!(cpu_pre.len(), gpu_pre.len());
        for ((cp, gp), &(l, _)) in cpu_pre.iter().zip(&gpu_pre).zip(&pre_in) {
            assert_eq!(cp.rows(), gp.rows());
            assert_eq!(
                cp.live_mask(l.public.n_cols, p.n),
                gp.live_mask(l.public.n_cols, p.n),
                "prestaged mask polynomials differ"
            );
            assert_eq!(cp.public.a1, gp.public.a1, "prestaged a1 differs");
            assert_eq!(cp.public.a2, gp.public.a2, "prestaged a2 differs");
        }
    }
}
