// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Vulkan compute path for the server work of [`crate::stream_reinspire`], bit-exact against the CPU code.
//!
//! * [`GpuStream::scan`]: `Y5 = B_in * W` as an exact integer GEMM. The activations are split into balanced
//!   base-256 digit planes and every (plane, 4 contraction steps) is one packed int8 dot product when the device
//!   has `shaderIntegerDotProduct` (four multiply-adds otherwise); per-plane `i32` sums are exact.
//! * [`GpuStream::mask_polys`], [`GpuStream::chain_inputs`], [`GpuStream::block_chain_inputs`]: the block engine
//!   over the auxiliary prime. A block is one workgroup per column (weight-polynomial NTTs, accumulation
//!   against the `A` spectra, inverse NTTs, limb recombination mod `q`, spectrum of one centered limb), one
//!   workgroup per NTT slot (the column-index DFT, in place), and one workgroup per Horner step (inverse NTT and
//!   limb recombination). One limb is resident at a time, so the block's device scratch is two `n x n` word
//!   arrays (`S`, `O`) instead of the CPU's four; the mask polynomials are never written back between kernels.
//!
//! The device runs only the arithmetic: weights and `A` spectra are uploaded once per layer
//! ([`GpuStream::upload_layer`]), a block is `n` workgroups per kernel.

use crate::bonsai_ternary_pouw::IntWeight;
use crate::stream_reinspire::{inv5_powers, mulp, powq, Ctx, Q_STREAM, P_AUX};
use crate::vulkan_ffi::{GpuBuffer, PipeId, VkCompute};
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

const SPV_COL: [(usize, &[u8]); 3] = [
    (256, include_bytes!("../shaders/stream/aux_col_n256.spv")),
    (2048, include_bytes!("../shaders/stream/aux_col_n2048.spv")),
    (4096, include_bytes!("../shaders/stream/aux_col_n4096.spv")),
];
const SPV_DFT: [(usize, &[u8]); 3] = [
    (256, include_bytes!("../shaders/stream/aux_dft_n256.spv")),
    (2048, include_bytes!("../shaders/stream/aux_dft_n2048.spv")),
    (4096, include_bytes!("../shaders/stream/aux_dft_n4096.spv")),
];
const SPV_OUT: [(usize, &[u8]); 3] = [
    (256, include_bytes!("../shaders/stream/aux_out_n256.spv")),
    (2048, include_bytes!("../shaders/stream/aux_out_n2048.spv")),
    (4096, include_bytes!("../shaders/stream/aux_out_n4096.spv")),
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

fn mont(x: u64) -> u64 {
    (((x as u128) << 64) % P_AUX as u128) as u64
}

/// Table buffer of `aux_common.glsl` for ring degree `n`.
fn build_tab(aux: &crate::stream_reinspire::Aux, n: usize) -> Vec<u64> {
    let shoup = |w: u64| (((w as u128) << 64) / P_AUX as u128) as u64;
    let two_n = 2 * n;
    let mut tab = Vec::with_capacity(6 * n + n / 2 + 1);
    for &w in &aux.psi_pow {
        tab.push(w);
        tab.push(shoup(w));
    }
    for i in 0..n {
        let w = mulp(aux.n_inv, aux.psi_pow[(two_n - i) % two_n]);
        tab.push(w);
        tab.push(shoup(w));
    }
    tab.extend(inv5_powers(n, n / 2).into_iter().map(|h| h as u64));
    tab.push(powq(n as u64, Q_STREAM - 2));
    tab
}

/// Weights resident on the device: `wp[k / 4][col]` packs bytes `k % 4` of each column (little endian).
pub struct DevWeights {
    wp: GpuBuffer,
    pub k: usize,
    pub ncols: usize,
}

/// One layer on the device: the weights, the `A`-block spectra (Montgomery scaled) and the table buffer.
pub struct DevLayer {
    pub weights: DevWeights,
    n: usize,
    tab: GpuBuffer,
    aspec: GpuBuffer,
}

struct NPipes {
    col: PipeId,
    dft: PipeId,
    out: PipeId,
}

/// Device milliseconds per kernel group (submit to fence of each dispatch), accumulated until [`GpuStream::take_phases`].
#[derive(Clone, Copy, Debug, Default)]
pub struct GpuPhaseMs {
    pub scan: f64,
    /// `aux_col.comp` in mask mode: the `n` mask polynomials.
    pub mask: f64,
    /// `aux_col.comp` in spectrum modes: mask polynomials recomputed and one limb's spectra.
    pub spectra: f64,
    /// `aux_dft.comp`.
    pub dft: f64,
    /// `aux_out.comp`.
    pub inverse: f64,
}

/// The device wrapper. Open once; layers are uploaded with [`Self::upload_layer`].
pub struct GpuStream {
    vk: VkCompute,
    has_dot: bool,
    scan_pipe: PipeId,
    pipes: HashMap<usize, NPipes>,
    s_buf: Option<GpuBuffer>,
    f_buf: Option<GpuBuffer>,
    o_buf: Option<GpuBuffer>,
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
        Ok(Self {
            vk,
            has_dot,
            scan_pipe,
            pipes: HashMap::new(),
            s_buf: None,
            f_buf: None,
            o_buf: None,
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

    /// Bytes of block scratch (`S`, `F`, `O`) currently allocated; the maximum over the session.
    pub fn scratch_bytes(&self) -> u64 {
        [&self.s_buf, &self.f_buf, &self.o_buf].iter().filter_map(|b| b.as_ref()).map(|b| b.size()).sum()
    }

    pub fn peak_scratch_bytes(&self) -> u64 {
        self.peak_scratch
    }

    /// Driver statistics (registers, spills, occupancy) of the kernels for ring degree `n`, when the process
    /// has `DPW_VK_PIPELINE_STATS=1`.
    pub fn kernel_stats(&mut self, n: usize) -> Result<Vec<(&'static str, Vec<(String, String)>)>, String> {
        let p = self.pipes_for(n)?;
        let (col, dft, out) = (p.col, p.dft, p.out);
        Ok(vec![
            ("aux_col", self.vk.pipeline_stats(col)?),
            ("aux_dft", self.vk.pipeline_stats(dft)?),
            ("aux_out", self.vk.pipeline_stats(out)?),
            ("scan", self.vk.pipeline_stats(self.scan_pipe)?),
        ])
    }

    fn pipes_for(&mut self, n: usize) -> Result<&NPipes, String> {
        if !self.pipes.contains_key(&n) {
            let find = |t: &[(usize, &'static [u8])]| t.iter().find(|(d, _)| *d == n).map(|(_, b)| *b).ok_or_else(|| format!("no shader built for ring degree {n} (have {GPU_RING_DEGREES:?})"));
            let (c, d, o) = (find(&SPV_COL)?, find(&SPV_DFT)?, find(&SPV_OUT)?);
            let col = self.vk.add_pipeline(&spv_words(c), 5, 16)?;
            let dft = self.vk.add_pipeline(&spv_words(d), 2, 16)?;
            let out = self.vk.add_pipeline(&spv_words(o), 3, 16)?;
            self.pipes.insert(n, NPipes { col, dft, out });
        }
        Ok(&self.pipes[&n])
    }

    fn upload_words(&mut self, words: &[u64]) -> Result<GpuBuffer, String> {
        let b = self.vk.alloc(8 * words.len() as u64)?;
        self.vk.upload(&b, as_bytes(words))?;
        Ok(b)
    }

    /// Upload a layer's weights (for [`Self::scan`] and the mask kernels).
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

    /// Upload the weights, the `A`-block spectra and the transform tables of a CPU [`Ctx`].
    pub(crate) fn upload_layer(&mut self, ctx: &Ctx) -> Result<DevLayer, String> {
        let n = ctx.p.n;
        self.pipes_for(n)?;
        let weights = self.upload_weights(ctx.w)?;
        let tab = self.upload_words(&build_tab(&ctx.aux, n))?;
        let mut aspec = Vec::with_capacity(ctx.a_specs.len() * 2 * n);
        for s in &ctx.a_specs {
            aspec.extend(s.lo.iter().map(|&x| mont(x)));
            aspec.extend(s.hi.iter().map(|&x| mont(x)));
        }
        let aspec = self.upload_words(&aspec)?;
        Ok(DevLayer { weights, n, tab, aspec })
    }

    pub fn free_layer(&mut self, l: DevLayer) {
        self.vk.free(l.tab);
        self.vk.free(l.aspec);
        self.vk.free(l.weights.wp);
    }

    fn ensure(&mut self, which: u8, words: usize) -> Result<(), String> {
        let slot = match which {
            0 => &mut self.s_buf,
            1 => &mut self.f_buf,
            _ => &mut self.o_buf,
        };
        if slot.as_ref().is_some_and(|b| b.size() >= 8 * words as u64) {
            return Ok(());
        }
        if let Some(b) = slot.take() {
            self.vk.free(b);
        }
        let b = self.vk.alloc(8 * words as u64)?;
        match which {
            0 => self.s_buf = Some(b),
            1 => self.f_buf = Some(b),
            _ => self.o_buf = Some(b),
        }
        self.peak_scratch = self.peak_scratch.max(self.scratch_bytes());
        Ok(())
    }

    /// Release the block scratch (it is kept between calls otherwise).
    pub fn free_scratch(&mut self) {
        for b in [self.s_buf.take(), self.f_buf.take(), self.o_buf.take()].into_iter().flatten() {
            self.vk.free(b);
        }
    }

    fn col_pass(&mut self, l: &DevLayer, jb: usize, mode: u32) -> Result<f64, String> {
        let n = l.n;
        let col = self.pipes[&n].col;
        let (s, f) = (self.s_buf.as_ref().or(self.f_buf.as_ref()).expect("scratch"), self.f_buf.as_ref().or(self.s_buf.as_ref()).expect("scratch"));
        let push = push4([jb as u32, l.weights.ncols as u32, l.weights.k as u32, mode]);
        self.vk.run(col, &[&l.tab, s, f, &l.weights.wp, &l.aspec], &push, [n as u32, 1, 1])
    }

    /// The `n` mask polynomials `f'_i` of block `jb` (mirrors `mask_polys` of the CPU path).
    pub fn mask_polys(&mut self, l: &DevLayer, jb: usize) -> Result<Vec<Vec<u64>>, String> {
        let n = l.n;
        self.ensure(1, n * n)?;
        let ms = self.col_pass(l, jb, 0)?;
        self.phases.mask += ms;
        let mut flat = vec![0u64; n * n];
        self.vk.download(self.f_buf.as_ref().unwrap(), as_bytes_mut(&mut flat))?;
        Ok(flat.chunks_exact(n).map(<[u64]>::to_vec).collect())
    }

    fn dft_and_out(&mut self, l: &DevLayer, limb: u32) -> Result<(), String> {
        let n = l.n;
        let (dft, out) = (self.pipes[&n].dft, self.pipes[&n].out);
        let s = self.s_buf.as_ref().unwrap();
        let o = self.o_buf.as_ref().unwrap();
        let ms = self.vk.run(dft, &[&l.tab, s], &push4([0; 4]), [n as u32, 1, 1])?;
        self.phases.dft += ms;
        let ms = self.vk.run(out, &[&l.tab, s, o], &push4([limb, 0, 0, 0]), [n as u32, 1, 1])?;
        self.phases.inverse += ms;
        Ok(())
    }

    fn download_chain(&mut self, n: usize) -> Result<(Vec<Vec<u64>>, Vec<Vec<u64>>), String> {
        let m = n / 2;
        let mut flat = vec![0u64; n * n];
        self.vk.download(self.o_buf.as_ref().unwrap(), as_bytes_mut(&mut flat))?;
        let rows: Vec<Vec<u64>> = flat.chunks_exact(n).map(<[u64]>::to_vec).collect();
        let minus = rows[m..].to_vec();
        let mut plus = rows;
        plus.truncate(m);
        Ok((plus, minus))
    }

    /// `W^+_k, W^-_k` for `k < n / 2` from the mask polynomials `f` (mirrors `chain_inputs` of the CPU path).
    pub fn chain_inputs(&mut self, l: &DevLayer, f: &[Vec<u64>]) -> Result<(Vec<Vec<u64>>, Vec<Vec<u64>>), String> {
        let n = l.n;
        if f.len() != n || f.iter().any(|p| p.len() != n) {
            return Err(format!("chain_inputs wants {n} polynomials of {n} coefficients"));
        }
        for which in 0..3 {
            self.ensure(which, n * n)?;
        }
        let flat: Vec<u64> = f.iter().flatten().copied().collect();
        self.vk.upload(self.f_buf.as_ref().unwrap(), as_bytes(&flat))?;
        for limb in 0..2u32 {
            let ms = self.col_pass(l, 0, 3 + limb)?;
            self.phases.spectra += ms;
            self.dft_and_out(l, limb)?;
        }
        self.download_chain(n)
    }

    /// Mask polynomials, spectra, column DFT and inverse transforms of block `jb` without the mask polynomials
    /// leaving the device; the chain inputs stay resident in the output scratch ([`Self::take_chain_inputs`]).
    pub fn block_chain_inputs_resident(&mut self, l: &DevLayer, jb: usize) -> Result<(), String> {
        let n = l.n;
        self.ensure(0, n * n)?;
        self.ensure(2, n * n)?;
        for limb in 0..2u32 {
            let ms = self.col_pass(l, jb, 1 + limb)?;
            self.phases.spectra += ms;
            self.dft_and_out(l, limb)?;
        }
        Ok(())
    }

    /// Download the chain inputs left by [`Self::block_chain_inputs_resident`]: `(W^+_k, W^-_k)`.
    pub fn take_chain_inputs(&mut self, n: usize) -> Result<(Vec<Vec<u64>>, Vec<Vec<u64>>), String> {
        self.download_chain(n)
    }

    /// Block `jb`'s chain inputs from the weights alone (mask polynomials recomputed per limb on the device).
    pub fn block_chain_inputs(&mut self, l: &DevLayer, jb: usize) -> Result<(Vec<Vec<u64>>, Vec<Vec<u64>>), String> {
        self.block_chain_inputs_resident(l, jb)?;
        self.take_chain_inputs(l.n)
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

/// CPU against GPU, phase by phase, on one profile with a synthetic `K x cols` weight of entries in `[-12, 12]`
/// (`2/3` nonzero): scan, `mask_polys`, `chain_inputs` and the fused block. Equality is element for element.
/// `cpu_ms` of the block phases times the coefficient-domain aux reference the kernels mirror; the fused entry's
/// `cpu_slot_engine_ms` times what the CPU prestage runs for the same block (mask spectra and slot-domain chain
/// inputs over `Z_q`, equal to the reference up to the transform).
#[doc(hidden)]
pub fn bench_profile_json(profile: crate::stream_reinspire::StreamReinsPireProfile, o: &BenchOpts) -> Result<String, String> {
    use crate::stream_reinspire::{chain_inputs, mask_polys, scan_mod_q};
    use hfhss_benches::SplitMix64;
    let p = profile.params();
    let n = p.n;
    let mut g = GpuStream::open()?;
    let mut rng = SplitMix64::new(0xB0A5 ^ n as u64);
    let w: Vec<i8> = (0..o.k * o.cols).map(|_| if rng.next_u64() % 3 == 0 { 0 } else { ((rng.next_u64() % 25) as i64 - 12) as i8 }).collect();
    let w = IntWeight::from_integers(o.k, o.cols, w).ok_or("weight shape")?;
    let seed = [9u8; 32];
    let (ctx, ctx_ms) = time_ms(|| Ctx::new(&p, &seed, 5, &w));
    let (layer, upload_ms) = time_ms(|| g.upload_layer(&ctx));
    let layer = layer?;
    let load_before = load_avg();
    let reps = o.reps.max(1);
    let mut out = serde_json::Map::new();
    out.insert("profile".into(), profile.name().into());
    out.insert("ring_degree".into(), n.into());
    out.insert("k".into(), o.k.into());
    out.insert("columns".into(), o.cols.into());
    out.insert("hardware".into(), o.hardware.clone().into());
    out.insert("gpu_int8_dot_product".into(), g.has_int_dot().into());
    out.insert("cpu_threads".into(), crate::par::num_threads().into());
    out.insert("gpu_reps_median_of".into(), reps.into());
    out.insert("cpu_ctx_setup_ms".into(), ctx_ms.into());
    out.insert("gpu_layer_upload_ms".into(), upload_ms.into());

    // scan
    let dw = &layer.weights;
    let half = (crate::stream_reinspire::Q_STREAM / 2) as i64;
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

    // block engine
    let jb = 0usize;
    let (cpu_f, cpu_mask_ms) = time_ms(|| mask_polys(&ctx.aux, &p, &ctx.a_specs, &w, jb));
    let ((cpu_p, cpu_m), cpu_chain_ms) = time_ms(|| chain_inputs(&ctx.aux, &p, &cpu_f));
    let (_, cpu_slot_ms) = time_ms(|| {
        let eng = crate::stream_reinspire::Engine::new(&p, &seed, 5, &w);
        eng.chain_inputs_hat(&eng.mask_spectra(jb))
    });
    let (mut mw, mut mk, mut eq_mask) = (Vec::new(), Vec::new(), true);
    for _ in 0..reps {
        g.take_phases();
        let (f, ms) = time_ms(|| g.mask_polys(&layer, jb));
        eq_mask &= f? == cpu_f;
        mw.push(ms);
        mk.push(g.take_phases().mask);
    }
    let (mut cw, mut ck, mut eq_chain) = (Vec::new(), Vec::new(), true);
    for _ in 0..reps {
        g.take_phases();
        let (r, ms) = time_ms(|| g.chain_inputs(&layer, &cpu_f));
        let (gp, gm) = r?;
        eq_chain &= gp == cpu_p && gm == cpu_m;
        cw.push(ms);
        let ph = g.take_phases();
        ck.push(ph.spectra + ph.dft + ph.inverse);
    }
    let (mut fw, mut fk, mut eq_fused, mut last) = (Vec::new(), Vec::new(), true, GpuPhaseMs::default());
    for _ in 0..reps {
        g.take_phases();
        let (r, ms) = time_ms(|| g.block_chain_inputs(&layer, jb));
        let (gp, gm) = r?;
        eq_fused &= gp == cpu_p && gm == cpu_m;
        fw.push(ms);
        last = g.take_phases();
        fk.push(last.spectra + last.dft + last.inverse);
    }
    out.insert("mask_polys".into(), serde_json::json!({"cpu_ms": cpu_mask_ms, "gpu_wall_ms": median(&mut mw), "gpu_kernel_ms": median(&mut mk), "equal": eq_mask}));
    out.insert("chain_inputs".into(), serde_json::json!({"cpu_ms": cpu_chain_ms, "gpu_wall_ms": median(&mut cw), "gpu_kernel_ms": median(&mut ck), "equal": eq_chain}));
    out.insert(
        "block_chain_inputs_fused".into(),
        serde_json::json!({
            "cpu_ms": cpu_mask_ms + cpu_chain_ms, "cpu_slot_engine_ms": cpu_slot_ms, "gpu_wall_ms": median(&mut fw), "gpu_kernel_ms": median(&mut fk), "equal": eq_fused,
            "gpu_kernel_ms_breakdown_last_rep": {"spectra_incl_mask_recompute": last.spectra, "column_dft": last.dft, "inverse_and_recombine": last.inverse},
        }),
    );
    let words = (n * n * 8) as u64;
    out.insert(
        "scratch_bytes".into(),
        serde_json::json!({
            "gpu_fused_block_resident": 2 * words,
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
    use crate::stream_reinspire::{chain_inputs, mask_polys, scan_mod_q, StreamParams, StreamReinsPireProfile};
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

    fn check_block_engine(p: StreamParams, k: usize, cols: usize, wmax: i64, jb: usize, test: &str) {
        let Some(mut g) = open_or_skip(test) else { return };
        let mut rng = SplitMix64::new(0x57AE ^ p.n as u64);
        let w = weight(k, cols, wmax, &mut rng);
        let ctx = Ctx::new(&p, &CRS, 5, &w);
        let layer = g.upload_layer(&ctx).expect("upload");
        let cpu_f = mask_polys(&ctx.aux, &p, &ctx.a_specs, &w, jb);
        let gpu_f = g.mask_polys(&layer, jb).expect("gpu mask_polys");
        assert!(cpu_f == gpu_f, "mask_polys differ (n = {})", p.n);
        let (cpu_p, cpu_m) = chain_inputs(&ctx.aux, &p, &cpu_f);
        let (gp, gm) = g.chain_inputs(&layer, &cpu_f).expect("gpu chain_inputs");
        assert!(cpu_p == gp && cpu_m == gm, "chain_inputs differ (n = {})", p.n);
        let (fp, fm) = g.block_chain_inputs(&layer, jb).expect("fused block");
        assert!(cpu_p == fp && cpu_m == fm, "fused block chain inputs differ (n = {})", p.n);
        g.free_layer(layer);
    }

    #[test]
    fn gpu_block_engine_matches_cpu_small_ring() {
        // 600 columns over a 256-ring: two blocks, the second ragged; K not a multiple of n.
        let p = StreamParams::insecure_test(256);
        check_block_engine(p, 700, 600, 12, 0, "small ring block 0");
        check_block_engine(p, 700, 600, 12, 2, "small ring ragged block");
    }

    #[test]
    fn gpu_block_engine_matches_cpu_everyday80() {
        let p = StreamReinsPireProfile::Everyday80.params();
        check_block_engine(p, 5120, 300, 12, 0, "Everyday80");
    }

    #[test]
    fn gpu_block_engine_matches_cpu_standard128() {
        let p = StreamReinsPireProfile::Standard128.params();
        check_block_engine(p, 5120, 300, 12, 0, "Standard128");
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
