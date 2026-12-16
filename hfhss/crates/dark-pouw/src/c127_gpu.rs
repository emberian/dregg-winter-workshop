// SPDX-License-Identifier: AGPL-3.0-or-later
//! The C127 `ct x ct` datapath ([`crate::c127_ctct_lora`]) on a Vulkan compute device.
//!
//! Every kernel is a SPIR-V module compiled from `shaders/fhe/*.comp` (checked in next to its source; the
//! compiler version is pinned in `shaders/fhe/GLSLANG_VERSION`) and loaded through [`crate::vulkan_ffi`]. All
//! kernels compute canonical residues, so each device result is compared bit for bit against the CPU path
//! ([`gate`]).
//!
//! | CPU ([`crate::c127_ctct_lora`]) | device |
//! |---|---|
//! | `FastNtt::{forward, inverse}`, `ntt_rows`, `ntt_cols` | `ntt.comp`: one workgroup per length-`n` line, all stages in workgroup memory |
//! | `SlotConv` slot transform | `slot.comp`: the same 82-multiplication CRT convolution per point |
//! | `mod_up`, `mod_down` | `pointwise.comp` around the two transforms |
//! | `KsKey::a_rows` (XOF expansion of the key's `a` half) | `xof_a.comp`: the `a` half never crosses the bus and is never stored |
//! | `ks_acc_r2key` | `ks_ip.comp` on tiles of rows, fed by `xof_a.comp` |
//! | `relin_accumulate`, `relinearize` (`HybridR2`) | [`GpuFhe::relin_accumulate`], [`GpuFhe::relinearize`] |
//! | `relinearize_extract_rank` | `extract.comp` between the inner products and a rank-`r` `ModDown` |
//! | `trace_w_rvec` (`ks_acc_rkey`, slot rotations) | `ks_ip_r.comp` with `R`-sized keys |
//! | `relin_switch_out` (`mod_down_to_q0`, `switch_q0_to_out`) | `out_switch.comp` |
//! | `lora_forward` (`HybridR2`) | [`GpuFhe::lora_forward`]: the whole server side, operands and keys on the device |
//! | `tensor`, `tensor_rank` (`mod_gemm_abt` per prime and slot) | `gather.comp` + `gemm.comp`: 64 x 64 output tiles, 4 x 4 outputs per invocation, 27-bit limb products, operand chunks in workgroup memory |
//!
//! A device vector ([`DVec`]) is one RNS component of one ring element (or of an `RVec`), in the CPU layout.
//! Each has its own allocation: the driver used for the measurements caps a single allocation at 2 GiB.

use crate::c127_ctct_lora::{orbit_params, C127CtCt, C127Ring, GaloisKeys, KeyShape, KsKey, RVecCt, RelinMode, Shape, DEG_W, TRACE_STEPS};
use crate::vulkan_ffi::{BatchTimes, GpuBuffer, PipeId, VkCompute};
use crate::xof::ds;
use std::collections::BTreeMap;
use std::time::Instant;

const SPV_NTT: &[u8] = include_bytes!("../shaders/fhe/ntt.spv");
const SPV_NTT_FROM: &[u8] = include_bytes!("../shaders/fhe/ntt_from.spv");
const SPV_NTT_MD: &[u8] = include_bytes!("../shaders/fhe/ntt_md.spv");
const SPV_SLOT: &[u8] = include_bytes!("../shaders/fhe/slot.spv");
const SPV_SLOT_CONV: &[u8] = include_bytes!("../shaders/fhe/slot_conv.spv");
const SPV_POINTWISE: &[u8] = include_bytes!("../shaders/fhe/pointwise.spv");
const SPV_KS_IP: &[u8] = include_bytes!("../shaders/fhe/ks_ip.spv");
const SPV_KS_NTT: &[u8] = include_bytes!("../shaders/fhe/ks_ntt.spv");
const SPV_BCONV: &[u8] = include_bytes!("../shaders/fhe/bconv.spv");
const SPV_BCONV_I8: &[u8] = include_bytes!("../shaders/fhe/bconv_i8.spv");
const SPV_XOF_A: &[u8] = include_bytes!("../shaders/fhe/xof_a.spv");
const SPV_GATHER: &[u8] = include_bytes!("../shaders/fhe/gather.spv");
const SPV_GEMM: &[u8] = include_bytes!("../shaders/fhe/gemm.spv");
const SPV_GEMM_I8: &[u8] = include_bytes!("../shaders/fhe/gemm_i8.spv");
const SPV_GEMM_PT: &[u8] = include_bytes!("../shaders/fhe/gemm_pt.spv");
const SPV_EXTRACT: &[u8] = include_bytes!("../shaders/fhe/extract.spv");
const SPV_KS_IP_R: &[u8] = include_bytes!("../shaders/fhe/ks_ip_r.spv");
const SPV_OUT_SWITCH: &[u8] = include_bytes!("../shaders/fhe/out_switch.spv");
const SPV_BSGS: &[u8] = include_bytes!("../shaders/fhe/bsgs.spv");
const SPV_NTT32: &[u8] = include_bytes!("../shaders/fhe/ntt32.spv");
const SPV_SLOT32: &[u8] = include_bytes!("../shaders/fhe/slot32.spv");
const SPV_GEMM_PT32: &[u8] = include_bytes!("../shaders/fhe/gemm_pt32.spv");
const SPV_GEMM_I8_32: &[u8] = include_bytes!("../shaders/fhe/gemm_i8_32.spv");
const SPV_BCONV32: &[u8] = include_bytes!("../shaders/fhe/bconv32.spv");
const SPV_KS32: &[u8] = include_bytes!("../shaders/fhe/ks32.spv");
const SPV_XOF_A32: &[u8] = include_bytes!("../shaders/fhe/xof_a32.spv");
const SPV_PW32: &[u8] = include_bytes!("../shaders/fhe/pw32.spv");
const SPV_AUTO32: &[u8] = include_bytes!("../shaders/fhe/auto32.spv");
const SPV_KS_R32: &[u8] = include_bytes!("../shaders/fhe/ks_r32.spv");

/// Offsets inside one prime's table block (`shaders/fhe/common.glsl` & `common32.glsl`).
const TAB_NINV: usize = 3;
const TAB_SLOT_FWD: usize = 8;
const TAB_SLOT_INV: usize = 90;
pub const TAB_TW: usize = 176;

const OP_CONVERT: u32 = 0;
const OP_MD_DELTA: u32 = 1;
const OP_MD_FIN: u32 = 2;
const OP_ADD: u32 = 3;
const OP_MULADD: u32 = 4;
const OP_COPY: u32 = 5;

pub(crate) fn spv_words(bytes: &[u8]) -> Vec<u32> {
    assert_eq!(bytes.len() % 4, 0);
    bytes.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect()
}

/// Push-constant block builder (std430: `u64` members aligned to 8).
#[derive(Default)]
struct Push(Vec<u8>);

impl Push {
    fn u32s(mut self, v: &[u32]) -> Self {
        for x in v {
            self.0.extend_from_slice(&x.to_le_bytes());
        }
        self
    }

    fn u64s(mut self, v: &[u64]) -> Self {
        assert_eq!(self.0.len() % 8, 0, "u64 push member must be 8-aligned");
        for x in v {
            self.0.extend_from_slice(&x.to_le_bytes());
        }
        self
    }
}

pub(crate) fn as_bytes(v: &[u64]) -> &[u8] {
    // SAFETY: `u64` has no padding and any alignment suits `u8`; the device is little-endian like the host.
    unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, std::mem::size_of_val(v)) }
}

pub(crate) fn as_bytes_mut(v: &mut [u64]) -> &mut [u8] {
    // SAFETY: as above; every bit pattern is a valid `u64`.
    unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, std::mem::size_of_val(v)) }
}

fn as_bytes_u32(v: &[u32]) -> &[u8] {
    // SAFETY: `u32` has no padding and the device is little-endian like the host.
    unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, std::mem::size_of_val(v)) }
}

fn as_bytes_u32_mut(v: &mut [u32]) -> &mut [u8] {
    // SAFETY: as above; every bit pattern is a valid `u32`.
    unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, std::mem::size_of_val(v)) }
}

/// 32-bit Montgomery constants `(mu32 = -p^{-1} mod 2^32, r2_32 = 2^64 mod p)` for an odd prime `p < 2^30`.
pub fn mont32_params(p: u32) -> (u32, u32) {
    debug_assert!(p & 1 == 1 && p < (1u32 << 30));
    let mut inv = 1u32;
    for _ in 0..5 {
        inv = inv.wrapping_mul(2u32.wrapping_sub(p.wrapping_mul(inv)));
    }
    let mu = inv.wrapping_neg();
    let r = ((1u64 << 32) % (p as u64)) as u64;
    let r2 = ((r * r) % (p as u64)) as u32;
    (mu, r2)
}

#[inline]
pub fn to_mont32(x: u32, p: u32) -> u32 {
    (((x as u64) << 32) % (p as u64)) as u32
}

#[inline]
pub fn from_mont32(x: u32, p: u32, mu: u32) -> u32 {
    let m = x.wrapping_mul(mu);
    let prod = (m as u64) * (p as u64);
    let u = ((prod >> 32) as u32) + u32::from(x != 0);
    if u >= p { u - p } else { u }
}

/// 32-bit table buffer (`common32.glsl`) for a 30-bit [`C127Ring`]: one block of `TAB_TW + 4n` `u32` words
/// per prime (`p < 2^30`), holding 32-bit Montgomery constants, 32-bit CRT slot matrices, and 32-bit Shoup
/// twiddles `(w, floor(w * 2^32 / p))`.
pub fn tables32(ring: &C127Ring) -> Vec<u32> {
    assert!(ring.is_rns30(), "tables32 requires all primes < 2^30");
    let n = ring.n;
    let mut t = Vec::with_capacity(ring.pr.len() * table_block(n));
    for pr in &ring.pr {
        let p = pr.p as u32;
        let (mu, r2) = mont32_params(p);
        let c64 = pr.ctx();
        let shoup32 = |w: u64| -> (u32, u32) { (w as u32, ((w << 32) / pr.p) as u32) };
        let mut blk = vec![0u32; table_block(n)];
        blk[0] = p;
        blk[1] = mu;
        blk[2] = r2;
        (blk[TAB_NINV], blk[TAB_NINV + 1]) = shoup32(pr.fntt.ninv.0);
        for (off, conv) in [(TAB_SLOT_FWD, &pr.fwd_conv), (TAB_SLOT_INV, &pr.inv_conv)] {
            let words = conv.l1.iter().chain(conv.l2.iter().flatten().flatten()).chain(conv.l6.iter().flatten().flatten());
            for (dst, &w_m64) in blk[off..off + 82].iter_mut().zip(words) {
                let plain = c64.from_mont(w_m64) as u32;
                *dst = to_mont32(plain, p);
            }
        }
        for i in 0..n {
            (blk[TAB_TW + 2 * i], blk[TAB_TW + 2 * i + 1]) = shoup32(pr.fntt.tw[i].0);
            (blk[TAB_TW + 2 * n + 2 * i], blk[TAB_TW + 2 * n + 2 * i + 1]) = shoup32(pr.fntt.itw[i].0);
        }
        t.extend_from_slice(&blk);
    }
    t
}

/// One 30-bit RNS component on the device (`len` `u32` words = 4 bytes/residue).
pub struct DVec32 {
    buf: GpuBuffer,
    pub len: usize,
}

/// A 30-bit RNS basis conversion's table on the device (`bconv32.comp`).
pub struct DevBconv32 {
    pub alpha: usize,
    pub beta: usize,
    t: DVec32,
}

/// The table buffer: one block of `TAB_TW + 4n` words per prime of the ring (see `shaders/fhe/common.glsl`).
pub fn tables(ring: &C127Ring) -> Vec<u64> {
    let n = ring.n;
    let mut t = Vec::with_capacity(ring.pr.len() * table_block(n));
    for pr in &ring.pr {
        let c = pr.ctx();
        let mut blk = vec![0u64; table_block(n)];
        blk[0] = pr.p;
        blk[1] = c.mu_neg_inv;
        blk[2] = c.r2;
        (blk[TAB_NINV], blk[TAB_NINV + 1]) = pr.fntt.ninv;
        for (off, conv) in [(TAB_SLOT_FWD, &pr.fwd_conv), (TAB_SLOT_INV, &pr.inv_conv)] {
            let words = conv.l1.iter().chain(conv.l2.iter().flatten().flatten()).chain(conv.l6.iter().flatten().flatten());
            for (dst, &w) in blk[off..off + 82].iter_mut().zip(words) {
                *dst = w;
            }
        }
        for i in 0..n {
            (blk[TAB_TW + 2 * i], blk[TAB_TW + 2 * i + 1]) = pr.fntt.tw[i];
            (blk[TAB_TW + 2 * n + 2 * i], blk[TAB_TW + 2 * n + 2 * i + 1]) = pr.fntt.itw[i];
        }
        t.extend_from_slice(&blk);
    }
    t
}

pub fn table_block(n: usize) -> usize {
    TAB_TW + 4 * n
}

/// Fused input or output of an NTT pass.
#[derive(Clone, Copy)]
enum NttIo<'a> {
    InPlace,
    /// Read the input from this vector, write the result to the transformed one.
    From(&'a DVec),
    /// Do not store the result `x`; set `u = (u - x) k` instead (`k` Montgomery): the last step of `ModDown`.
    ModDownInto(&'a DVec, u64),
}

/// One RNS component on the device (`len` words).
pub struct DVec {
    buf: GpuBuffer,
    pub len: usize,
}

/// Accumulated wall time (submit to fence) and call count per phase label.
#[derive(Default, Clone)]
pub struct Profile(pub BTreeMap<&'static str, (f64, u64)>);

impl Profile {
    fn add(&mut self, label: &'static str, ms: f64) {
        let e = self.0.entry(label).or_insert((0.0, 0));
        e.0 += ms;
        e.1 += 1;
    }

    pub fn ms(&self, label: &str) -> f64 {
        self.0.get(label).map_or(0.0, |e| e.0)
    }

    pub fn total(&self) -> f64 {
        self.0.values().map(|e| e.0).sum()
    }
}

/// A hybrid key-switching key on the device: the `b` half per `(digit, prime)`; the `a` half stays a seed.
pub struct DevKey {
    pub b: Vec<Vec<DVec>>,
    /// The `a` half expanded once on the device and kept there, or `None` to re-expand it tile by tile in
    /// every inner product.
    a: Option<Vec<Vec<DVec>>>,
    seed_a: crate::xof::Digest,
}

/// `k` `R`-ciphertexts on the device, `[prime]` (`RVecCt`).
pub struct DevRVec {
    pub k: usize,
    pub b: Vec<DVec>,
    pub a: Vec<DVec>,
}

/// A public int8 weight matrix (`k x n_out`) on the device for [`GpuFhe::matmul_plain`]: offset bytes
/// `w + 128`, four consecutive `k` per `u32`, `[j * k4 + k / 4]`, zero bytes past `k`.
pub struct DevWeights {
    pub k: usize,
    pub n_out: usize,
    /// `max_j sum_k |w_kj|`, the factor [`GpuFhe::matmul_plain`] multiplies the noise bound by.
    pub max_col_l1: u64,
    k4: usize,
    buf: DVec,
}

/// A basis conversion's tables on the device ([`GpuFhe::upload_bconv`]).
pub struct DevBconv {
    pub alpha: usize,
    pub beta: usize,
    t: DVec,
    tb: DVec,
}

/// `[component][prime]` accumulators modulo `Q P`.
pub type DevQp = [Vec<DVec>; 2];

/// Runs a pipeline (`vk.run_rw` with explicit buffer write mask) and books its time under `label`, unless
/// `label` is in `GpuFhe::skip`: `Result<(), String>`.
macro_rules! dispatch_rw {
    ($s:ident, $label:expr, $pipe:expr, $bufs:expr, $wmask:expr, $push:expr, $groups:expr $(,)?) => {{
        let label: &'static str = $label;
        if $s.skip.contains(&label) {
            Ok(())
        } else {
            match $s.vk.run_rw($pipe, $bufs, $wmask, $push, $groups) {
                Ok(ms) => {
                    $s.note(label, ms);
                    Ok(())
                }
                Err(e) => Err(e),
            }
        }
    }};
}

pub struct GpuFhe<'r> {
    vk: VkCompute,
    pub ring: &'r C127Ring,
    tab: GpuBuffer,
    p_ntt: PipeId,
    p_ntt_from: PipeId,
    p_ntt_md: PipeId,
    p_slot_conv: PipeId,
    /// `ModUp` / `ModDown` through `slot_conv.comp` and the NTT's fused input and output, or as separate passes
    /// (default). Both are gated. On the RX 6750 XT the fused form is not faster: the passes it removes were
    /// cheap, and one invocation doing three slot transforms runs slower than three passes doing one each.
    pub fuse: bool,
    p_slot: PipeId,
    p_pw: PipeId,
    p_ip: PipeId,
    p_ks_ntt: PipeId,
    p_bconv: PipeId,
    /// `bconv_i8.comp`, when the device has packed int8 dot products.
    p_bconv_i8: Option<PipeId>,
    /// `HybridR2` key inner products fused into the last forward NTT pass of the digits (`ks_ntt.comp`): the
    /// converted digits are never written in the evaluation domain, the keys are read once and `u` is written
    /// once per relinearization. Needs resident key `a` halves.
    pub fuse_ip: bool,
    p_xof: PipeId,
    p_gather: PipeId,
    p_gemm: PipeId,
    /// `gemm_i8.comp`, when the device has packed int8 dot products.
    p_gemm_i8: Option<PipeId>,
    /// Run the tensor GEMMs through `gemm_i8.comp` (byte-decomposed operands) instead of `gemm.comp`: the default
    /// when the device has packed int8 dot products (39 ms against 48-58 ms for the native kernel at K_1 = 285 on
    /// the RX 6750 XT).
    pub gemm_i8: bool,
    /// Output tile (rows, columns) of the loaded `gemm_i8` module: `16 BR x 16 BC`.
    pub gemm_i8_tile: (usize, usize),
    /// `gemm_pt.comp` (plaintext-weight GEMM over ciphertext coefficients), when the device has packed int8 dot
    /// products, and its output tile (points, outputs).
    p_gemm_pt: Option<PipeId>,
    pub gemm_pt_tile: (usize, usize),
    /// Why the device was opened without packed int8 dot products, if it was (the int8 GEMM and its gate checks
    /// are then absent; the bench prints this).
    pub int8_unavailable: Option<String>,
    p_extract: PipeId,
    p_ip_r: PipeId,
    p_out: PipeId,
    p_bsgs: PipeId,
    /// Native 30-bit `uint32` GPU pipelines & table buffer (`Some` when `ring.is_rns30()`, or compiled on demand).
    tab32: Option<GpuBuffer>,
    p_ntt32: PipeId,
    p_slot32: PipeId,
    p_gemm_pt32: Option<PipeId>,
    p_gemm_i8_32: Option<PipeId>,
    p_bconv32: PipeId,
    p_ks32: PipeId,
    p_xof32: PipeId,
    /// Generic-`L` 30-bit key switching: pointwise ops, Galois gather, and the `R`-key inner product.
    p_pw32: PipeId,
    p_auto32: PipeId,
    p_ksr32: PipeId,
    /// `galois_index(j, h, .)` tables on the device, by `(j, h)`.
    perm32: BTreeMap<(usize, usize), DVec32>,
    /// Super-strip height (in row tiles) for 2D Infinity-Cache swizzling in `gemm_pt` / `gemm_pt32`.
    pub gemm_pt_swizzle: u32,
    /// Freed 64-bit device vectors by length, reused by [`Self::alloc`].
    pool: BTreeMap<usize, Vec<DVec>>,
    /// Freed 32-bit device vectors by length, reused by [`Self::alloc32`].
    pool32: BTreeMap<usize, Vec<DVec32>>,
    /// Rows of `n` points per key inner-product tile (XOF expansion followed by the inner product on the
    /// same rows). `18 n` rows is one whole `R2` component.
    pub tile_rows: usize,
    /// Labels of the dispatches recorded in the open batch, in order.
    batch_labels: Option<Vec<&'static str>>,
    /// Barriers emitted and total GPU ms of the most recently ended batch.
    pub last_batch_barriers: u64,
    pub last_batch_gpu_ms: f64,
    /// Adjacent columns (rows) one NTT workgroup transforms together in column (row) mode.
    pub col_strip: usize,
    pub row_strip: usize,
    /// Scratch for the expanded `a` tiles of the two digits.
    a_tile: Option<[DVec; 2]>,
    pub prof: Profile,
    /// Dispatch labels that are not run at all (results are then wrong): the Amdahl measurement of what the
    /// rest of a computation costs with those kernels at zero. Empty except in that benchmark.
    pub skip: Vec<&'static str>,
    /// Bytes written host to device since creation.
    pub uploaded_bytes: u64,
}

impl<'r> GpuFhe<'r> {
    pub fn new(ring: &'r C127Ring) -> Result<Self, String> {
        // Supports arbitrary runtime modulus chains (54-bit deployed `L = 2` AND multi-limb 30-bit `L >= 2`).
        let (mut vk, int8_unavailable) = match VkCompute::open(true) {
            Ok(vk) => (vk, None),
            Err(e) => (VkCompute::open(false)?, Some(e)),
        };
        let int_dot = int8_unavailable.is_none();
        let p_ntt = vk.add_pipeline(&spv_words(SPV_NTT), 3, 40)?;
        let p_ntt_from = vk.add_pipeline(&spv_words(SPV_NTT_FROM), 3, 40)?;
        let p_ntt_md = vk.add_pipeline(&spv_words(SPV_NTT_MD), 3, 40)?;
        let p_slot_conv = vk.add_pipeline(&spv_words(SPV_SLOT_CONV), 4, 56)?;
        let p_slot = vk.add_pipeline(&spv_words(SPV_SLOT), 2, 24)?;
        let p_pw = vk.add_pipeline(&spv_words(SPV_POINTWISE), 3, 40)?;
        let p_ip = vk.add_pipeline(&spv_words(SPV_KS_IP), 9, 24)?;
        let p_ks_ntt = vk.add_pipeline(&spv_words(SPV_KS_NTT), 15, 36)?;
        let p_bconv = vk.add_pipeline(&spv_words(SPV_BCONV), 4, 16)?;
        let p_bconv_i8 = if int_dot { Some(vk.add_pipeline(&spv_words(SPV_BCONV_I8), 4, 16)?) } else { None };
        let p_xof = vk.add_pipeline(&spv_words(SPV_XOF_A), 1, 112)?;
        let p_gather = vk.add_pipeline(&spv_words(SPV_GATHER), 2, 24)?;
        let p_gemm = vk.add_pipeline(&spv_words(SPV_GEMM), 7, 28)?;
        let p_gemm_i8 = if int_dot { Some(vk.add_pipeline(&spv_words(SPV_GEMM_I8), 7, 28)?) } else { None };
        let p_gemm_pt = if int_dot { Some(vk.add_pipeline(&spv_words(SPV_GEMM_PT), 4, 24)?) } else { None };
        let p_extract = vk.add_pipeline(&spv_words(SPV_EXTRACT), 2, 16)?;
        let p_ip_r = vk.add_pipeline(&spv_words(SPV_KS_IP_R), 10, 32)?;
        let p_out = vk.add_pipeline(&spv_words(SPV_OUT_SWITCH), 4, 96)?;
        let p_bsgs = vk.add_pipeline(&spv_words(SPV_BSGS), 4, 32)?;
        // 30-bit native uint32 pipelines.
        let p_ntt32 = vk.add_pipeline(&spv_words(SPV_NTT32), 2, 32)?;
        let p_slot32 = vk.add_pipeline(&spv_words(SPV_SLOT32), 2, 24)?;
        let p_gemm_pt32 = if int_dot { Some(vk.add_pipeline(&spv_words(SPV_GEMM_PT32), 4, 24)?) } else { None };
        let p_gemm_i8_32 = if int_dot { Some(vk.add_pipeline(&spv_words(SPV_GEMM_I8_32), 7, 28)?) } else { None };
        let p_bconv32 = vk.add_pipeline(&spv_words(SPV_BCONV32), 3, 16)?;
        let p_ks32 = vk.add_pipeline(&spv_words(SPV_KS32), 6, 16)?;
        let p_xof32 = vk.add_pipeline(&spv_words(SPV_XOF_A32), 1, 112)?;
        let p_pw32 = vk.add_pipeline(&spv_words(SPV_PW32), 4, 36)?;
        let p_auto32 = vk.add_pipeline(&spv_words(SPV_AUTO32), 4, 24)?;
        let p_ksr32 = vk.add_pipeline(&spv_words(SPV_KS_R32), 7, 20)?;
        let t = tables(ring);
        let tab = vk.alloc(8 * t.len() as u64)?;
        vk.upload(&tab, as_bytes(&t))?;
        let tab32 = if ring.is_rns30() {
            let t32 = tables32(ring);
            let b32 = vk.alloc(4 * t32.len() as u64)?;
            vk.upload(&b32, as_bytes_u32(&t32))?;
            Some(b32)
        } else {
            None
        };
        Ok(Self {
            vk, ring, tab, p_ntt, p_ntt_from, p_ntt_md, p_slot_conv, fuse: false, p_slot, p_pw, p_ip, p_ks_ntt,
            p_bconv, p_bconv_i8, fuse_ip: false, p_xof, p_gather, p_gemm, p_gemm_i8, gemm_i8: p_gemm_i8.is_some(),
            gemm_i8_tile: (32, 16), p_gemm_pt, gemm_pt_tile: (64, 32), int8_unavailable, p_extract, p_ip_r, p_out,
            p_bsgs, tab32, p_ntt32, p_slot32, p_gemm_pt32, p_gemm_i8_32, p_bconv32, p_ks32, p_xof32,
            p_pw32, p_auto32, p_ksr32, perm32: BTreeMap::new(), gemm_pt_swizzle: 8, pool: BTreeMap::new(), pool32: BTreeMap::new(), tile_rows: DEG_W * ring.n,
            col_strip: 8, row_strip: 1, batch_labels: None, last_batch_barriers: 0, last_batch_gpu_ms: 0.0,
            a_tile: None, prof: Profile::default(), skip: Vec::new(), uploaded_bytes: 0,
        })
    }

    /// Enable or disable per-dispatch `PIPE_BOTTOM` timestamps inside [`Self::batched`].
    /// When `false` (default), independent dispatches overlap across CUs with hazard-only barriers.
    pub fn set_profile_dispatches(&mut self, enable: bool) {
        self.vk.profile_dispatches = enable;
    }

    pub fn profile_dispatches(&self) -> bool {
        self.vk.profile_dispatches
    }

    /// Records a dispatch's time under `label`: its submit-to-fence time, or (inside a batch) a slot that
    /// [`Self::end_batch`] fills with the dispatch's GPU timestamp interval.
    fn note(&mut self, label: &'static str, ms: f64) {
        match self.batch_labels.as_mut() {
            Some(l) => l.push(label),
            None => self.prof.add(label, ms),
        }
    }

    /// From here until [`Self::end_batch`], kernels are recorded into one submission instead of one each.
    pub fn begin_batch(&mut self) -> Result<(), String> {
        self.vk.begin_batch()?;
        self.batch_labels = Some(Vec::new());
        Ok(())
    }

    /// Submits the batch, waits, and updates profile stats (per-dispatch GPU times when
    /// `profile_dispatches` is set, or dispatch counts + total batch GPU time when overlapped).
    pub fn end_batch(&mut self) -> Result<BatchTimes, String> {
        let labels = self.batch_labels.take().ok_or("no batch open")?;
        let t = self.vk.end_batch()?;
        self.last_batch_barriers = t.barriers;
        self.last_batch_gpu_ms = t.gpu_ms;
        if t.dispatch_ms.len() == labels.len() {
            for (l, ms) in labels.iter().zip(&t.dispatch_ms) {
                self.prof.add(l, *ms);
            }
        } else {
            for l in &labels {
                self.prof.add(l, 0.0);
            }
            if t.gpu_ms > 0.0 {
                self.prof.add("batch_gpu", t.gpu_ms);
            }
        }
        Ok(t)
    }

    /// Runs `f` as one batch (one submission unless a transfer or more than 4,095 dispatches intervene).
    pub fn batched<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, String>) -> Result<T, String> {
        self.begin_batch()?;
        let r = f(self);
        let e = self.end_batch();
        let v = r?;
        e?;
        Ok(v)
    }

    /// Submits and waits for whatever the open batch has recorded while keeping the batch open.
    pub fn flush_batch(&mut self) -> Result<(), String> {
        self.vk.flush_batch()
    }

    pub fn batching(&self) -> bool {
        self.batch_labels.is_some()
    }

    /// Replaces the `gemm_pt` module (register-blocking sweeps); `tile` is its (points, outputs) tile.
    pub fn load_gemm_pt(&mut self, spv: &[u8], tile: (usize, usize)) -> Result<(), String> {
        if self.p_gemm_pt.is_none() {
            return Err("gemm_pt needs shaderIntegerDotProduct".into());
        }
        self.p_gemm_pt = Some(self.vk.add_pipeline(&spv_words(spv), 4, 24)?);
        self.gemm_pt_tile = tile;
        Ok(())
    }

    /// Replaces the `gemm_i8` module (for sweeps over its register blocking); `tile` is its output tile.
    pub fn load_gemm_i8(&mut self, spv: &[u8], tile: (usize, usize)) -> Result<(), String> {
        if self.p_gemm_i8.is_none() {
            return Err("no shaderIntegerDotProduct".into());
        }
        self.p_gemm_i8 = Some(self.vk.add_pipeline(&spv_words(spv), 7, 28)?);
        self.gemm_i8_tile = tile;
        Ok(())
    }

    /// Replaces `ntt.comp` (the in-place transform) with another build of it, for timing experiments.
    pub fn load_ntt(&mut self, spv: &[u8]) -> Result<(), String> {
        self.p_ntt = self.vk.add_pipeline(&spv_words(spv), 3, 40)?;
        Ok(())
    }

    /// Replaces `ks_ntt.comp` with another build of it (another `KS_LS` workgroup size).
    pub fn load_ks_ntt(&mut self, spv: &[u8]) -> Result<(), String> {
        self.p_ks_ntt = self.vk.add_pipeline(&spv_words(spv), 15, 36)?;
        Ok(())
    }

    /// Driver statistics (registers, spills, occupancy) of each kernel, by kernel name; needs
    /// `DPW_VK_PIPELINE_STATS=1` in the environment when the device is opened.
    pub fn kernel_stats(&self) -> Result<Vec<(&'static str, Vec<(String, String)>)>, String> {
        let mut out = vec![
            ("ntt", self.vk.pipeline_stats(self.p_ntt)?),
            ("ks_ip", self.vk.pipeline_stats(self.p_ip)?),
            ("ks_ntt", self.vk.pipeline_stats(self.p_ks_ntt)?),
            ("slot", self.vk.pipeline_stats(self.p_slot)?),
            ("slot_conv", self.vk.pipeline_stats(self.p_slot_conv)?),
            ("ntt_md", self.vk.pipeline_stats(self.p_ntt_md)?),
            ("gemm", self.vk.pipeline_stats(self.p_gemm)?),
        ];
        if let Some(p) = self.p_gemm_pt {
            out.push(("gemm_pt", self.vk.pipeline_stats(p)?));
        }
        if let Some(p) = self.p_gemm_i8 {
            out.push(("gemm_i8", self.vk.pipeline_stats(p)?));
        }
        out.push(("ntt32", self.vk.pipeline_stats(self.p_ntt32)?));
        out.push(("slot32", self.vk.pipeline_stats(self.p_slot32)?));
        out.push(("bconv32", self.vk.pipeline_stats(self.p_bconv32)?));
        out.push(("ks32", self.vk.pipeline_stats(self.p_ks32)?));
        if let Some(p) = self.p_gemm_pt32 {
            out.push(("gemm_pt32", self.vk.pipeline_stats(p)?));
        }
        if let Some(p) = self.p_gemm_i8_32 {
            out.push(("gemm_i8_32", self.vk.pipeline_stats(p)?));
        }
        Ok(out)
    }

    pub fn has_int_dot(&self) -> bool {
        self.p_gemm_i8.is_some()
    }

    pub fn device_name(&self) -> &str {
        &self.vk.device_name
    }

    pub fn api_version(&self) -> (u32, u32, u32) {
        self.vk.api_version
    }

    /// Replaces the device table buffer (the bit-exact gate's corrupted-twiddle check uploads a mutated copy).
    pub fn set_tables(&mut self, t: &[u64]) -> Result<(), String> {
        assert_eq!(t.len(), self.ring.pr.len() * table_block(self.ring.n));
        self.vk.upload(&self.tab, as_bytes(t))
    }

    fn pb(&self, j: usize) -> u32 {
        (j * table_block(self.ring.n)) as u32
    }

    /// A device vector of `len` words with unspecified contents (a pooled one when available).
    pub fn alloc(&mut self, len: usize) -> Result<DVec, String> {
        if let Some(v) = self.pool.get_mut(&len).and_then(Vec::pop) {
            return Ok(v);
        }
        Ok(DVec { buf: self.vk.alloc(8 * len as u64)?, len })
    }

    /// Returns `v` to the pool.
    pub fn free(&mut self, v: DVec) {
        self.pool.entry(v.len).or_default().push(v);
    }

    /// Fills every pooled (freed) vector with `u64::MAX` / `u32::MAX`, which is no residue: a later comparison
    /// whose kernel fails to write its output cannot pass on a value an earlier run left in a reused buffer.
    pub fn poison_pool(&mut self) -> Result<(), String> {
        let bufs: Vec<(usize, usize)> = self.pool.iter().flat_map(|(&len, v)| (0..v.len()).map(move |k| (len, k))).collect();
        for (len, k) in bufs {
            let junk = vec![u64::MAX; len];
            self.vk.upload(&self.pool[&len][k].buf, as_bytes(&junk))?;
        }
        let bufs32: Vec<(usize, usize)> = self.pool32.iter().flat_map(|(&len, v)| (0..v.len()).map(move |k| (len, k))).collect();
        for (len, k) in bufs32 {
            let junk = vec![u32::MAX; len];
            self.vk.upload(&self.pool32[&len][k].buf, as_bytes_u32(&junk))?;
        }
        Ok(())
    }

    pub fn trim(&mut self) {
        for v in std::mem::take(&mut self.pool).into_values().flatten() {
            self.vk.free(v.buf);
        }
        for v in std::mem::take(&mut self.pool32).into_values().flatten() {
            self.vk.free(v.buf);
        }
    }

    /// Host to device, timed under `"upload"`.
    pub fn upload(&mut self, data: &[u64]) -> Result<DVec, String> {
        let v = self.alloc(data.len())?;
        self.write(&v, data)?;
        Ok(v)
    }

    pub fn write(&mut self, v: &DVec, data: &[u64]) -> Result<(), String> {
        assert_eq!(data.len(), v.len);
        self.uploaded_bytes += 8 * data.len() as u64;
        let t0 = Instant::now();
        self.vk.upload(&v.buf, as_bytes(data))?;
        self.prof.add("upload", t0.elapsed().as_secs_f64() * 1e3);
        Ok(())
    }

    /// Device to host, timed under `"download"`.
    pub fn download(&mut self, v: &DVec) -> Result<Vec<u64>, String> {
        let mut out = vec![0u64; v.len];
        let t0 = Instant::now();
        self.vk.download(&v.buf, as_bytes_mut(&mut out))?;
        self.prof.add("download", t0.elapsed().as_secs_f64() * 1e3);
        Ok(out)
    }

    /// `(gx, [gx, gy, 1])` covering `count` invocations with workgroups of `ls`.
    fn grid(count: usize, ls: usize) -> (u32, [u32; 3]) {
        let groups = count.div_ceil(ls).max(1) as u32;
        let gx = groups.min(32768);
        (gx, [gx, groups.div_ceil(gx), 1])
    }

    /// Negacyclic NTT along contiguous length-`n` rows (`cols = false`) or along the row index of each
    /// `n x n` plane (`cols = true`), in place.
    pub fn ntt(&mut self, label: &'static str, j: usize, v: &DVec, cols: bool, inverse: bool) -> Result<(), String> {
        self.ntt_ex(label, j, v, cols, inverse, NttIo::InPlace)
    }

    /// [`Self::ntt`] with the fused input or output of [`NttIo`].
    #[allow(clippy::too_many_arguments)]
    fn ntt_ex(&mut self, label: &'static str, j: usize, v: &DVec, cols: bool, inverse: bool, io: NttIo) -> Result<(), String> {
        let n = self.ring.n;
        assert!(v.len % n == 0 && (!cols || v.len % (n * n) == 0));
        let lines = v.len / n;
        // Lines per workgroup: a power of two dividing the line count (and `n` in column mode), within the
        // kernel's 4096 words of workgroup memory.
        let want = if cols { self.col_strip } else { self.row_strip };
        let mut logs = 0u32;
        while (2usize << logs) <= want && (n << (logs + 1)) <= 4096 && (if cols { n } else { lines }) % (2 << logs) == 0 {
            logs += 1;
        }
        let ngroups = lines >> logs;
        let (gx, groups) = Self::grid(ngroups, 1);
        let (pipe, aux, k, wmask) = match io {
            NttIo::InPlace => (self.p_ntt, v, 0, 1u32 << 0),
            NttIo::From(src) => {
                assert_eq!(src.len, v.len);
                (self.p_ntt_from, src, 0, 1u32 << 0)
            }
            NttIo::ModDownInto(u, k) => {
                assert_eq!(u.len, v.len);
                (self.p_ntt_md, u, k, 1u32 << 2)
            }
        };
        let mode = inverse as u32 | (cols as u32) << 1;
        let push = Push::default().u32s(&[n as u32, n.trailing_zeros(), mode, self.pb(j), 0, gx, ngroups as u32, logs]).u64s(&[k]);
        dispatch_rw!(self, label, pipe, &[&v.buf, &self.tab, &aux.buf], wmask, &push.0, groups)?;
        Ok(())
    }

    /// Slot transform over elements of 18 planes of `plane` points, in place.
    pub fn slot(&mut self, label: &'static str, j: usize, v: &DVec, plane: usize, inverse: bool) -> Result<(), String> {
        assert_eq!(v.len % (DEG_W * plane), 0);
        let count = v.len / DEG_W;
        let (gx, groups) = Self::grid(count, 64);
        let hoff = self.pb(j) + if inverse { TAB_SLOT_INV } else { TAB_SLOT_FWD } as u32;
        let push = Push::default().u32s(&[plane as u32, self.pb(j), hoff, 0, gx, count as u32]);
        dispatch_rw!(self, label, self.p_slot, &[&v.buf, &self.tab], 1u32 << 0, &push.0, groups)?;
        Ok(())
    }

    /// Coefficients to the evaluation domain, in place (`C127Ring::fwd`).
    pub fn fwd(&mut self, j: usize, shape: Shape, v: &DVec) -> Result<(), String> {
        let n = self.ring.n;
        assert_eq!(v.len, shape.len(self.ring));
        match shape {
            Shape::R2 => {
                self.slot("slot", j, v, n * n, false)?;
                self.ntt("ntt_rows", j, v, false, false)?;
                self.ntt("ntt_cols", j, v, true, false)
            }
            Shape::RVec(_) => {
                self.slot("slot", j, v, n, false)?;
                self.ntt("ntt_rows", j, v, false, false)
            }
        }
    }

    /// Evaluation domain to coefficients, in place (`C127Ring::inv`).
    pub fn inv(&mut self, j: usize, shape: Shape, v: &DVec) -> Result<(), String> {
        let n = self.ring.n;
        assert_eq!(v.len, shape.len(self.ring));
        match shape {
            Shape::R2 => {
                self.ntt("ntt_cols", j, v, true, true)?;
                self.ntt("ntt_rows", j, v, false, true)?;
                self.slot("slot", j, v, n * n, true)
            }
            Shape::RVec(_) => {
                self.ntt("ntt_rows", j, v, false, true)?;
                self.slot("slot", j, v, n, true)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn pointwise(&mut self, label: &'static str, op: u32, a: &DVec, b: &DVec, pi: usize, pj: usize, k: [u64; 2]) -> Result<(), String> {
        assert_eq!(a.len, b.len);
        let (gx, groups) = Self::grid(a.len, 64);
        let wmask = match op {
            OP_CONVERT | OP_MD_DELTA | OP_COPY => 1u32 << 1,
            _ => 1u32 << 0,
        };
        let push = Push::default().u32s(&[op, a.len as u32, gx, self.pb(pi), self.pb(pj), 0]).u64s(&k);
        dispatch_rw!(self, label, self.p_pw, &[&a.buf, &b.buf, &self.tab], wmask, &push.0, groups)?;
        Ok(())
    }

    /// A device copy of `v`.
    pub fn copy(&mut self, v: &DVec) -> Result<DVec, String> {
        let out = self.alloc(v.len)?;
        self.pointwise("copy", OP_COPY, v, &out, 0, 0, [0, 0])?;
        Ok(out)
    }

    /// `a += b` modulo prime `j`.
    pub fn add_assign(&mut self, j: usize, a: &DVec, b: &DVec) -> Result<(), String> {
        self.pointwise("add", OP_ADD, a, b, j, j, [0, 0])
    }

    /// `a += k b` modulo prime `j` (`k` in Montgomery form).
    pub fn mul_add_assign(&mut self, j: usize, a: &DVec, b: &DVec, k: u64) -> Result<(), String> {
        self.pointwise("add", OP_MULADD, a, b, j, j, [k, 0])
    }

    /// RNS digits of `c` (`[prime]`, evaluation domain) modulo every prime of `Q P`: `[i][j]`, with `None` at
    /// `j == i` standing for `c[i]` itself (`C127CtCt::mod_up`).
    pub fn mod_up(&mut self, c: &[DVec], shape: Shape) -> Result<Vec<Vec<Option<DVec>>>, String> {
        self.mod_up_ex(c, shape, true)
    }

    /// [`Self::mod_up`]; without `last_cols` (`R2` only) the converted digits stop before their forward column
    /// NTT pass, which `ks_ntt.comp` runs.
    fn mod_up_ex(&mut self, c: &[DVec], shape: Shape, last_cols: bool) -> Result<Vec<Vec<Option<DVec>>>, String> {
        assert!(last_cols || shape == Shape::R2);
        if self.fuse {
            return self.mod_up_fused(c, shape, last_cols);
        }
        assert_eq!(c.len(), self.ring.l);
        let mut out = Vec::with_capacity(self.ring.l);
        for i in 0..self.ring.l {
            let coef = self.copy(&c[i])?;
            self.inv(i, shape, &coef)?;
            let mut row = Vec::with_capacity(self.ring.l + 1);
            for j in 0..=self.ring.l {
                if j == i {
                    row.push(None);
                    continue;
                }
                let d = self.alloc(coef.len)?;
                self.pointwise("convert", OP_CONVERT, &coef, &d, i, j, [0, 0])?;
                if shape == Shape::R2 {
                    // The digit's column pass has its own label, so it can be counted and stubbed on its own.
                    self.slot("slot", j, &d, self.plane(shape), false)?;
                    self.ntt("ntt_rows", j, &d, false, false)?;
                    if last_cols {
                        self.ntt("ntt_cols_digit", j, &d, true, false)?;
                    }
                } else {
                    self.fwd(j, shape, &d)?;
                }
                row.push(Some(d));
            }
            self.free(coef);
            out.push(row);
        }
        Ok(out)
    }

    pub fn free_digits(&mut self, digits: Vec<Vec<Option<DVec>>>) {
        for d in digits.into_iter().flatten().flatten() {
            self.free(d);
        }
    }

    /// `(u - delta) / P` modulo `Q` with `delta = T [u T^{-1}]_P` (`C127CtCt::mod_down`); consumes `u`
    /// (`[prime]`, modulo `Q P`).
    pub fn mod_down(&mut self, u: Vec<DVec>, shape: Shape, tmul: u64) -> Result<Vec<DVec>, String> {
        if self.fuse {
            return self.mod_down_fused(u, shape, tmul);
        }
        self.mod_down_unfused(u, shape, tmul)
    }

    fn mod_down_unfused(&mut self, mut u: Vec<DVec>, shape: Shape, tmul: u64) -> Result<Vec<DVec>, String> {
        assert_eq!(u.len(), self.ring.l + 1);
        let ring = self.ring;
        let pp = &ring.pr[self.ring.l];
        let r = u.pop().unwrap();
        self.inv(self.ring.l, shape, &r)?;
        let tinv = pp.ctx().to_mont(invmod(tmul % pp.p, pp.p));
        let delta = self.alloc(r.len)?;
        for (j, uj) in u.iter().enumerate() {
            let pr = &ring.pr[j];
            let tm = pr.ctx().to_mont(tmul % pr.p);
            let pinv = pr.ctx().to_mont(invmod(self.ring.pr[self.ring.sp()].p % pr.p, pr.p));
            self.pointwise("convert", OP_MD_DELTA, &r, &delta, self.ring.l, j, [tinv, tm])?;
            self.fwd(j, shape, &delta)?;
            self.pointwise("md_fin", OP_MD_FIN, uj, &delta, j, j, [pinv, 0])?;
        }
        self.free(r);
        self.free(delta);
        Ok(u)
    }

    /// The X/Z NTT passes of an inverse transform (everything but the slot step), the first reading from `src`
    /// into `dst`.
    fn inv_xz_from(&mut self, j: usize, shape: Shape, src: Option<&DVec>, dst: &DVec) -> Result<(), String> {
        let first = src.map_or(NttIo::InPlace, NttIo::From);
        match shape {
            Shape::R2 => {
                self.ntt_ex("ntt_cols", j, dst, true, true, first)?;
                self.ntt("ntt_rows", j, dst, false, true)
            }
            Shape::RVec(_) => self.ntt_ex("ntt_rows", j, dst, false, true, first),
        }
    }

    /// The X/Z NTT passes of a forward transform, the last one optionally ending in the `ModDown` epilogue.
    fn fwd_xz(&mut self, j: usize, shape: Shape, v: &DVec, last: NttIo) -> Result<(), String> {
        match shape {
            Shape::R2 => {
                self.ntt("ntt_rows", j, v, false, false)?;
                self.ntt_ex("ntt_cols", j, v, true, false, last)
            }
            Shape::RVec(_) => self.ntt_ex("ntt_rows", j, v, false, false, last),
        }
    }

    /// `slot_conv.comp`: inverse slot transform mod `p_i`, centred conversion to each `targets[t].0` with
    /// multipliers `k0` (mod `p_i`) and `targets[t].1` (mod the target), forward slot transform.
    fn slot_conv(&mut self, src: &DVec, i: usize, k0: u64, targets: &[(usize, u64, &DVec)], plane: usize) -> Result<(), String> {
        assert!((1..=2).contains(&targets.len()));
        let count = src.len / DEG_W;
        let (gx, groups) = Self::grid(count, 64);
        let t1 = targets.get(1).copied().unwrap_or(targets[0]);
        let push = Push::default()
            .u32s(&[plane as u32, count as u32, gx, self.pb(i), self.pb(targets[0].0), self.pb(t1.0), targets.len() as u32, 0])
            .u64s(&[k0, targets[0].1, t1.1]);
        let wmask = if targets.len() > 1 { (1u32 << 1) | (1u32 << 2) } else { 1u32 << 1 };
        dispatch_rw!(self, "slot_conv", self.p_slot_conv, &[&src.buf, &targets[0].2.buf, &t1.2.buf, &self.tab], wmask, &push.0, groups)?;
        Ok(())
    }

    fn plane(&self, shape: Shape) -> usize {
        match shape {
            Shape::R2 => self.ring.n * self.ring.n,
            Shape::RVec(_) => self.ring.n,
        }
    }

    /// [`Self::mod_up`] with the copy folded into the first inverse NTT pass and the inverse slot transform,
    /// digit conversion and forward slot transforms in one kernel.
    fn mod_up_fused(&mut self, c: &[DVec], shape: Shape, last_cols: bool) -> Result<Vec<Vec<Option<DVec>>>, String> {
        assert_eq!(c.len(), self.ring.l);
        let plane = self.plane(shape);
        let mut out = Vec::with_capacity(self.ring.l);
        for i in 0..self.ring.l {
            let coef = self.alloc(c[i].len)?;
            self.inv_xz_from(i, shape, Some(&c[i]), &coef)?;
            let one = |j: usize, me: &Self| me.ring.pr[j].ctx().to_mont(1);
            let mut row: Vec<Option<DVec>> = Vec::with_capacity(self.ring.l + 1);
            let js: Vec<usize> = (0..=self.ring.l).filter(|&j| j != i).collect();
            let outs: Vec<DVec> = js.iter().map(|_| self.alloc(coef.len)).collect::<Result<_, _>>()?;
            let targets: Vec<(usize, u64, &DVec)> = js.iter().zip(&outs).map(|(&j, d)| (j, one(j, self), d)).collect();
            self.slot_conv(&coef, i, one(i, self), &targets, plane)?;
            self.free(coef);
            for (&j, d) in js.iter().zip(&outs) {
                if shape == Shape::R2 {
                    self.ntt("ntt_rows", j, d, false, false)?;
                    if last_cols {
                        self.ntt("ntt_cols_digit", j, d, true, false)?;
                    }
                } else {
                    self.fwd_xz(j, shape, d, NttIo::InPlace)?;
                }
            }
            let mut it = outs.into_iter();
            for j in 0..=self.ring.l {
                row.push(if j == i { None } else { it.next() });
            }
            out.push(row);
        }
        Ok(out)
    }

    /// [`Self::mod_down`] with the inverse slot transform, delta conversion and forward slot transforms in one
    /// kernel and the subtraction and division by `P` in the last forward NTT pass.
    fn mod_down_fused(&mut self, mut u: Vec<DVec>, shape: Shape, tmul: u64) -> Result<Vec<DVec>, String> {
        assert_eq!(u.len(), self.ring.l + 1);
        let ring = self.ring;
        let plane = self.plane(shape);
        let pp = &ring.pr[self.ring.l];
        let r = u.pop().unwrap();
        self.inv_xz_from(self.ring.l, shape, None, &r)?;
        let tinv = pp.ctx().to_mont(invmod(tmul % pp.p, pp.p));
        let deltas: Vec<DVec> = (0..self.ring.l).map(|_| self.alloc(r.len)).collect::<Result<_, _>>()?;
        let targets: Vec<(usize, u64, &DVec)> = (0..self.ring.l).map(|j| (j, ring.pr[j].ctx().to_mont(tmul % ring.pr[j].p), &deltas[j])).collect();
        self.slot_conv(&r, self.ring.l, tinv, &targets, plane)?;
        self.free(r);
        for (j, (uj, d)) in u.iter().zip(deltas).enumerate() {
            let pr = &ring.pr[j];
            let pinv = pr.ctx().to_mont(invmod(self.ring.pr[self.ring.sp()].p % pr.p, pr.p));
            self.fwd_xz(j, shape, &d, NttIo::ModDownInto(uj, pinv))?;
            self.free(d);
        }
        Ok(u)
    }

    pub fn mod_down_pair(&mut self, u: DevQp, shape: Shape, tmul: u64) -> Result<DevQp, String> {
        let [u0, u1] = u;
        Ok([self.mod_down(u0, shape, tmul)?, self.mod_down(u1, shape, tmul)?])
    }

    /// Uploads the `b` half of an `R2` key. The `a` half never crosses the bus: with `resident_a` it is
    /// expanded from `seed_a` on the device once and kept (as much device memory again as `b`), otherwise every
    /// inner product re-expands it into a transient tile.
    pub fn upload_key(&mut self, key: &KsKey, resident_a: bool) -> Result<DevKey, String> {
        assert_eq!(key.shape, KeyShape::R2);
        let mut b = Vec::with_capacity(self.ring.l);
        for bi in &key.b {
            let mut row = Vec::with_capacity(self.ring.l + 1);
            for bij in bi {
                row.push(self.upload(bij)?);
            }
            b.push(row);
        }
        let a = if resident_a {
            let rows = self.ring.r2len() / self.ring.n;
            let mut a = Vec::with_capacity(self.ring.l);
            for i in 0..self.ring.l {
                let mut row = Vec::with_capacity(self.ring.l + 1);
                for j in 0..=self.ring.l {
                    let v = self.alloc(self.ring.r2len())?;
                    self.expand_a(&key.seed_a, i, j, 0, rows, &v)?;
                    row.push(v);
                }
                a.push(row);
            }
            Some(a)
        } else {
            None
        };
        Ok(DevKey { b, a, seed_a: key.seed_a })
    }

    pub fn free_key(&mut self, key: DevKey) {
        for v in key.b.into_iter().chain(key.a.into_iter().flatten()).flatten() {
            self.free(v);
        }
    }

    /// Lanes 0..9 of the single absorbed block of the `a`-row stream of `(digit i, prime j)` for row id 0:
    /// `seed (32) || "c127ctct_ksk_a" (14) || i (8) || j (8) || id (8)` and the domain byte at offset 70.
    fn xof_template(seed: &crate::xof::Digest, i: usize, j: usize) -> [u64; 9] {
        let mut blk = [0u8; 72];
        blk[..32].copy_from_slice(seed);
        blk[32..46].copy_from_slice(b"c127ctct_ksk_a");
        blk[46..54].copy_from_slice(&(i as u64).to_le_bytes());
        blk[54..62].copy_from_slice(&(j as u64).to_le_bytes());
        blk[70] = ds::KEYGEN;
        std::array::from_fn(|k| u64::from_le_bytes(blk[8 * k..8 * k + 8].try_into().unwrap()))
    }

    /// Lanes 0..9 of the single absorbed block of `RVecCt::expand_a_level` for `kk = 0`, prime `j`:
    /// `seed (32) || "c127ctct_a" (10) || kk (8 at offset 42) || j (8 at offset 50) || ds::KEYGEN (offset 58)`.
    fn xof_rvec_template(seed: &crate::xof::Digest, j: usize) -> [u64; 9] {
        let mut blk = [0u8; 72];
        blk[..32].copy_from_slice(seed);
        blk[32..42].copy_from_slice(b"c127ctct_a");
        blk[50..58].copy_from_slice(&(j as u64).to_le_bytes());
        blk[58] = ds::KEYGEN;
        std::array::from_fn(|k| u64::from_le_bytes(blk[8 * k..8 * k + 8].try_into().unwrap()))
    }

    /// Expands `ct.seed_a` for `k` `R`-ciphertexts modulo prime `j` on the GPU (`xof_a.comp`, `pad = 1`),
    /// avoiding PCIe transfer of `ct.a` (`84-178 MB`). Bit-identical to `RVecCt::expand_a_level`.
    pub fn expand_rvec_a(&mut self, seed_a: &crate::xof::Digest, j: usize, k: usize, out: &DVec) -> Result<(), String> {
        let rl = self.ring.rlen();
        assert_eq!(out.len, k * rl);
        let p = self.ring.pr[j].p;
        let (gx, groups) = Self::grid(k, 64);
        let push = Push::default()
            .u32s(&[rl as u32, k as u32, 0, gx, 0, 1])
            .u64s(&[p, p.next_power_of_two().wrapping_sub(1)])
            .u64s(&Self::xof_rvec_template(seed_a, j));
        dispatch_rw!(self, "xof_a", self.p_xof, &[&out.buf], 1u32 << 0, &push.0, groups)?;
        Ok(())
    }

    /// Rows `row0 .. row0 + rows` of the `a` half of `(digit i, prime j)` into `out[..rows * n]`
    /// (`KsKey::a_rows`).
    pub fn expand_a(&mut self, seed: &crate::xof::Digest, i: usize, j: usize, row0: usize, rows: usize, out: &DVec) -> Result<(), String> {
        self.expand_a_at(seed, i, j, row0, rows, out, 0)
    }

    /// [`Self::expand_a`] writing from word `obase` of `out`.
    #[allow(clippy::too_many_arguments)]
    fn expand_a_at(&mut self, seed: &crate::xof::Digest, i: usize, j: usize, row0: usize, rows: usize, out: &DVec, obase: usize) -> Result<(), String> {
        let n = self.ring.n;
        assert!(obase + rows * n <= out.len);
        let p = self.ring.pr[j].p;
        let (gx, groups) = Self::grid(rows, 64);
        let push = Push::default()
            .u32s(&[n as u32, rows as u32, row0 as u32, gx, obase as u32, 0])
            .u64s(&[p, p.next_power_of_two().wrapping_sub(1)])
            .u64s(&Self::xof_template(seed, i, j));
        dispatch_rw!(self, "xof_a", self.p_xof, &[&out.buf], 1u32 << 0, &push.0, groups)?;
        Ok(())
    }

    /// `u_0 += <digits, b>`, `u_1 += <digits, a>` modulo `Q P` for an `R2` key on `R2` data
    /// (`C127CtCt::ks_acc_r2key`), tile by tile. With `first`, `u` is written without being read.
    pub fn ks_acc_r2key(&mut self, c: &[DVec], digits: &[Vec<Option<DVec>>], key: &DevKey, u: &DevQp, first: bool) -> Result<(), String> {
        let n = self.ring.n;
        let rows = self.ring.r2len() / n;
        if let Some(a) = &key.a {
            // Resident `a`: one dispatch per prime over the whole component.
            let count = rows * n;
            let (gx, groups) = Self::grid(count, 64);
            for j in 0..=self.ring.l {
                let dig = |i: usize| digits[i][j].as_ref().unwrap_or(&c[i]);
                let push = Push::default().u32s(&[count as u32, gx, self.pb(j), 0, 0, first as u32]);
                let bufs = [
                    &dig(0).buf, &dig(1).buf, &key.b[0][j].buf, &key.b[1][j].buf, &a[0][j].buf, &a[1][j].buf, &u[0][j].buf, &u[1][j].buf,
                    &self.tab,
                ];
                dispatch_rw!(self, "ks_ip", self.p_ip, &bufs, (1u32 << 6) | (1u32 << 7), &push.0, groups)?;
            }
            return Ok(());
        }
        let tile = self.tile_rows.min(rows);
        let a_tile = match self.a_tile.take() {
            Some(t) if t[0].len >= tile * n => t,
            stale => {
                if let Some(t) = stale {
                    t.into_iter().for_each(|v| self.free(v));
                }
                [self.alloc(tile * n)?, self.alloc(tile * n)?]
            }
        };
        let dig = |i: usize, j: usize| digits[i][j].as_ref().unwrap_or(&c[i]);
        let mut result = Ok(());
        'outer: for j in 0..=self.ring.l {
            for row0 in (0..rows).step_by(tile) {
                let nrows = tile.min(rows - row0);
                for (i, at) in a_tile.iter().enumerate() {
                    if let Err(e) = self.expand_a(&key.seed_a, i, j, row0, nrows, at) {
                        result = Err(e);
                        break 'outer;
                    }
                }
                let count = nrows * n;
                let (gx, groups) = Self::grid(count, 64);
                let push = Push::default().u32s(&[count as u32, gx, self.pb(j), (row0 * n) as u32, 0, first as u32]);
                let bufs = [
                    &dig(0, j).buf, &dig(1, j).buf, &key.b[0][j].buf, &key.b[1][j].buf, &a_tile[0].buf, &a_tile[1].buf, &u[0][j].buf,
                    &u[1][j].buf, &self.tab,
                ];
                match dispatch_rw!(self, "ks_ip", self.p_ip, &bufs, (1u32 << 6) | (1u32 << 7), &push.0, groups) {
                    Ok(()) => {}
                    Err(e) => {
                        result = Err(e);
                        break 'outer;
                    }
                }
            }
        }
        self.a_tile = Some(a_tile);
        result
    }

    /// `ks_ntt.comp` for prime `j`: `u (+)= sum_s <src_s, key_s>` over `(data, kb, ka, needs column NTT)`
    /// sources (at most four), `u` written without being read when `first`.
    fn ks_ntt(&mut self, j: usize, srcs: &[(&DVec, &DVec, &DVec, bool)], u: [&DVec; 2], first: bool) -> Result<(), String> {
        let n = self.ring.n;
        assert!((1..=4).contains(&srcs.len()));
        if n * n.min(4096 / n) < 256 {
            return Err(format!("ks_ntt.comp needs a column strip of at least 256 points; n = {n} gives {}", n * n.min(4096 / n)));
        }
        let logs = n.min(4096 / n).trailing_zeros();
        let ngroups = DEG_W * (n >> logs);
        let (gx, groups) = Self::grid(ngroups, 1);
        let at = |k: usize| srcs[k.min(srcs.len() - 1)];
        let mask = srcs.iter().enumerate().fold(0u32, |m, (k, s)| m | (s.3 as u32) << k);
        let push = Push::default().u32s(&[n as u32, n.trailing_zeros(), self.pb(j), gx, ngroups as u32, logs, srcs.len() as u32, mask, first as u32]);
        let bufs = [
            &at(0).0.buf, &at(1).0.buf, &at(2).0.buf, &at(3).0.buf, &at(0).1.buf, &at(1).1.buf, &at(2).1.buf, &at(3).1.buf,
            &at(0).2.buf, &at(1).2.buf, &at(2).2.buf, &at(3).2.buf, &u[0].buf, &u[1].buf, &self.tab,
        ];
        dispatch_rw!(self, "ks_ntt", self.p_ks_ntt, &bufs, (1u32 << 12) | (1u32 << 13), &push.0, groups)
    }

    /// The fused accumulation of the `R2` keys `keys[k]` over the digits `digits[k]` of `c[k]` (left by
    /// [`Self::mod_up_ex`] before their column pass) into `u`, one `ks_ntt` dispatch per prime.
    fn ks_acc_fused(&mut self, c: &[&[DVec]], digits: &[&Vec<Vec<Option<DVec>>>], keys: &[&DevKey], u: &DevQp, first: bool) -> Result<(), String> {
        let mut a_of = Vec::new();
        for k in keys {
            a_of.push(k.a.as_ref().ok_or("ks_ntt.comp needs resident key a halves (upload_key(.., true))")?);
        }
        for j in 0..=self.ring.l {
            let mut srcs = Vec::with_capacity(2 * keys.len());
            for (k, key) in keys.iter().enumerate() {
                for i in 0..self.ring.l {
                    let (d, tr) = match &digits[k][i][j] {
                        Some(d) => (d, true),
                        None => (&c[k][i], false),
                    };
                    srcs.push((d, &key.b[i][j], &a_of[k][i][j], tr));
                }
            }
            self.ks_ntt(j, &srcs, [&u[0][j], &u[1][j]], first)?;
        }
        Ok(())
    }

    /// The `fuse_ip` form of [`Self::relin_accumulate`], into the fresh accumulators `u`.
    fn relin_accumulate_fused(&mut self, c2: &[DVec], c3: &[DVec], k_z: SzKey<'_>, k_xz: &DevKey, u: &DevQp) -> Result<(), String> {
        match k_z {
            SzKey::Hybrid(kz) => {
                let d2 = self.mod_up_ex(c2, Shape::R2, false)?;
                let d3 = match self.mod_up_ex(c3, Shape::R2, false) {
                    Ok(d) => d,
                    Err(e) => {
                        self.free_digits(d2);
                        return Err(e);
                    }
                };
                let r = self.ks_acc_fused(&[c2, c3], &[&d2, &d3], &[kz, k_xz], u, true);
                self.free_digits(d2);
                self.free_digits(d3);
                r
            }
            SzKey::Galois(gk) => {
                self.untwist_s_z(c2, gk, u)?;
                let d3 = self.mod_up_ex(c3, Shape::R2, false)?;
                let r = self.ks_acc_fused(&[c3], &[&d3], &[k_xz], u, false);
                self.free_digits(d3);
                r
            }
        }
    }

    /// The tables of a basis conversion on the device (`rns_bconv::Bconv::table` and `byte_table`).
    pub fn upload_bconv(&mut self, bc: &crate::rns_bconv::Bconv) -> Result<DevBconv, String> {
        let t = self.upload(&bc.table())?;
        let w = bc.byte_table();
        let packed: Vec<u64> = w.chunks(2).map(|c| c[0] as u64 | (c.get(1).copied().unwrap_or(0) as u64) << 32).collect();
        let tb = match self.upload(&packed) {
            Ok(tb) => tb,
            Err(e) => {
                self.free(t);
                return Err(e);
            }
        };
        Ok(DevBconv { alpha: bc.alpha(), beta: bc.beta(), t, tb })
    }

    pub fn free_bconv(&mut self, b: DevBconv) {
        self.free(b.t);
        self.free(b.tb);
    }

    /// `y = Bconv::convert(x)` for `npts` points (`x`: `alpha` limbs, `y`: `beta` limbs, limb-major), through
    /// `bconv_i8.comp` (byte-sliced int8 dot products) or `bconv.comp` (64-bit words).
    pub fn bconv(&mut self, b: &DevBconv, x: &DVec, y: &DVec, npts: usize, int8: bool) -> Result<(), String> {
        assert!(x.len >= b.alpha * npts && y.len >= b.beta * npts && b.alpha <= crate::rns_bconv::MAX_ALPHA);
        let (pipe, label) = if int8 {
            (self.p_bconv_i8.ok_or("bconv_i8.comp needs packed int8 dot products, which this device lacks")?, "bconv_i8")
        } else {
            (self.p_bconv, "bconv")
        };
        let (gx, groups) = Self::grid(npts, 64);
        let push = Push::default().u32s(&[npts as u32, b.alpha as u32, b.beta as u32, gx]);
        dispatch_rw!(self, label, pipe, &[&x.buf, &y.buf, &b.t.buf, &b.tb.buf], 1u32 << 1, &push.0, groups)
    }

    pub fn alloc_qp(&mut self, len: usize) -> Result<DevQp, String> {
        let mut mk = || (0..=self.ring.l).map(|_| self.alloc(len)).collect::<Result<Vec<_>, _>>();
        Ok([mk()?, mk()?])
    }

    /// `u` modulo `Q P` with `u_0 + u_1 s_X = P (c_2 s_Z + c_3 s_X s_Z) + t N` (`C127CtCt::relin_accumulate`,
    /// `RelinMode::HybridR2`).
    pub fn relin_accumulate<'k>(&mut self, c2: &[DVec], c3: &[DVec], k_z: impl Into<SzKey<'k>>, k_xz: &DevKey) -> Result<DevQp, String> {
        let u = self.alloc_qp(self.ring.r2len())?;
        if self.fuse_ip {
            if let Err(e) = self.relin_accumulate_fused(c2, c3, k_z.into(), k_xz, &u) {
                let [u0, u1] = u;
                u0.into_iter().chain(u1).for_each(|v| self.free(v));
                return Err(e);
            }
            return Ok(u);
        }
        match k_z.into() {
            SzKey::Hybrid(kz) => {
                let digits = self.mod_up(c2, Shape::R2)?;
                self.ks_acc_r2key(c2, &digits, kz, &u, true)?;
                self.free_digits(digits);
            }
            SzKey::Galois(gk) => self.untwist_s_z(c2, gk, &u)?,
        }
        let digits = self.mod_up(c3, Shape::R2)?;
        self.ks_acc_r2key(c3, &digits, k_xz, &u, false)?;
        self.free_digits(digits);
        Ok(u)
    }

    /// `(c_0, c_1) += ModDown(relin_accumulate(c_2, c_3))` in place (`C127CtCt::relinearize`, `HybridR2`).
    pub fn relinearize<'k>(&mut self, c: &[Vec<DVec>; 4], k_z: impl Into<SzKey<'k>>, k_xz: &DevKey, t: u64) -> Result<(), String> {
        let u = self.relin_accumulate(&c[2], &c[3], k_z, k_xz)?;
        let ks = self.mod_down_pair(u, Shape::R2, t)?;
        for (comp, kc) in ks.into_iter().enumerate() {
            for (j, v) in kc.into_iter().enumerate() {
                self.add_assign(j, &c[comp][j], &v)?;
                self.free(v);
            }
        }
        Ok(())
    }
}

impl GpuFhe<'_> {
    /// Uploads `ct.b` to device VRAM, and expands `ct.a` directly on the GPU via `xof_a.comp` whenever
    /// `ct.seed_a` is present (saving 2x PCIe upload bandwidth!). Falls back to uploading `ct.a` when unseeded.
    pub fn upload_rvec(&mut self, ct: &RVecCt) -> Result<DevRVec, String> {
        let b = ct.b.iter().map(|v| self.upload(v)).collect::<Result<_, _>>()?;
        let a = if let Some(seed_a) = &ct.seed_a {
            let rl = self.ring.rlen();
            let mut out = Vec::with_capacity(ct.b.len());
            for j in 0..ct.b.len() {
                let dv = self.alloc(ct.k * rl)?;
                self.expand_rvec_a(seed_a, j, ct.k, &dv)?;
                out.push(dv);
            }
            out
        } else {
            ct.a.iter().map(|v| self.upload(v)).collect::<Result<_, _>>()?
        };
        Ok(DevRVec { k: ct.k, b, a })
    }

    pub fn free_rvec(&mut self, ct: DevRVec) {
        ct.b.into_iter().chain(ct.a).for_each(|v| self.free(v));
    }

    /// Operand rows `row0 .. row0 + nrows` of every slot from one ciphertext component (`gather.comp`).
    fn gather(&mut self, src: &DVec, dst: &DVec, kdim: usize, rtot: usize, row0: usize, nrows: usize) -> Result<(), String> {
        let n = self.ring.n;
        assert!(src.len == kdim * DEG_W * n && dst.len == DEG_W * rtot * kdim && row0 + nrows <= rtot && nrows <= n);
        let (gx, groups) = Self::grid(DEG_W * nrows * kdim, 64);
        let push = Push::default().u32s(&[n as u32, kdim as u32, rtot as u32, row0 as u32, nrows as u32, gx]);
        dispatch_rw!(self, "gather", self.p_gather, &[&src.buf, &dst.buf], 1u32 << 1, &push.0, groups)?;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn gemm(&mut self, j: usize, gl: &DVec, gr: &DVec, cols: usize, kdim: usize, mode: u32, r: usize, rp: usize, out: [&DVec; 4]) -> Result<(), String> {
        let n = self.ring.n;

        let push = Push::default().u32s(&[n as u32, cols as u32, kdim as u32, self.pb(j), mode, r as u32, rp as u32]);
        let (pipe, (tr, tc), label) = if self.gemm_i8 {
            (self.p_gemm_i8.ok_or("gemm_i8 needs shaderIntegerDotProduct")?, self.gemm_i8_tile, "gemm_i8")
        } else {
            (self.p_gemm, (64, 64), "gemm")
        };
        let groups = [cols.div_ceil(tc) as u32, (2 * n).div_ceil(tr) as u32, DEG_W as u32];
        let bufs = [&gl.buf, &gr.buf, &out[0].buf, &out[1].buf, &out[2].buf, &out[3].buf, &self.tab];
        dispatch_rw!(self, label, pipe, &bufs, 0b0011_1100, &push.0, groups)?;
        Ok(())
    }

    /// `left (x) right` over `R2`: `c[component][prime]` (`C127CtCt::tensor`).
    pub fn tensor(&mut self, left: &DevRVec, right: &DevRVec) -> Result<[Vec<DVec>; 4], String> {
        let (n, kdim) = (self.ring.n, left.k);
        assert_eq!(right.k, kdim);
        let n2 = 2 * n;
        let (gl, gr) = (self.alloc(DEG_W * n2 * kdim)?, self.alloc(DEG_W * n2 * kdim)?);
        let mut c: [Vec<DVec>; 4] = Default::default();
        for j in 0..self.ring.l {
            for (ct, g) in [(left, &gl), (right, &gr)] {
                self.gather(&ct.b[j], g, kdim, n2, 0, n)?;
                self.gather(&ct.a[j], g, kdim, n2, n, n)?;
            }
            let out: Vec<DVec> = (0..4).map(|_| self.alloc(self.ring.r2len())).collect::<Result<_, _>>()?;
            self.gemm(j, &gl, &gr, n2, kdim, 0, 0, 0, [&out[0], &out[1], &out[2], &out[3]])?;
            for (cc, o) in c.iter_mut().zip(out) {
                cc.push(o);
            }
        }
        self.free(gl);
        self.free(gr);
        Ok(c)
    }

    /// The rank-`r` stage-1 tensor: `(c01, c23)` with `c_0, c_1` as their first `r` `Z`-coefficients
    /// (`C127CtCt::tensor_rank`).
    #[allow(clippy::type_complexity)]
    pub fn tensor_rank(&mut self, left: &DevRVec, right: &DevRVec, r: usize) -> Result<([Vec<DVec>; 2], [Vec<DVec>; 2]), String> {
        let (n, rl, kdim) = (self.ring.n, self.ring.rlen(), left.k);
        assert!(right.k == kdim && r <= n);
        let rp = r.next_multiple_of(4);
        let (n2, cols) = (2 * n, rp + n);
        let (gl, gr) = (self.alloc(DEG_W * n2 * kdim)?, self.alloc(DEG_W * cols * kdim)?);
        let (mut c01, mut c23): ([Vec<DVec>; 2], [Vec<DVec>; 2]) = Default::default();
        for j in 0..self.ring.l {
            // `b_v` with `Z` in the coefficient domain: one inverse NTT per row.
            let bz = self.copy(&right.b[j])?;
            self.ntt("ntt_rows", j, &bz, false, true)?;
            self.gather(&left.b[j], &gl, kdim, n2, 0, n)?;
            self.gather(&left.a[j], &gl, kdim, n2, n, n)?;
            self.gather(&bz, &gr, kdim, cols, 0, r)?;
            self.gather(&right.a[j], &gr, kdim, cols, rp, n)?;
            self.free(bz);
            let o01 = [self.alloc(r * rl)?, self.alloc(r * rl)?];
            let o23 = [self.alloc(self.ring.r2len())?, self.alloc(self.ring.r2len())?];
            self.gemm(j, &gl, &gr, cols, kdim, 1, r, rp, [&o01[0], &o01[1], &o23[0], &o23[1]])?;
            for (cc, o) in c01.iter_mut().zip(o01).chain(c23.iter_mut().zip(o23)) {
                cc.push(o);
            }
        }
        self.free(gl);
        self.free(gr);
        Ok((c01, c23))
    }
}

impl GpuFhe<'_> {
    /// Packs raw signed `int8` weights `w` (`k x n_out`) four consecutive `k` per `u32` (NO `+128` offset —
    /// `gemm_pt.comp` and `gemm_pt32.comp` use signed `u7 x i8` packed dot4 directly!).
    pub fn upload_weights(&mut self, w: &[i8], k: usize, n_out: usize) -> Result<DevWeights, String> {
        assert_eq!(w.len(), k * n_out);
        let k4 = k.div_ceil(4);
        let mut words = vec![0u32; n_out * k4];
        for kk in 0..k {
            for j in 0..n_out {
                words[j * k4 + kk / 4] |= (w[kk * n_out + j] as u8 as u32) << (8 * (kk % 4));
            }
        }
        let packed: Vec<u64> = words.chunks(2).map(|c| c[0] as u64 | (c.get(1).copied().unwrap_or(0) as u64) << 32).collect();
        let max_col_l1 = crate::c127_coeff_gemm::max_col_l1(w, k, n_out);
        Ok(DevWeights { k, n_out, max_col_l1, k4, buf: self.upload(&packed)? })
    }

    pub fn free_weights(&mut self, w: DevWeights) {
        self.free(w.buf);
    }

    /// `out[j][i] = sum_k w[k][j] src[k][i] mod p_j` for `rows` points (`gemm_pt.comp`: signed `u7 x i8`
    /// dot4 + 2D Infinity-Cache workgroup swizzling, ZERO `colsum()` pass!), the device form of
    /// `c127_coeff_gemm::coeff_gemm_residues`.
    pub fn gemm_pt(&mut self, j: usize, src: &DVec, rows: usize, w: &DevWeights, out: &DVec) -> Result<(), String> {
        let pipe = self.p_gemm_pt.ok_or("gemm_pt needs shaderIntegerDotProduct")?;
        if src.len != w.k * rows || out.len != w.n_out * rows {
            return Err(format!("gemm_pt: buffers of {} and {} words for K = {}, n_out = {}, {rows} points", src.len, out.len, w.k, w.n_out));
        }
        // The kernel indexes in u32: k rows + i, j rows + i, j k4 + k / 4.
        if [w.k * rows, w.n_out * rows, w.n_out * w.k4].iter().any(|&v| v >= 1 << 32) {
            return Err(format!("gemm_pt: K = {}, n_out = {}, {rows} points overflow the kernel's 32-bit indices", w.k, w.n_out));
        }
        let pb = self.pb(j);
        let (tr, tc) = self.gemm_pt_tile;
        let n_rtiles = rows.div_ceil(tr) as u32;
        let n_ctiles = w.n_out.div_ceil(tc) as u32;
        let swz = self.gemm_pt_swizzle.max(1).min(n_rtiles.max(1));
        let push = Push::default().u32s(&[rows as u32, w.k as u32, w.n_out as u32, pb, w.k4 as u32, swz]);
        let bufs = [&src.buf, &w.buf.buf, &out.buf, &self.tab];
        dispatch_rw!(self, "gemm_pt", pipe, &bufs, 1u32 << 2, &push.0, [n_ctiles * swz, n_rtiles.div_ceil(swz), 1])?;
        Ok(())
    }

    /// `C127CtCt::matmul_plain` on the device: output ciphertext `j` is `sum_k W_kj ct_k`, per prime and
    /// component. `coeff_bound` is the input's worst-case decrypted coefficient (as in `ChannelOperand`); the call
    /// is refused when `max_j ||W_j||_1` times it does not stay below `Q / 2`, and returns the output's bound.
    pub fn matmul_plain(&mut self, x: &DevRVec, w: &DevWeights, coeff_bound: f64) -> Result<(DevRVec, f64), String> {
        if x.k != w.k {
            return Err(format!("matmul_plain: {} ciphertexts against K = {}", x.k, w.k));
        }
        let out_bound = w.max_col_l1 as f64 * coeff_bound;
        let lq = self.ring.log2_q(x.b.len());
        if !(coeff_bound >= 0.0 && out_bound.log2() < lq - 1.0) {
            return Err(format!("matmul_plain: output bound 2^{:.1} does not fit Q / 2", out_bound.log2()));
        }
        let rl = self.ring.rlen();
        // Flush between individual `gemm_pt` dispatches on large matrices (e.g. 9216 x 5120 x 5120) so
        // multiple multi-hundred-ms GEMMs never stack into a single GPU watchdog-exceeding submission.
        let flush_each = self.batching() && (rl as u128 * w.k as u128 * w.n_out as u128) >= 16_000_000_000;
        let (mut b, mut a) = (Vec::with_capacity(x.b.len()), Vec::with_capacity(x.a.len()));
        for j in 0..x.b.len() {
            for (src, dst) in [(&x.b[j], &mut b), (&x.a[j], &mut a)] {
                let o = self.alloc(w.n_out * rl)?;
                self.gemm_pt(j, src, rl, w, &o)?;
                if flush_each {
                    self.flush_batch()?;
                }
                dst.push(o);
            }
        }
        Ok((DevRVec { k: w.n_out, b, a }, out_bound))
    }

    /// `C127CtCt::tensor_plain_rank` on the device: the `c_0, c_1` columns of the stage tensor for a plaintext
    /// right operand (`wz[prime]`, `Z` in coefficients), through the selected GEMM kernel.
    pub fn tensor_plain_rank(&mut self, left: &DevRVec, wz: &[DVec], r: usize) -> Result<DevRVec, String> {
        let (n, rl, kdim) = (self.ring.n, self.ring.rlen(), left.k);
        assert!(r <= n && wz.len() == self.ring.l);
        let (n2, rp) = (2 * n, r.next_multiple_of(4));
        let (gl, gr) = (self.alloc(DEG_W * n2 * kdim)?, self.alloc(DEG_W * rp * kdim)?);
        let (mut b, mut a) = (Vec::with_capacity(self.ring.l), Vec::with_capacity(self.ring.l));
        for j in 0..self.ring.l {
            self.gather(&left.b[j], &gl, kdim, n2, 0, n)?;
            self.gather(&left.a[j], &gl, kdim, n2, n, n)?;
            self.gather(&wz[j], &gr, kdim, rp, 0, r)?;
            let (o0, o1) = (self.alloc(r * rl)?, self.alloc(r * rl)?);
            // mode 1 with cols = rp: columns below r go to c_0 / c_1, the padding up to rp is not stored
            self.gemm(j, &gl, &gr, rp, kdim, 1, r, rp, [&o0, &o1, &o0, &o1])?;
            b.push(o0);
            a.push(o1);
        }
        self.free(gl);
        self.free(gr);
        Ok(DevRVec { k: r, b, a })
    }
}

/// An `R`-sized key-switching key on the device, both halves (`a` expanded there from the seed).
pub struct DevRKey {
    b: Vec<Vec<DVec>>,
    a: Vec<Vec<DVec>>,
}

/// Several `R`-sized keys back to back (key `k` at word `k 18 n` of each `(digit, prime)` half), for the
/// per-orbit keys of [`RelinMode::GaloisBsgs`].
pub struct DevRKeys {
    keys: DevRKey,
}

/// The orbit keys and index tables of [`RelinMode::GaloisBsgs`] on the device.
pub struct DevGalois {
    baby: DevRKeys,
    giant: DevRKeys,
    /// Per orbit: baby key index; giant key index or `u32::MAX` (no giant step).
    kidx_baby: DVec,
    kidx_giant: DVec,
    /// Per prime `j < self.ring.l`: gather table `x' n + z_g(x')`, by `o n + x`.
    gather: Vec<DVec>,
    /// Per prime `j <= self.ring.l`: `(X -> X^G)` index of `x` for orbit `o`'s giant element, by `o n + x`.
    perm_giant: Vec<DVec>,
    /// Per prime `j <= self.ring.l`: the orbit of the point `(x, z)`, by `x n + z`.
    orbit_of: Vec<DVec>,
    /// The plaintext modulus the keys were made for (orbit noise is a multiple of `t n`).
    t: u64,
}

/// The key that switches `c_2 s_Z` back to `s_X`.
pub enum DevSz {
    Hybrid(DevKey),
    Galois(DevGalois),
}

/// A borrowed [`DevSz`] (an `R2` key converts into the `HybridR2` case).
#[derive(Clone, Copy)]
pub enum SzKey<'a> {
    Hybrid(&'a DevKey),
    Galois(&'a DevGalois),
}

impl<'a> From<&'a DevKey> for SzKey<'a> {
    fn from(k: &'a DevKey) -> Self {
        SzKey::Hybrid(k)
    }
}

impl<'a> From<&'a DevSz> for SzKey<'a> {
    fn from(k: &'a DevSz) -> Self {
        match k {
            DevSz::Hybrid(k) => SzKey::Hybrid(k),
            DevSz::Galois(g) => SzKey::Galois(g),
        }
    }
}

/// Every evaluation key of the LoRA forward pass.
pub struct DevKeys {
    pub k_z: DevSz,
    pub k_xz: DevKey,
    /// `sigma^j` for `j` in `TRACE_STEPS`.
    pub k_sigma: Vec<DevRKey>,
}

impl GpuFhe<'_> {
    /// Uploads the `b` half of an `R`-sized key and expands its `a` half on the device.
    pub fn upload_rkey(&mut self, key: &KsKey) -> Result<DevRKey, String> {
        assert_eq!(key.shape, KeyShape::R);
        let (mut b, mut a) = (Vec::with_capacity(self.ring.l), Vec::with_capacity(self.ring.l));
        for (i, bi) in key.b.iter().enumerate() {
            let (mut rb, mut ra) = (Vec::with_capacity(self.ring.l + 1), Vec::with_capacity(self.ring.l + 1));
            for (j, bij) in bi.iter().enumerate() {
                rb.push(self.upload(bij)?);
                let v = self.alloc(self.ring.rlen())?;
                self.expand_a(&key.seed_a, i, j, 0, DEG_W, &v)?;
                ra.push(v);
            }
            b.push(rb);
            a.push(ra);
        }
        Ok(DevRKey { b, a })
    }

    /// All keys of `fhe`, either relinearization mode; `resident_a` as in [`Self::upload_key`] (orbit and
    /// trace keys are `R`-sized and always resident).
    pub fn upload_keys(&mut self, fhe: &C127CtCt, resident_a: bool) -> Result<DevKeys, String> {
        let k_z = match fhe.mode {
            RelinMode::HybridR2 => DevSz::Hybrid(self.upload_key(fhe.keys.k_z.as_ref().ok_or("HybridR2 without an s_Z key")?, resident_a)?),
            RelinMode::GaloisBsgs => DevSz::Galois(self.upload_galois(fhe.keys.galois.as_ref().ok_or("GaloisBsgs without orbit keys")?, fhe.t())?),
        };
        let k_xz = self.upload_key(&fhe.keys.k_xz, resident_a)?;
        let k_sigma = fhe.keys.k_sigma.iter().map(|k| self.upload_rkey(k)).collect::<Result<_, _>>()?;
        Ok(DevKeys { k_z, k_xz, k_sigma })
    }

    pub fn free_keys(&mut self, keys: DevKeys) {
        match keys.k_z {
            DevSz::Hybrid(k) => self.free_key(k),
            DevSz::Galois(g) => self.free_galois(g),
        }
        self.free_key(keys.k_xz);
        for k in keys.k_sigma {
            k.b.into_iter().chain(k.a).flatten().for_each(|v| self.free(v));
        }
    }

    /// `u_c += <sigma^rot(digits), key_c>` on `k` `R` elements (`C127CtCt::ks_acc_rkey` with one key for every
    /// element); `c1` is the polynomial the digits were taken from.
    #[allow(clippy::too_many_arguments)]
    fn ks_acc_rkey(&mut self, c1: &[DVec], digits: &[Vec<Option<DVec>>], rot: usize, key: &DevRKey, u: &DevQp, first: bool) -> Result<(), String> {
        self.ks_acc_rkey_ex(c1, digits, rot, key, None, u, first)
    }

    /// [`Self::ks_acc_rkey`]; with `kidx`, element `blk` uses key `kidx[blk]` of the concatenated keys in `key`
    /// (`u32::MAX` skips the element).
    #[allow(clippy::too_many_arguments)]
    fn ks_acc_rkey_ex(&mut self, c1: &[DVec], digits: &[Vec<Option<DVec>>], rot: usize, key: &DevRKey, kidx: Option<&DVec>, u: &DevQp, first: bool) -> Result<(), String> {
        let n = self.ring.n;
        let count = c1[0].len;
        let (gx, groups) = Self::grid(count, 64);
        for j in 0..=self.ring.l {
            let dig = |i: usize| digits[i][j].as_ref().unwrap_or(&c1[i]);
            let push = Push::default().u32s(&[count as u32, gx, self.pb(j), n as u32, (rot % DEG_W) as u32, first as u32, 0, kidx.is_some() as u32]);
            let kb = kidx.map_or(&self.tab, |k| &k.buf);
            let bufs = [
                &dig(0).buf, &dig(1).buf, &key.b[0][j].buf, &key.b[1][j].buf, &key.a[0][j].buf, &key.a[1][j].buf, &u[0][j].buf, &u[1][j].buf,
                &self.tab, kb,
            ];
            dispatch_rw!(self, "ks_ip_r", self.p_ip_r, &bufs, (1u32 << 6) | (1u32 << 7), &push.0, groups)?;
        }
        Ok(())
    }

    /// `dst += sigma^rot(src)` modulo prime `j` on `R` elements (slot planes rotated left by `rot`).
    fn rot_add(&mut self, j: usize, dst: &DVec, src: &DVec, rot: usize) -> Result<(), String> {
        let (gx, groups) = Self::grid(dst.len, 64);
        let push = Push::default().u32s(&[dst.len as u32, gx, self.pb(j), self.ring.n as u32, (rot % DEG_W) as u32, 0, 1, 0]);
        // Mode 1 reads binding 0 and updates binding 6; the others only need to be valid buffers.
        let bufs = [&src.buf, &src.buf, &src.buf, &src.buf, &src.buf, &src.buf, &dst.buf, &src.buf, &self.tab, &self.tab];
        dispatch_rw!(self, "rot_add", self.p_ip_r, &bufs, 1u32 << 6, &push.0, groups)?;
        Ok(())
    }

    /// `ct + sum_{s in steps} sigma^s(ct)` on `k` `R`-ciphertexts (`C127CtCt::add_automorphisms`).
    fn add_automorphisms(&mut self, ct: &DevRVec, steps: &[usize], keys: &DevKeys, t: u64) -> Result<DevRVec, String> {
        let shape = Shape::RVec(ct.k);
        let digits = self.mod_up(&ct.a, shape)?;
        let u = self.alloc_qp(shape.len(self.ring))?;
        for (idx, &st) in steps.iter().enumerate() {
            let ki = TRACE_STEPS.iter().position(|&s| s == st).expect("no key for this automorphism");
            self.ks_acc_rkey(&ct.a, &digits, st, &keys.k_sigma[ki], &u, idx == 0)?;
        }
        self.free_digits(digits);
        let ks = self.mod_down_pair(u, shape, t)?;
        let (mut b, mut a) = (Vec::with_capacity(self.ring.l), Vec::with_capacity(self.ring.l));
        let [ks0, ks1] = ks;
        for (j, (k0, k1)) in ks0.into_iter().zip(ks1).enumerate() {
            let (ob, oa) = (self.copy(&ct.b[j])?, self.copy(&ct.a[j])?);
            for &st in steps {
                self.rot_add(j, &ob, &ct.b[j], st)?;
            }
            self.add_assign(j, &ob, &k0)?;
            self.add_assign(j, &oa, &k1)?;
            self.free(k0);
            self.free(k1);
            b.push(ob);
            a.push(oa);
        }
        Ok(DevRVec { k: ct.k, b, a })
    }

    /// Trace over `W` of `k` `R`-ciphertexts: three hoisted key-switch passes (`C127CtCt::trace_w_rvec`).
    pub fn trace_w_rvec(&mut self, ct: &DevRVec, keys: &DevKeys, t: u64) -> Result<DevRVec, String> {
        let s1 = self.add_automorphisms(ct, &[9], keys, t)?;
        let s2 = self.add_automorphisms(&s1, &[3, 6], keys, t)?;
        self.free_rvec(s1);
        let s3 = self.add_automorphisms(&s2, &[1, 2], keys, t)?;
        self.free_rvec(s2);
        Ok(s3)
    }

    /// The first `r` `Z`-coefficients of an `R2` component as `r` `R` elements (`C127Ring::extract_cols`).
    fn extract_cols(&mut self, j: usize, v: &DVec, r: usize) -> Result<DVec, String> {
        let (n, rl) = (self.ring.n, self.ring.rlen());
        let zc = self.copy(v)?;
        self.ntt("ntt_rows", j, &zc, false, true)?;
        let out = self.alloc(r * rl)?;
        let (gx, groups) = Self::grid(r * rl, 64);
        let push = Push::default().u32s(&[n as u32, rl as u32, (r * rl) as u32, gx]);
        dispatch_rw!(self, "extract", self.p_extract, &[&zc.buf, &out.buf], 1u32 << 1, &push.0, groups)?;
        self.free(zc);
        Ok(out)
    }

    /// Rank-`r` relinearization of a stage-1 tensor; consumes `c01` and `c23`
    /// (`C127CtCt::relinearize_extract_rank`).
    pub fn relinearize_extract_rank(&mut self, c01: [Vec<DVec>; 2], c23: [Vec<DVec>; 2], r: usize, keys: &DevKeys, t: u64) -> Result<DevRVec, String> {
        let u = self.relin_accumulate(&c23[0], &c23[1], &keys.k_z, &keys.k_xz)?;
        c23.into_iter().flatten().for_each(|v| self.free(v));
        let mut ur: DevQp = Default::default();
        for (dst, uc) in ur.iter_mut().zip(u) {
            for (j, v) in uc.into_iter().enumerate() {
                dst.push(self.extract_cols(j, &v, r)?);
                self.free(v);
            }
        }
        let ks = self.mod_down_pair(ur, Shape::RVec(r), t)?;
        for (dc, kc) in c01.iter().zip(ks) {
            for (j, v) in kc.into_iter().enumerate() {
                self.add_assign(j, &dc[j], &v)?;
                self.free(v);
            }
        }
        let [b, a] = c01;
        Ok(DevRVec { k: r, b, a })
    }

    /// Final relinearization fused with the output switch; consumes the stage-2 tensor and returns the two
    /// components modulo `q_out` in the coefficient domain, canonical (`C127CtCt::relin_switch_out`, `OutCt::d`).
    pub fn relin_switch_out(&mut self, c: [Vec<DVec>; 4], keys: &DevKeys, t: u64) -> Result<[DVec; 2], String> {
        let ring = self.ring;
        let (q0, q1, p) = (self.ring.pr[0].p, self.ring.pr[1].p, self.ring.pr[self.ring.sp()].p);
        let (c0, c1, cp) = (ring.pr[0].ctx(), ring.pr[1].ctx(), ring.pr[self.ring.l].ctx());
        let u = self.relin_accumulate(&c[2], &c[3], &keys.k_z, &keys.k_xz)?;
        for (uc, cc) in u.iter().zip(&c[..2]) {
            for j in 0..self.ring.l {
                let pr = &ring.pr[j];
                self.mul_add_assign(j, &uc[j], &cc[j], pr.ctx().to_mont(p % pr.p))?;
            }
        }
        c.into_iter().flatten().for_each(|v| self.free(v));
        let pq1 = p as u128 * q1 as u128;
        let half = pq1 / 2;
        let k_delta = [
            cp.to_mont(invmod(t % p, p)),
            c1.to_mont(invmod(t % q1, q1)),
            c1.to_mont(invmod(p % q1, q1)),
            c0.to_mont(p % q0),
            c0.to_mont((pq1 % q0 as u128) as u64),
            c0.to_mont(t % q0),
            (half >> 64) as u64,
            half as u64,
        ];
        let inv = c0.to_mont(invmod((pq1 % q0 as u128) as u64, q0));
        let co = ring.pr[self.ring.out_idx()].ctx();
        let k_switch = [
            c0.to_mont(mulmod(self.ring.pr[self.ring.out_idx()].p % q0, invmod(t % q0, q0), q0)),
            co.to_mont(mulmod(self.ring.pr[self.ring.out_idx()].p - t % self.ring.pr[self.ring.out_idx()].p, invmod(q0 % self.ring.pr[self.ring.out_idx()].p, self.ring.pr[self.ring.out_idx()].p), self.ring.pr[self.ring.out_idx()].p)),
            0,
            0,
            0,
            0,
            0,
            0,
        ];
        let mut out = Vec::with_capacity(2);
        for uc in u {
            let [v0, r1, rp]: [DVec; 3] = uc.try_into().map_err(|_| "accumulator shape")?;
            self.inv(1, Shape::R2, &r1)?;
            self.inv(self.ring.l, Shape::R2, &rp)?;
            let delta = self.alloc(rp.len)?;
            let (gx, groups) = Self::grid(rp.len, 64);
            let head = |op: u32, me: &Self| [op, rp.len as u32, gx, me.pb(0), me.pb(1), me.pb(self.ring.l), me.pb(self.ring.out_idx()), 0];
            let push = Push::default().u32s(&head(0, self)).u64s(&k_delta);
            dispatch_rw!(self, "out_switch", self.p_out, &[&rp.buf, &r1.buf, &delta.buf, &self.tab], 1u32 << 2, &push.0, groups)?;
            self.inv(0, Shape::R2, &v0)?;
            self.pointwise("md_fin", OP_MD_FIN, &v0, &delta, 0, 0, [inv, 0])?;
            // The switch writes binding 1; `delta` is reused as its output.
            let push = Push::default().u32s(&head(1, self)).u64s(&k_switch);
            dispatch_rw!(self, "out_switch", self.p_out, &[&v0.buf, &delta.buf, &rp.buf, &self.tab], 1u32 << 1, &push.0, groups)?;
            self.free(v0);
            self.free(r1);
            self.free(rp);
            out.push(delta);
        }
        out.try_into().map_err(|_| "two components".to_string())
    }

    /// The server side of the encrypted rank-`r` LoRA `X A B` (`C127CtCt::lora_forward`, `HybridR2`): stage-1
    /// tensor, rank-`r` relinearization, trace, stage-2 tensor, fused relinearization and output switch, with
    /// nothing returning to the host in between.
    pub fn lora_forward(&mut self, ct_x: &DevRVec, ct_a: &DevRVec, ct_b: &DevRVec, r: usize, keys: &DevKeys, t: u64) -> Result<[DVec; 2], String> {
        let (c01, c23) = self.tensor_rank(ct_x, ct_a, r)?;
        let left = self.relinearize_extract_rank(c01, c23, r, keys, t)?;
        let traced = self.trace_w_rvec(&left, keys, t)?;
        self.free_rvec(left);
        let tc = self.tensor(&traced, ct_b)?;
        self.free_rvec(traced);
        self.relin_switch_out(tc, keys, t)
    }
}

impl GpuFhe<'_> {
    /// `u32` words on the device (packed two per 64-bit word).
    fn upload_u32(&mut self, v: &[u32]) -> Result<DVec, String> {
        let words: Vec<u64> = v.chunks(2).map(|c| c[0] as u64 | (c.get(1).copied().unwrap_or(0) as u64) << 32).collect();
        self.upload(&words)
    }

    /// `R`-sized keys concatenated: `b` halves uploaded, `a` halves expanded on the device.
    fn upload_rkeys(&mut self, keys: &[KsKey]) -> Result<DevRKeys, String> {
        let rl = self.ring.rlen();
        let total = keys.len().max(1) * rl;
        let (mut b, mut a) = (Vec::with_capacity(self.ring.l), Vec::with_capacity(self.ring.l));
        for i in 0..self.ring.l {
            let (mut rb, mut ra) = (Vec::with_capacity(self.ring.l + 1), Vec::with_capacity(self.ring.l + 1));
            for j in 0..=self.ring.l {
                let mut host = vec![0u64; total];
                for (k, key) in keys.iter().enumerate() {
                    assert_eq!(key.shape, KeyShape::R);
                    host[k * rl..(k + 1) * rl].copy_from_slice(&key.b[i][j]);
                }
                rb.push(self.upload(&host)?);
                let av = self.alloc(total)?;
                for (k, key) in keys.iter().enumerate() {
                    self.expand_a_at(&key.seed_a, i, j, 0, DEG_W, &av, k * rl)?;
                }
                ra.push(av);
            }
            b.push(rb);
            a.push(ra);
        }
        Ok(DevRKeys { keys: DevRKey { b, a } })
    }

    /// Orbit keys and the index tables of the untwist for every prime.
    pub fn upload_galois(&mut self, gk: &GaloisKeys, t: u64) -> Result<DevGalois, String> {
        let ring = self.ring;
        let n = ring.n;
        let orbits: Vec<_> = (0..n).map(|o| orbit_params(n, gk.b5, o)).collect();
        let baby = self.upload_rkeys(&gk.baby)?;
        let giant = self.upload_rkeys(&gk.giant)?;
        let kb: Vec<u32> = orbits.iter().map(|o| o.1 as u32).collect();
        let kg: Vec<u32> = orbits.iter().map(|o| o.2.checked_sub(1).map_or(u32::MAX, |m| m as u32)).collect();
        let (kidx_baby, kidx_giant) = (self.upload_u32(&kb)?, self.upload_u32(&kg)?);
        let (mut gather, mut perm_giant, mut orbit_of) = (Vec::new(), Vec::new(), Vec::new());
        for j in 0..=self.ring.l {
            if j < self.ring.l {
                let mut t = vec![0u32; n * n];
                for (o, &(g, _, _, _, ginv)) in orbits.iter().enumerate() {
                    for x in 0..n {
                        let xp = ring.galois_index(j, ginv, x);
                        t[o * n + x] = (xp * n + ring.galois_index(j, g, xp)) as u32;
                    }
                }
                gather.push(self.upload_u32(&t)?);
            }
            let mut pg = vec![0u32; n * n];
            let mut ob = vec![u32::MAX; n * n];
            for (o, &(g, _, _, big, _)) in orbits.iter().enumerate() {
                for x in 0..n {
                    pg[o * n + x] = ring.galois_index(j, big, x) as u32;
                    let z = ring.galois_index(j, g, x);
                    assert_eq!(ob[x * n + z], u32::MAX, "two orbits through one point");
                    ob[x * n + z] = o as u32;
                }
            }
            assert!(ob.iter().all(|&o| o != u32::MAX), "the orbits cover R2");
            perm_giant.push(self.upload_u32(&pg)?);
            orbit_of.push(self.upload_u32(&ob)?);
        }
        Ok(DevGalois { baby, giant, kidx_baby, kidx_giant, gather, perm_giant, orbit_of, t })
    }

    fn free_galois(&mut self, g: DevGalois) {
        for k in [g.baby, g.giant] {
            k.keys.b.into_iter().chain(k.keys.a).flatten().for_each(|v| self.free(v));
        }
        for v in [g.kidx_baby, g.kidx_giant].into_iter().chain(g.gather).chain(g.perm_giant).chain(g.orbit_of) {
            self.free(v);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn bsgs(&mut self, op: u32, a: &DVec, b: &DVec, idx: &DVec, j: usize, count: usize, first: bool, k: u64) -> Result<(), String> {
        let (gx, groups) = Self::grid(count, 64);
        let wmask = match op {
            0 | 1 => 1u32 << 1,
            2 => (1u32 << 0) | (1u32 << 1),
            _ => 1u32 << 0,
        };
        let push = Push::default().u32s(&[op, count as u32, gx, self.ring.n as u32, self.pb(j), first as u32]).u64s(&[k]);
        dispatch_rw!(self, "bsgs_index", self.p_bsgs, &[&a.buf, &b.buf, &idx.buf, &self.tab], wmask, &push.0, groups)?;
        Ok(())
    }

    /// The Galois-orbit untwist of `c s_Z` written into `u` (`C127CtCt::untwist_s_z`; `u` is overwritten, not
    /// added to): gather each orbit's `R` element, baby-step key switch, `ModDown` of the second component by
    /// `t n`, giant-step automorphism and key switch, scatter back to `R2`.
    pub fn untwist_s_z(&mut self, c: &[DVec], gk: &DevGalois, u: &DevQp) -> Result<(), String> {
        let ring = self.ring;
        let (n, rl) = (ring.n, ring.rlen());
        let shape = Shape::RVec(n);
        let len = n * rl;
        // Gather sigma_G^{-1}(p_g) for every orbit.
        let gathered: Vec<DVec> = (0..self.ring.l).map(|_| self.alloc(len)).collect::<Result<_, _>>()?;
        for j in 0..self.ring.l {
            self.bsgs(0, &c[j], &gathered[j], &gk.gather[j], j, len, false, 0)?;
        }
        // Baby step.
        let digits = self.mod_up(&gathered, shape)?;
        let v = self.alloc_qp(len)?;
        self.ks_acc_rkey_ex(&gathered, &digits, 0, &gk.baby.keys, Some(&gk.kidx_baby), &v, true)?;
        self.free_digits(digits);
        gathered.into_iter().for_each(|d| self.free(d));
        let [v0, v1] = v;
        let v1m = self.mod_down(v1, shape, ring.n as u64 * gk.t)?;
        // Giant step: w_0 = sigma_G(v_0), h = sigma_G(v_1 / P); orbits without a giant step move h P into w_1.
        let mut w0 = Vec::with_capacity(self.ring.l + 1);
        for (j, v) in v0.into_iter().enumerate() {
            let o = self.alloc(len)?;
            self.bsgs(1, &v, &o, &gk.perm_giant[j], j, len, false, 0)?;
            self.free(v);
            w0.push(o);
        }
        let mut h = Vec::with_capacity(self.ring.l);
        for (j, v) in v1m.into_iter().enumerate() {
            let o = self.alloc(len)?;
            self.bsgs(1, &v, &o, &gk.perm_giant[j], j, len, false, 0)?;
            self.free(v);
            h.push(o);
        }
        let mut w1 = Vec::with_capacity(self.ring.l + 1);
        for j in 0..=self.ring.l {
            let o = self.alloc(len)?;
            if j < self.ring.l {
                let pm = ring.pr[j].ctx().to_mont(self.ring.pr[self.ring.sp()].p % ring.pr[j].p);
                self.bsgs(2, &h[j], &o, &gk.kidx_giant, j, len, false, pm)?;
            } else {
                // Modulo P, w_1 starts at zero (P h vanishes there).
                self.bsgs(4, &o, &o, &gk.kidx_giant, j, len, false, 0)?;
            }
            w1.push(o);
        }
        let w: DevQp = [w0, w1];
        let digits = self.mod_up(&h, shape)?;
        self.ks_acc_rkey_ex(&h, &digits, 0, &gk.giant.keys, Some(&gk.kidx_giant), &w, false)?;
        self.free_digits(digits);
        h.into_iter().for_each(|d| self.free(d));
        // Scatter each orbit's R element back to its points of R2.
        for (uc, wc) in u.iter().zip(&w) {
            for j in 0..=self.ring.l {
                self.bsgs(3, &uc[j], &wc[j], &gk.orbit_of[j], j, ring.r2len(), true, 0)?;
            }
        }
        let [w0, w1] = w;
        w0.into_iter().chain(w1).for_each(|d| self.free(d));
        Ok(())
    }
}

fn mulmod(a: u64, b: u64, m: u64) -> u64 {
    ((a as u128 * b as u128) % m as u128) as u64
}

fn invmod(a: u64, m: u64) -> u64 {
    let (mut acc, mut b, mut e) = (1u64, a % m, m - 2);
    while e > 0 {
        if e & 1 == 1 {
            acc = mulmod(acc, b, m);
        }
        b = mulmod(b, b, m);
        e >>= 1;
    }
    acc
}


/// Bit-exact comparison of every device phase against the CPU path, with mutations each of which it must detect.
pub mod gate {
    use super::*;
    use crate::c127_ctct_lora::{C127CtCt, LoraShape, RelinMode, RVecCt, TensorCt, T_PRIMES};
    use crate::xof::SeedSource;

    /// One comparison: `mismatches` of `len` words differ between device and CPU.
    #[derive(Clone, Debug)]
    pub struct Check {
        pub name: String,
        pub len: usize,
        pub mismatches: usize,
    }

    /// One mutation: the gate must report a mismatch (`detected`) for the mutated input.
    #[derive(Clone, Debug)]
    pub struct Mutation {
        pub name: String,
        pub mismatches: usize,
        pub detected: bool,
    }

    #[derive(Default)]
    pub struct Report {
        pub checks: Vec<Check>,
        pub mutations: Vec<Mutation>,
    }

    impl Report {
        pub fn ok(&self) -> bool {
            !self.checks.is_empty() && self.checks.iter().all(|c| c.mismatches == 0) && self.mutations.iter().all(|t| t.detected)
        }

        fn check(&mut self, name: impl Into<String>, gpu: &[u64], cpu: &[u64]) {
            let name = name.into();
            assert_eq!(gpu.len(), cpu.len(), "{name}: length");
            self.checks.push(Check { name, len: cpu.len(), mismatches: diff(gpu, cpu) });
        }

        fn mutation(&mut self, name: &str, mismatches: usize) {
            self.mutations.push(Mutation { name: name.into(), mismatches, detected: mismatches > 0 });
        }
    }

    fn diff(a: &[u64], b: &[u64]) -> usize {
        a.iter().zip(b).filter(|(x, y)| x != y).count()
    }

    fn rnd(state: &mut u64, len: usize, p: u64) -> Vec<u64> {
        (0..len)
            .map(|_| {
                *state ^= *state << 13;
                *state ^= *state >> 7;
                *state ^= *state << 17;
                *state % p
            })
            .collect()
    }

    /// Step 1: the RNS NTT / INTT and the slot transform on every prime, both layouts, against `FastNtt` and
    /// `SlotConv`. Mutation it must detect: one corrupted forward twiddle in the device table.
    pub fn transforms(g: &mut GpuFhe, rep: &mut Report) -> Result<(), String> {
        let ring = g.ring;
        let n = ring.n;
        let mut st = 0x9E37_79B9_7F4A_7C15u64;
        for (j, pr) in ring.pr.iter().enumerate().take(ring.l + 1) {
            let src = rnd(&mut st, ring.r2len(), pr.p);
            let dv = g.upload(&src)?;
            let mut cpu = src.clone();
            for (name, cols, inverse) in [("ntt_rows", false, false), ("ntt_cols", true, false), ("intt_cols", true, true), ("intt_rows", false, true)] {
                g.ntt(if cols { "ntt_cols" } else { "ntt_rows" }, j, &dv, cols, inverse)?;
                if cols { pr.ntt_cols(&mut cpu, inverse) } else { pr.ntt_rows(&mut cpu, inverse) }
                rep.check(format!("{name} prime {j}"), &g.download(&dv)?, &cpu);
            }
            for inverse in [false, true] {
                g.slot("slot", j, &dv, n * n, inverse)?;
                pr.slot_apply(inverse, &mut cpu, n * n);
                rep.check(format!("slot {} prime {j}", if inverse { "inverse" } else { "forward" }), &g.download(&dv)?, &cpu);
            }
            // Every strip width the kernel supports at this `n`.
            let saved = (g.col_strip, g.row_strip);
            for strip in [1usize, 2, 8] {
                (g.col_strip, g.row_strip) = (strip, strip);
                g.ntt("ntt_cols", j, &dv, true, false)?;
                g.ntt("ntt_rows", j, &dv, false, true)?;
                pr.ntt_cols(&mut cpu, false);
                pr.ntt_rows(&mut cpu, true);
                rep.check(format!("ntt_cols + intt_rows prime {j}, strips of {strip}"), &g.download(&dv)?, &cpu);
            }
            (g.col_strip, g.row_strip) = saved;
            g.fwd(j, Shape::R2, &dv)?;
            ring.fwd_r2(j, &mut cpu);
            rep.check(format!("fwd_r2 prime {j}"), &g.download(&dv)?, &cpu);
            g.inv(j, Shape::R2, &dv)?;
            ring.inv_r2(j, &mut cpu);
            rep.check(format!("inv_r2 prime {j}"), &g.download(&dv)?, &cpu);
            g.free(dv);
            // `RVec` layout: 3 `R` elements.
            let shape = Shape::RVec(3);
            let mut cpu = rnd(&mut st, shape.len(ring), pr.p);
            let dv = g.upload(&cpu)?;
            g.fwd(j, shape, &dv)?;
            ring.fwd(j, shape, &mut cpu);
            rep.check(format!("fwd RVec prime {j}"), &g.download(&dv)?, &cpu);
            g.inv(j, shape, &dv)?;
            ring.inv(j, shape, &mut cpu);
            rep.check(format!("inv RVec prime {j}"), &g.download(&dv)?, &cpu);
            g.free(dv);
        }
        // Mutation: flip one bit of one forward twiddle of prime 0 (stage `m = 2`, used by half of every line).
        let good = tables(ring);
        let mut bad = good.clone();
        bad[TAB_TW + 2 * 2] ^= 1;
        g.set_tables(&bad)?;
        let pr = &ring.pr[0];
        let mut cpu = rnd(&mut st, ring.r2len(), pr.p);
        let dv = g.upload(&cpu)?;
        g.ntt("ntt_rows", 0, &dv, false, false)?;
        pr.ntt_rows(&mut cpu, false);
        rep.mutation("corrupted twiddle (prime 0, index 2, bit 0)", diff(&g.download(&dv)?, &cpu));
        g.free(dv);
        g.set_tables(&good)
    }

    fn upload_rns(g: &mut GpuFhe, c: &[Vec<u64>]) -> Result<Vec<DVec>, String> {
        c.iter().map(|v| g.upload(v)).collect()
    }

    fn free_all(g: &mut GpuFhe, v: impl IntoIterator<Item = DVec>) {
        v.into_iter().for_each(|d| g.free(d));
    }

    /// `HybridR2` keys, two operand ciphertexts with contraction length `k1` (the stage-1 operands of a LoRA
    /// with `K = 18 k1`, rank `r`) and their tensor, at the ring's size.
    pub struct Fixture<'r> {
        pub fhe: C127CtCt<'r>,
        pub ct_x: RVecCt,
        pub ct_a: RVecCt,
        /// The stage-2 right operand (`k = r`).
        pub ct_b: RVecCt,
        pub r: usize,
        pub tc: TensorCt,
    }

    pub fn fixture(ring: &C127Ring, k1: usize, rank: usize, mode: RelinMode) -> Fixture<'_> {
        let n = ring.n;
        let seeds = SeedSource::FixedForBenchmark(b"c127-gpu-gate");
        let fhe = C127CtCt::keygen(ring, T_PRIMES[0], mode, &seeds);
        let sh = LoraShape::new(n, n, 18 * k1, rank.min(n), 18 * n);
        let mut st = 1u64;
        let mut gen = |len: usize| -> Vec<i8> {
            (0..len)
                .map(|_| {
                    st ^= st << 13;
                    st ^= st >> 7;
                    st ^= st << 17;
                    ((st % 255) as i16 - 127) as i8
                })
                .collect()
        };
        let (x, a, b) = (gen(sh.t_tok * sh.k_in), gen(sh.k_in * sh.r), gen(sh.r * sh.n_out));
        fhe.check_noise(&sh);
        let ct_x = fhe.encrypt(&fhe.encode_x(&x, &sh), sh.k1, &seeds);
        let ct_a = fhe.encrypt(&fhe.encode_a(&a, &sh), sh.k1, &seeds);
        let ct_b = fhe.encrypt(&fhe.encode_b(&b, &sh), sh.r, &seeds);
        let tc = fhe.tensor(&ct_x, &ct_a);
        Fixture { fhe, ct_x, ct_a, ct_b, r: sh.r, tc }
    }

    /// Step 4: the stage tensors (`gather.comp`, `gemm.comp`) against `C127CtCt::tensor` and
    /// `C127CtCt::tensor_rank`. Mutation it must detect: one tampered coefficient of an operand ciphertext.
    pub fn tensors(g: &mut GpuFhe, fx: &Fixture, rep: &mut Report) -> Result<(), String> {
        let saved = g.gemm_i8;
        let kernels: &[bool] = if g.has_int_dot() { &[false, true] } else { &[false] };
        for &i8k in kernels {
            g.gemm_i8 = i8k;
            tensors_with(g, fx, rep, if i8k { " (int8 dot-product GEMM)" } else { "" })?;
        }
        g.gemm_i8 = saved;
        Ok(())
    }

    fn tensors_with(g: &mut GpuFhe, fx: &Fixture, rep: &mut Report, tag: &str) -> Result<(), String> {
        // Every comparison below must have gone through the selected GEMM kernel.
        let label = if g.gemm_i8 { "gemm_i8" } else { "gemm" };
        let before = g.prof.0.get(label).map_or(0, |e| e.1);
        let r = tensors_inner(g, fx, rep, tag);
        let ran = g.prof.0.get(label).map_or(0, |e| e.1) > before;
        rep.checks.push(Check { name: format!("tensor checks ran {label}{tag}"), len: 1, mismatches: (!ran) as usize });
        r
    }

    fn tensors_inner(g: &mut GpuFhe, fx: &Fixture, rep: &mut Report, tag: &str) -> Result<(), String> {
        let (dx, da) = (g.upload_rvec(&fx.ct_x)?, g.upload_rvec(&fx.ct_a)?);
        let c = g.tensor(&dx, &da)?;
        for comp in 0..4 {
            for j in 0..g.ring.l {
                rep.check(format!("tensor c{comp} prime {j}{tag}"), &g.download(&c[comp][j])?, &fx.tc.c[comp][j]);
            }
        }
        free_all(g, c.into_iter().flatten());
        let cpu = fx.fhe.tensor_rank(&fx.ct_x, &fx.ct_a, fx.r);
        let (c01, c23) = g.tensor_rank(&dx, &da, fx.r)?;
        for hx in 0..2 {
            for j in 0..g.ring.l {
                rep.check(format!("tensor_rank c{hx} (r = {}) prime {j}{tag}", fx.r), &g.download(&c01[hx][j])?, &cpu.c01[hx][j]);
                rep.check(format!("tensor_rank c{} prime {j}{tag}", 2 + hx), &g.download(&c23[hx][j])?, &cpu.c23[hx][j]);
            }
        }
        free_all(g, c01.into_iter().chain(c23).flatten());
        // Mutation: one coefficient of the right operand's `a` (prime 1) is off by one.
        let mut bad = fx.ct_a.a[1].clone();
        let pos = bad.len() / 2 + 3;
        bad[pos] = if bad[pos] == 0 { 1 } else { bad[pos] - 1 };
        g.write(&da.a[1], &bad)?;
        let c = g.tensor(&dx, &da)?;
        let mut mism = 0;
        for comp in 0..4 {
            for j in 0..g.ring.l {
                mism += diff(&g.download(&c[comp][j])?, &fx.tc.c[comp][j]);
            }
        }
        rep.mutation(&format!("tampered operand coefficient (right a, prime 1, one point off by one){tag}"), mism);
        free_all(g, c.into_iter().flatten());
        g.free_rvec(dx);
        g.free_rvec(da);
        Ok(())
    }

    /// `RelinMode::GaloisBsgs`: the orbit untwist, `relin_accumulate` and `relinearize` against the CPU on a real
    /// tensor ciphertext. Mutation it must detect: one coefficient of one baby-step key off by one.
    /// `relin_accumulate` with the key inner products fused into the digits' last NTT pass (`ks_ntt.comp`),
    /// alone and with the fused ModUp, against the CPU; that the fused form dispatches `ks_ip.comp` zero times
    /// and skips one column pass per converted digit; and a corrupted resident key word seen through it.
    pub fn fused_key_inner_product(g: &mut GpuFhe, fhe: &C127CtCt, tc: &TensorCt, rep: &mut Report) -> Result<(), String> {
        let ring = g.ring;
        let keys = g.upload_keys(fhe, true)?;
        let mode = format!("{:?}", fhe.mode);
        // R2 keys whose digits go through ks_ntt.comp: k_Z and k_XZ, or k_XZ alone under GaloisBsgs.
        let r2_keys = if fhe.mode == RelinMode::HybridR2 { 2 } else { 1 };
        let (c2, c3) = (upload_rns(g, &tc.c[2])?, upload_rns(g, &tc.c[3])?);
        let cpu_acc = fhe.relin_accumulate(&tc.c[2], &tc.c[3]);
        let count = |g: &GpuFhe, l: &str| g.prof.0.get(l).map_or(0, |e| e.1);
        let (saved_ip, saved_fuse) = (g.fuse_ip, g.fuse);
        let mut runs = Vec::new();
        for (fuse_ip, fuse) in [(false, false), (true, false), (true, true)] {
            g.poison_pool()?;
            (g.fuse_ip, g.fuse) = (fuse_ip, fuse);
            let before = ["ks_ip", "ks_ntt", "ntt_cols_digit", "ntt_cols"].map(|l| count(g, l));
            let u = g.batched(|g| g.relin_accumulate(&c2, &c3, &keys.k_z, &keys.k_xz));
            (g.fuse_ip, g.fuse) = (saved_ip, saved_fuse);
            let u = u?;
            let after = ["ks_ip", "ks_ntt", "ntt_cols_digit", "ntt_cols"].map(|l| count(g, l));
            runs.push([0, 1, 2, 3].map(|k| after[k] - before[k]));
            let tag = match (fuse_ip, fuse) {
                (false, _) => "separate inner product",
                (true, false) => "inner product in ks_ntt",
                (true, true) => "inner product in ks_ntt, fused ModUp",
            };
            let mut mism = 0;
            for comp in 0..2 {
                for j in 0..=ring.l {
                    mism += diff(&g.download(&u[comp][j])?, &cpu_acc[comp][j]);
                }
            }
            rep.checks.push(Check { name: format!("relin_accumulate ({mode}, {tag})"), len: 2 * (ring.l + 1) * ring.r2len(), mismatches: mism });
            let [u0, u1] = u;
            free_all(g, u0.into_iter().chain(u1));
        }
        let (sep, fused) = (runs[0], runs[1]);
        let expect = |ok: bool| (!ok) as usize;
        rep.checks.push(Check { name: format!("fused relin_accumulate ({mode}) dispatches ks_ip.comp zero times"), len: 1, mismatches: expect(fused[0] == 0 && sep[0] > 0) });
        rep.checks.push(Check { name: format!("fused relin_accumulate ({mode}) dispatches ks_ntt.comp once per prime"), len: 1, mismatches: expect(fused[1] == (ring.l as u64 + 1) && sep[1] == 0) });
        rep.checks.push(Check {
            name: format!("fused relin_accumulate ({mode}) runs none of the {} digit column passes, the other column passes unchanged", r2_keys * ring.l * ring.l),
            len: 1,
            mismatches: expect(sep[2] == (r2_keys * ring.l * ring.l) as u64 && fused[2] == 0 && sep[3] == fused[3]),
        });
        // One word of k_XZ's resident a half (digit 1, prime P) off by one: the fused accumulation must differ.
        let a = &keys.k_xz.a.as_ref().expect("resident a")[1][ring.l];
        let good = g.download(a)?;
        let mut bad = good.clone();
        let pos = bad.len() / 2 + 3;
        bad[pos] = if bad[pos] == 0 { 1 } else { bad[pos] - 1 };
        g.write(a, &bad)?;
        g.poison_pool()?;
        g.fuse_ip = true;
        let before = count(g, "ks_ntt");
        let u = g.batched(|g| g.relin_accumulate(&c2, &c3, &keys.k_z, &keys.k_xz));
        g.fuse_ip = saved_ip;
        let restored = g.write(a, &good);
        let u = match (u, restored) {
            (Ok(u), Ok(())) => u,
            (Err(e), Ok(())) => return Err(e),
            (Ok(u), Err(r)) => {
                let [u0, u1] = u;
                free_all(g, u0.into_iter().chain(u1));
                return Err(format!("restoring the corrupted key word failed: {r}"));
            }
            (Err(e), Err(r)) => return Err(format!("{e}; restoring the corrupted key word also failed: {r}")),
        };
        let ran = count(g, "ks_ntt") > before;
        let mut mism = 0;
        for comp in 0..2 {
            for j in 0..=ring.l {
                mism += diff(&g.download(&u[comp][j])?, &cpu_acc[comp][j]);
            }
        }
        rep.checks.push(Check { name: format!("corrupted-key run ({mode}) went through ks_ntt.comp"), len: 1, mismatches: expect(ran) });
        rep.mutation(&format!("wrong resident key a word (k_XZ, digit 1, prime P, one word off by one) through ks_ntt ({mode})"), mism);
        let [u0, u1] = u;
        free_all(g, u0.into_iter().chain(u1).chain(c2).chain(c3));
        g.free_keys(keys);
        Ok(())
    }

    /// The basis conversion (`rns_bconv`) on the device, both kernels, against the CPU reference for several
    /// `(alpha, beta)` with a partial last workgroup; with `alpha = 1` the reference is C127's `ModUp` digit
    /// extension. Mutations it must detect: one word of `M'` off by one in each kernel's table.
    pub fn bconv(g: &mut GpuFhe, rep: &mut Report) -> Result<(), String> {
        use crate::rns_bconv::{primes_below, Bconv};
        let ring = g.ring;
        let mut st = 0xB0C0_77EE_1234_5678u64;
        for i in 0..ring.l {
            let x = rnd(&mut st, 4099, ring.pr[i].p);
            let ok = Bconv::matches_c127_digit_extension(ring, i, &x);
            rep.checks.push(Check { name: format!("bconv reference, alpha = 1, equals the C127 digit extension of prime {i}"), len: 1, mismatches: (!ok) as usize });
        }
        let kernels: Vec<bool> = if g.p_bconv_i8.is_some() { vec![false, true] } else { vec![false] };
        let npts = 1000;
        for (alpha, beta) in [(1, 2), (2, 3), (3, 1), (4, 4), (5, 7), (8, 8), (16, 17), (33, 5), (64, 64)] {
            let pr = primes_below(54, alpha + beta);
            let bc = Bconv::new(&pr[..alpha], &pr[alpha..]);
            let x: Vec<u64> = (0..alpha).flat_map(|i| rnd(&mut st, npts, bc.q[i])).collect();
            let cpu = bc.convert(&x, npts);
            let db = g.upload_bconv(&bc)?;
            let dx = g.upload(&x)?;
            let dy = g.alloc(beta * npts)?;
            // Every run starts from an output of words no residue can equal, so a kernel that writes nothing (or
            // only part of y) cannot pass on what an earlier run left there.
            let poison = vec![u64::MAX; beta * npts];
            let count = |g: &GpuFhe, l: &str| g.prof.0.get(l).map_or(0, |e| e.1);
            for &int8 in &kernels {
                let label = if int8 { "bconv_i8" } else { "bconv" };
                g.write(&dy, &poison)?;
                let before = count(g, label);
                g.bconv(&db, &dx, &dy, npts, int8)?;
                let ran = count(g, label) > before;
                let name = format!("bconv alpha {alpha} beta {beta} ({})", if int8 { "int8 dot products" } else { "64-bit words" });
                rep.check(name.clone(), &g.download(&dy)?[..beta * npts], &cpu);
                rep.checks.push(Check { name: format!("{name} dispatched {label}.comp"), len: 1, mismatches: (!ran) as usize });
            }
            if (alpha, beta) == (16, 17) {
                // One M' word off by one: in the 64-bit table for bconv.comp, in its low byte for bconv_i8.comp.
                let a = alpha;
                let at = 4 * a + 3 * beta + 5 * a + 7; // M'_{7, 5}
                let mut t = bc.table();
                t[at] = if t[at] == 0 { 1 } else { t[at] - 1 };
                g.write(&db.t, &t)?;
                g.write(&dy, &poison)?;
                g.bconv(&db, &dx, &dy, npts, false)?;
                let mism = diff(&g.download(&dy)?[..beta * npts], &cpu);
                g.write(&db.t, &bc.table())?;
                rep.mutation("one word of M' off by one (bconv.comp, 64-bit words)", mism);
                if kernels.len() == 2 {
                    let mut w = bc.byte_table();
                    let a4 = a.div_ceil(4);
                    let k = (5 * 7) * a4 + 7 / 4; // [j = 5][v = 0][k = 1]: byte 3 is M'_{7, 5} low byte
                    w[k] ^= 1 << 24;
                    let packed: Vec<u64> = w.chunks(2).map(|c| c[0] as u64 | (c.get(1).copied().unwrap_or(0) as u64) << 32).collect();
                    g.write(&db.tb, &packed)?;
                    g.write(&dy, &poison)?;
                    g.bconv(&db, &dx, &dy, npts, true)?;
                    let mism = diff(&g.download(&dy)?[..beta * npts], &cpu);
                    let w = bc.byte_table();
                    let packed: Vec<u64> = w.chunks(2).map(|c| c[0] as u64 | (c.get(1).copied().unwrap_or(0) as u64) << 32).collect();
                    g.write(&db.tb, &packed)?;
                    rep.mutation("low byte of one M' word flipped (bconv_i8.comp, int8 dot products)", mism);
                }
            }
            g.free(dx);
            g.free(dy);
            g.free_bconv(db);
        }
        Ok(())
    }

    pub fn galois(g: &mut GpuFhe, fhe: &C127CtCt, tc: &TensorCt, rep: &mut Report) -> Result<(), String> {
        let ring = g.ring;
        assert_eq!(fhe.mode, RelinMode::GaloisBsgs);
        let keys = g.upload_keys(fhe, true)?;
        let DevSz::Galois(gk) = &keys.k_z else { unreachable!() };
        let c2 = upload_rns(g, &tc.c[2])?;
        let mut cpu_u = fhe.zero_qp(Shape::R2);
        fhe.untwist_s_z(&tc.c[2], &mut cpu_u);
        let u = g.alloc_qp(ring.r2len())?;
        g.untwist_s_z(&c2, gk, &u)?;
        for comp in 0..2 {
            for j in 0..=ring.l {
                rep.check(format!("untwist_s_z u{comp} prime {j}"), &g.download(&u[comp][j])?, &cpu_u[comp][j]);
            }
        }
        let [u0, u1] = u;
        free_all(g, u0.into_iter().chain(u1));
        let c3 = upload_rns(g, &tc.c[3])?;
        let cpu_acc = fhe.relin_accumulate(&tc.c[2], &tc.c[3]);
        let u = g.batched(|g| g.relin_accumulate(&c2, &c3, &keys.k_z, &keys.k_xz))?;
        for comp in 0..2 {
            for j in 0..=ring.l {
                rep.check(format!("relin_accumulate (GaloisBsgs) u{comp} prime {j}"), &g.download(&u[comp][j])?, &cpu_acc[comp][j]);
            }
        }
        let [u0, u1] = u;
        free_all(g, u0.into_iter().chain(u1));
        let cpu_relin = fhe.relinearize(TensorCt { c: tc.c.clone() });
        let c: [Vec<DVec>; 4] = [upload_rns(g, &tc.c[0])?, upload_rns(g, &tc.c[1])?, c2, c3];
        g.batched(|g| g.relinearize(&c, &keys.k_z, &keys.k_xz, fhe.t()))?;
        for comp in 0..2 {
            for j in 0..ring.l {
                rep.check(format!("relinearize (GaloisBsgs) d{comp} prime {j}"), &g.download(&c[comp][j])?, &cpu_relin.d[comp][j]);
            }
        }
        // Mutation: baby key 3, digit 1, prime 0, one coefficient of the b half off by one.
        let rl = ring.rlen();
        let host = &fhe.keys.galois.as_ref().unwrap().baby;
        let ki = 3.min(host.len() - 1);
        let mut bad: Vec<u64> = host.iter().flat_map(|k| k.b[1][0].iter().copied()).collect();
        let pos = ki * rl + rl / 2;
        bad[pos] = if bad[pos] == 0 { 1 } else { bad[pos] - 1 };
        g.write(&gk.baby.keys.b[1][0], &bad)?;
        let u = g.batched(|g| g.relin_accumulate(&c[2], &c[3], &keys.k_z, &keys.k_xz))?;
        let mut mism = 0;
        for comp in 0..2 {
            for j in 0..=ring.l {
                mism += diff(&g.download(&u[comp][j])?, &cpu_acc[comp][j]);
            }
        }
        rep.mutation("wrong baby-step orbit key (key 3, digit 1, prime 0, one coefficient off by one)", mism);
        let [u0, u1] = u;
        free_all(g, u0.into_iter().chain(u1));
        free_all(g, c.into_iter().flatten());
        g.free_keys(keys);
        Ok(())
    }

    /// The plaintext-weight GEMM over ciphertext coefficients (`gemm_pt.comp`) against
    /// `C127CtCt::matmul_plain`, one submission per kernel and as one batch, and the comparison path
    /// (`tensor_plain_rank` then `trace_w_rvec`) against `C127CtCt::matmul_plain_slots`. A separate comparison
    /// runs the kernel's fold path at the edge of its u32 bound. Mutation it must detect: one weight off by one.
    pub fn coeff_gemm(g: &mut GpuFhe, fx: &Fixture, rep: &mut Report) -> Result<(), String> {
        if !g.has_int_dot() {
            eprintln!("coefficient GEMM gate SKIPPED: the device has no packed int8 dot products");
            return Ok(());
        }
        let before = g.prof.0.get("gemm_pt").map_or(0, |e| e.1);
        let (fhe, ring) = (&fx.fhe, g.ring);
        let rl = ring.rlen();
        let seeds = SeedSource::FixedForBenchmark(b"c127-gpu-gate-pt");
        let mut st = 0x7F4A_7C15u64;
        let mut gen = |len: usize| -> Vec<i8> {
            (0..len)
                .map(|i| match i % 11 {
                    0 => -128,
                    1 => 127,
                    _ => {
                        st ^= st << 13;
                        st ^= st >> 7;
                        st ^= st << 17;
                        (st % 256) as u8 as i8
                    }
                })
                .collect()
        };
        // Neither K nor n_out is a multiple of a tile or of 4.
        let (k, n_out) = (37, 70);
        let (x, w) = (gen(rl * k), gen(k * n_out));
        let xo = fhe.encrypt_channels(&x, rl, k, &seeds);
        let cpu = fhe.matmul_plain(&xo, &w, n_out).map_err(|e| format!("gate operand: {e}"))?;
        let dx = g.upload_rvec(&xo.ct)?;
        let dw = g.upload_weights(&w, k, n_out)?;
        let (y, yb) = g.matmul_plain(&dx, &dw, xo.coeff_bound)?;
        rep.checks.push(Check { name: "matmul_plain bound equals the CPU's".into(), len: 1, mismatches: (yb != cpu.coeff_bound) as usize });
        check_rvec(g, rep, "matmul_plain (gemm_pt)", &y, &cpu.ct)?;
        g.free_rvec(y);
        let (y, _) = g.batched(|g| g.matmul_plain(&dx, &dw, xo.coeff_bound))?;
        check_rvec(g, rep, "matmul_plain (gemm_pt), one batch", &y, &cpu.ct)?;
        g.free_rvec(y);
        let mut wbad = w.clone();
        wbad[5 * n_out + 3] = if wbad[5 * n_out + 3] == 127 { 126 } else { wbad[5 * n_out + 3] + 1 };
        let dwb = g.upload_weights(&wbad, k, n_out)?;
        let (y, _) = g.matmul_plain(&dx, &dwb, xo.coeff_bound)?;
        let mut mism = 0;
        for j in 0..ring.l {
            mism += diff(&g.download(&y.b[j])?, &cpu.ct.b[j]) + diff(&g.download(&y.a[j])?, &cpu.ct.a[j]);
        }
        rep.mutation("one weight off by one (gemm_pt, row 5, column 3)", mism);
        g.free_rvec(y);
        g.free_rvec(dx);
        g.free_weights(dw);
        g.free_weights(dwb);
        // The fold path: every word p - 1 (0x3FFFFFFFD84000: bytes 3, 4 and 5 are 255) against w = 127 (offset
        // byte 255) makes diagonals 3, 4 and 5 grow by 255^2 per step. K = 131,172 crosses two folds (every 65,536 steps); without them the
        // diagonal would pass 66,051 steps, the most a u32 holds, and saturate. Column 1 is w = -128 (byte 0).
        let (rows, kbig) = (64usize, 131_172usize);
        let pr = &ring.pr[0];
        let src = vec![pr.p - 1; kbig * rows];
        let wb: Vec<i8> = (0..kbig * 2).map(|i| if i % 2 == 0 { 127 } else { -128 }).collect();
        let want: Vec<u64> = (0..2 * rows)
            .map(|o| {
                let wv = if o / rows == 0 { 127i128 } else { -128 };
                (wv * kbig as i128 * (pr.p - 1) as i128).rem_euclid(pr.p as i128) as u64
            })
            .collect();
        let (ds, dwb2, out) = (g.upload(&src)?, g.upload_weights(&wb, kbig, 2)?, g.alloc(2 * rows)?);
        g.gemm_pt(0, &ds, rows, &dwb2, &out)?;
        rep.check("gemm_pt fold path (K = 131,172, words p - 1, w = 127 and -128)", &g.download(&out)?, &want);
        g.free(ds);
        g.free(out);
        g.free_weights(dwb2);
        let ran = g.prof.0.get("gemm_pt").map_or(0, |e| e.1) > before;
        rep.checks.push(Check { name: "coefficient GEMM checks ran gemm_pt".into(), len: 1, mismatches: (!ran) as usize });
        // The comparison path, through the selected tensor GEMM and the device trace.
        let (r, k_in) = (fx.r.min(ring.n), 18 * fx.ct_x.k);
        let wp = gen(k_in * r);
        let wz = fhe.encode_plain_right(&wp, k_in, r);
        let cpu = fhe.matmul_plain_slots(&fx.ct_x, &wz, r);
        let keys = g.upload_keys(fhe, true)?;
        let dwz: Vec<DVec> = wz.iter().map(|v| g.upload(v)).collect::<Result<_, _>>()?;
        let dx = g.upload_rvec(&fx.ct_x)?;
        let c = g.tensor_plain_rank(&dx, &dwz, r)?;
        let y = g.trace_w_rvec(&c, &keys, fhe.t())?;
        check_rvec(g, rep, "matmul_plain_slots (tensor_plain_rank, trace_w_rvec)", &y, &cpu)?;
        g.free_rvec(c);
        g.free_rvec(y);
        g.free_rvec(dx);
        free_all(g, dwz);
        g.free_keys(keys);
        Ok(())
    }

    fn check_rvec(g: &mut GpuFhe, rep: &mut Report, name: &str, dev: &DevRVec, cpu: &RVecCt) -> Result<(), String> {
        for j in 0..g.ring.l {
            rep.check(format!("{name} b prime {j}"), &g.download(&dev.b[j])?, &cpu.b[j]);
            rep.check(format!("{name} a prime {j}"), &g.download(&dev.a[j])?, &cpu.a[j]);
        }
        Ok(())
    }

    /// The whole `HybridR2` LoRA forward pass, stage by stage and end to end, against `C127CtCt`:
    /// `relinearize_extract_rank`, `trace_w_rvec`, `relin_switch_out`, and [`GpuFhe::lora_forward`] against the
    /// CPU's downloadable output ciphertext. Mutation it must detect: one coefficient of one trace key off by one.
    pub fn lora(g: &mut GpuFhe, fx: &Fixture, rep: &mut Report) -> Result<(), String> {
        let (fhe, t) = (&fx.fhe, fx.fhe.t());
        let keys = g.upload_keys(fhe, true)?;
        let (dx, da, db) = (g.upload_rvec(&fx.ct_x)?, g.upload_rvec(&fx.ct_a)?, g.upload_rvec(&fx.ct_b)?);
        // Stage by stage, each device stage fed by the previous device stage.
        let cpu_left = fhe.relinearize_extract_rank(fhe.tensor_rank(&fx.ct_x, &fx.ct_a, fx.r));
        let (c01, c23) = g.tensor_rank(&dx, &da, fx.r)?;
        let left = g.relinearize_extract_rank(c01, c23, fx.r, &keys, t)?;
        check_rvec(g, rep, "relinearize_extract_rank", &left, &cpu_left)?;
        let cpu_traced = fhe.trace_w_rvec(&cpu_left);
        let traced = g.trace_w_rvec(&left, &keys, t)?;
        check_rvec(g, rep, "trace_w_rvec", &traced, &cpu_traced)?;
        g.free_rvec(left);
        let cpu_out = fhe.relin_switch_out(fhe.tensor(&cpu_traced, &fx.ct_b));
        let tc = g.tensor(&traced, &db)?;
        g.free_rvec(traced);
        let out = g.relin_switch_out(tc, &keys, t)?;
        for (comp, o) in out.iter().enumerate() {
            rep.check(format!("relin_switch_out d{comp} (mod q_out, coefficients)"), &g.download(o)?, &cpu_out.d[comp]);
        }
        free_all(g, out);
        // End to end in one call, one submission per kernel and then the whole pass as one batch.
        let out = g.lora_forward(&dx, &da, &db, fx.r, &keys, t)?;
        for (comp, o) in out.iter().enumerate() {
            rep.check(format!("lora_forward output d{comp}"), &g.download(o)?, &cpu_out.d[comp]);
        }
        free_all(g, out);
        let out = g.batched(|g| g.lora_forward(&dx, &da, &db, fx.r, &keys, t))?;
        for (comp, o) in out.iter().enumerate() {
            rep.check(format!("lora_forward output d{comp}, one batch"), &g.download(o)?, &cpu_out.d[comp]);
        }
        free_all(g, out);
        // Mutation: one coefficient of the sigma^9 trace key's b half (digit 0, prime 1) is off by one.
        let kb = &fhe.keys.k_sigma[0].b[0][1];
        let mut bad = kb.clone();
        let pos = bad.len() / 2;
        bad[pos] = if bad[pos] == 0 { 1 } else { bad[pos] - 1 };
        g.write(&keys.k_sigma[0].b[0][1], &bad)?;
        let out = g.batched(|g| g.lora_forward(&dx, &da, &db, fx.r, &keys, t))?;
        let mut mism = 0;
        for (comp, o) in out.iter().enumerate() {
            mism += diff(&g.download(o)?, &cpu_out.d[comp]);
        }
        rep.mutation("wrong trace key (sigma^9, digit 0, prime 1, one coefficient off by one), seen at the output", mism);
        free_all(g, out);
        g.free_rvec(dx);
        g.free_rvec(da);
        g.free_rvec(db);
        g.free_keys(keys);
        Ok(())
    }

    /// Steps 2 and 3: seed expansion of the key `a` half, `ModUp`, the key inner product, `ModDown` and the
    /// whole `HybridR2` relinearization on a real tensor ciphertext, each against its CPU function. Mutations it must detect: one
    /// wrong key coefficient, one tampered ciphertext coefficient.
    pub fn key_switch(g: &mut GpuFhe, fhe: &C127CtCt, tc: &TensorCt, rep: &mut Report) -> Result<(), String> {
        let ring = g.ring;
        let n = ring.n;
        let (k_z, k_xz) = (fhe.keys.k_z.as_ref().expect("HybridR2 keys"), &fhe.keys.k_xz);
        // Key `a` rows from the seed.
        let rows = ring.r2len() / n;
        let at = g.alloc(ring.r2len())?;
        for i in 0..ring.l {
            for j in 0..=ring.l {
                g.expand_a(&k_xz.seed_a, i, j, 0, rows, &at)?;
                let mut cpu = vec![0u64; ring.r2len()];
                crate::par::par_chunks_mut(&mut cpu, n, |row, dst| k_xz.a_rows(ring, i, j, row, dst));
                rep.check(format!("xof a rows digit {i} prime {j}"), &g.download(&at)?, &cpu);
            }
        }
        // A tile that starts mid-buffer, as the tiled inner product requests it.
        let (row0, nrows) = (rows / 3, rows.min(5));
        g.expand_a(&k_z.seed_a, 1, 2, row0, nrows, &at)?;
        let mut cpu = vec![0u64; nrows * n];
        k_z.a_rows(ring, 1, 2, row0, &mut cpu);
        rep.check("xof a rows tile offset", &g.download(&at)?[..nrows * n], &cpu);
        g.free(at);

        // ModUp of c_2.
        let c2 = upload_rns(g, &tc.c[2])?;
        let digits = g.mod_up(&c2, Shape::R2)?;
        let cpu_digits = fhe.mod_up(&tc.c[2], Shape::R2);
        for i in 0..ring.l {
            for j in 0..=ring.l {
                if let Some(d) = &digits[i][j] {
                    rep.check(format!("mod_up digit {i} prime {j}"), &g.download(d)?, &cpu_digits[i][j]);
                }
            }
        }
        // Key inner product with the s_Z key, whole-component tile and a small tile.
        let dk_z = g.upload_key(k_z, false)?;
        let mut cpu_u = fhe.zero_qp(Shape::R2);
        fhe.ks_acc_r2key(&cpu_digits, k_z, &mut cpu_u);
        let saved_tile = g.tile_rows;
        for tile in [saved_tile, 7.min(rows)] {
            g.tile_rows = tile;
            let u = g.alloc_qp(ring.r2len())?;
            // The small-tile run is one batch of about 12,000 dispatches, so it also exercises the batch's
            // automatic resubmission when its timestamp pool fills.
            if tile < saved_tile {
                g.batched(|g| g.ks_acc_r2key(&c2, &digits, &dk_z, &u, true))?;
            } else {
                g.ks_acc_r2key(&c2, &digits, &dk_z, &u, true)?;
            }
            for comp in 0..2 {
                for j in 0..=ring.l {
                    rep.check(format!("ks inner product u{comp} prime {j} (tile {tile} rows{})", if tile < saved_tile { ", batched" } else { "" }), &g.download(&u[comp][j])?, &cpu_u[comp][j]);
                }
            }
            let [u0, u1] = u;
            free_all(g, u0.into_iter().chain(u1));
        }
        g.tile_rows = saved_tile;
        // The same inner product with the `a` half resident on the device.
        let dk_res = g.upload_key(k_z, true)?;
        let u = g.alloc_qp(ring.r2len())?;
        g.ks_acc_r2key(&c2, &digits, &dk_res, &u, true)?;
        for comp in 0..2 {
            for j in 0..=ring.l {
                rep.check(format!("ks inner product u{comp} prime {j} (resident a)"), &g.download(&u[comp][j])?, &cpu_u[comp][j]);
            }
        }
        let [u0, u1] = u;
        free_all(g, u0.into_iter().chain(u1));
        g.free_key(dk_res);
        // Mutation: one coefficient of the key's b half is wrong on the device.
        let mut bad = k_z.b[1][0].clone();
        let pos = bad.len() / 2 + 1;
        bad[pos] = if bad[pos] == 0 { 1 } else { bad[pos] - 1 };
        g.write(&dk_z.b[1][0], &bad)?;
        let u = g.alloc_qp(ring.r2len())?;
        g.ks_acc_r2key(&c2, &digits, &dk_z, &u, true)?;
        let mut mism = 0;
        for comp in 0..2 {
            for j in 0..=ring.l {
                mism += diff(&g.download(&u[comp][j])?, &cpu_u[comp][j]);
            }
        }
        rep.mutation("wrong key digit (s_Z key, digit 1, prime 0, one coefficient off by one)", mism);
        g.write(&dk_z.b[1][0], &k_z.b[1][0])?;
        g.free_digits(digits);
        // ModDown of the (correct) CPU accumulators.
        let [u0, u1] = u;
        free_all(g, u0.into_iter().chain(u1));
        let u_dev: DevQp = [upload_rns(g, &cpu_u[0])?, upload_rns(g, &cpu_u[1])?];
        let down = g.mod_down_pair(u_dev, Shape::R2, fhe.t())?;
        let cpu_down = fhe.mod_down_pair(cpu_u, Shape::R2);
        for comp in 0..2 {
            for j in 0..ring.l {
                rep.check(format!("mod_down component {comp} prime {j}"), &g.download(&down[comp][j])?, &cpu_down[comp][j]);
            }
        }
        let [d0, d1] = down;
        free_all(g, d0.into_iter().chain(d1));
        // Both ModUp / ModDown implementations (fused and the separate passes), on R2 and on the RVec layout
        // (three R elements cut from c_2, c_3).
        let saved = g.fuse;
        let rv = Shape::RVec(3);
        let cut = |c: &[Vec<u64>], len: usize| -> Vec<Vec<u64>> { c.iter().map(|v| v[..len].to_vec()).collect() };
        let qp_cut = |len: usize| -> Vec<Vec<u64>> {
            (0..=ring.l).map(|j| if j < ring.l { tc.c[3][j][..len].to_vec() } else { tc.c[2][0][..len].iter().map(|&x| x % ring.pr[ring.l].p).collect() }).collect()
        };
        for fuse in [false, true] {
            g.fuse = fuse;
            let tag = if fuse { "fused" } else { "separate passes" };
            for shape in [Shape::R2, rv] {
                let len = shape.len(ring);
                let src = cut(&tc.c[2], len);
                let dsrc = upload_rns(g, &src)?;
                let dig = g.mod_up(&dsrc, shape)?;
                let cpu = fhe.mod_up(&src, shape);
                let mut mism = 0;
                for i in 0..ring.l {
                    for j in 0..=ring.l {
                        if let Some(d) = &dig[i][j] {
                            mism += diff(&g.download(d)?, &cpu[i][j]);
                        }
                    }
                }
                rep.checks.push(Check { name: format!("mod_up {shape:?} ({tag})"), len: ring.l * ring.l * len, mismatches: mism });
                g.free_digits(dig);
                free_all(g, dsrc);
                let u = qp_cut(len);
                let du = upload_rns(g, &u)?;
                let down = g.mod_down(du, shape, fhe.t())?;
                let cpu = fhe.mod_down(u, shape, fhe.t());
                let mut mism = 0;
                for j in 0..ring.l {
                    mism += diff(&g.download(&down[j])?, &cpu[j]);
                }
                rep.checks.push(Check { name: format!("mod_down {shape:?} ({tag})"), len: ring.l * len, mismatches: mism });
                free_all(g, down);
            }
        }
        g.fuse = saved;
        // Mutation: one inverse slot leaf coefficient of the special prime P off by one; the fused ModDown must differ.
        {
            let good = tables(ring);
            let mut bad = good.clone();
            let at = ring.l * table_block(ring.n) + TAB_SLOT_INV + 20;
            bad[at] = if bad[at] == 0 { 1 } else { bad[at] - 1 };
            g.set_tables(&bad)?;
            let u = qp_cut(rv.len(ring));
            let du = upload_rns(g, &u)?;
            g.fuse = true;
            let before = g.prof.0.get("slot_conv").map_or(0, |e| e.1);
            let down = g.mod_down(du, rv, fhe.t());
            g.fuse = saved;
            let down = down?;
            // The mutation check only means something if the fused kernels ran (the separate passes read the same leaf).
            let ran = g.prof.0.get("slot_conv").map_or(0, |e| e.1) > before;
            rep.checks.push(Check { name: "fused ModDown mutation run went through slot_conv.comp".into(), len: 1, mismatches: (!ran) as usize });
            let cpu = fhe.mod_down(u, rv, fhe.t());
            let mut mism = 0;
            for j in 0..ring.l {
                mism += diff(&g.download(&down[j])?, &cpu[j]);
            }
            free_all(g, down);
            g.set_tables(&good)?;
            rep.mutation("corrupted inverse slot leaf of P (one Montgomery coefficient off by one), fused ModDown", mism);
        }

        // Whole relinearization.
        let dk_xz = g.upload_key(k_xz, false)?;
        let c3 = upload_rns(g, &tc.c[3])?;
        let u = g.relin_accumulate(&c2, &c3, &dk_z, &dk_xz)?;
        let cpu_acc = fhe.relin_accumulate(&tc.c[2], &tc.c[3]);
        for comp in 0..2 {
            for j in 0..=ring.l {
                rep.check(format!("relin_accumulate u{comp} prime {j}"), &g.download(&u[comp][j])?, &cpu_acc[comp][j]);
            }
        }
        let [u0, u1] = u;
        free_all(g, u0.into_iter().chain(u1));
        let cpu_relin = fhe.relinearize(TensorCt { c: tc.c.clone() });
        let c: [Vec<DVec>; 4] = [upload_rns(g, &tc.c[0])?, upload_rns(g, &tc.c[1])?, c2, c3];
        g.relinearize(&c, &dk_z, &dk_xz, fhe.t())?;
        for comp in 0..2 {
            for j in 0..ring.l {
                rep.check(format!("relinearize d{comp} prime {j}"), &g.download(&c[comp][j])?, &cpu_relin.d[comp][j]);
            }
        }
        // Mutation: one tampered coefficient of c_3 (evaluation domain, prime 1).
        let mut bad = tc.c[3][1].clone();
        let pos = bad.len() / 3;
        bad[pos] = if bad[pos] == 0 { 1 } else { bad[pos] - 1 };
        g.write(&c[3][1], &bad)?;
        g.write(&c[0][0], &tc.c[0][0])?;
        g.write(&c[0][1], &tc.c[0][1])?;
        g.write(&c[1][0], &tc.c[1][0])?;
        g.write(&c[1][1], &tc.c[1][1])?;
        g.relinearize(&c, &dk_z, &dk_xz, fhe.t())?;
        let mut mism = 0;
        for comp in 0..2 {
            for j in 0..ring.l {
                mism += diff(&g.download(&c[comp][j])?, &cpu_relin.d[comp][j]);
            }
        }
        rep.mutation("tampered ciphertext coefficient (c_3, prime 1, one point off by one)", mism);
        free_all(g, c.into_iter().flatten());
        g.free_key(dk_z);
        g.free_key(dk_xz);
        Ok(())
    }
}

/// Phase timings of the device against the CPU path on the same inputs (minimum over `reps` runs each).
pub mod bench {
    use super::gate::Fixture;
    use super::*;
    use crate::c127_ctct_lora::TensorCt;
    use crate::par::par_chunks_mut;

    pub struct Row {
        pub phase: String,
        /// CPU wall time on this host, all worker threads.
        pub cpu_ms: Option<f64>,
        /// Device wall time: the driver call from entry to return (all submissions waited on).
        pub gpu_ms: Option<f64>,
        /// Bytes crossing the bus, for transfer rows.
        pub bytes: Option<usize>,
        /// Per-kernel submit-to-fence time inside the best device run: `(label, ms, dispatches)`.
        pub kernels: Vec<(&'static str, f64, u64)>,
    }

    fn best(reps: usize, mut f: impl FnMut()) -> f64 {
        (0..reps)
            .map(|_| {
                let t0 = Instant::now();
                f();
                t0.elapsed().as_secs_f64() * 1e3
            })
            .fold(f64::INFINITY, f64::min)
    }

    /// Minimum wall time of `f` over `reps` runs, with the kernel breakdown of the fastest run.
    fn best_gpu(g: &mut GpuFhe, reps: usize, mut f: impl FnMut(&mut GpuFhe) -> Result<(), String>) -> Result<(f64, Vec<(&'static str, f64, u64)>), String> {
        let mut out = (f64::INFINITY, Vec::new());
        for _ in 0..reps {
            g.prof = Profile::default();
            let t0 = Instant::now();
            f(g)?;
            let ms = t0.elapsed().as_secs_f64() * 1e3;
            if ms < out.0 {
                out = (ms, g.prof.0.iter().map(|(k, v)| (*k, v.0, v.1)).collect());
            }
        }
        Ok(out)
    }

    fn upload_rns_dev(g: &mut GpuFhe, c: &[Vec<u64>]) -> Result<Vec<DVec>, String> {
        c.iter().map(|v| g.upload(v)).collect()
    }

    fn free_qp(g: &mut GpuFhe, u: DevQp) {
        let [u0, u1] = u;
        u0.into_iter().chain(u1).for_each(|v| g.free(v));
    }

    /// The `HybridR2` LoRA forward pass stage by stage and whole, CPU against device (operands and keys resident),
    /// RX 6750 XT issue rate for the basis-conversion roofline: 40 CUs x 64 lanes at the 2.6 GHz boost clock,
    /// at most one instruction per lane per clock.
    const LANE_HZ: f64 = 2560.0 * 2.6e9;
    /// Issue slots per 54-bit multiply-accumulate, lower bounds: `mac128` is four 32 x 32 -> 64 products, eight
    /// multiply instructions of at least one slot each; the byte-sliced form is 49 dot products per 4
    /// contraction steps. AMD does not publish the RDNA2 rates of `v_mul_lo/hi_u32` or `v_dot4_u32_u8`; the
    /// compiler's cost model has the multiplies at a quarter rate (32 slots), printed as a model, not a bound.
    const SLOTS_NATIVE: f64 = 8.0;
    const SLOTS_NATIVE_QUARTER_RATE_MODEL: f64 = 32.0;
    const SLOTS_I8: f64 = 49.0 / 4.0;

    /// The basis conversion (`rns_bconv`) through both kernels, interleaved: `alpha = beta` from 1 to 64 (and
    /// C127's `alpha = 1, beta = 2`), at 32,768 points (inputs and outputs inside the 96 MB Infinity Cache) and at
    /// 4,718,592 points (one `n = 512` R2 component per limb: past the cache once `alpha + beta >= 3`). Each run is
    /// one submission of 4 conversions; the row is the per-conversion GPU time, minimum of 10 interleaved runs,
    /// with the median and maximum. Roofline rows: DRAM bytes once at 432 GB/s, and the issue-slot lower bound.
    pub fn bconv(g: &mut GpuFhe) -> Result<Vec<Row>, String> {
        use crate::rns_bconv::{primes_below, Bconv};
        let mut rows: Vec<Row> = Vec::new();
        let mut push = |phase: String, gpu: Option<(f64, Vec<(&'static str, f64, u64)>)>, bytes: Option<usize>| {
            let (gpu_ms, kernels) = gpu.map_or((None, Vec::new()), |(m, k)| (Some(m), k));
            rows.push(Row { phase, cpu_ms: None, gpu_ms, bytes, kernels });
        };
        let kernels: Vec<bool> = if g.p_bconv_i8.is_some() { vec![false, true] } else { vec![false] };
        let mut st = 0x5EED_0F_BC0Bu64;
        for npts in [32_768usize, 4_718_592] {
            for (alpha, beta) in [(1usize, 2usize), (1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 64)] {
                let pr = primes_below(54, alpha + beta);
                let bc = Bconv::new(&pr[..alpha], &pr[alpha..]);
                let mut x = Vec::with_capacity(alpha * npts);
                for &q in &bc.q {
                    for _ in 0..npts {
                        // splitmix64
                        st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                        let mut z = st;
                        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                        x.push((z ^ (z >> 31)) % q);
                    }
                }
                let db = g.upload_bconv(&bc)?;
                let dx = g.upload(&x)?;
                drop(x);
                let dy = g.alloc(beta * npts)?;
                let mut t: Vec<Vec<f64>> = vec![Vec::new(); kernels.len()];
                let saved_prof = g.profile_dispatches();
                g.set_profile_dispatches(true);
                for _ in 0..10 {
                    for (side, &int8) in kernels.iter().enumerate() {
                        g.prof = Profile::default();
                        g.batched(|g| (0..4).try_for_each(|_| g.bconv(&db, &dx, &dy, npts, int8)))?;
                        t[side].push(g.prof.ms(if int8 { "bconv_i8" } else { "bconv" }) / 4.0);
                    }
                }
                g.set_profile_dispatches(saved_prof);
                let macs = (alpha * beta * npts) as f64;
                let bytes = 8 * (alpha + beta) * npts;
                // The same buffers are converted 4 times per submission: when inputs and outputs fit the 96 MB
                // Infinity Cache they need not cross DRAM each time, and the DRAM time is no lower bound.
                let resident = bytes <= 96_000_000;
                let floor = bytes as f64 / 432e9 * 1e3;
                for (side, &int8) in kernels.iter().enumerate() {
                    let v = &mut t[side];
                    v.sort_by(f64::total_cmp);
                    let what = if int8 { "int8 dot products" } else { "64-bit words" };
                    let kern = vec![("median", v[v.len() / 2], 1), ("max", v[v.len() - 1], 1)];
                    push(format!("bconv alpha {alpha} beta {beta}, {npts} points, {what}, GPU ms per conversion (min of 10 interleaved)"), Some((v[0], kern)), Some(bytes));
                    let slots = if int8 { SLOTS_I8 } else { SLOTS_NATIVE };
                    let issue = macs * slots / LANE_HZ * 1e3;
                    let (ideal, how) = if resident { (issue, "issue slots; data cache-resident") } else { (floor.max(issue), "max of DRAM bytes and issue slots") };
                    push(format!("roofline bconv alpha {alpha} beta {beta}, {npts} points, {what}: protocol ideal ({how})"), Some((ideal, Vec::new())), None);
                    if !int8 {
                        let model = macs * SLOTS_NATIVE_QUARTER_RATE_MODEL / LANE_HZ * 1e3;
                        push(format!("model bconv alpha {alpha} beta {beta}, {npts} points, 64-bit words: multiplies at a quarter rate (compiler cost model, not a bound)"), Some((model, Vec::new())), None);
                    }
                }
                let what = if resident { "DRAM streaming reference, not a floor (data fits the 96 MB cache)" } else { "physical floor (inputs and outputs once through DRAM at 432 GB/s)" };
                push(format!("roofline bconv alpha {alpha} beta {beta}, {npts} points: {what}"), Some((floor, Vec::new())), Some(bytes));
                g.free(dx);
                g.free(dy);
                g.free_bconv(db);
            }
            g.trim();
        }
        Ok(rows)
    }

    /// with the transfers a host-resident caller pays.
    /// `X W` for a public int8 `W` (`k x n_out`) both ways. The coefficient GEMM (`matmul_plain`) takes the
    /// channel layout, `18 n` tokens per call; the comparison path (`tensor_plain_rank` + `trace_w_rvec`) takes
    /// the slot-packed layout, `n` tokens per call and `n` output columns per block, so its rows run
    /// `ceil(n_out / n)` blocks. Device rows are one submission each. CPU rows run when `cpu` is set.
    pub fn pt_matmul(mut g: Option<&mut GpuFhe>, fx: &Fixture, reps: usize, k: usize, n_out: usize, cpu: bool) -> Result<Vec<Row>, String> {
        let (fhe, t) = (&fx.fhe, fx.fhe.t());
        let ring = fhe.ring;
        let (n, rl) = (ring.n, ring.rlen());
        let seeds = crate::xof::SeedSource::FixedForBenchmark(b"c127-pt-matmul-bench");
        let mut st = 5u64;
        let mut gen = |len: usize| -> Vec<i8> {
            (0..len)
                .map(|_| {
                    st ^= st << 13;
                    st ^= st >> 7;
                    st ^= st << 17;
                    (st % 256) as u8 as i8
                })
                .collect()
        };
        let mut rows: Vec<Row> = Vec::new();
        // Coefficient GEMM, full occupancy. Respect C127_SAMPLE_CAP: when K * rlen exceeds the per-key
        // sample cap (e.g. throughput benchmark at K = 5120 -> 47M samples), generate synthetic canonical
        // residues for the matmul timing instead of bypassing the secret-key cap.
        let w = gen(k * n_out);
        let encrypted = (k * rl) as u64 <= crate::c127_ctct_lora::C127_SAMPLE_CAP - fhe.keys.sk.samples_used();
        let xo = if encrypted {
            let x = gen(rl * k);
            fhe.encrypt_channels(&x, rl, k, &seeds)
        } else {
            let mut st_ct = 0x51a7_c127_u64;
            let mut mk = || -> Vec<Vec<u64>> {
                (0..ring.l)
                    .map(|j| {
                        let p = ring.pr[j].p;
                        (0..k * rl)
                            .map(|_| {
                                st_ct = st_ct.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                                st_ct % p
                            })
                            .collect()
                    })
                    .collect()
            };
            crate::c127_coeff_gemm::ChannelOperand {
                ct: crate::c127_ctct_lora::RVecCt { k, b: mk(), a: mk(), seed_a: None },
                t_tok: rl,
                coeff_bound: 1.5 * fhe.t() as f64,
            }
        };
        let c_coef = cpu.then(|| best(reps, || drop(fhe.matmul_plain(&xo, &w, n_out).expect("fits"))));
        // Comparison path: K = 18 k_1 slot-packed channels, blocks of at most n columns.
        let k1 = k.div_ceil(DEG_W);
        let k_in = DEG_W * k1;
        let sh = crate::c127_ctct_lora::LoraShape::new(n, n, k_in, 1, n);
        let xs = gen(n * k_in);
        let ct_xs = fhe.encrypt(&fhe.encode_x(&xs, &sh), k1, &seeds);
        let blocks: Vec<(usize, Vec<Vec<u64>>)> = (0..n_out.div_ceil(n))
            .map(|b| {
                let r = n.min(n_out - b * n);
                (r, fhe.encode_plain_right(&gen(k_in * r), k_in, r))
            })
            .collect();
        let c_slots = cpu.then(|| {
            best(reps, || {
                for (r, wz) in &blocks {
                    drop(fhe.matmul_plain_slots(&ct_xs, wz, *r));
                }
            })
        });
        let label_c = format!("pt matmul, coefficient GEMM, K = {k}, n_out = {n_out}, {rl} tokens per call");
        let label_c = if encrypted { label_c } else { format!("{label_c} (synthetic modular GEMM, LCG residues)") };
        let label_s = format!("pt matmul, slot tensor + trace, K = {k_in}, n_out = {n_out}, {n} tokens per call ({} blocks)", blocks.len());
        let Some(g) = g.as_deref_mut() else {
            rows.push(Row { phase: label_c, cpu_ms: c_coef, gpu_ms: None, bytes: None, kernels: Vec::new() });
            rows.push(Row { phase: label_s, cpu_ms: c_slots, gpu_ms: None, bytes: None, kernels: Vec::new() });
            return Ok(rows);
        };
        let dx = g.upload_rvec(&xo.ct)?;
        let dw = g.upload_weights(&w, k, n_out)?;
        let (d_coef, kern_c) = best_gpu(g, reps, |g| {
            let (y, _) = g.batched(|g| g.matmul_plain(&dx, &dw, xo.coeff_bound))?;
            g.free_rvec(y);
            Ok(())
        })?;
        g.free_rvec(dx);
        g.free_weights(dw);
        rows.push(Row { phase: label_c, cpu_ms: c_coef, gpu_ms: Some(d_coef), bytes: None, kernels: kern_c });
        let keys = g.upload_keys(fhe, true)?;
        let dxs = g.upload_rvec(&ct_xs)?;
        let dblocks: Vec<(usize, Vec<DVec>)> =
            blocks.iter().map(|(r, wz)| Ok((*r, wz.iter().map(|v| g.upload(v)).collect::<Result<Vec<_>, String>>()?))).collect::<Result<_, String>>()?;
        let (d_slots, kern_s) = best_gpu(g, reps, |g| {
            g.batched(|g| {
                for (r, dwz) in &dblocks {
                    let c = g.tensor_plain_rank(&dxs, dwz, *r)?;
                    g.flush_batch()?;
                    let y = g.trace_w_rvec(&c, &keys, t)?;
                    g.free_rvec(c);
                    g.free_rvec(y);
                    g.flush_batch()?;
                }
                Ok(())
            })
        })?;
        for (_, d) in dblocks {
            free_all_dev(g, d);
        }
        g.free_rvec(dxs);
        g.free_keys(keys);
        rows.push(Row { phase: label_s, cpu_ms: c_slots, gpu_ms: Some(d_slots), bytes: None, kernels: kern_s });
        Ok(rows)
    }

    fn free_all_dev(g: &mut GpuFhe, v: Vec<DVec>) {
        v.into_iter().for_each(|d| g.free(d));
    }

    pub fn forward(mut g: Option<&mut GpuFhe>, fx: &Fixture, reps: usize) -> Result<Vec<Row>, String> {
        let (fhe, t) = (&fx.fhe, fx.fhe.t());
        let ring = fhe.ring;
        let mut rows: Vec<Row> = Vec::new();
        let mut push = |phase: &str, cpu: Option<f64>, gpu: Option<(f64, Vec<(&'static str, f64, u64)>)>, bytes: Option<usize>| {
            let (gpu_ms, kernels) = gpu.map_or((None, Vec::new()), |(m, k)| (Some(m), k));
            rows.push(Row { phase: phase.into(), cpu_ms: cpu, gpu_ms, bytes, kernels });
        };
        // CPU stages, each on the CPU output of the previous one.
        let cpu_tc1 = |_: ()| fhe.tensor_rank(&fx.ct_x, &fx.ct_a, fx.r);
        let c_t1 = best(reps, || drop(cpu_tc1(())));
        let mut cpu_left = None;
        let c_relin = {
            let mut ins: Vec<_> = (0..reps).map(|_| cpu_tc1(())).collect();
            best(reps, || cpu_left = Some(fhe.relinearize_extract_rank(ins.pop().unwrap())))
        };
        let cpu_left = cpu_left.unwrap();
        let mut cpu_traced = None;
        let c_trace = best(reps, || cpu_traced = Some(fhe.trace_w_rvec(&cpu_left)));
        let cpu_traced = cpu_traced.unwrap();
        let c_t2 = best(reps, || drop(fhe.tensor(&cpu_traced, &fx.ct_b)));
        let c_out = {
            let mut ins: Vec<_> = (0..reps).map(|_| fhe.tensor(&cpu_traced, &fx.ct_b)).collect();
            best(reps, || drop(fhe.relin_switch_out(ins.pop().unwrap())))
        };
        let sh = crate::c127_ctct_lora::LoraShape::new(ring.n, ring.n, 18 * fx.ct_x.k, fx.r, 18 * ring.n);
        let c_all = best(reps, || drop(fhe.lora_forward(&fx.ct_x, &fx.ct_a, &fx.ct_b, &sh)));
        let Some(g) = g.as_deref_mut() else {
            push("stage-1 tensor_rank", Some(c_t1), None, None);
            push("relinearize_extract_rank", Some(c_relin), None, None);
            push("trace_w_rvec", Some(c_trace), None, None);
            push("stage-2 tensor", Some(c_t2), None, None);
            push("relin_switch_out", Some(c_out), None, None);
            push("lora_forward (server side, whole)", Some(c_all), None, None);
            return Ok(rows);
        };
        g.prof = Profile::default();
        let t0 = Instant::now();
        let up0 = g.uploaded_bytes;
        let keys = g.upload_keys(fhe, true)?;
        let key_ms = t0.elapsed().as_secs_f64() * 1e3;
        let kern: Vec<_> = g.prof.0.iter().map(|(k, v)| (*k, v.0, v.1)).collect();
        let key_bytes = (g.uploaded_bytes - up0) as usize;
        push("upload all evaluation-key b halves, expand a halves on the device (once per key set)", None, Some((key_ms, kern)), Some(key_bytes));
        let ct_bytes = |ct: &RVecCt| 2 * ring.l * ct.k * ring.rlen() * 8;
        let up = best_gpu(g, reps, |g| {
            let cts = [g.upload_rvec(&fx.ct_x)?, g.upload_rvec(&fx.ct_a)?, g.upload_rvec(&fx.ct_b)?];
            cts.into_iter().for_each(|c| g.free_rvec(c));
            Ok(())
        })?;
        push("upload ct(X), ct(A), ct(B)", None, Some(up), Some(ct_bytes(&fx.ct_x) + ct_bytes(&fx.ct_a) + ct_bytes(&fx.ct_b)));
        let (dx, da, db) = (g.upload_rvec(&fx.ct_x)?, g.upload_rvec(&fx.ct_a)?, g.upload_rvec(&fx.ct_b)?);
        // Device stages, each on the device output of the previous one.
        let gp = best_gpu(g, reps, |g| {
            let (c01, c23) = g.tensor_rank(&dx, &da, fx.r)?;
            c01.into_iter().chain(c23).flatten().for_each(|v| g.free(v));
            Ok(())
        })?;
        push("stage-1 tensor_rank", Some(c_t1), Some(gp), None);
        let mut left = None;
        let mut best_relin = (f64::INFINITY, Vec::new());
        for _ in 0..reps {
            let (c01, c23) = g.tensor_rank(&dx, &da, fx.r)?;
            if let Some(old) = left.take() {
                g.free_rvec(old);
            }
            g.prof = Profile::default();
            let t0 = Instant::now();
            left = Some(g.relinearize_extract_rank(c01, c23, fx.r, &keys, t)?);
            let ms = t0.elapsed().as_secs_f64() * 1e3;
            if ms < best_relin.0 {
                best_relin = (ms, g.prof.0.iter().map(|(k, v)| (*k, v.0, v.1)).collect());
            }
        }
        let left = left.unwrap();
        push("relinearize_extract_rank", Some(c_relin), Some(best_relin), None);
        let mut traced = None;
        let gp = best_gpu(g, reps, |g| {
            if let Some(old) = traced.replace(g.trace_w_rvec(&left, &keys, t)?) {
                g.free_rvec(old);
            }
            Ok(())
        })?;
        let traced = traced.unwrap();
        g.free_rvec(left);
        push("trace_w_rvec", Some(c_trace), Some(gp), None);
        let gp = best_gpu(g, reps, |g| {
            let c = g.tensor(&traced, &db)?;
            c.into_iter().flatten().for_each(|v| g.free(v));
            Ok(())
        })?;
        push("stage-2 tensor", Some(c_t2), Some(gp), None);
        let mut best_out = (f64::INFINITY, Vec::new());
        for _ in 0..reps {
            let c = g.tensor(&traced, &db)?;
            g.prof = Profile::default();
            let t0 = Instant::now();
            let out = g.relin_switch_out(c, &keys, t)?;
            let ms = t0.elapsed().as_secs_f64() * 1e3;
            out.into_iter().for_each(|v| g.free(v));
            if ms < best_out.0 {
                best_out = (ms, g.prof.0.iter().map(|(k, v)| (*k, v.0, v.1)).collect());
            }
        }
        g.free_rvec(traced);
        push("relin_switch_out", Some(c_out), Some(best_out), None);
        let mut out = None;
        let gp = best_gpu(g, reps, |g| {
            if let Some(old) = out.replace(g.lora_forward(&dx, &da, &db, fx.r, &keys, t)?) {
                old.into_iter().for_each(|v: DVec| g.free(v));
            }
            Ok(())
        })?;
        push("lora_forward (server side, whole)", Some(c_all), Some(gp), None);
        let saved = g.fuse;
        for fuse in [false, true] {
            g.fuse = fuse;
            let gp = best_gpu(g, reps, |g| {
                let o = g.batched(|g| g.lora_forward(&dx, &da, &db, fx.r, &keys, t))?;
                o.into_iter().for_each(|v| g.free(v));
                Ok(())
            })?;
            let how = if fuse { "fused ModUp/ModDown" } else { "ModUp/ModDown as separate passes" };
            push(&format!("lora_forward (server side, whole), one submission, {how}; kernels are GPU timestamp intervals"), Some(c_all), Some(gp), None);
        }
        g.fuse = saved;
        if g.gemm_i8 {
            g.gemm_i8 = false;
            let gp = best_gpu(g, reps, |g| {
                let o = g.batched(|g| g.lora_forward(&dx, &da, &db, fx.r, &keys, t))?;
                o.into_iter().for_each(|v| g.free(v));
                Ok(())
            })?;
            g.gemm_i8 = true;
            let how = if g.fuse { "fused ModUp/ModDown" } else { "separate passes" };
            push(&format!("lora_forward (server side, whole), one submission, {how}, native-word GEMM"), Some(c_all), Some(gp), None);
        }
        let out = out.unwrap();
        let down = best_gpu(g, reps, |g| {
            for o in &out {
                g.download(o)?;
            }
            Ok(())
        })?;
        push("download the output ciphertext (2 components, one word per coefficient)", None, Some(down), Some(2 * ring.r2len() * 8));
        out.into_iter().for_each(|v| g.free(v));
        g.free_rvec(dx);
        g.free_rvec(da);
        g.free_rvec(db);
        g.free_keys(keys);
        g.trim();
        Ok(rows)
    }

    /// Runs every phase on the CPU and, when `g` is given, on the device. `key_switch = false` keeps only the
    /// tensor phases (for contraction lengths whose key-switch inputs are the same as any other).
    pub fn run(mut g: Option<&mut GpuFhe>, fx: &Fixture, reps: usize, key_switch: bool) -> Result<Vec<Row>, String> {
        let fhe = &fx.fhe;
        let ring = fhe.ring;
        let n = ring.n;
        let mut rows: Vec<Row> = Vec::new();
        let mut push = |phase: &str, cpu: Option<f64>, gpu: Option<(f64, Vec<(&'static str, f64, u64)>)>, bytes: Option<usize>| {
            let (gpu_ms, kernels) = gpu.map_or((None, Vec::new()), |(m, k)| (Some(m), k));
            rows.push(Row { phase: phase.into(), cpu_ms: cpu, gpu_ms, bytes, kernels });
        };
        macro_rules! gpu {
            ($f:expr) => {
                match g.as_deref_mut() {
                    Some(g) => Some(best_gpu(g, reps, $f)?),
                    None => None,
                }
            };
        }

        // Stage tensors on device-resident operands.
        let kdim = fx.ct_x.k;
        let ct_bytes = 2 * 2 * ring.l * kdim * ring.rlen() * 8;
        let dev_cts = match g.as_deref_mut() {
            Some(g) => Some((g.upload_rvec(&fx.ct_x)?, g.upload_rvec(&fx.ct_a)?)),
            None => None,
        };
        let up = gpu!(|g| {
            let (x, a) = (g.upload_rvec(&fx.ct_x)?, g.upload_rvec(&fx.ct_a)?);
            g.free_rvec(x);
            g.free_rvec(a);
            Ok(())
        });
        push(&format!("upload two operand ciphertexts (K_1 = {kdim})"), None, up, Some(ct_bytes));
        // These two rows use the native-word GEMM; the int8 rows follow.
        let saved_i8 = g.as_deref().is_some_and(|g| g.gemm_i8);
        if let Some(g) = g.as_deref_mut() {
            g.gemm_i8 = false;
        }
        let cpu = best(reps, || drop(fhe.tensor(&fx.ct_x, &fx.ct_a)));
        let gp = gpu!(|g| {
            let (x, a) = dev_cts.as_ref().unwrap();
            let c = g.tensor(x, a)?;
            c.into_iter().flatten().for_each(|v| g.free(v));
            Ok(())
        });
        push(&format!("tensor (2n x {kdim} x 2n per prime and slot), native-word GEMM"), Some(cpu), gp, None);
        let cpu = best(reps, || drop(fhe.tensor_rank(&fx.ct_x, &fx.ct_a, fx.r)));
        let gp = gpu!(|g| {
            let (x, a) = dev_cts.as_ref().unwrap();
            let (c01, c23) = g.tensor_rank(x, a, fx.r)?;
            c01.into_iter().chain(c23).flatten().for_each(|v| g.free(v));
            Ok(())
        });
        push(&format!("tensor_rank (2n x {kdim} x (n + {}) per prime and slot), native-word GEMM", fx.r), Some(cpu), gp, None);
        if let Some(g) = g.as_deref_mut() {
            g.gemm_i8 = saved_i8;
        }
        if g.as_deref().is_some_and(|g| g.has_int_dot()) {
            let gd = g.as_deref_mut().unwrap();
            gd.gemm_i8 = true;
            let (x, a) = dev_cts.as_ref().unwrap();
            let gp = best_gpu(gd, reps, |g| {
                let c = g.tensor(x, a)?;
                c.into_iter().flatten().for_each(|v| g.free(v));
                Ok(())
            })?;
            push(&format!("tensor (2n x {kdim} x 2n), int8 dot-product GEMM"), None, Some(gp), None);
            let gp = best_gpu(gd, reps, |g| {
                let (c01, c23) = g.tensor_rank(x, a, fx.r)?;
                c01.into_iter().chain(c23).flatten().for_each(|v| g.free(v));
                Ok(())
            })?;
            push(&format!("tensor_rank (2n x {kdim} x (n + {})), int8 dot-product GEMM", fx.r), None, Some(gp), None);
            // The two GEMM kernels alone, interleaved (clocks drift between runs), GPU timestamp intervals.
            let mut t = [Vec::new(), Vec::new()];
            let mut dispatches = [0u64; 2];
            for _ in 0..10 {
                for (side, i8k) in [(0, false), (1, true)] {
                    gd.gemm_i8 = i8k;
                    gd.prof = Profile::default();
                    let c = gd.batched(|g| g.tensor(x, a))?;
                    c.into_iter().flatten().for_each(|v| gd.free(v));
                    let label = if i8k { "gemm_i8" } else { "gemm" };
                    t[side].push(gd.prof.ms(label));
                    dispatches[side] = gd.prof.0.get(label).map_or(0, |e| e.1);
                }
            }
            gd.gemm_i8 = saved_i8;
            for (side, name) in [(0, "native 64-bit words"), (1, "int8 dot products")] {
                let v = &mut t[side];
                v.sort_by(f64::total_cmp);
                // Each value is the sum over the GEMM dispatches of one tensor (one per prime).
                let d = dispatches[side];
                let kern = vec![("min", v[0], d), ("median", v[v.len() / 2], d), ("max", v[v.len() - 1], d)];
                push(&format!("GEMM kernel of tensor (K_1 = {kdim}), {name}, 10 interleaved runs, GPU time (min)"), None, Some((v[0], kern)), None);
            }
        }
        if let (Some(g), Some((x, a))) = (g.as_deref_mut(), dev_cts) {
            g.free_rvec(x);
            g.free_rvec(a);
        }
        if !key_switch {
            return Ok(rows);
        }

        // Transforms of one R2 component (prime 0).
        let pr = &ring.pr[0];
        let mut v = fx.tc.c[2][0].clone();
        let dv = match g.as_deref_mut() {
            Some(g) => Some(g.upload(&v)?),
            None => None,
        };
        // A lone 1 ms dispatch is timed while the device is still raising its clocks, so each transform runs
        // `BURST` times back to back and the row reports the mean.
        const BURST: usize = 16;
        let per = |x: f64| x / BURST as f64;
        let scale = |r: Option<(f64, Vec<(&'static str, f64, u64)>)>| r.map(|(ms, _)| (ms / BURST as f64, Vec::new()));
        for (name, cols, inverse) in [("NTT rows", false, false), ("NTT columns", true, false), ("INTT columns", true, true), ("INTT rows", false, true)] {
            let cpu = best(reps, || (0..BURST).for_each(|_| if cols { pr.ntt_cols(&mut v, inverse) } else { pr.ntt_rows(&mut v, inverse) }));
            let gp = gpu!(|g| (0..BURST).try_for_each(|_| g.ntt("ntt", 0, dv.as_ref().unwrap(), cols, inverse)));
            push(&format!("{name}, one R2 component (mean of {BURST} back to back)"), Some(per(cpu)), scale(gp), None);
        }
        let cpu = best(reps, || (0..BURST).for_each(|_| pr.slot_apply(false, &mut v, n * n)));
        let gp = gpu!(|g| (0..BURST).try_for_each(|_| g.slot("slot", 0, dv.as_ref().unwrap(), n * n, false)));
        push(&format!("slot transform, one R2 component (mean of {BURST} back to back)"), Some(per(cpu)), scale(gp), None);
        let cpu = best(reps, || (0..BURST).for_each(|_| ring.fwd_r2(0, &mut v)));
        let gp = gpu!(|g| (0..BURST).try_for_each(|_| g.fwd(0, Shape::R2, dv.as_ref().unwrap())));
        push(&format!("fwd_r2 (slot + rows + columns), one R2 component (mean of {BURST} back to back)"), Some(per(cpu)), scale(gp), None);
        let cpu = best(reps, || (0..BURST).for_each(|_| ring.inv_r2(0, &mut v)));
        let gp = gpu!(|g| (0..BURST).try_for_each(|_| g.inv(0, Shape::R2, dv.as_ref().unwrap())));
        push(&format!("inv_r2, one R2 component (mean of {BURST} back to back)"), Some(per(cpu)), scale(gp), None);
        let (k_z, k_xz) = (fhe.keys.k_z.as_ref().expect("HybridR2 keys"), &fhe.keys.k_xz);
        let rows_r2 = ring.r2len() / n;
        let cpu = best(reps, || par_chunks_mut(&mut v, n, |row, dst| k_xz.a_rows(ring, 0, 0, row, dst)));
        let gp = gpu!(|g| g.expand_a(&k_xz.seed_a, 0, 0, 0, rows_r2, dv.as_ref().unwrap()));
        push("key a-half expansion from seed, one (digit, prime)", Some(cpu), gp, None);
        if let (Some(g), Some(dv)) = (g.as_deref_mut(), dv) {
            g.free(dv);
        }
        drop(v);

        // Transfers.
        let comp_bytes = ring.r2len() * 8;
        let mut dkeys = match g.as_deref_mut() {
            Some(g) => {
                g.prof = Profile::default();
                let t0 = Instant::now();
                let keys = (g.upload_key(k_z, false)?, g.upload_key(k_xz, false)?);
                let ms = t0.elapsed().as_secs_f64() * 1e3;
                push("upload b halves of both R2 keys (once per key set)", None, Some((ms, Vec::new())), Some(2 * ring.l * (ring.l + 1) * comp_bytes));
                Some(keys)
            }
            None => None,
        };
        let dc: Option<[Vec<DVec>; 4]> = match g.as_deref_mut() {
            Some(g) => {
                let mut c: [Vec<DVec>; 4] = Default::default();
                for (dst, src) in c.iter_mut().zip(&fx.tc.c) {
                    for v in src {
                        dst.push(g.upload(v)?);
                    }
                }
                Some(c)
            }
            None => None,
        };
        let up = gpu!(|g| {
            for (dst, src) in dc.as_ref().unwrap().iter().zip(&fx.tc.c) {
                for (d, v) in dst.iter().zip(src) {
                    g.write(d, v)?;
                }
            }
            Ok(())
        });
        push("upload tensor ciphertext (4 components x 2 primes)", None, up, Some(4 * ring.l * comp_bytes));
        let down = gpu!(|g| {
            for d in dc.as_ref().unwrap()[..2].iter().flatten() {
                g.download(d)?;
            }
            Ok(())
        });
        push("download relinearized ciphertext (2 components x 2 primes)", None, down, Some(2 * ring.l * comp_bytes));

        // Key-switch phases on device-resident data.
        let mut cpu_digits = Vec::new();
        let cpu = best(reps, || cpu_digits = fhe.mod_up(&fx.tc.c[2], Shape::R2));
        let gp = gpu!(|g| {
            let d = g.mod_up(&dc.as_ref().unwrap()[2], Shape::R2)?;
            g.free_digits(d);
            Ok(())
        });
        push("mod_up of one R2 component pair (2 digits x 3 primes)", Some(cpu), gp, None);
        let mut cpu_u = fhe.zero_qp(Shape::R2);
        fhe.ks_acc_r2key(&cpu_digits, k_z, &mut cpu_u);
        let cpu = best(reps, || fhe.ks_acc_r2key(&cpu_digits, k_z, &mut cpu_u));
        drop(cpu_digits);
        match g.as_deref_mut() {
            Some(g) => {
                let (c2, dk) = (&dc.as_ref().unwrap()[2], &dkeys.as_ref().unwrap().0);
                let digits = g.mod_up(c2, Shape::R2)?;
                let u = g.alloc_qp(ring.r2len())?;
                let whole = g.tile_rows;
                let mut tiles = vec![whole];
                for t in [2048usize, 256, 32] {
                    if t < whole.min(rows_r2) {
                        tiles.push(t);
                    }
                }
                for (idx, t) in tiles.into_iter().enumerate() {
                    g.tile_rows = t;
                    let gp = best_gpu(g, reps, |g| g.ks_acc_r2key(c2, &digits, dk, &u, true))?;
                    push(
                        &format!("key inner product, one R2 key, a-half streamed from seed (tiles of {} rows)", t.min(rows_r2)),
                        (idx == 0).then_some(cpu),
                        Some(gp),
                        None,
                    );
                }
                g.tile_rows = whole;
                let dk_res = g.upload_key(k_z, true)?;
                let gp = best_gpu(g, reps, |g| g.ks_acc_r2key(c2, &digits, &dk_res, &u, true))?;
                push("key inner product, one R2 key, a-half resident on the device", None, Some(gp), None);
                g.free_key(dk_res);
                g.free_digits(digits);
                free_qp(g, u);
            }
            None => push("key inner product, one R2 key, a-half streamed from seed", Some(cpu), None, None),
        }
        let cpu = {
            let clones: Vec<_> = (0..reps).map(|_| cpu_u.clone()).collect();
            let mut it = clones.into_iter();
            best(reps, || drop(fhe.mod_down_pair(it.next().unwrap(), Shape::R2)))
        };
        // The device gets the same accumulator; each run starts from a device-side copy made before its clock
        // starts.
        let gp = match g.as_deref_mut() {
            Some(g) => {
                let src: DevQp = [upload_rns_dev(g, &cpu_u[0])?, upload_rns_dev(g, &cpu_u[1])?];
                let mut best_run = (f64::INFINITY, Vec::new());
                for _ in 0..reps {
                    let mut u: DevQp = Default::default();
                    for (dst, sc) in u.iter_mut().zip(&src) {
                        for v in sc {
                            dst.push(g.copy(v)?);
                        }
                    }
                    g.prof = Profile::default();
                    let t0 = Instant::now();
                    let d = g.mod_down_pair(u, Shape::R2, fhe.t())?;
                    let ms = t0.elapsed().as_secs_f64() * 1e3;
                    if ms < best_run.0 {
                        best_run = (ms, g.prof.0.iter().map(|(k, v)| (*k, v.0, v.1)).collect());
                    }
                    free_qp(g, d);
                }
                free_qp(g, src);
                Some(best_run)
            }
            None => None,
        };
        drop(cpu_u);
        push("mod_down of an accumulator pair (2 components x 3 primes)", Some(cpu), gp, None);
        let cpu = best(reps, || drop(fhe.relin_accumulate(&fx.tc.c[2], &fx.tc.c[3])));
        let gp = gpu!(|g| {
            let (c, k) = (dc.as_ref().unwrap(), dkeys.as_ref().unwrap());
            let u = g.relin_accumulate(&c[2], &c[3], &k.0, &k.1)?;
            free_qp(g, u);
            Ok(())
        });
        push("relin_accumulate (2 mod_up + 2 key inner products)", Some(cpu), gp, None);
        let cpu = {
            let clones: Vec<_> = (0..reps).map(|_| TensorCt { c: fx.tc.c.clone() }).collect();
            let mut it = clones.into_iter();
            best(reps, || drop(fhe.relinearize(it.next().unwrap())))
        };
        let gp = gpu!(|g| {
            let (c, k) = (dc.as_ref().unwrap(), dkeys.as_ref().unwrap());
            g.relinearize(c, &k.0, &k.1, fhe.t())
        });
        push("relinearize, operands on device, key a-halves streamed from seed", Some(cpu), gp, None);
        if let Some(g) = g.as_deref_mut() {
            let (c, old) = (dc.as_ref().unwrap(), dkeys.take().unwrap());
            g.free_key(old.0);
            g.free_key(old.1);
            g.prof = Profile::default();
            let t0 = Instant::now();
            let keys = (g.upload_key(k_z, true)?, g.upload_key(k_xz, true)?);
            let ms = t0.elapsed().as_secs_f64() * 1e3;
            let kern: Vec<_> = g.prof.0.iter().map(|(k, v)| (*k, v.0, v.1)).collect();
            push("upload b halves and expand a halves of both R2 keys on the device (once per key set)", None, Some((ms, kern)), Some(2 * ring.l * (ring.l + 1) * comp_bytes));
            let gp = best_gpu(g, reps, |g| g.relinearize(c, &keys.0, &keys.1, fhe.t()))?;
            push("relinearize, operands on device, key a-halves resident", Some(cpu), Some(gp), None);
            let saved = g.fuse;
            g.fuse = false;
            let gp = best_gpu(g, reps, |g| g.batched(|g| g.relinearize(c, &keys.0, &keys.1, fhe.t())))?;
            push("relinearize, key a-halves resident, one submission, ModUp/ModDown as separate passes", Some(cpu), Some(gp), None);
            g.fuse = true;
            let gp = best_gpu(g, reps, |g| g.batched(|g| g.relinearize(c, &keys.0, &keys.1, fhe.t())))?;
            push("relinearize, key a-halves resident, one submission, fused ModUp/ModDown", Some(cpu), Some(gp), None);
            let saved_ip = g.fuse_ip;
            g.fuse_ip = true;
            for fuse in [false, true] {
                g.fuse = fuse;
                let gp = best_gpu(g, reps, |g| g.batched(|g| g.relinearize(c, &keys.0, &keys.1, fhe.t())))?;
                let how = if fuse { "fused ModUp/ModDown" } else { "ModUp/ModDown as separate passes" };
                push(&format!("relinearize, key a-halves resident, one submission, key inner product in the digit column NTT (ks_ntt), {how}"), Some(cpu), Some(gp), None);
            }
            g.fuse = false;
            // Interleaved, on one clock (the sum of the GPU timestamp intervals of one submission): the two
            // inner-product schedules and Amdahl stubs (named kernels not dispatched, output wrong). 10 rounds;
            // each row reports the minimum with that run's kernel breakdown, and the median and maximum.
            let variants: [(&str, bool, &[&'static str]); 8] = [
                ("separate inner product (ks_ip)", false, &[]),
                ("inner product in the digit column NTT (ks_ntt)", true, &[]),
                ("Amdahl, separate, ks_ip + the converted digits' column passes not run (the region ks_ntt replaces)", false, &["ks_ip", "ntt_cols_digit"]),
                ("Amdahl, separate, ks_ip not run", false, &["ks_ip"]),
                ("Amdahl, separate, every NTT pass and ks_ip not run", false, &["ks_ip", "ntt_rows", "ntt_cols", "ntt_cols_digit"]),
                ("Amdahl, separate, slot + convert + copy + md_fin not run", false, &["slot", "convert", "copy", "md_fin"]),
                ("Amdahl, ks_ntt, ks_ntt not run", true, &["ks_ntt"]),
                ("Amdahl, ks_ntt, every NTT pass and ks_ntt not run", true, &["ks_ntt", "ntt_rows", "ntt_cols"]),
            ];
            let mut t: Vec<Vec<(f64, Vec<(&'static str, f64, u64)>)>> = vec![Vec::new(); variants.len()];
            let saved_prof = g.profile_dispatches();
            g.set_profile_dispatches(true);
            for _ in 0..10 {
                for (v, (_, fuse_ip, stub)) in variants.iter().enumerate() {
                    g.fuse_ip = *fuse_ip;
                    g.skip = stub.to_vec();
                    g.prof = Profile::default();
                    let r = g.batched(|g| g.relinearize(c, &keys.0, &keys.1, fhe.t()));
                    g.skip.clear();
                    r?;
                    t[v].push((g.prof.total(), g.prof.0.iter().map(|(k, e)| (*k, e.0, e.1)).collect()));
                }
            }
            g.set_profile_dispatches(saved_prof);
            // A stub label that names no kernel of the unstubbed run of the same schedule would time the whole
            // computation under a stub's name.
            for (v, (what, fuse_ip, stub)) in variants.iter().enumerate() {
                let base = &t[if *fuse_ip { 1 } else { 0 }][0].1;
                if let Some(l) = stub.iter().find(|l| !base.iter().any(|(k, _, _)| k == *l)) {
                    return Err(format!("bench row '{what}': stubbed label {l} is not dispatched by its schedule"));
                }
                // And the stubbed runs really left those kernels out.
                if let Some(l) = stub.iter().find(|l| t[v].iter().any(|(_, k)| k.iter().any(|(kl, _, _)| kl == *l))) {
                    return Err(format!("bench row '{what}': stubbed label {l} was dispatched anyway"));
                }
            }
            for (v, (what, _, _)) in variants.iter().enumerate() {
                let runs = &mut t[v];
                runs.sort_by(|a, b| a.0.total_cmp(&b.0));
                let (med, max) = (runs[runs.len() / 2].0, runs[runs.len() - 1].0);
                let (min, mut k) = runs.swap_remove(0);
                k.push(("median", med, 1));
                k.push(("max", max, 1));
                push(&format!("relinearize, {what}, 10 interleaved runs, sum of GPU kernel intervals (min)"), None, Some((min, k)), None);
            }
            g.fuse_ip = saved_ip;
            g.fuse = saved;
            // Roofline of the key inner product of one HybridR2 relinearization at 432 GB/s (RX 6750 XT GDDR6),
            // in R2 components of `comp_bytes`. Floor: the key words (b and resident a, 2 keys x ring.l digits x
            // (ring.l + 1) primes x 2 halves) read once. Ideal of each schedule: the bytes it must move.
            //   separate: 2 ring.l^2 converted digits' last column pass (read + write), then per prime ks_ip reads
            //             ring.l digits + 2 ring.l key halves and writes u (first key) or reads and writes u (second key);
            //   ks_ntt:   per prime 2 ring.l digits (ring.l^2 of them before their column pass) + 4 ring.l key halves read,
            //             u written once.
            let gbs = 432e9;
            let floor = (2 * ring.l * (ring.l + 1) * 2) as f64;
            let sep = (2 * 2 * ring.l * ring.l + (ring.l + 1) * ((3 * ring.l + 2) + (3 * ring.l + 4))) as f64;
            let fused = ((ring.l + 1) * (2 * ring.l + 4 * ring.l + 2)) as f64;
            for (what, comps) in [
                ("physical floor: key words read once", floor),
                ("protocol ideal: last column pass of the converted digits + ks_ip (bytes)", sep),
                ("protocol ideal: ks_ntt (bytes)", fused),
            ] {
                let bytes = comps * comp_bytes as f64;
                push(&format!("roofline, key inner product of one relinearization, {what}, {comps} components at 432 GB/s"), None, Some((bytes / gbs * 1e3, Vec::new())), Some(bytes as usize));
            }
            dkeys = Some(keys);
        }
        if let (Some(g), Some(c), Some((ka, kb))) = (g.as_deref_mut(), dc, dkeys) {
            c.into_iter().flatten().for_each(|v| g.free(v));
            g.free_key(ka);
            g.free_key(kb);
            g.trim();
        }
        Ok(rows)
    }
}

// ============================================================================
// Native 30-bit `uint32` GPU FHE Pipelines (`p_j < 2^30`, 4 bytes/residue)
// ============================================================================

impl GpuFhe<'_> {
    pub fn alloc32(&mut self, len: usize) -> Result<DVec32, String> {
        if let Some(v) = self.pool32.get_mut(&len).and_then(Vec::pop) {
            return Ok(v);
        }
        Ok(DVec32 { buf: self.vk.alloc(4 * len as u64)?, len })
    }

    pub fn free32(&mut self, v: DVec32) {
        self.pool32.entry(v.len).or_default().push(v);
    }

    pub fn upload32(&mut self, data: &[u32]) -> Result<DVec32, String> {
        let v = self.alloc32(data.len())?;
        self.uploaded_bytes += 4 * data.len() as u64;
        self.vk.upload(&v.buf, as_bytes_u32(data))?;
        Ok(v)
    }

    pub fn download32(&mut self, v: &DVec32) -> Result<Vec<u32>, String> {
        let mut out = vec![0u32; v.len];
        self.vk.download(&v.buf, as_bytes_u32_mut(&mut out))?;
        Ok(out)
    }

    /// 30-bit `uint32` Negacyclic NTT / INTT (`ntt32.comp`, 8192-word LDS -> 2x lines/workgroup).
    pub fn ntt32(&mut self, label: &'static str, j: usize, v: &DVec32, cols: bool, inverse: bool) -> Result<(), String> {
        let n = self.ring.n;
        assert!(v.len % n == 0 && (!cols || v.len % (n * n) == 0));
        let lines = v.len / n;
        let want = if cols { self.col_strip } else { self.row_strip };
        let mut logs = 0u32;
        while (2usize << logs) <= want && (n << (logs + 1)) <= 8192 && (if cols { n } else { lines }) % (2 << logs) == 0 {
            logs += 1;
        }
        let ngroups = lines >> logs;
        let (gx, groups) = Self::grid(ngroups, 1);
        let mode = inverse as u32 | (cols as u32) << 1;
        let push = Push::default().u32s(&[n as u32, n.trailing_zeros(), mode, self.pb(j), 0, gx, ngroups as u32, logs]);
        let Some(tab32) = &self.tab32 else {
            return Err("30-bit uint32 GPU pipelines require Chain::rns30 (all primes < 2^30)".into());
        };
        dispatch_rw!(self, label, self.p_ntt32, &[&v.buf, tab32], 1u32 << 0, &push.0, groups)
    }

    /// 30-bit `uint32` zero-spill W-slot CRT transform (`slot32.comp`).
    pub fn slot32(&mut self, label: &'static str, j: usize, v: &DVec32, plane: usize, inverse: bool) -> Result<(), String> {
        assert_eq!(v.len % (DEG_W * plane), 0);
        let count = v.len / DEG_W;
        let (gx, groups) = Self::grid(count, 64);
        let hoff = self.pb(j) + if inverse { TAB_SLOT_INV } else { TAB_SLOT_FWD } as u32;
        let push = Push::default().u32s(&[plane as u32, self.pb(j), hoff, 0, gx, count as u32]);
        let Some(tab32) = &self.tab32 else {
            return Err("30-bit uint32 GPU pipelines require Chain::rns30 (all primes < 2^30)".into());
        };
        dispatch_rw!(self, label, self.p_slot32, &[&v.buf, tab32], 1u32 << 0, &push.0, groups)
    }

    /// 30-bit `uint32` plaintext-weight GEMM (`gemm_pt32.comp`): `NCHUNK = 5` signed `u7 x i8` dot4,
    /// `64 x 32` tile, 2D Infinity-Cache swizzling, 0 `colsum()` pass, 4 bytes/residue!
    pub fn gemm_pt32(&mut self, j: usize, src: &DVec32, rows: usize, w: &DevWeights, out: &DVec32) -> Result<(), String> {
        let pipe = self.p_gemm_pt32.ok_or("gemm_pt32 needs shaderIntegerDotProduct")?;
        if src.len != w.k * rows || out.len != w.n_out * rows {
            return Err(format!("gemm_pt32: mismatched buffer sizes {} / {}", src.len, out.len));
        }
        if [w.k * rows, w.n_out * rows, w.n_out * w.k4].iter().any(|&v| v >= 1 << 32) {
            return Err(format!("gemm_pt32: K = {}, n_out = {}, {rows} points overflow the kernel's 32-bit indices", w.k, w.n_out));
        }
        let pb = self.pb(j);
        let (tr, tc) = (64usize, 32usize);
        let n_rtiles = rows.div_ceil(tr) as u32;
        let n_ctiles = w.n_out.div_ceil(tc) as u32;
        let swz = self.gemm_pt_swizzle.max(1).min(n_rtiles.max(1));
        let push = Push::default().u32s(&[rows as u32, w.k as u32, w.n_out as u32, pb, w.k4 as u32, swz]);
        let Some(tab32) = &self.tab32 else {
            return Err("30-bit uint32 GPU pipelines require Chain::rns30 (all primes < 2^30)".into());
        };
        dispatch_rw!(self, "gemm_pt32", pipe, &[&src.buf, &w.buf.buf, &out.buf, tab32], 1u32 << 2, &push.0, [n_ctiles * swz, n_rtiles.div_ceil(swz), 1])
    }

    /// 30-bit `uint32` `ct x ct` tensor GEMM (`gemm_i8_32.comp`): 4 bytes -> 16 dot4s (3.06x fewer than 54-bit!).
    #[allow(clippy::too_many_arguments)]
    pub fn gemm_i8_32(&mut self, j: usize, gl: &DVec32, gr: &DVec32, cols: usize, kdim: usize, mode: u32, r: usize, rp: usize, out: [&DVec32; 4]) -> Result<(), String> {
        let pipe = self.p_gemm_i8_32.ok_or("gemm_i8_32 needs shaderIntegerDotProduct")?;
        let n = self.ring.n;
        let push = Push::default().u32s(&[n as u32, cols as u32, kdim as u32, self.pb(j), mode, r as u32, rp as u32]);
        let groups = [cols.div_ceil(32) as u32, (2 * n).div_ceil(32) as u32, DEG_W as u32];
        let Some(tab32) = &self.tab32 else {
            return Err("30-bit uint32 GPU pipelines require Chain::rns30 (all primes < 2^30)".into());
        };
        let bufs = [&gl.buf, &gr.buf, &out[0].buf, &out[1].buf, &out[2].buf, &out[3].buf, tab32];
        dispatch_rw!(self, "gemm_i8_32", pipe, &bufs, 0b0011_1100, &push.0, groups)
    }

    /// Builds and uploads a 30-bit `bconv32.comp` conversion table from source primes `q` to target primes `p`.
    pub fn upload_bconv32(&mut self, q: &[u32], p: &[u32]) -> Result<DevBconv32, String> {
        let (a, b) = (q.len(), p.len());
        assert!(a >= 1 && a <= 64 && b >= 1);
        let mut tbl = Vec::with_capacity(4 * a + 3 * b + a * b);
        let mut h_src = Vec::with_capacity(a);
        for (i, &qi) in q.iter().enumerate() {
            let (mui, _) = mont32_params(qi);
            let qhat = q.iter().enumerate().filter(|&(o, _)| o != i).fold(1u64, |acc, (_, &qo)| (acc * (qo as u64 % qi as u64)) % qi as u64);
            let qhat_inv = invmod(qhat, qi as u64) as u32;
            let hi = qi / 2;
            h_src.push(hi);
            tbl.extend_from_slice(&[qi, mui, to_mont32(qhat_inv, qi), hi]);
        }
        let mut m_mat = vec![0u32; b * a];
        for (j, &pj) in p.iter().enumerate() {
            let (muj, _) = mont32_params(pj);
            let mut hj_sum = 0u64;
            for (i, &qi) in q.iter().enumerate() {
                let qhat_j = q.iter().enumerate().filter(|&(o, _)| o != i).fold(1u64, |acc, (_, &qo)| (acc * (qo as u64 % pj as u64)) % pj as u64);
                m_mat[j * a + i] = to_mont32(qhat_j as u32, pj);
                hj_sum = (hj_sum + (h_src[i] as u64) * qhat_j) % pj as u64;
                let _ = qi;
            }
            tbl.extend_from_slice(&[pj, muj, hj_sum as u32]);
        }
        tbl.extend_from_slice(&m_mat);
        Ok(DevBconv32 { alpha: a, beta: b, t: self.upload32(&tbl)? })
    }

    pub fn free_bconv32(&mut self, b: DevBconv32) {
        self.free32(b.t);
    }

    /// 30-bit `uint32` arbitrary-`(alpha, beta)` RNS basis conversion (`bconv32.comp`).
    pub fn bconv32(&mut self, b: &DevBconv32, x: &DVec32, y: &DVec32, npts: usize) -> Result<(), String> {
        assert!(x.len >= b.alpha * npts && y.len >= b.beta * npts);
        let (gx, groups) = Self::grid(npts, 64);
        let push = Push::default().u32s(&[npts as u32, b.alpha as u32, b.beta as u32, gx]);
        dispatch_rw!(self, "bconv32", self.p_bconv32, &[&x.buf, &y.buf, &b.t.buf], 1u32 << 1, &push.0, groups)
    }

    /// 30-bit `uint32` arbitrary-`L` key-switching inner product (`ks32.comp`).
    #[allow(clippy::too_many_arguments)]
    pub fn ks_acc32(&mut self, j: usize, d: &DVec32, kb: &DVec32, ka: &DVec32, u0: &DVec32, u1: &DVec32, first: bool) -> Result<(), String> {
        let count = d.len;
        let (gx, groups) = Self::grid(count, 64);
        let push = Push::default().u32s(&[count as u32, gx, self.pb(j), first as u32]);
        let Some(tab32) = &self.tab32 else {
            return Err("30-bit uint32 GPU pipelines require Chain::rns30 (all primes < 2^30)".into());
        };
        dispatch_rw!(self, "ks32", self.p_ks32, &[&d.buf, &kb.buf, &ka.buf, &u0.buf, &u1.buf, tab32], (1u32 << 3) | (1u32 << 4), &push.0, groups)
    }

    /// 30-bit `uint32` on-GPU `seed_a` expansion directly into `DVec32` (`xof_a32.comp`, `mode = 1`).
    pub fn expand_rvec_a32(&mut self, seed_a: &crate::xof::Digest, j: usize, k: usize, out: &DVec32) -> Result<(), String> {
        let rl = self.ring.rlen();
        assert_eq!(out.len, k * rl);
        let p = self.ring.pr[j].p;
        let (gx, groups) = Self::grid(k, 64);
        let push = Push::default()
            .u32s(&[rl as u32, k as u32, 0, gx, 0, 1])
            .u64s(&[p, p.next_power_of_two().wrapping_sub(1)])
            .u64s(&Self::xof_rvec_template(seed_a, j));
        dispatch_rw!(self, "xof_a32", self.p_xof32, &[&out.buf], 1u32 << 0, &push.0, groups)
    }
}

// ============================================================================
// Generic-`L` 30-bit RNS Key Switching on the Device (`pw32`, `auto32`, `ks_r32`)
// ============================================================================

/// `pw32.comp` modes (see the shader header).
pub mod pw32 {
    pub const ADD: u32 = 0;
    pub const SUB: u32 = 1;
    pub const MULADD_C: u32 = 2;
    pub const SCALE_C: u32 = 3;
    pub const MULADD_V: u32 = 4;
    pub const MUL_V: u32 = 5;
    pub const CONVERT: u32 = 6;
    pub const MD_FIN: u32 = 7;
    pub const NEG: u32 = 8;
    pub const COPY: u32 = 9;
    pub const ZERO: u32 = 10;
    pub const MULADD_VC: u32 = 11;
    pub const DOT_CH: u32 = 12;
    pub const BCAST: u32 = 13;
    pub(crate) const ADD_PLANES: u32 = 14;
}

/// CPU 64-bit Montgomery residues (`C127Ring` storage) to the device's 32-bit Montgomery form of the same
/// residue: `x 2^64 -> x 2^32` is one 32-bit Montgomery reduction (`v < p < 2^30`).
pub fn mont64_to_dev32(v: &[u64], p: u64) -> Vec<u32> {
    let (mu, _) = mont32_params(p as u32);
    v.iter().map(|&x| from_mont32(x as u32, p as u32, mu)).collect()
}

/// Inverse of [`mont64_to_dev32`].
pub fn dev32_to_mont64(v: &[u32], p: u64) -> Vec<u64> {
    v.iter().map(|&x| to_mont32(x, p as u32) as u64).collect()
}

/// The 32-bit Montgomery form of a plain residue `x < p`.
pub fn mont32_of(x: u64, p: u64) -> u32 {
    to_mont32((x % p) as u32, p as u32)
}

/// An `R`-sized key-switching key ([`KsKey`], [`KeyShape::R`]) on the device: `b[i][kj]`, `a[i][kj]` over the key's
/// own `Q P` basis (`kj` as in `KsLayout::key_pos`), in 32-bit Montgomery form.
pub struct DevRKey32 {
    pub layout: crate::c127_ctct_lora::KsLayout,
    pub b: Vec<Vec<DVec32>>,
    pub a: Vec<Vec<DVec32>>,
}

impl DevRKey32 {
    /// Position of `Q P` position `pos` of a level-`lvl` ciphertext inside the key's basis.
    fn key_pos(&self, lvl: usize, pos: usize) -> usize {
        if pos < lvl { pos } else { self.layout.top() + pos - lvl }
    }
}

const NO_TAB32: &str = "30-bit uint32 GPU pipelines require Chain::rns30 (all primes < 2^30)";

impl GpuFhe<'_> {
    /// One `pw32.comp` pass over `d` (modulo ring prime `jd`); `s` is modulo ring prime `js` (`CONVERT` only differs),
    /// `v` is read at `g mod v.len`. Unused operands may be `None`.
    #[allow(clippy::too_many_arguments)]
    pub fn pw32(
        &mut self,
        label: &'static str,
        mode: u32,
        d: &DVec32,
        s: Option<&DVec32>,
        v: Option<&DVec32>,
        jd: usize,
        js: usize,
        c_s: u32,
        c_d: u32,
        flags: u32,
    ) -> Result<(), String> {
        if s.is_some_and(|s| s.len != d.len) {
            return Err(format!("pw32 {label}: operand lengths differ"));
        }
        let vlen = v.map_or(1, |v| v.len);
        if v.is_some_and(|v| v.len == 0 || d.len % v.len != 0) {
            return Err(format!("pw32 {label}: broadcast length {vlen} does not divide {}", d.len));
        }
        self.pw32_raw(label, mode, d, s, v, jd, js, c_s, c_d, flags, vlen)
    }

    /// `d += sum_{c < k} s_c v_c` over `k` channels of `rl` points each (`pw32` `DOT_CH`; `d` holds one channel).
    pub fn dot_ch32(&mut self, j: usize, d: &DVec32, s: &DVec32, v: &DVec32, k: usize, accumulate: bool) -> Result<(), String> {
        if s.len != v.len || s.len != k * d.len {
            return Err(format!("dot_ch32: {} / {} words for {k} channels of {}", s.len, v.len, d.len));
        }
        self.pw32_raw("dot_ch32", pw32::DOT_CH, d, Some(s), Some(v), j, j, accumulate as u32, 0, k as u32, 1)
    }

    /// Add one public scalar per (channel, W) plane.
    pub(crate) fn add_planes32(&mut self, j: usize, d: &DVec32, bias: &DVec32) -> Result<(), String> {
        if bias.len.checked_mul(self.ring.n) != Some(d.len) {
            return Err("add_planes32: mismatched plane count".into());
        }
        self.pw32_raw("bias32", pw32::ADD_PLANES, d, Some(bias), None, j, j, 0, 0, 0, self.ring.n)
    }

    /// `d[c rl + i] = s[i] v[c]`: one `R` element times a per-channel constant (`pw32` `BCAST`).
    pub fn bcast32(&mut self, j: usize, d: &DVec32, s: &DVec32, v: &DVec32) -> Result<(), String> {
        if s.len == 0 || d.len != s.len * v.len {
            return Err(format!("bcast32: {} words from {} x {}", d.len, s.len, v.len));
        }
        self.pw32_raw("bcast32", pw32::BCAST, d, Some(s), Some(v), j, j, 0, 0, 0, s.len)
    }

    #[allow(clippy::too_many_arguments)]
    fn pw32_raw(
        &mut self,
        label: &'static str,
        mode: u32,
        d: &DVec32,
        s: Option<&DVec32>,
        v: Option<&DVec32>,
        jd: usize,
        js: usize,
        c_s: u32,
        c_d: u32,
        flags: u32,
        vlen: usize,
    ) -> Result<(), String> {
        let (gx, groups) = Self::grid(d.len, 64);
        let push = Push::default().u32s(&[d.len as u32, gx, mode, self.pb(jd), self.pb(js), c_s, c_d, flags, vlen as u32]);
        let Some(tab32) = &self.tab32 else { return Err(NO_TAB32.into()) };
        let sb = s.map_or(&d.buf, |x| &x.buf);
        let vb = v.map_or(&d.buf, |x| &x.buf);
        let bufs = [&d.buf, sb, vb, tab32];
        dispatch_rw!(self, label, self.p_pw32, &bufs, 1u32 << 0, &push.0, groups)
    }

    /// A zeroed device vector.
    pub fn zeros32(&mut self, len: usize) -> Result<DVec32, String> {
        let v = self.alloc32(len)?;
        self.pw32("zero32", pw32::ZERO, &v, None, None, 0, 0, 0, 0, 0)?;
        Ok(v)
    }

    /// A device copy of `v`.
    pub fn copy32(&mut self, v: &DVec32) -> Result<DVec32, String> {
        let out = self.alloc32(v.len)?;
        self.pw32("copy32", pw32::COPY, &out, Some(v), None, 0, 0, 0, 0, 0)?;
        Ok(out)
    }

    /// Coefficients to the evaluation domain of `k` `R` elements modulo ring prime `j` (`C127Ring::fwd_r`).
    pub fn fwd32(&mut self, j: usize, v: &DVec32) -> Result<(), String> {
        let n = self.ring.n;
        self.slot32("slot32", j, v, n, false)?;
        self.ntt32("ntt32_rows", j, v, false, false)
    }

    /// Evaluation domain to coefficients (`C127Ring::inv_r`).
    pub fn inv32(&mut self, j: usize, v: &DVec32) -> Result<(), String> {
        let n = self.ring.n;
        self.ntt32("ntt32_rows", j, v, false, true)?;
        self.slot32("slot32", j, v, n, true)
    }

    /// The device table `perm[x] = galois_index(j, h, x)`, uploaded once per `(j, h)`.
    fn perm32(&mut self, j: usize, h: usize) -> Result<(), String> {
        if !self.perm32.contains_key(&(j, h)) {
            let n = self.ring.n;
            let perm: Vec<u32> = (0..n).map(|x| if h == 1 { x as u32 } else { self.ring.galois_index(j, h, x) as u32 }).collect();
            let d = self.upload32(&perm)?;
            self.perm32.insert((j, h), d);
        }
        Ok(())
    }

    /// `dst (+)= tau(src)` modulo ring prime `j` for `tau = (X -> X^h, W -> sigma^rot(W))` (`automorphism_eval`).
    pub fn auto32(&mut self, j: usize, dst: &DVec32, src: &DVec32, (h, rot): (usize, usize), accumulate: bool) -> Result<(), String> {
        if dst.len != src.len || dst.len % self.ring.rlen() != 0 {
            return Err(format!("auto32: lengths {} / {}", dst.len, src.len));
        }
        self.perm32(j, h)?;
        let (gx, groups) = Self::grid(dst.len, 64);
        let push = Push::default().u32s(&[dst.len as u32, gx, self.ring.n as u32, (rot % DEG_W) as u32, self.pb(j), accumulate as u32]);
        let Some(tab32) = &self.tab32 else { return Err(NO_TAB32.into()) };
        let perm = &self.perm32[&(j, h)].buf;
        dispatch_rw!(self, "auto32", self.p_auto32, &[&dst.buf, &src.buf, perm, tab32], 1u32 << 0, &push.0, groups)
    }

    /// Uploads an `R`-sized key ([`KeyShape::R`]) in 32-bit Montgomery form.
    pub fn upload_rkey32(&mut self, key: &KsKey) -> Result<DevRKey32, String> {
        if key.shape != KeyShape::R {
            return Err("upload_rkey32 needs an R-sized key".into());
        }
        let primes = key.primes();
        let mut b = Vec::with_capacity(key.b.len());
        let mut a = Vec::with_capacity(key.b.len());
        for i in 0..key.b.len() {
            let mut bi = Vec::with_capacity(primes.len());
            let mut ai = Vec::with_capacity(primes.len());
            for (kj, &j) in primes.iter().enumerate() {
                let p = self.ring.pr[j].p;
                bi.push(self.upload32(&mont64_to_dev32(&key.b[i][kj], p))?);
                ai.push(self.upload32(&mont64_to_dev32(&key.a_r[i][kj], p))?);
            }
            b.push(bi);
            a.push(ai);
        }
        Ok(DevRKey32 { layout: key.layout.clone(), b, a })
    }

    pub fn free_rkey32(&mut self, key: DevRKey32) {
        for v in key.b.into_iter().chain(key.a).flatten() {
            self.free32(v);
        }
    }

    /// Digits of `c` (level `c.len()`, evaluation domain) over the `Q P` basis of `layout`
    /// (`C127Ring::mod_up` for one-prime digits): `[digit][position in layout.qp(lvl)]`.
    pub fn mod_up32(&mut self, c: &[DVec32], layout: &crate::c127_ctct_lora::KsLayout) -> Result<Vec<Vec<DVec32>>, String> {
        let lvl = c.len();
        let groups = layout.at(lvl);
        if groups.iter().any(|&(s, e)| e != s + 1) {
            return Err("mod_up32 supports one-prime digits (KsLayout::per_prime)".into());
        }
        let qp = layout.qp(lvl);
        let mut out = Vec::with_capacity(groups.len());
        for (i, _) in groups {
            let coef = self.copy32(&c[i])?;
            self.inv32(i, &coef)?;
            let one_i = mont32_of(1, self.ring.pr[i].p);
            let mut row = Vec::with_capacity(qp.len());
            for &j in &qp {
                if j == i {
                    row.push(self.copy32(&c[i])?);
                    continue;
                }
                let d = self.alloc32(coef.len)?;
                let one_j = mont32_of(1, self.ring.pr[j].p);
                self.pw32("modup_convert32", pw32::CONVERT, &d, Some(&coef), None, j, i, one_i, one_j, 0)?;
                self.fwd32(j, &d)?;
                row.push(d);
            }
            self.free32(coef);
            out.push(row);
        }
        Ok(out)
    }

    pub fn free_digits32(&mut self, digits: Vec<Vec<DVec32>>) {
        for v in digits.into_iter().flatten() {
            self.free32(v);
        }
    }

    /// `(u - delta) / P` over the data primes (`C127Ring::mod_down`): `u` is over `0..lvl` followed by `specials`
    /// (ring prime indices); consumes `u`.
    pub fn mod_down32(&mut self, mut u: Vec<DVec32>, specials: &[usize], tmul: u64) -> Result<Vec<DVec32>, String> {
        let k = specials.len();
        if k == 0 || u.len() <= k {
            return Err(format!("mod_down32: {} components for {k} special primes", u.len()));
        }
        let lvl = u.len() - k;
        let sp: Vec<u64> = specials.iter().map(|&j| self.ring.pr[j].p).collect();
        let phat_mod = |i: usize, m: u64| (0..k).filter(|&o| o != i).fold(1u64, |acc, o| mulmod(acc, sp[o] % m, m));
        let rs: Vec<DVec32> = u.drain(lvl..).collect();
        for (i, r) in rs.iter().enumerate() {
            self.inv32(specials[i], r)?;
        }
        let ws_c: Vec<u32> = (0..k)
            .map(|i| mont32_of(mulmod(invmod(tmul % sp[i], sp[i]), invmod(phat_mod(i, sp[i]), sp[i]), sp[i]), sp[i]))
            .collect();
        for (j, uj) in u.iter().enumerate() {
            let p = self.ring.pr[j].p;
            let delta = self.alloc32(uj.len)?;
            for i in 0..k {
                let coef = mont32_of(mulmod(tmul % p, phat_mod(i, p), p), p);
                self.pw32("moddown_delta32", pw32::CONVERT, &delta, Some(&rs[i]), None, j, specials[i], ws_c[i], coef, (i > 0) as u32)?;
            }
            self.fwd32(j, &delta)?;
            let pmod = sp.iter().fold(1u64, |acc, &q| mulmod(acc, q % p, p));
            let pinv = mont32_of(invmod(pmod, p), p);
            self.pw32("moddown_fin32", pw32::MD_FIN, uj, Some(&delta), None, j, j, 0, pinv, 0)?;
            self.free32(delta);
        }
        for r in rs {
            self.free32(r);
        }
        Ok(u)
    }

    /// `u_0 += <tau(digits), b>`, `u_1 += <tau(digits), a>` over the `Q P` basis of a level-`lvl` ciphertext, any
    /// digit count (`C127Ring::ks_acc_rkey` with one key for every element).
    pub fn ks_acc_rkey32(
        &mut self,
        digits: &[Vec<DVec32>],
        lvl: usize,
        (h, rot): (usize, usize),
        key: &DevRKey32,
        u: &[Vec<DVec32>; 2],
    ) -> Result<(), String> {
        let qp = key.layout.qp(lvl);
        if digits.len() != key.layout.at(lvl).len() || u[0].len() != qp.len() || u[1].len() != qp.len() {
            return Err(format!("ks_acc_rkey32: {} digits, {} accumulator primes for level {lvl}", digits.len(), u[0].len()));
        }
        for &j in &qp {
            self.perm32(j, h)?;
        }
        let n = self.ring.n;
        for (i, di) in digits.iter().enumerate() {
            for (pos, &j) in qp.iter().enumerate() {
                let kj = key.key_pos(lvl, pos);
                let d = &di[pos];
                let (gx, groups) = Self::grid(d.len, 64);
                let push = Push::default().u32s(&[d.len as u32, gx, n as u32, (rot % DEG_W) as u32, self.pb(j)]);
                let Some(tab32) = &self.tab32 else { return Err(NO_TAB32.into()) };
                let perm = &self.perm32[&(j, h)].buf;
                let bufs = [&d.buf, &key.b[i][kj].buf, &key.a[i][kj].buf, &u[0][pos].buf, &u[1][pos].buf, perm, tab32];
                dispatch_rw!(self, "ks_r32", self.p_ksr32, &bufs, (1u32 << 3) | (1u32 << 4), &push.0, groups)?;
            }
        }
        Ok(())
    }

    /// Zeroed `Q P` accumulators of `len` words per prime for a level-`lvl` ciphertext with `n_sp` special primes.
    pub fn zero_qp32(&mut self, len: usize, lvl: usize, n_sp: usize) -> Result<[Vec<DVec32>; 2], String> {
        let mk = |g: &mut Self| -> Result<Vec<DVec32>, String> { (0..lvl + n_sp).map(|_| g.zeros32(len)).collect() };
        let u0 = mk(self)?;
        let u1 = mk(self)?;
        Ok([u0, u1])
    }
}

/// Bit-exact gate and benchmark suite for the 30-bit `uint32` GPU FHE datapath (`ntt32`, `slot32`,
/// `gemm_pt32`, `gemm_i8_32`, `bconv32`, `ks32`, `xof_a32`) and upgraded 54-bit `gemm_pt` + hazard barriers.
pub mod rns30_gpu {
    use super::*;
    use crate::c127_coeff_gemm::coeff_gemm_residues;
    use crate::c127_ctct_lora::{Chain, RVecCt};
    use crate::xof::SeedSource;

    pub fn gate_30bit(g: &mut GpuFhe) -> Result<Vec<(String, usize, usize)>, String> {
        let ring = g.ring;
        assert!(ring.is_rns30());
        let (n, rl) = (ring.n, ring.rlen());
        let mut checks = Vec::new();
        let mut st = 0x3030_F4E1_ABCD_1234u64;
        let mut nxt = || {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            st
        };

        // 1. ntt32 (forward + inverse, rows + cols) bit-exact vs CPU FastNtt
        let p0 = ring.pr[0].p as u32;
        let raw_r: Vec<u32> = (0..rl).map(|_| (nxt() % p0 as u64) as u32).collect();
        let mut cpu_ntt: Vec<u64> = raw_r.iter().map(|&v| v as u64).collect();
        ring.pr[0].ntt_rows(&mut cpu_ntt, false);
        let d_ntt = g.upload32(&raw_r)?;
        g.ntt32("ntt32_fwd", 0, &d_ntt, false, false)?;
        let gpu_fwd = g.download32(&d_ntt)?;
        let mism_fwd = gpu_fwd.iter().zip(&cpu_ntt).filter(|(&a, &b)| a as u64 != b).count();
        checks.push(("ntt32 forward rows vs CPU".into(), rl, mism_fwd));
        g.ntt32("ntt32_inv", 0, &d_ntt, false, true)?;
        let gpu_inv = g.download32(&d_ntt)?;
        let mism_inv = gpu_inv.iter().zip(&raw_r).filter(|(&a, &b)| a != b).count();
        checks.push(("ntt32 roundtrip inv(fwd(x)) == x".into(), rl, mism_inv));
        g.free32(d_ntt);

        // 2. slot32 (forward + inverse) bit-exact vs CPU SlotConv (converting between Mont64 and Mont32)
        let (mu0, _) = mont32_params(p0);
        let plain_r: Vec<u32> = (0..rl).map(|_| (nxt() % p0 as u64) as u32).collect();
        let m32_in: Vec<u32> = plain_r.iter().map(|&v| to_mont32(v, p0)).collect();
        let mut m64_cpu: Vec<u64> = plain_r.iter().map(|&v| ring.pr[0].ctx().to_mont(v as u64)).collect();
        ring.pr[0].slot_apply(false, &mut m64_cpu, n);
        let cpu_slot_plain: Vec<u32> = m64_cpu.iter().map(|&v| ring.pr[0].ctx().from_mont(v) as u32).collect();
        let d_sl = g.upload32(&m32_in)?;
        g.slot32("slot32_fwd", 0, &d_sl, n, false)?;
        let gpu_sl_plain: Vec<u32> = g.download32(&d_sl)?.into_iter().map(|v| from_mont32(v, p0, mu0)).collect();
        let mism_sl = gpu_sl_plain.iter().zip(&cpu_slot_plain).filter(|(&a, &b)| a != b).count();
        checks.push(("slot32 forward vs CPU SlotConv".into(), rl, mism_sl));
        g.slot32("slot32_inv", 0, &d_sl, n, true)?;
        let gpu_sl_rt: Vec<u32> = g.download32(&d_sl)?.into_iter().map(|v| from_mont32(v, p0, mu0)).collect();
        let mism_sl_rt = gpu_sl_rt.iter().zip(&plain_r).filter(|(&a, &b)| a != b).count();
        checks.push(("slot32 roundtrip inv(fwd(x)) == x".into(), rl, mism_sl_rt));
        g.free32(d_sl);

        // 3. gemm_pt32 (signed u7 x i8 dot4 + 2D IC swizzle, 0 colsum) bit-exact vs CPU coeff_gemm_residues
        let (k, n_out) = (67usize, 133usize);
        let src_u32: Vec<u32> = (0..k * rl).map(|i| match i % 5 { 0 => 0, 1 => p0 - 1, _ => (nxt() % p0 as u64) as u32 }).collect();
        let src_u64: Vec<u64> = src_u32.iter().map(|&v| v as u64).collect();
        let w: Vec<i8> = (0..k * n_out).map(|i| match i % 7 { 0 => -128, 1 => 127, _ => (nxt() % 256) as u8 as i8 }).collect();
        let cpu_pt = coeff_gemm_residues(ring.pr[0].ctx(), p0 as u64, &src_u64, k, rl, &w, n_out);
        let d_src = g.upload32(&src_u32)?;
        let dw = g.upload_weights(&w, k, n_out)?;
        let d_out = g.alloc32(n_out * rl)?;
        g.gemm_pt32(0, &d_src, rl, &dw, &d_out)?;
        let gpu_pt = g.download32(&d_out)?;
        let mism_pt = gpu_pt.iter().zip(&cpu_pt).filter(|(&a, &b)| a as u64 != b).count();
        checks.push(("gemm_pt32 (u7 x i8 + IC swizzle) vs CPU".into(), n_out * rl, mism_pt));
        g.free32(d_src);
        g.free32(d_out);
        g.free_weights(dw);

        // 4. gemm_i8_32 (4-byte 16-dot4 tensor GEMM) bit-exact vs u64 reference
        let kdim = 37usize;
        let n2 = 2 * n;
        let gl_plain: Vec<u32> = (0..DEG_W * n2 * kdim).map(|_| (nxt() % p0 as u64) as u32).collect();
        let gr_plain: Vec<u32> = (0..DEG_W * n2 * kdim).map(|_| (nxt() % p0 as u64) as u32).collect();
        let gl_m32: Vec<u32> = gl_plain.iter().map(|&v| to_mont32(v, p0)).collect();
        let gr_m32: Vec<u32> = gr_plain.iter().map(|&v| to_mont32(v, p0)).collect();
        let d_gl = g.upload32(&gl_m32)?;
        let d_gr = g.upload32(&gr_m32)?;
        let o0 = g.alloc32(ring.r2len())?;
        let o1 = g.alloc32(ring.r2len())?;
        let o2 = g.alloc32(ring.r2len())?;
        let o3 = g.alloc32(ring.r2len())?;
        g.gemm_i8_32(0, &d_gl, &d_gr, n2, kdim, 0, 0, 0, [&o0, &o1, &o2, &o3])?;
        let g0: Vec<u32> = g.download32(&o0)?.into_iter().map(|v| from_mont32(v, p0, mu0)).collect();
        let mut mism_t = 0usize;
        for l in 0..DEG_W {
            for x in 0..n.min(4) {
                for z in 0..n.min(8) {
                    let mut sum = 0u128;
                    for kk in 0..kdim {
                        sum += gl_plain[(l * n2 + x) * kdim + kk] as u128 * gr_plain[(l * n2 + z) * kdim + kk] as u128;
                    }
                    let want = (sum % p0 as u128) as u32;
                    if g0[(l * n + x) * n + z] != want {
                        mism_t += 1;
                    }
                }
            }
        }
        checks.push(("gemm_i8_32 (16-dot4 tensor) vs exact reference".into(), DEG_W * n.min(4) * n.min(8), mism_t));
        g.free32(d_gl);
        g.free32(d_gr);
        for o in [o0, o1, o2, o3] { g.free32(o); }

        // 5. bconv32 (6 -> 2 multi-limb basis conversion) bit-exact vs exact centered CRT reference
        let (alpha, beta) = (ring.l.min(6), ring.specials.len().min(2));
        let qs: Vec<u32> = (0..alpha).map(|i| ring.pr[i].p as u32).collect();
        let ps: Vec<u32> = (0..beta).map(|j| ring.pr[ring.l + j].p as u32).collect();
        let npts = 513usize;
        let mut x_bc = Vec::with_capacity(alpha * npts);
        for &qi in &qs {
            for _ in 0..npts {
                x_bc.push((nxt() % qi as u64) as u32);
            }
        }
        let db32 = g.upload_bconv32(&qs, &ps)?;
        let dx32 = g.upload32(&x_bc)?;
        let dy32 = g.alloc32(beta * npts)?;
        g.bconv32(&db32, &dx32, &dy32, npts)?;
        let gy32 = g.download32(&dy32)?;
        let mut mism_bc = 0usize;
        // Exact CPU centered fast basis conversion check
        for pt in 0..npts {
            let cs: Vec<i64> = (0..alpha)
                .map(|i| {
                    let qi = qs[i] as u64;
                    let qhat = (0..alpha).filter(|&o| o != i).fold(1u64, |acc, o| (acc * (qs[o] as u64 % qi)) % qi);
                    let qhat_inv = invmod(qhat, qi);
                    let c = (x_bc[i * npts + pt] as u64 * qhat_inv) % qi;
                    let c_shifted = (c + qi / 2) % qi;
                    c_shifted as i64 - (qi / 2) as i64
                })
                .collect();
            for j in 0..beta {
                let pj = ps[j] as i128;
                let mut acc = 0i128;
                for i in 0..alpha {
                    let qhat_j = (0..alpha).filter(|&o| o != i).fold(1u64, |acc, o| (acc * (qs[o] as u64 % ps[j] as u64)) % ps[j] as u64) as i128;
                    acc += cs[i] as i128 * qhat_j;
                }
                let want = acc.rem_euclid(pj) as u32;
                if gy32[j * npts + pt] != want {
                    mism_bc += 1;
                }
            }
        }
        checks.push((format!("bconv32 ({alpha} -> {beta}) vs exact centered CRT"), beta * npts, mism_bc));
        g.free_bconv32(db32);
        g.free32(dx32);
        g.free32(dy32);

        // 6. ks32 (arbitrary-L 30-bit key-switching inner product across 6 digits)
        let cnt = rl;
        let d_u0 = g.alloc32(cnt)?;
        let d_u1 = g.alloc32(cnt)?;
        let mut want0 = vec![0u64; cnt];
        let mut want1 = vec![0u64; cnt];
        for dig in 0..ring.l {
            let dv: Vec<u32> = (0..cnt).map(|_| (nxt() % p0 as u64) as u32).collect();
            let kb: Vec<u32> = (0..cnt).map(|_| (nxt() % p0 as u64) as u32).collect();
            let ka: Vec<u32> = (0..cnt).map(|_| (nxt() % p0 as u64) as u32).collect();
            for i in 0..cnt {
                want0[i] = (want0[i] + dv[i] as u64 * kb[i] as u64) % p0 as u64;
                want1[i] = (want1[i] + dv[i] as u64 * ka[i] as u64) % p0 as u64;
            }
            let dd = g.upload32(&dv.iter().map(|&v| to_mont32(v, p0)).collect::<Vec<_>>())?;
            let dkb = g.upload32(&kb.iter().map(|&v| to_mont32(v, p0)).collect::<Vec<_>>())?;
            let dka = g.upload32(&ka.iter().map(|&v| to_mont32(v, p0)).collect::<Vec<_>>())?;
            g.ks_acc32(0, &dd, &dkb, &dka, &d_u0, &d_u1, dig == 0)?;
            g.free32(dd);
            g.free32(dkb);
            g.free32(dka);
        }
        let gu0: Vec<u32> = g.download32(&d_u0)?.into_iter().map(|v| from_mont32(v, p0, mu0)).collect();
        let gu1: Vec<u32> = g.download32(&d_u1)?.into_iter().map(|v| from_mont32(v, p0, mu0)).collect();
        let mism_ks = gu0.iter().zip(&want0).filter(|(&a, &b)| a as u64 != b).count()
            + gu1.iter().zip(&want1).filter(|(&a, &b)| a as u64 != b).count();
        checks.push((format!("ks32 ({}-digit arbitrary-L) vs CPU", ring.l), 2 * cnt, mism_ks));
        g.free32(d_u0);
        g.free32(d_u1);

        // 7. xof_a32 (on-GPU seed_a expansion directly into uint32) bit-exact vs CPU RVecCt::expand_a_level
        let seed_a = SeedSource::FixedForBenchmark(b"xof32-gate").draw(b"seed");
        let k_xof = 11usize;
        let cpu_a = RVecCt::expand_a_level(ring, &seed_a, k_xof, 2);
        let d_a0 = g.alloc32(k_xof * rl)?;
        let d_a1 = g.alloc32(k_xof * rl)?;
        g.expand_rvec_a32(&seed_a, 0, k_xof, &d_a0)?;
        g.expand_rvec_a32(&seed_a, 1, k_xof, &d_a1)?;
        let ga0 = g.download32(&d_a0)?;
        let ga1 = g.download32(&d_a1)?;
        let mism_xof = ga0.iter().zip(&cpu_a[0]).filter(|(&a, &b)| a as u64 != b).count()
            + ga1.iter().zip(&cpu_a[1]).filter(|(&a, &b)| a as u64 != b).count();
        checks.push(("xof_a32 on-GPU seed_a expansion vs CPU".into(), 2 * k_xof * rl, mism_xof));
        g.free32(d_a0);
        g.free32(d_a1);

        Ok(checks)
    }

    /// Runs the 30-bit GPU bit-exact gate + multi-limb RX 6750 XT performance benchmark (called from
    /// ignored test `rns30_gpu_gate_and_bench` on the GPU host).
    pub fn run_30bit_gate_and_bench_json() -> Result<String, String> {
        let n = 512usize;
        let chain = Chain::rns30(n, 6, 2);
        let ring = C127Ring::with_chain(n, &chain);
        let mut g = GpuFhe::new(&ring)?;
        let checks = gate_30bit(&mut g)?;
        let all_ok = checks.iter().all(|c| c.2 == 0);
        if !all_ok {
            return Err(format!("30-bit GPU gate failed: {checks:?}"));
        }
        let rl = ring.rlen(); // 9216
        let (k, n_out) = (5120usize, 5120usize);
        let mut st = 0x5EED_3030u64;
        let mut nxt = || { st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); st };
        let w: Vec<i8> = (0..k * n_out).map(|_| (nxt() % 256) as u8 as i8).collect();
        let dw = g.upload_weights(&w, k, n_out)?;
        let p0 = ring.pr[0].p as u32;
        let src32: Vec<u32> = (0..k * rl).map(|_| (nxt() % p0 as u64) as u32).collect();
        let d_src32 = g.upload32(&src32)?;
        let d_out32 = g.alloc32(n_out * rl)?;

        // Measure swizzled vs unswizzled 30-bit gemm_pt32 (1 limb, 9216 x 5120 x 5120).
        let mut bench_gemm_pt32 = |swz: u32| -> Result<f64, String> {
            g.gemm_pt_swizzle = swz;
            let mut best = f64::INFINITY;
            for _ in 0..3 {
                let t0 = Instant::now();
                g.batched(|g| g.gemm_pt32(0, &d_src32, rl, &dw, &d_out32))?;
                best = best.min(t0.elapsed().as_secs_f64() * 1e3);
            }
            Ok(best)
        };
        let pt32_noswz_ms = bench_gemm_pt32(1)?;
        let pt32_swz8_ms = bench_gemm_pt32(8)?;
        g.free32(d_src32);
        g.free32(d_out32);
        g.free_weights(dw);

        // Measure 30-bit ntt32 & slot32 on one R2 component (4,718,592 words = 18.87 MB).
        let r2 = ring.r2len();
        let d_r2 = g.alloc32(r2)?;
        let mut best_ntt32_r = f64::INFINITY;
        let mut best_slot32 = f64::INFINITY;
        for _ in 0..5 {
            let t0 = Instant::now();
            g.batched(|g| g.ntt32("ntt32", 0, &d_r2, false, false))?;
            best_ntt32_r = best_ntt32_r.min(t0.elapsed().as_secs_f64() * 1e3);
            let t0 = Instant::now();
            g.batched(|g| g.slot32("slot32", 0, &d_r2, n * n, false))?;
            best_slot32 = best_slot32.min(t0.elapsed().as_secs_f64() * 1e3);
        }
        g.free32(d_r2);

        // Measure overlapped hazard-only batch vs serialized per-dispatch timestamps across 6 independent primes!
        let mut d_vecs = Vec::new();
        for _ in 0..6 { d_vecs.push(g.alloc32(rl * 32)?); }
        let run_6primes = |g: &mut GpuFhe, prof: bool| -> Result<(f64, u64), String> {
            g.set_profile_dispatches(prof);
            let mut best = f64::INFINITY;
            let mut bars = 0;
            for _ in 0..5 {
                let t0 = Instant::now();
                g.batched(|g| {
                    for j in 0..6 {
                        g.ntt32("ntt32", j, &d_vecs[j], false, false)?;
                    }
                    for j in 0..6 {
                        g.slot32("slot32", j, &d_vecs[j], n, false)?;
                    }
                    Ok(())
                })?;
                best = best.min(t0.elapsed().as_secs_f64() * 1e3);
                bars = g.last_batch_barriers;
            }
            Ok((best, bars))
        };
        let (ov_ms, ov_bars) = run_6primes(&mut g, false)?;
        let (ser_ms, ser_bars) = run_6primes(&mut g, true)?;
        for v in d_vecs { g.free32(v); }
        g.trim();

        // Check pipeline scratch spill stats if DPW_VK_PIPELINE_STATS=1 is set.
        let stats_str = match g.kernel_stats() {
            Ok(st) => st
                .into_iter()
                .map(|(k, v)| {
                    let inner: Vec<String> = v.into_iter().map(|(kk, vv)| format!("\"{}\":\"{}\"", kk, vv.replace('"', "'"))).collect();
                    format!("\"{k}\":{{{}}}", inner.join(","))
                })
                .collect::<Vec<_>>()
                .join(","),
            Err(_) => String::new(),
        };

        let chk_json: Vec<String> = checks.iter().map(|(nm, len, m)| format!("{{\"name\":\"{nm}\",\"len\":{len},\"mismatches\":{m}}}")).collect();
        Ok(format!(
            "{{\"device\":\"{}\",\"n\":{n},\"l_data\":6,\"l_special\":2,\"gate_ok\":{all_ok},\"gate_checks\":[{}],\"gemm_pt32_input\":\"synthetic modular GEMM, LCG residues\",\"gemm_pt32_5120x5120_9216tok_1limb_noswz_ms\":{pt32_noswz_ms:.3},\"gemm_pt32_5120x5120_9216tok_1limb_swz8_ms\":{pt32_swz8_ms:.3},\"ntt32_r2_rows_ms\":{best_ntt32_r:.3},\"slot32_r2_ms\":{best_slot32:.3},\"batch6_overlapped_ms\":{ov_ms:.3},\"batch6_overlapped_barriers\":{ov_bars},\"batch6_serialized_ms\":{ser_ms:.3},\"batch6_serialized_barriers\":{ser_bars},\"pipeline_stats\":{{{stats_str}}}}}",
            g.device_name(),
            chk_json.join(",")
        ))
    }
}

#[cfg(test)]
mod rns30_gpu_tests {
    use super::rns30_gpu;

    #[test]
    #[ignore = "requires Vulkan 1.3 GPU hardware (run with -- --ignored --nocapture)"]
    fn rns30_gpu_gate_and_bench() {
        let json = rns30_gpu::run_30bit_gate_and_bench_json().expect("30-bit GPU gate and bench");
        println!("{json}");
    }

    /// `GpuFhe::new` falls back to a Vulkan 1.2 device when `shaderIntegerDotProduct` is unavailable, and
    /// Vulkan 1.2 accepts SPIR-V up to 1.5.
    #[test]
    fn embedded_spirv_modules_are_at_most_version_1_5() {
        use super::*;
        let embedded: [(&str, &[u8]); 29] = [
            ("ntt", SPV_NTT),
            ("ntt_from", SPV_NTT_FROM),
            ("ntt_md", SPV_NTT_MD),
            ("slot", SPV_SLOT),
            ("slot_conv", SPV_SLOT_CONV),
            ("pointwise", SPV_POINTWISE),
            ("ks_ip", SPV_KS_IP),
            ("ks_ntt", SPV_KS_NTT),
            ("bconv", SPV_BCONV),
            ("bconv_i8", SPV_BCONV_I8),
            ("xof_a", SPV_XOF_A),
            ("gather", SPV_GATHER),
            ("gemm", SPV_GEMM),
            ("gemm_i8", SPV_GEMM_I8),
            ("gemm_pt", SPV_GEMM_PT),
            ("extract", SPV_EXTRACT),
            ("ks_ip_r", SPV_KS_IP_R),
            ("out_switch", SPV_OUT_SWITCH),
            ("bsgs", SPV_BSGS),
            ("ntt32", SPV_NTT32),
            ("slot32", SPV_SLOT32),
            ("gemm_pt32", SPV_GEMM_PT32),
            ("gemm_i8_32", SPV_GEMM_I8_32),
            ("bconv32", SPV_BCONV32),
            ("ks32", SPV_KS32),
            ("xof_a32", SPV_XOF_A32),
            ("pw32", SPV_PW32),
            ("auto32", SPV_AUTO32),
            ("ks_r32", SPV_KS_R32),
        ];
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("shaders/fhe");
        let mut on_disk: Vec<String> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| p.extension().is_some_and(|x| x == "spv"))
            .map(|p| p.file_stem().unwrap().to_str().unwrap().to_owned())
            .collect();
        on_disk.sort();
        let mut names: Vec<String> = embedded.iter().map(|(n, _)| n.to_string()).collect();
        names.sort();
        assert_eq!(names, on_disk, "every checked-in module is embedded and listed here");
        for (name, bytes) in embedded {
            assert_eq!(std::fs::read(dir.join(format!("{name}.spv"))).unwrap(), bytes, "{name}: name matches its constant");
            let words = spv_words(bytes);
            assert_eq!(words[0], 0x0723_0203, "{name}: SPIR-V magic");
            assert!(words[1] <= 0x0001_0500, "{name}: SPIR-V version word {:#010x} exceeds 1.5", words[1]);
        }
    }

    #[test]
    fn mont32_and_tables32_match_mont64_and_reject_non_rns30_chains() {
        use super::{from_mont32, mont32_params, tables32, to_mont32, table_block, TAB_SLOT_FWD, TAB_SLOT_INV, TAB_TW};
        use crate::c127_ctct_lora::{C127Ring, Chain};

        let n = 16usize;
        let chain = Chain::rns30(n, 4, 2);
        let ring = C127Ring::with_chain(n, &chain);
        assert!(ring.is_rns30());
        let t32 = tables32(&ring);
        assert_eq!(t32.len(), ring.pr.len() * table_block(n));

        for (j, pr) in ring.pr.iter().enumerate() {
            let p = pr.p as u32;
            let (mu, r2) = mont32_params(p);
            assert_eq!(p.wrapping_mul(mu), u32::MAX, "p * mu == -1 mod 2^32");
            assert_eq!(r2 as u64, ((1u64 << 32) % pr.p) * ((1u64 << 32) % pr.p) % pr.p);
            for x in [0u32, 1, 2, p / 2, p - 2, p - 1] {
                let m = to_mont32(x, p);
                assert_eq!(from_mont32(m, p, mu), x);
            }
            let base = j * table_block(n);
            assert_eq!(t32[base], p);
            assert_eq!(t32[base + 1], mu);
            assert_eq!(t32[base + 2], r2);
            // Slot leaf matrices in tab32 must round-trip identically to Mont64 leaf matrices.
            let words64: Vec<u64> = pr.fwd_conv.l1.iter()
                .chain(pr.fwd_conv.l2.iter().flatten().flatten())
                .chain(pr.fwd_conv.l6.iter().flatten().flatten())
                .copied()
                .collect();
            for (k, &w64) in words64.iter().enumerate() {
                let plain = pr.ctx().from_mont(w64) as u32;
                assert_eq!(from_mont32(t32[base + TAB_SLOT_FWD + k], p, mu), plain);
            }
            let _ = (TAB_SLOT_INV, TAB_TW);
        }

        // Negative check: calling tables32 on a 54-bit chain panics cleanly instead of truncating primes.
        let ring54 = C127Ring::new(4);
        assert!(!ring54.is_rns30());
        let panicked = std::panic::catch_unwind(|| tables32(&ring54)).is_err();
        assert!(panicked, "tables32 must reject 54-bit primes");
    }
}
