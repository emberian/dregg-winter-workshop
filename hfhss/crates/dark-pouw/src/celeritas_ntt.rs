// SPDX-License-Identifier: AGPL-3.0-or-later
//! Celeritas (`arXiv:2612.06132`) Compressed-Shoup & Root-Power-Stepped Negacyclic RNS-NTT
//! + Argand (`ePrint 2026/3271`) Directed $s$-$t$ Min-Cut Deferred Relinearization over C127 FHE.
//!
//! ## 1. Celeritas In-Register Twiddle Reconstruction & Parity/Radix-4 Stepping
//! Standard Harvey Shoup NTT stores `(w, w')` where `w' = floor(w * 2^W / p)` (`2` words per twiddle,
//! `4 n` words per prime across forward and inverse tables). For odd prime `p < 2^W` and nonzero
//! twiddle `0 < w < p`, the Shoup quotient uniquely determines `w`:
//!
//! ```text
//! w = floor(w' * p / 2^W) + 1 = mulhi_W(w', p) + 1
//! ```
//!
//! Three traffic-reduction levels are implemented for both 30-bit (`u32`, `p < 2^30`) and 55/60-bit
//! (`u64`, `p < 2^55`) C127 RNS primes, all **bit-for-bit identical** in canonical output to
//! [`crate::c127_ctct_lora::FastNtt::forward`] / [`crate::c127_ctct_lora::FastNtt::inverse`]:
//! - [`CeleritasMode::CompressedShoup50`]: stores only `w'` (`50.0%` global table & traffic cut;
//!   bit-identical even at every intermediate lazy `[0, 4p)` butterfly!).
//! - [`CeleritasMode::ParityFactored75`]: stores only EVEN-index Shoup quotients `w'[2k]` plus the
//!   register-resident 4th-root constants `psi^{n/2}, psi^{-n/2}` (`75.0%` global twiddle table cut;
//!   matches the compiled Vulkan shader `shaders/fhe/celeritas_ntt32.comp`!).
//! - [`CeleritasMode::Radix4Stepped87`]: stores only stride-4 Shoup quotients `w'[4k]` plus a
//!   4-element 8th-root register table (`87.5%` global twiddle table cut for large `n`!).
//!
//! ## 2. Argand Directed $s$-$t$ Min-Cut Deferred Relinearization
//! Implements Algorithm 1 of `ePrint 2026/3271` via exact Dinic max-flow over C127 algebraic LLM
//! DAGs (`BilinearGLU`, `ChunkedPowerRetentionP2`, `BPMaxP4`, and composed `Algebraic3` blocks),
//! together with linear-dependence shared relinearization (`U_3 = U_1 ± U_2`) and a live 3-component
//! `(d_0, d_1, d_2)` C127 execution engine ([`CkksChannelCt3`]).

use crate::c127_coeff_gemm::{
    coeff_gemm_residues, max_col_l1, switch_slot_error, CkksChannelCt, CkksEngine, CkksServerKeys, CtMeta,
};
use crate::c127_ctct_lora::{C127Ring, RVecCt, Shape};
use crate::par::{par_chunks_mut, par_map};
use crate::single_server_fhe::{CausalAttnWeights, GatedFfnWeights};
use std::collections::{BTreeMap, VecDeque};
use std::time::Instant;

/// Compiled SPIR-V for `shaders/fhe/celeritas_ntt32.comp` (75%-reduced 30-bit Compressed Shoup NTT).
#[cfg(feature = "gpu")]
pub const SPV_CELERITAS_NTT32: &[u8] = spirv!("fhe/celeritas_ntt32");

/// Header words per prime in [`celeritas_tables32`]:
/// `[p, ninv_s, i_fwd, i_fwd_s, i_inv, i_inv_s, 0, 0]`, followed by `n/2` forward + `n/2` inverse
/// even-index 32-bit Shoup quotients.
pub const CTAB32_HEADER: usize = 8;

/// Global twiddle-table compression mode for Celeritas RNS-NTT.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CeleritasMode {
    /// Store `w'` only (`2 n` words/prime vs `4 n` standard -> exact `50.0%` reduction).
    CompressedShoup50,
    /// Store even `w'[2k]` only + 4th-root constants (`n` words/prime vs `4 n` -> `75.0%` reduction).
    ParityFactored75,
    /// Store stride-4 `w'[4k]` only + 8th-root 4-element table (`n/2` words/prime vs `4 n` -> `87.5%` reduction).
    Radix4Stepped87,
}

/// Measured twiddle-table storage and read-traffic comparison vs standard Shoup NTT.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TwiddleTrafficReport {
    pub mode: CeleritasMode,
    pub n: usize,
    pub word_bytes: usize,
    pub standard_table_bytes: usize,
    pub celeritas_table_bytes: usize,
    pub table_reduction_pct: f64,
    pub standard_stage_read_bytes: usize,
    pub celeritas_stage_read_bytes: usize,
    pub read_traffic_reduction_pct: f64,
}

/// Reconstruct exact nonzero twiddle `0 < w < p < 2^30` (odd `p`) from its 32-bit Shoup quotient
/// `ws = floor(w * 2^32 / p)` via one 32x32->64 high-half multiply and `+ 1`.
#[inline(always)]
pub const fn celeritas_recover_w32(ws: u32, p: u32) -> u32 {
    (((ws as u64) * (p as u64)) >> 32) as u32 + 1
}

/// Reconstruct exact nonzero twiddle `0 < w < p < 2^64` (odd `p`) from its 64-bit Shoup quotient
/// `ws = floor(w * 2^64 / p)` via one 64x64->128 high-half multiply and `+ 1`.
#[inline(always)]
pub const fn celeritas_recover_w64(ws: u64, p: u64) -> u64 {
    (((ws as u128) * (p as u128)) >> 64) as u64 + 1
}

#[inline(always)]
const fn shoup32_q(w: u32, p: u32) -> u32 {
    (((w as u64) << 32) / (p as u64)) as u32
}

#[inline(always)]
const fn shoup64_q(w: u64, p: u64) -> u64 {
    (((w as u128) << 64) / (p as u128)) as u64
}

#[inline(always)]
const fn mul_lazy32(x: u32, w: u32, ws: u32, p: u32) -> u32 {
    let q = (((x as u64) * (ws as u64)) >> 32) as u32;
    x.wrapping_mul(w).wrapping_sub(q.wrapping_mul(p))
}

#[inline(always)]
const fn mul_lazy64(x: u64, w: u64, ws: u64, p: u64) -> u64 {
    let q = (((x as u128) * (ws as u128)) >> 64) as u64;
    x.wrapping_mul(w).wrapping_sub(q.wrapping_mul(p))
}

#[inline(always)]
const fn reduce4_u32(x: u32, p: u32) -> u32 {
    let p2 = p << 1;
    let x = if x >= p2 { x - p2 } else { x };
    if x >= p { x - p } else { x }
}

#[inline(always)]
const fn reduce4_u64(x: u64, p: u64) -> u64 {
    let p2 = p << 1;
    let x = if x >= p2 { x - p2 } else { x };
    if x >= p { x - p } else { x }
}

/// 30-bit (`p < 2^30`) Celeritas RNS-NTT kernel with Shoup-quotient twiddle reconstruction and
/// optional parity (`75%`) or radix-4 (`87.5%`) root-power stepping.
#[derive(Clone, Debug)]
pub struct CeleritasNtt32 {
    pub n: usize,
    pub p: u32,
    pub mode: CeleritasMode,
    /// Compressed forward Shoup quotients: length `n` (50%), `n/2` (75%), or `n/4` (87.5%).
    pub fwd_ws: Vec<u32>,
    /// Compressed inverse Shoup quotients: length `n` (50%), `n/2` (75%), or `n/4` (87.5%).
    pub inv_ws: Vec<u32>,
    /// Compressed Shoup quotient of `n^{-1} mod p`.
    pub ninv_ws: u32,
    /// Register-resident fine factor constants `(w, ws)` for indices `0..4` (`tw[0..4]`).
    pub fwd_fine: [(u32, u32); 4],
    pub inv_fine: [(u32, u32); 4],
}

impl CeleritasNtt32 {
    /// Construct directly from standard `(w, ws64)` twiddle tables of a C127 30-bit prime (`p < 2^30`).
    pub fn from_twiddles(
        n: usize,
        p: u32,
        tw: &[(u64, u64)],
        itw: &[(u64, u64)],
        ninv: (u64, u64),
        mode: CeleritasMode,
    ) -> Self {
        assert!(n >= 4 && n.is_power_of_two(), "n must be a power of 2 >= 4");
        assert!(p & 1 == 1 && p < (1u32 << 30), "CeleritasNtt32 requires odd prime p < 2^30");
        assert_eq!(tw.len(), n);
        assert_eq!(itw.len(), n);
        let stride = match mode {
            CeleritasMode::CompressedShoup50 => 1usize,
            CeleritasMode::ParityFactored75 => 2usize,
            CeleritasMode::Radix4Stepped87 => 4usize,
        };
        let pack = |src: &[(u64, u64)]| -> Vec<u32> {
            (0..n / stride)
                .map(|k| {
                    let w = src[k * stride].0 as u32;
                    debug_assert!(w > 0 && w < p);
                    let ws = shoup32_q(w, p);
                    debug_assert_eq!(celeritas_recover_w32(ws, p), w);
                    ws
                })
                .collect()
        };
        let fine = |src: &[(u64, u64)]| -> [(u32, u32); 4] {
            std::array::from_fn(|r| {
                let w = src[r].0 as u32;
                (w, shoup32_q(w, p))
            })
        };
        Self {
            n,
            p,
            mode,
            fwd_ws: pack(tw),
            inv_ws: pack(itw),
            ninv_ws: shoup32_q(ninv.0 as u32, p),
            fwd_fine: fine(tw),
            inv_fine: fine(itw),
        }
    }

    /// Construct for prime `j` of a 30-bit [`C127Ring`].
    pub fn for_ring_prime(ring: &C127Ring, j: usize, mode: CeleritasMode) -> Self {
        assert!(ring.is_rns30(), "CeleritasNtt32 requires 30-bit RNS primes");
        let pr = &ring.pr[j];
        Self::from_twiddles(ring.n, pr.p as u32, &pr.fntt.tw, &pr.fntt.itw, pr.fntt.ninv, mode)
    }

    /// Exact table-storage and stage-read-traffic savings vs standard 32-bit Shoup NTT.
    pub fn traffic_report(&self) -> TwiddleTrafficReport {
        let standard_table_bytes = 4 * self.n * 4;
        let const_words = match self.mode {
            CeleritasMode::CompressedShoup50 => 0,
            CeleritasMode::ParityFactored75 => 4,
            CeleritasMode::Radix4Stepped87 => 12,
        };
        let celeritas_table_bytes = (self.fwd_ws.len() + self.inv_ws.len() + const_words) * 4;
        // Forward NTT visits `n - 1` twiddle indices `1..n` across all stages:
        // standard loads `2 * (n - 1)` u32s; CompressedShoup50 loads `1 * (n - 1)` u32s;
        // ParityFactored75 loads `n / 2` u32s (even indices shared by `(2k, 2k+1)`);
        // Radix4Stepped87 loads `n / 4` u32s (stride-4 indices shared by `4k..4k+3`).
        let standard_stage_read_bytes = 2 * (self.n - 1) * 4;
        let celeritas_reads = match self.mode {
            CeleritasMode::CompressedShoup50 => self.n - 1,
            CeleritasMode::ParityFactored75 => self.n / 2,
            CeleritasMode::Radix4Stepped87 => (self.n / 4).max(1),
        };
        let celeritas_stage_read_bytes = celeritas_reads * 4;
        TwiddleTrafficReport {
            mode: self.mode,
            n: self.n,
            word_bytes: 4,
            standard_table_bytes,
            celeritas_table_bytes,
            table_reduction_pct: 100.0 * (1.0 - celeritas_table_bytes as f64 / standard_table_bytes as f64),
            standard_stage_read_bytes,
            celeritas_stage_read_bytes,
            read_traffic_reduction_pct: 100.0 * (1.0 - celeritas_stage_read_bytes as f64 / standard_stage_read_bytes as f64),
        }
    }

    /// In-place forward negacyclic NTT on `a[..n]` (`a[i] < p`), bit-identical to [`crate::c127_ctct_lora::FastNtt::forward`].
    pub fn forward(&self, a: &mut [u32]) {
        assert_eq!(a.len(), self.n);
        let (n, p, p2) = (self.n, self.p, self.p << 1);
        let (mut t, mut m) = (n >> 1, 1usize);
        match self.mode {
            CeleritasMode::CompressedShoup50 => {
                while m < n {
                    for i in 0..m {
                        let ws = self.fwd_ws[m + i];
                        let w = celeritas_recover_w32(ws, p);
                        let (lo, hi) = a[2 * i * t..2 * i * t + 2 * t].split_at_mut(t);
                        for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                            let uu = if *u >= p2 { *u - p2 } else { *u };
                            let vv = mul_lazy32(*v, w, ws, p);
                            *u = uu + vv;
                            *v = uu + p2 - vv;
                        }
                    }
                    m <<= 1;
                    t >>= 1;
                }
            }
            CeleritasMode::ParityFactored75 => {
                let (i_r, i_rs) = self.fwd_fine[1];
                // Stage m = 1: idx = 1 -> w = tw[1] = i_r (zero table loads).
                {
                    let (lo, hi) = a.split_at_mut(t);
                    for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                        let uu = if *u >= p2 { *u - p2 } else { *u };
                        let vv = mul_lazy32(*v, i_r, i_rs, p);
                        *u = uu + vv;
                        *v = uu + p2 - vv;
                    }
                    m <<= 1;
                    t >>= 1;
                }
                while m < n {
                    // Process pairs `(2*q, 2*q + 1)` sharing ONE `fwd_ws[(m >> 1) + q]` load!
                    let half_m = m >> 1;
                    for q in 0..half_m {
                        let ws = self.fwd_ws[half_m + q];
                        let w = celeritas_recover_w32(ws, p);
                        let base0 = 4 * q * t;
                        let (lo0, hi0) = a[base0..base0 + 2 * t].split_at_mut(t);
                        for (u, v) in lo0.iter_mut().zip(hi0.iter_mut()) {
                            let uu = if *u >= p2 { *u - p2 } else { *u };
                            let vv = mul_lazy32(*v, w, ws, p);
                            *u = uu + vv;
                            *v = uu + p2 - vv;
                        }
                        let base1 = base0 + 2 * t;
                        let (lo1, hi1) = a[base1..base1 + 2 * t].split_at_mut(t);
                        for (u, v) in lo1.iter_mut().zip(hi1.iter_mut()) {
                            let uu = if *u >= p2 { *u - p2 } else { *u };
                            let vt = mul_lazy32(*v, i_r, i_rs, p);
                            let vv = mul_lazy32(vt, w, ws, p);
                            *u = uu + vv;
                            *v = uu + p2 - vv;
                        }
                    }
                    m <<= 1;
                    t >>= 1;
                }
            }
            CeleritasMode::Radix4Stepped87 => {
                // Early stages `m = 1, 2` use ONLY the 4 register-resident fine constants (`0` table loads!).
                while m < 4 && m < n {
                    for i in 0..m {
                        let (w, ws) = self.fwd_fine[m + i];
                        let (lo, hi) = a[2 * i * t..2 * i * t + 2 * t].split_at_mut(t);
                        for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                            let uu = if *u >= p2 { *u - p2 } else { *u };
                            let vv = mul_lazy32(*v, w, ws, p);
                            *u = uu + vv;
                            *v = uu + p2 - vv;
                        }
                    }
                    m <<= 1;
                    t >>= 1;
                }
                // Stages `m >= 4`: groups of 4 share ONE `fwd_ws[(m >> 2) + q]` load!
                while m < n {
                    let quarter_m = m >> 2;
                    for q in 0..quarter_m {
                        let ws = self.fwd_ws[quarter_m + q];
                        let w = celeritas_recover_w32(ws, p);
                        for r in 0..4usize {
                            let base = (8 * q + 2 * r) * t;
                            let (lo, hi) = a[base..base + 2 * t].split_at_mut(t);
                            if r == 0 {
                                for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                                    let uu = if *u >= p2 { *u - p2 } else { *u };
                                    let vv = mul_lazy32(*v, w, ws, p);
                                    *u = uu + vv;
                                    *v = uu + p2 - vv;
                                }
                            } else {
                                let (fr, frs) = self.fwd_fine[r];
                                for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                                    let uu = if *u >= p2 { *u - p2 } else { *u };
                                    let vt = mul_lazy32(*v, fr, frs, p);
                                    let vv = mul_lazy32(vt, w, ws, p);
                                    *u = uu + vv;
                                    *v = uu + p2 - vv;
                                }
                            }
                        }
                    }
                    m <<= 1;
                    t >>= 1;
                }
            }
        }
        for x in a.iter_mut() {
            *x = reduce4_u32(*x, p);
        }
    }

    /// In-place inverse negacyclic NTT on `a[..n]` (`a[i] < p`), bit-identical to [`crate::c127_ctct_lora::FastNtt::inverse`].
    pub fn inverse(&self, a: &mut [u32]) {
        assert_eq!(a.len(), self.n);
        let (n, p, p2) = (self.n, self.p, self.p << 1);
        let (mut t, mut m) = (1usize, n >> 1);
        match self.mode {
            CeleritasMode::CompressedShoup50 => {
                while m >= 1 {
                    for i in 0..m {
                        let ws = self.inv_ws[m + i];
                        let w = celeritas_recover_w32(ws, p);
                        let (lo, hi) = a[2 * i * t..2 * i * t + 2 * t].split_at_mut(t);
                        for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                            let (uu, vv) = (*u, *v);
                            let s = uu + vv;
                            *u = if s >= p2 { s - p2 } else { s };
                            *v = mul_lazy32(uu + p2 - vv, w, ws, p);
                        }
                    }
                    t <<= 1;
                    m >>= 1;
                }
            }
            CeleritasMode::ParityFactored75 => {
                let (i_r, i_rs) = self.inv_fine[1];
                while m >= 2 {
                    let half_m = m >> 1;
                    for q in 0..half_m {
                        let ws = self.inv_ws[half_m + q];
                        let w = celeritas_recover_w32(ws, p);
                        let base0 = 4 * q * t;
                        let (lo0, hi0) = a[base0..base0 + 2 * t].split_at_mut(t);
                        for (u, v) in lo0.iter_mut().zip(hi0.iter_mut()) {
                            let (uu, vv) = (*u, *v);
                            let s = uu + vv;
                            *u = if s >= p2 { s - p2 } else { s };
                            *v = mul_lazy32(uu + p2 - vv, w, ws, p);
                        }
                        let base1 = base0 + 2 * t;
                        let (lo1, hi1) = a[base1..base1 + 2 * t].split_at_mut(t);
                        for (u, v) in lo1.iter_mut().zip(hi1.iter_mut()) {
                            let (uu, vv) = (*u, *v);
                            let s = uu + vv;
                            *u = if s >= p2 { s - p2 } else { s };
                            let dt = mul_lazy32(uu + p2 - vv, i_r, i_rs, p);
                            *v = mul_lazy32(dt, w, ws, p);
                        }
                    }
                    t <<= 1;
                    m >>= 1;
                }
                // Stage m = 1: idx = 1 -> inv_fine[1].
                let (lo, hi) = a.split_at_mut(t);
                for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                    let (uu, vv) = (*u, *v);
                    let s = uu + vv;
                    *u = if s >= p2 { s - p2 } else { s };
                    *v = mul_lazy32(uu + p2 - vv, i_r, i_rs, p);
                }
            }
            CeleritasMode::Radix4Stepped87 => {
                while m >= 4 {
                    let quarter_m = m >> 2;
                    for q in 0..quarter_m {
                        let ws = self.inv_ws[quarter_m + q];
                        let w = celeritas_recover_w32(ws, p);
                        for r in 0..4usize {
                            let base = (8 * q + 2 * r) * t;
                            let (lo, hi) = a[base..base + 2 * t].split_at_mut(t);
                            if r == 0 {
                                for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                                    let (uu, vv) = (*u, *v);
                                    let s = uu + vv;
                                    *u = if s >= p2 { s - p2 } else { s };
                                    *v = mul_lazy32(uu + p2 - vv, w, ws, p);
                                }
                            } else {
                                let (fr, frs) = self.inv_fine[r];
                                for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                                    let (uu, vv) = (*u, *v);
                                    let s = uu + vv;
                                    *u = if s >= p2 { s - p2 } else { s };
                                    let dt = mul_lazy32(uu + p2 - vv, fr, frs, p);
                                    *v = mul_lazy32(dt, w, ws, p);
                                }
                            }
                        }
                    }
                    t <<= 1;
                    m >>= 1;
                }
                while m >= 1 {
                    for i in 0..m {
                        let (w, ws) = self.inv_fine[m + i];
                        let (lo, hi) = a[2 * i * t..2 * i * t + 2 * t].split_at_mut(t);
                        for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                            let (uu, vv) = (*u, *v);
                            let s = uu + vv;
                            *u = if s >= p2 { s - p2 } else { s };
                            *v = mul_lazy32(uu + p2 - vv, w, ws, p);
                        }
                    }
                    t <<= 1;
                    m >>= 1;
                }
            }
        }
        let ninv = celeritas_recover_w32(self.ninv_ws, p);
        for x in a.iter_mut() {
            *x = reduce4_u32(mul_lazy32(*x, ninv, self.ninv_ws, p), p);
        }
    }

    /// Horizontally fused forward NTT over `S` lines sharing one prime (amortizing every
    /// Compressed Shoup twiddle reconstruction `S`-fold across late stages, per Celeritas §5.2!).
    pub fn forward_fused_batch(&self, lines: &mut [u32], batch: usize) {
        assert_eq!(lines.len(), self.n * batch);
        let (n, p, p2) = (self.n, self.p, self.p << 1);
        let (mut t, mut m) = (n >> 1, 1usize);
        let (i_r, i_rs) = self.fwd_fine[1];
        match self.mode {
            CeleritasMode::CompressedShoup50 => {
                while m < n {
                    for i in 0..m {
                        let ws = self.fwd_ws[m + i];
                        let w = celeritas_recover_w32(ws, p);
                        for j in 2 * i * t..2 * i * t + t {
                            let (u_off, v_off) = (j * batch, (j + t) * batch);
                            for b in 0..batch {
                                let u = lines[u_off + b];
                                let v = lines[v_off + b];
                                let uu = if u >= p2 { u - p2 } else { u };
                                let vv = mul_lazy32(v, w, ws, p);
                                lines[u_off + b] = uu + vv;
                                lines[v_off + b] = uu + p2 - vv;
                            }
                        }
                    }
                    m <<= 1;
                    t >>= 1;
                }
            }
            CeleritasMode::ParityFactored75 => {
                for j in 0..t {
                    let (u_off, v_off) = (j * batch, (j + t) * batch);
                    for b in 0..batch {
                        let u = lines[u_off + b];
                        let v = lines[v_off + b];
                        let uu = if u >= p2 { u - p2 } else { u };
                        let vv = mul_lazy32(v, i_r, i_rs, p);
                        lines[u_off + b] = uu + vv;
                        lines[v_off + b] = uu + p2 - vv;
                    }
                }
                m <<= 1;
                t >>= 1;
                while m < n {
                    let half_m = m >> 1;
                    for q in 0..half_m {
                        let ws = self.fwd_ws[half_m + q];
                        let w = celeritas_recover_w32(ws, p);
                        let base0 = 4 * q * t;
                        for j in base0..base0 + t {
                            let (u_off, v_off) = (j * batch, (j + t) * batch);
                            for b in 0..batch {
                                let u = lines[u_off + b];
                                let v = lines[v_off + b];
                                let uu = if u >= p2 { u - p2 } else { u };
                                let vv = mul_lazy32(v, w, ws, p);
                                lines[u_off + b] = uu + vv;
                                lines[v_off + b] = uu + p2 - vv;
                            }
                        }
                        let base1 = base0 + 2 * t;
                        for j in base1..base1 + t {
                            let (u_off, v_off) = (j * batch, (j + t) * batch);
                            for b in 0..batch {
                                let u = lines[u_off + b];
                                let v = lines[v_off + b];
                                let uu = if u >= p2 { u - p2 } else { u };
                                let vt = mul_lazy32(v, i_r, i_rs, p);
                                let vv = mul_lazy32(vt, w, ws, p);
                                lines[u_off + b] = uu + vv;
                                lines[v_off + b] = uu + p2 - vv;
                            }
                        }
                    }
                    m <<= 1;
                    t >>= 1;
                }
            }
            CeleritasMode::Radix4Stepped87 => {
                while m < 4 && m < n {
                    for i in 0..m {
                        let (w, ws) = self.fwd_fine[m + i];
                        for j in 2 * i * t..2 * i * t + t {
                            let (u_off, v_off) = (j * batch, (j + t) * batch);
                            for b in 0..batch {
                                let u = lines[u_off + b];
                                let v = lines[v_off + b];
                                let uu = if u >= p2 { u - p2 } else { u };
                                let vv = mul_lazy32(v, w, ws, p);
                                lines[u_off + b] = uu + vv;
                                lines[v_off + b] = uu + p2 - vv;
                            }
                        }
                    }
                    m <<= 1;
                    t >>= 1;
                }
                while m < n {
                    let quarter_m = m >> 2;
                    for q in 0..quarter_m {
                        let ws = self.fwd_ws[quarter_m + q];
                        let w = celeritas_recover_w32(ws, p);
                        for r in 0..4usize {
                            let base = (8 * q + 2 * r) * t;
                            for j in base..base + t {
                                let (u_off, v_off) = (j * batch, (j + t) * batch);
                                if r == 0 {
                                    for b in 0..batch {
                                        let u = lines[u_off + b];
                                        let v = lines[v_off + b];
                                        let uu = if u >= p2 { u - p2 } else { u };
                                        let vv = mul_lazy32(v, w, ws, p);
                                        lines[u_off + b] = uu + vv;
                                        lines[v_off + b] = uu + p2 - vv;
                                    }
                                } else {
                                    let (fr, frs) = self.fwd_fine[r];
                                    for b in 0..batch {
                                        let u = lines[u_off + b];
                                        let v = lines[v_off + b];
                                        let uu = if u >= p2 { u - p2 } else { u };
                                        let vt = mul_lazy32(v, fr, frs, p);
                                        let vv = mul_lazy32(vt, w, ws, p);
                                        lines[u_off + b] = uu + vv;
                                        lines[v_off + b] = uu + p2 - vv;
                                    }
                                }
                            }
                        }
                    }
                    m <<= 1;
                    t >>= 1;
                }
            }
        }
        for x in lines.iter_mut() {
            *x = reduce4_u32(*x, p);
        }
    }
}

/// 55/60-bit (`p < 2^62`, odd `p`) Celeritas RNS-NTT kernel with 64-bit Shoup-quotient twiddle
/// reconstruction and parity/radix-4 stepping, bit-identical to [`crate::c127_ctct_lora::FastNtt`].
#[derive(Clone, Debug)]
pub struct CeleritasNtt64 {
    pub n: usize,
    pub p: u64,
    pub mode: CeleritasMode,
    pub fwd_ws: Vec<u64>,
    pub inv_ws: Vec<u64>,
    pub ninv_ws: u64,
    pub fwd_fine: [(u64, u64); 4],
    pub inv_fine: [(u64, u64); 4],
}

impl CeleritasNtt64 {
    pub fn from_twiddles(
        n: usize,
        p: u64,
        tw: &[(u64, u64)],
        itw: &[(u64, u64)],
        ninv: (u64, u64),
        mode: CeleritasMode,
    ) -> Self {
        assert!(n >= 4 && n.is_power_of_two(), "n must be a power of 2 >= 4");
        assert!(p & 1 == 1 && p < (1u64 << 62), "CeleritasNtt64 requires odd prime p < 2^62");
        assert_eq!(tw.len(), n);
        assert_eq!(itw.len(), n);
        let stride = match mode {
            CeleritasMode::CompressedShoup50 => 1usize,
            CeleritasMode::ParityFactored75 => 2usize,
            CeleritasMode::Radix4Stepped87 => 4usize,
        };
        let pack = |src: &[(u64, u64)]| -> Vec<u64> {
            (0..n / stride)
                .map(|k| {
                    let (w, ws) = src[k * stride];
                    debug_assert!(w > 0 && w < p);
                    debug_assert_eq!(ws, shoup64_q(w, p));
                    debug_assert_eq!(celeritas_recover_w64(ws, p), w);
                    ws
                })
                .collect()
        };
        Self {
            n,
            p,
            mode,
            fwd_ws: pack(tw),
            inv_ws: pack(itw),
            ninv_ws: ninv.1,
            fwd_fine: [tw[0], tw[1], tw[2], tw[3]],
            inv_fine: [itw[0], itw[1], itw[2], itw[3]],
        }
    }

    pub fn for_ring_prime(ring: &C127Ring, j: usize, mode: CeleritasMode) -> Self {
        let pr = &ring.pr[j];
        Self::from_twiddles(ring.n, pr.p, &pr.fntt.tw, &pr.fntt.itw, pr.fntt.ninv, mode)
    }

    pub fn traffic_report(&self) -> TwiddleTrafficReport {
        let standard_table_bytes = 4 * self.n * 8;
        let const_words = match self.mode {
            CeleritasMode::CompressedShoup50 => 0,
            CeleritasMode::ParityFactored75 => 4,
            CeleritasMode::Radix4Stepped87 => 12,
        };
        let celeritas_table_bytes = (self.fwd_ws.len() + self.inv_ws.len() + const_words) * 8;
        let standard_stage_read_bytes = 2 * (self.n - 1) * 8;
        let celeritas_reads = match self.mode {
            CeleritasMode::CompressedShoup50 => self.n - 1,
            CeleritasMode::ParityFactored75 => self.n / 2,
            CeleritasMode::Radix4Stepped87 => (self.n / 4).max(1),
        };
        let celeritas_stage_read_bytes = celeritas_reads * 8;
        TwiddleTrafficReport {
            mode: self.mode,
            n: self.n,
            word_bytes: 8,
            standard_table_bytes,
            celeritas_table_bytes,
            table_reduction_pct: 100.0 * (1.0 - celeritas_table_bytes as f64 / standard_table_bytes as f64),
            standard_stage_read_bytes,
            celeritas_stage_read_bytes,
            read_traffic_reduction_pct: 100.0 * (1.0 - celeritas_stage_read_bytes as f64 / standard_stage_read_bytes as f64),
        }
    }

    pub fn forward(&self, a: &mut [u64]) {
        assert_eq!(a.len(), self.n);
        let (n, p, p2) = (self.n, self.p, self.p << 1);
        let (mut t, mut m) = (n >> 1, 1usize);
        match self.mode {
            CeleritasMode::CompressedShoup50 => {
                while m < n {
                    for i in 0..m {
                        let ws = self.fwd_ws[m + i];
                        let w = celeritas_recover_w64(ws, p);
                        let (lo, hi) = a[2 * i * t..2 * i * t + 2 * t].split_at_mut(t);
                        for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                            let uu = if *u >= p2 { *u - p2 } else { *u };
                            let vv = mul_lazy64(*v, w, ws, p);
                            *u = uu + vv;
                            *v = uu + p2 - vv;
                        }
                    }
                    m <<= 1;
                    t >>= 1;
                }
            }
            CeleritasMode::ParityFactored75 => {
                let (i_r, i_rs) = self.fwd_fine[1];
                {
                    let (lo, hi) = a.split_at_mut(t);
                    for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                        let uu = if *u >= p2 { *u - p2 } else { *u };
                        let vv = mul_lazy64(*v, i_r, i_rs, p);
                        *u = uu + vv;
                        *v = uu + p2 - vv;
                    }
                    m <<= 1;
                    t >>= 1;
                }
                while m < n {
                    let half_m = m >> 1;
                    for q in 0..half_m {
                        let ws = self.fwd_ws[half_m + q];
                        let w = celeritas_recover_w64(ws, p);
                        let base0 = 4 * q * t;
                        let (lo0, hi0) = a[base0..base0 + 2 * t].split_at_mut(t);
                        for (u, v) in lo0.iter_mut().zip(hi0.iter_mut()) {
                            let uu = if *u >= p2 { *u - p2 } else { *u };
                            let vv = mul_lazy64(*v, w, ws, p);
                            *u = uu + vv;
                            *v = uu + p2 - vv;
                        }
                        let base1 = base0 + 2 * t;
                        let (lo1, hi1) = a[base1..base1 + 2 * t].split_at_mut(t);
                        for (u, v) in lo1.iter_mut().zip(hi1.iter_mut()) {
                            let uu = if *u >= p2 { *u - p2 } else { *u };
                            let vt = mul_lazy64(*v, i_r, i_rs, p);
                            let vv = mul_lazy64(vt, w, ws, p);
                            *u = uu + vv;
                            *v = uu + p2 - vv;
                        }
                    }
                    m <<= 1;
                    t >>= 1;
                }
            }
            CeleritasMode::Radix4Stepped87 => {
                while m < 4 && m < n {
                    for i in 0..m {
                        let (w, ws) = self.fwd_fine[m + i];
                        let (lo, hi) = a[2 * i * t..2 * i * t + 2 * t].split_at_mut(t);
                        for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                            let uu = if *u >= p2 { *u - p2 } else { *u };
                            let vv = mul_lazy64(*v, w, ws, p);
                            *u = uu + vv;
                            *v = uu + p2 - vv;
                        }
                    }
                    m <<= 1;
                    t >>= 1;
                }
                while m < n {
                    let quarter_m = m >> 2;
                    for q in 0..quarter_m {
                        let ws = self.fwd_ws[quarter_m + q];
                        let w = celeritas_recover_w64(ws, p);
                        for r in 0..4usize {
                            let base = (8 * q + 2 * r) * t;
                            let (lo, hi) = a[base..base + 2 * t].split_at_mut(t);
                            if r == 0 {
                                for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                                    let uu = if *u >= p2 { *u - p2 } else { *u };
                                    let vv = mul_lazy64(*v, w, ws, p);
                                    *u = uu + vv;
                                    *v = uu + p2 - vv;
                                }
                            } else {
                                let (fr, frs) = self.fwd_fine[r];
                                for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                                    let uu = if *u >= p2 { *u - p2 } else { *u };
                                    let vt = mul_lazy64(*v, fr, frs, p);
                                    let vv = mul_lazy64(vt, w, ws, p);
                                    *u = uu + vv;
                                    *v = uu + p2 - vv;
                                }
                            }
                        }
                    }
                    m <<= 1;
                    t >>= 1;
                }
            }
        }
        for x in a.iter_mut() {
            *x = reduce4_u64(*x, p);
        }
    }

    pub fn inverse(&self, a: &mut [u64]) {
        assert_eq!(a.len(), self.n);
        let (n, p, p2) = (self.n, self.p, self.p << 1);
        let (mut t, mut m) = (1usize, n >> 1);
        match self.mode {
            CeleritasMode::CompressedShoup50 => {
                while m >= 1 {
                    for i in 0..m {
                        let ws = self.inv_ws[m + i];
                        let w = celeritas_recover_w64(ws, p);
                        let (lo, hi) = a[2 * i * t..2 * i * t + 2 * t].split_at_mut(t);
                        for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                            let (uu, vv) = (*u, *v);
                            let s = uu + vv;
                            *u = if s >= p2 { s - p2 } else { s };
                            *v = mul_lazy64(uu + p2 - vv, w, ws, p);
                        }
                    }
                    t <<= 1;
                    m >>= 1;
                }
            }
            CeleritasMode::ParityFactored75 => {
                let (i_r, i_rs) = self.inv_fine[1];
                while m >= 2 {
                    let half_m = m >> 1;
                    for q in 0..half_m {
                        let ws = self.inv_ws[half_m + q];
                        let w = celeritas_recover_w64(ws, p);
                        let base0 = 4 * q * t;
                        let (lo0, hi0) = a[base0..base0 + 2 * t].split_at_mut(t);
                        for (u, v) in lo0.iter_mut().zip(hi0.iter_mut()) {
                            let (uu, vv) = (*u, *v);
                            let s = uu + vv;
                            *u = if s >= p2 { s - p2 } else { s };
                            *v = mul_lazy64(uu + p2 - vv, w, ws, p);
                        }
                        let base1 = base0 + 2 * t;
                        let (lo1, hi1) = a[base1..base1 + 2 * t].split_at_mut(t);
                        for (u, v) in lo1.iter_mut().zip(hi1.iter_mut()) {
                            let (uu, vv) = (*u, *v);
                            let s = uu + vv;
                            *u = if s >= p2 { s - p2 } else { s };
                            let dt = mul_lazy64(uu + p2 - vv, i_r, i_rs, p);
                            *v = mul_lazy64(dt, w, ws, p);
                        }
                    }
                    t <<= 1;
                    m >>= 1;
                }
                let (lo, hi) = a.split_at_mut(t);
                for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                    let (uu, vv) = (*u, *v);
                    let s = uu + vv;
                    *u = if s >= p2 { s - p2 } else { s };
                    *v = mul_lazy64(uu + p2 - vv, i_r, i_rs, p);
                }
            }
            CeleritasMode::Radix4Stepped87 => {
                while m >= 4 {
                    let quarter_m = m >> 2;
                    for q in 0..quarter_m {
                        let ws = self.inv_ws[quarter_m + q];
                        let w = celeritas_recover_w64(ws, p);
                        for r in 0..4usize {
                            let base = (8 * q + 2 * r) * t;
                            let (lo, hi) = a[base..base + 2 * t].split_at_mut(t);
                            if r == 0 {
                                for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                                    let (uu, vv) = (*u, *v);
                                    let s = uu + vv;
                                    *u = if s >= p2 { s - p2 } else { s };
                                    *v = mul_lazy64(uu + p2 - vv, w, ws, p);
                                }
                            } else {
                                let (fr, frs) = self.inv_fine[r];
                                for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                                    let (uu, vv) = (*u, *v);
                                    let s = uu + vv;
                                    *u = if s >= p2 { s - p2 } else { s };
                                    let dt = mul_lazy64(uu + p2 - vv, fr, frs, p);
                                    *v = mul_lazy64(dt, w, ws, p);
                                }
                            }
                        }
                    }
                    t <<= 1;
                    m >>= 1;
                }
                while m >= 1 {
                    for i in 0..m {
                        let (w, ws) = self.inv_fine[m + i];
                        let (lo, hi) = a[2 * i * t..2 * i * t + 2 * t].split_at_mut(t);
                        for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                            let (uu, vv) = (*u, *v);
                            let s = uu + vv;
                            *u = if s >= p2 { s - p2 } else { s };
                            *v = mul_lazy64(uu + p2 - vv, w, ws, p);
                        }
                    }
                    t <<= 1;
                    m >>= 1;
                }
            }
        }
        let ninv = celeritas_recover_w64(self.ninv_ws, p);
        for x in a.iter_mut() {
            *x = reduce4_u64(mul_lazy64(*x, ninv, self.ninv_ws, p), p);
        }
    }
}

/// Words per prime in [`celeritas_tables32`]: `8 + n` (`75%` smaller twiddle region than `4 n`).
pub const fn celeritas_table_block32(n: usize) -> usize {
    CTAB32_HEADER + n
}

/// Build the compact 32-bit GPU table buffer for `shaders/fhe/celeritas_ntt32.comp`.
pub fn celeritas_tables32(ring: &C127Ring) -> Vec<u32> {
    assert!(ring.is_rns30(), "celeritas_tables32 requires all primes < 2^30");
    let n = ring.n;
    let hn = n >> 1;
    let blk_len = celeritas_table_block32(n);
    let mut out = Vec::with_capacity(ring.pr.len() * blk_len);
    for pr in &ring.pr {
        let p = pr.p as u32;
        let mut blk = vec![0u32; blk_len];
        blk[0] = p;
        blk[1] = shoup32_q(pr.fntt.ninv.0 as u32, p);
        let i_fwd = pr.fntt.tw[1].0 as u32;
        let i_inv = pr.fntt.itw[1].0 as u32;
        blk[2] = i_fwd;
        blk[3] = shoup32_q(i_fwd, p);
        blk[4] = i_inv;
        blk[5] = shoup32_q(i_inv, p);
        for k in 0..hn {
            blk[CTAB32_HEADER + k] = shoup32_q(pr.fntt.tw[2 * k].0 as u32, p);
            blk[CTAB32_HEADER + hn + k] = shoup32_q(pr.fntt.itw[2 * k].0 as u32, p);
        }
        out.extend_from_slice(&blk);
    }
    out
}

/// Checked push-constant block matching `Push` in `shaders/fhe/celeritas_ntt32.comp` (`32` bytes).
///
/// Enforces the `shared uint sm[8192]` workgroup LDS capacity invariant (`logn + logs <= 13`,
/// `(n << logs) <= 8192`, `n` a power of two in `4..=8192`) and the column-mode non-zero stride
/// guard `(mode & 2 == 0) || logs <= logn`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CeleritasVkPush {
    pub n: u32,
    pub logn: u32,
    pub mode: u32,
    pub pb: u32,
    pub base: u32,
    pub gx: u32,
    pub groups: u32,
    pub logs: u32,
}

impl CeleritasVkPush {
    pub fn checked_new(
        n: u32,
        mode: u32,
        pb: u32,
        base: u32,
        gx: u32,
        groups: u32,
        logs: u32,
    ) -> Result<Self, String> {
        if !n.is_power_of_two() || !(4..=8192).contains(&n) {
            return Err(format!("celeritas_ntt32: n={n} must be a power of two in 4..=8192"));
        }
        let logn = n.trailing_zeros();
        if logs > 13 || logn.saturating_add(logs) > 13 {
            return Err(format!(
                "celeritas_ntt32: logn({logn}) + logs({logs}) = {} exceeds sm[8192] limit 13",
                logn.saturating_add(logs)
            ));
        }
        let total = n
            .checked_shl(logs)
            .ok_or_else(|| format!("celeritas_ntt32: shift overflow n={n} << logs={logs}"))?;
        if total > 8192 {
            return Err(format!(
                "celeritas_ntt32: workgroup LDS words (n << logs) = {total} exceeds sm[8192]"
            ));
        }
        if (mode & 2) != 0 && logs > logn {
            return Err(format!(
                "celeritas_ntt32: column mode requires logs({logs}) <= logn({logn}) so per = n >> logs >= 1"
            ));
        }
        if groups > 0 && gx == 0 {
            return Err("celeritas_ntt32: gx must be >= 1 when groups > 0".into());
        }
        Ok(Self { n, logn, mode, pb, base, gx, groups, logs })
    }

    pub fn to_le_bytes(&self) -> [u8; 32] {
        let words = [self.n, self.logn, self.mode, self.pb, self.base, self.gx, self.groups, self.logs];
        let mut out = [0u8; 32];
        for (i, w) in words.iter().enumerate() {
            out[4 * i..4 * (i + 1)].copy_from_slice(&w.to_le_bytes());
        }
        out
    }
}

/// Checked Vulkan dispatcher for `shaders/fhe/celeritas_ntt32.comp`, validating [`CeleritasVkPush`]
/// strictly before recording GPU work.
pub fn dispatch_celeritas_ntt32_vk(
    vk: &mut crate::vulkan_ffi::VkCompute,
    pipe: crate::vulkan_ffi::PipeId,
    b_data: &crate::vulkan_ffi::GpuBuffer,
    b_tab: &crate::vulkan_ffi::GpuBuffer,
    n: u32,
    mode: u32,
    pb: u32,
    base: u32,
    gx: u32,
    groups: u32,
    logs: u32,
) -> Result<f64, String> {
    let push = CeleritasVkPush::checked_new(n, mode, pb, base, gx, groups, logs)?;
    if push.groups == 0 {
        return Ok(0.0);
    }
    let gy = push.groups.div_ceil(push.gx);
    vk.run_rw(pipe, &[b_data, b_tab], 1u32 << 0, &push.to_le_bytes(), [push.gx, gy, 1])
}

/// Exact CPU emulation of `shaders/fhe/celeritas_ntt32.comp` (radix-4 LDS loop + 75% compressed
/// Shoup table) for bit-exact CPU/shader parity verification on any platform.
pub fn celeritas_ntt32_shader_emulate(data: &mut [u32], tab: &[u32], prime_idx: usize, n: usize, inverse: bool) {
    assert!(n >= 4 && n.is_power_of_two() && data.len() == n);
    let logn = n.trailing_zeros();
    let hn = n >> 1;
    let pb = prime_idx * celeritas_table_block32(n);
    let p = tab[pb];
    let p2 = p << 1;

    let bfly_fwd = |u: &mut u32, v: &mut u32, w: u32, ws: u32| {
        let uu = if *u >= p2 { *u - p2 } else { *u };
        let vv = mul_lazy32(*v, w, ws, p);
        *u = uu + vv;
        *v = uu + p2 - vv;
    };
    let bfly_fwd_odd = |u: &mut u32, v: &mut u32, w: u32, ws: u32, ir: u32, irs: u32| {
        let uu = if *u >= p2 { *u - p2 } else { *u };
        let vt = mul_lazy32(*v, ir, irs, p);
        let vv = mul_lazy32(vt, w, ws, p);
        *u = uu + vv;
        *v = uu + p2 - vv;
    };
    let bfly_inv = |u: &mut u32, v: &mut u32, w: u32, ws: u32| {
        let s = *u + *v;
        let diff = *u + p2 - *v;
        *u = if s >= p2 { s - p2 } else { s };
        *v = mul_lazy32(diff, w, ws, p);
    };
    let bfly_inv_odd = |u: &mut u32, v: &mut u32, w: u32, ws: u32, ir: u32, irs: u32| {
        let s = *u + *v;
        let diff = *u + p2 - *v;
        *u = if s >= p2 { s - p2 } else { s };
        let dt = mul_lazy32(diff, ir, irs, p);
        *v = mul_lazy32(dt, w, ws, p);
    };

    if !inverse {
        let tw = pb + CTAB32_HEADER;
        let (i_fwd, i_fwds) = (tab[pb + 2], tab[pb + 3]);
        let (mut lt, mut m) = (logn - 1, 1usize);
        if (logn & 1) != 0 {
            let t = 1usize << lt;
            for j in 0..t {
                let (mut u, mut v) = (data[j], data[j + t]);
                bfly_fwd(&mut u, &mut v, i_fwd, i_fwds);
                data[j] = u;
                data[j + t] = v;
            }
            m = 2;
            lt -= 1;
        }
        let quads = n >> 2;
        while m < n {
            let t = 1usize << (lt - 1);
            for b in 0..quads {
                let big_i = b >> (lt - 1);
                let j = b & (t - 1);
                let e0 = 4 * big_i * t + j;
                let (mut x0, mut x1, mut x2, mut x3) =
                    (data[e0], data[e0 + t], data[e0 + 2 * t], data[e0 + 3 * t]);
                let ma = m + big_i;
                let wsa = tab[tw + (ma >> 1)];
                let wa = celeritas_recover_w32(wsa, p);
                if (ma & 1) == 0 {
                    bfly_fwd(&mut x0, &mut x2, wa, wsa);
                    bfly_fwd(&mut x1, &mut x3, wa, wsa);
                } else {
                    bfly_fwd_odd(&mut x0, &mut x2, wa, wsa, i_fwd, i_fwds);
                    bfly_fwd_odd(&mut x1, &mut x3, wa, wsa, i_fwd, i_fwds);
                }
                let wsb = tab[tw + ma];
                let wb = celeritas_recover_w32(wsb, p);
                bfly_fwd(&mut x0, &mut x1, wb, wsb);
                bfly_fwd_odd(&mut x2, &mut x3, wb, wsb, i_fwd, i_fwds);
                data[e0] = x0;
                data[e0 + t] = x1;
                data[e0 + 2 * t] = x2;
                data[e0 + 3 * t] = x3;
            }
            m <<= 2;
            lt = lt.saturating_sub(2);
        }
        for x in data.iter_mut() {
            *x = reduce4_u32(*x, p);
        }
    } else {
        let tw = pb + CTAB32_HEADER + hn;
        let (i_inv, i_invs) = (tab[pb + 4], tab[pb + 5]);
        let (mut lt, mut m) = (0u32, hn);
        let quads = n >> 2;
        while m >= 2 {
            let t = 1usize << lt;
            for b in 0..quads {
                let big_i = b >> lt;
                let j = b & (t - 1);
                let e0 = 4 * big_i * t + j;
                let (mut x0, mut x1, mut x2, mut x3) =
                    (data[e0], data[e0 + t], data[e0 + 2 * t], data[e0 + 3 * t]);
                let mb = (m >> 1) + big_i;
                let wsa = tab[tw + mb];
                let wa = celeritas_recover_w32(wsa, p);
                bfly_inv(&mut x0, &mut x1, wa, wsa);
                bfly_inv_odd(&mut x2, &mut x3, wa, wsa, i_inv, i_invs);
                let wsb = tab[tw + (mb >> 1)];
                let wb = celeritas_recover_w32(wsb, p);
                if (mb & 1) == 0 {
                    bfly_inv(&mut x0, &mut x2, wb, wsb);
                    bfly_inv(&mut x1, &mut x3, wb, wsb);
                } else {
                    bfly_inv_odd(&mut x0, &mut x2, wb, wsb, i_inv, i_invs);
                    bfly_inv_odd(&mut x1, &mut x3, wb, wsb, i_inv, i_invs);
                }
                data[e0] = x0;
                data[e0 + t] = x1;
                data[e0 + 2 * t] = x2;
                data[e0 + 3 * t] = x3;
            }
            lt += 2;
            m >>= 2;
        }
        if m == 1 {
            let t = 1usize << lt;
            for j in 0..t {
                let (mut u, mut v) = (data[j], data[j + t]);
                bfly_inv(&mut u, &mut v, i_inv, i_invs);
                data[j] = u;
                data[j + t] = v;
            }
        }
        let nis = tab[pb + 1];
        let ni = celeritas_recover_w32(nis, p);
        for x in data.iter_mut() {
            *x = reduce4_u32(mul_lazy32(*x, ni, nis, p), p);
        }
    }
}

// ================================================================================================
// Section 2: Argand Directed s-t Min-Cut Deferred Relinearization Planner (ePrint 2026/3271 §4.3)
// ================================================================================================

/// SSA DAG operation in a C127 algebraic LLM / polynomial circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AlgebraicOp {
    /// Fresh 2-component ciphertext input.
    Input { name: String },
    /// Slotwise addition of two ciphertexts (supports `c in {2, 3}`, output `max(c1, c2)`).
    Add(usize, usize),
    /// Slotwise subtraction of two ciphertexts (supports `c in {2, 3}`).
    Sub(usize, usize),
    /// Public plaintext linear combination `sum_i coeff_i * ct_i` (supports `c in {2, 3}`, zero depth).
    PlainLinComb(Vec<(i64, usize)>),
    /// Public plaintext constant / bias addition (modifies `c_0` only: `delta_v = 0`).
    ConstAdd(usize),
    /// Componentwise `k_drop`-limb RNS rescale (supports `c in {2, 3}`, `delta_v = 0.5 * kappa_rescale`).
    Rescale { src: usize, k_drop: usize },
    /// Modulus limb drop without scaling (supports `c in {2, 3}`).
    DropLevel { src: usize, target_level: usize },
    /// Ciphertext × Ciphertext tensor product (requires `c = 2` inputs, outputs `c = 3`!).
    TensorMul(usize, usize),
    /// Ciphertext squaring `ct ⊗ ct` (requires `c = 2` input, outputs `c = 3`!).
    Square(usize),
    /// Causal Galois shift `X -> X^{5^{-tau}}` (requires `c = 2` input, outputs `c = 2`).
    GaloisShift { src: usize, tau: usize },
}

/// One node of an [`AlgebraicDag`].
#[derive(Clone, Debug)]
pub struct DagNode {
    pub id: usize,
    pub op: AlgebraicOp,
    /// Active RNS depth consumed so far (`0` = shallowest / most active limbs; `l_max` = deepest).
    pub depth: usize,
    /// Number of ciphertext channels carried by this SSA node (weights relinearization & linear costs).
    pub channels: usize,
    /// Current scale degree (`1` or `2`).
    pub scale_deg: usize,
}

/// Level-dependent single-channel latency table (`kappa_o(depth)` in microseconds).
#[derive(Clone, Debug)]
pub struct LevelTimings {
    pub l_total: usize,
    /// Key-switch relinearization cost per channel at consumed depth `d` (`T_act = l_total - d`).
    pub relin_us: Vec<f64>,
    /// Linear add / plaintext-combination cost per channel at consumed depth `d`.
    pub lin_us: Vec<f64>,
    /// RNS `ModDown` rescale cost per channel at consumed depth `d`.
    pub rescale_us: Vec<f64>,
}

impl LevelTimings {
    /// Realistic C127 30-bit RNS per-level timing model (key switching scales super-linearly with
    /// active limbs `T_act = l_total - depth`, matching Argand's `> 3.5x` shallow-to-deep ratio).
    pub fn c127_default(l_total: usize) -> Self {
        let mut relin_us = Vec::with_capacity(l_total + 1);
        let mut lin_us = Vec::with_capacity(l_total + 1);
        let mut rescale_us = Vec::with_capacity(l_total + 1);
        for d in 0..=l_total {
            let t_act = l_total.saturating_sub(d).max(1) as f64;
            // Relin does ModUp(t_act) + ks_acc(t_act * (t_act + special)) + ModDown(t_act).
            relin_us.push(80.0 * t_act * (t_act + 2.0));
            // Plain linear ops scale linearly with active limbs.
            lin_us.push(3.5 * t_act);
            // Rescale is one ModDown over active limbs.
            rescale_us.push(28.0 * t_act);
        }
        Self { l_total, relin_us, lin_us, rescale_us }
    }

    pub fn relin_cost(&self, depth: usize, channels: usize) -> f64 {
        let idx = depth.min(self.relin_us.len() - 1);
        self.relin_us[idx] * channels as f64
    }

    /// Extra 3-component overhead `delta_v ≈ 0.5 * kappa_o(depth)` (Argand §4.3 eq. 13).
    pub fn three_term_overhead(&self, op: &AlgebraicOp, depth: usize, channels: usize) -> f64 {
        let idx = depth.min(self.lin_us.len() - 1);
        let c = channels as f64;
        match op {
            AlgebraicOp::Add(_, _) | AlgebraicOp::Sub(_, _) => 0.5 * self.lin_us[idx] * c,
            AlgebraicOp::PlainLinComb(terms) => 0.5 * self.lin_us[idx] * c * (terms.len().max(1) as f64),
            AlgebraicOp::Rescale { .. } => 0.5 * self.rescale_us[idx] * c,
            AlgebraicOp::DropLevel { .. } => 0.1 * self.lin_us[idx] * c,
            AlgebraicOp::ConstAdd(_) => 0.0,
            _ => 0.0,
        }
    }
}

/// SSA DAG over C127 algebraic operations.
#[derive(Clone, Debug, Default)]
pub struct AlgebraicDag {
    pub nodes: Vec<DagNode>,
    pub outputs: Vec<usize>,
}

impl AlgebraicDag {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_node(&mut self, op: AlgebraicOp, depth: usize, channels: usize, scale_deg: usize) -> usize {
        let id = self.nodes.len();
        self.nodes.push(DagNode { id, op, depth, channels, scale_deg });
        id
    }

    pub fn mark_output(&mut self, id: usize) {
        if !self.outputs.contains(&id) {
            self.outputs.push(id);
        }
    }

    pub fn inputs_of(&self, id: usize) -> Vec<usize> {
        match &self.nodes[id].op {
            AlgebraicOp::Input { .. } => Vec::new(),
            AlgebraicOp::Add(a, b) | AlgebraicOp::Sub(a, b) | AlgebraicOp::TensorMul(a, b) => vec![*a, *b],
            AlgebraicOp::PlainLinComb(terms) => terms.iter().map(|&(_, s)| s).collect(),
            AlgebraicOp::ConstAdd(s)
            | AlgebraicOp::Rescale { src: s, .. }
            | AlgebraicOp::DropLevel { src: s, .. }
            | AlgebraicOp::Square(s)
            | AlgebraicOp::GaloisShift { src: s, .. } => vec![*s],
        }
    }

    pub fn consumers(&self) -> Vec<Vec<usize>> {
        let mut cons = vec![Vec::new(); self.nodes.len()];
        for n in &self.nodes {
            for src in self.inputs_of(n.id) {
                if !cons[src].contains(&n.id) {
                    cons[src].push(n.id);
                }
            }
        }
        cons
    }

    pub fn is_mul_producer(op: &AlgebraicOp) -> bool {
        matches!(op, AlgebraicOp::TensorMul(_, _) | AlgebraicOp::Square(_))
    }

    pub fn is_three_term_capable(op: &AlgebraicOp) -> bool {
        matches!(
            op,
            AlgebraicOp::TensorMul(_, _)
                | AlgebraicOp::Square(_)
                | AlgebraicOp::Add(_, _)
                | AlgebraicOp::Sub(_, _)
                | AlgebraicOp::PlainLinComb(_)
                | AlgebraicOp::ConstAdd(_)
                | AlgebraicOp::Rescale { .. }
                | AlgebraicOp::DropLevel { .. }
        )
    }

    pub fn requires_deg1_inputs(op: &AlgebraicOp) -> bool {
        matches!(op, AlgebraicOp::TensorMul(_, _) | AlgebraicOp::Square(_) | AlgebraicOp::GaloisShift { .. })
    }

    /// Build a `BilinearGLU` DAG: `h' = h + W_down ((W_gate h) ⊙ (W_up h))`.
    /// Each gate channel `f in 0..d_ff` multiplies `u_f ⊗ v_f` (producing `c = 3`), rescales, and
    /// feeds the `d_model` linear combinations of `W_down`.
    pub fn bilinear_glu(d_model: usize, d_ff: usize, k_drop: usize) -> Self {
        let mut g = Self::new();
        let h = g.add_node(AlgebraicOp::Input { name: "h".into() }, 0, d_model, 1);
        let mut gate_prods = Vec::with_capacity(d_ff);
        for f in 0..d_ff {
            let u_f = g.add_node(AlgebraicOp::PlainLinComb(vec![(1, h)]), 0, 1, 1);
            let v_f = g.add_node(AlgebraicOp::PlainLinComb(vec![(1, h)]), 0, 1, 1);
            let mul_f = g.add_node(AlgebraicOp::TensorMul(u_f, v_f), 0, 1, 2);
            let rs_f = g.add_node(AlgebraicOp::Rescale { src: mul_f, k_drop }, k_drop, 1, 1);
            let _ = f;
            gate_prods.push((1i64, rs_f));
        }
        let mut outs = Vec::with_capacity(d_model);
        for c in 0..d_model {
            let proj = g.add_node(AlgebraicOp::PlainLinComb(gate_prods.clone()), k_drop, 1, 1);
            let rs_out = g.add_node(AlgebraicOp::Rescale { src: proj, k_drop }, 2 * k_drop, 1, 1);
            let h_drop = g.add_node(AlgebraicOp::DropLevel { src: h, target_level: 2 * k_drop }, 2 * k_drop, 1, 1);
            let sum = g.add_node(AlgebraicOp::Add(rs_out, h_drop), 2 * k_drop, 1, 1);
            let _ = c;
            g.mark_output(sum);
            outs.push(sum);
        }
        let _ = outs;
        g
    }

    /// Build a `ChunkedPowerRetentionP2` DAG (`Out = W_O · ((Q K^T) V)` across `window` causal
    /// shifts, `d_head` head channels, `d_model` output channels).
    pub fn chunked_power_retention_p2(d_model: usize, d_head: usize, window: usize, k_drop: usize) -> Self {
        let mut g = Self::new();
        let x = g.add_node(AlgebraicOp::Input { name: "x".into() }, 0, d_model, 1);
        let q: Vec<usize> = (0..d_head)
            .map(|_| g.add_node(AlgebraicOp::PlainLinComb(vec![(1, x)]), 0, 1, 1))
            .collect();
        let k: Vec<usize> = (0..d_head)
            .map(|_| g.add_node(AlgebraicOp::PlainLinComb(vec![(1, x)]), 0, 1, 1))
            .collect();
        let v: Vec<usize> = (0..d_head)
            .map(|_| g.add_node(AlgebraicOp::PlainLinComb(vec![(1, x)]), 0, 1, 1))
            .collect();

        // Scores S_tau = sum_{c=0}^{d_head-1} Q_c ⊙ K_c^{(tau)} (d_head tensor muls merge into 1 relin!).
        let mut scores = Vec::with_capacity(window);
        for tau in 0..window {
            let mut terms = Vec::with_capacity(d_head);
            for c in 0..d_head {
                let k_tau = if tau == 0 {
                    k[c]
                } else {
                    g.add_node(AlgebraicOp::GaloisShift { src: k[c], tau }, 0, 1, 1)
                };
                let prod = g.add_node(AlgebraicOp::TensorMul(q[c], k_tau), 0, 1, 2);
                terms.push((1i64, prod));
            }
            let score_sum = g.add_node(AlgebraicOp::PlainLinComb(terms), 0, 1, 2);
            let score_rs = g.add_node(AlgebraicOp::Rescale { src: score_sum, k_drop }, k_drop, 1, 1);
            scores.push(score_rs);
        }

        // Value aggregation Ctx_c = sum_tau S_tau ⊙ V_c^{(tau)}, followed by W_O (d_head -> d_model).
        let mut ctx_terms = Vec::with_capacity(d_head);
        for c in 0..d_head {
            let v_drop = g.add_node(AlgebraicOp::DropLevel { src: v[c], target_level: k_drop }, k_drop, 1, 1);
            let mut sum_terms = Vec::with_capacity(window);
            for tau in 0..window {
                let v_tau = if tau == 0 {
                    v_drop
                } else {
                    g.add_node(AlgebraicOp::GaloisShift { src: v_drop, tau }, k_drop, 1, 1)
                };
                let sv = g.add_node(AlgebraicOp::TensorMul(scores[tau], v_tau), k_drop, 1, 2);
                sum_terms.push((1i64, sv));
            }
            let ctx_c = g.add_node(AlgebraicOp::PlainLinComb(sum_terms), k_drop, 1, 2);
            let ctx_rs = g.add_node(AlgebraicOp::Rescale { src: ctx_c, k_drop }, 2 * k_drop, 1, 1);
            ctx_terms.push((1i64, ctx_rs));
        }
        for _ in 0..d_model {
            let o = g.add_node(AlgebraicOp::PlainLinComb(ctx_terms.clone()), 2 * k_drop, 1, 1);
            let o_rs = g.add_node(AlgebraicOp::Rescale { src: o, k_drop }, 3 * k_drop, 1, 1);
            g.mark_output(o_rs);
        }
        g
    }

    /// Build a degree-4 `BPMaxP4` DAG over `branches` parallel channels:
    /// `y = sum_{b=0}^{branches-1} w_b * (x_b^2 + alpha)^2 + beta * x_b`,
    /// where the outer degree-4 products stay in `c = 3` through the weighted merge and rescale
    /// before ONE shared cut-point relinearization!
    pub fn bpmax_p4(branches: usize, k_drop: usize) -> Self {
        let mut g = Self::new();
        let mut outer_terms = Vec::with_capacity(branches);
        for b in 0..branches {
            let x = g.add_node(AlgebraicOp::Input { name: format!("bp_{b}") }, 0, 1, 1);
            let x2 = g.add_node(AlgebraicOp::Square(x), 0, 1, 2);
            let x2_rs = g.add_node(AlgebraicOp::Rescale { src: x2, k_drop }, k_drop, 1, 1);
            let x2_shift = g.add_node(AlgebraicOp::ConstAdd(x2_rs), k_drop, 1, 1);
            // Degree-4 squaring requires `c = 2` input (so `x2_shift` must be relinearized),
            // while its `c = 3` output feeds the branch linear combination + rescale!
            let x4 = g.add_node(AlgebraicOp::Square(x2_shift), k_drop, 1, 2);
            let x4_rs = g.add_node(AlgebraicOp::Rescale { src: x4, k_drop }, 2 * k_drop, 1, 1);
            outer_terms.push(((b as i64) + 1, x4_rs));
        }
        let merged = g.add_node(AlgebraicOp::PlainLinComb(outer_terms), 2 * k_drop, 1, 1);
        g.mark_output(merged);
        g
    }

    /// Build a composed `Algebraic3` transformer block DAG combining `ChunkedPowerRetentionP2`
    /// (`d_head` -> `d_model`) + `BPMaxP4` (`branches`) + `BilinearGLU` (`d_model` -> `d_ff` -> `d_model`).
    pub fn algebraic3_block(
        d_model: usize,
        d_head: usize,
        window: usize,
        bp_branches: usize,
        d_ff: usize,
        k_drop: usize,
    ) -> Self {
        let mut g = Self::new();
        // Stage 1: PowerRetentionP2 (0 -> 2*k_drop)
        let x = g.add_node(AlgebraicOp::Input { name: "x".into() }, 0, d_model, 1);
        let q: Vec<usize> = (0..d_head).map(|_| g.add_node(AlgebraicOp::PlainLinComb(vec![(1, x)]), 0, 1, 1)).collect();
        let k: Vec<usize> = (0..d_head).map(|_| g.add_node(AlgebraicOp::PlainLinComb(vec![(1, x)]), 0, 1, 1)).collect();
        let v: Vec<usize> = (0..d_head).map(|_| g.add_node(AlgebraicOp::PlainLinComb(vec![(1, x)]), 0, 1, 1)).collect();

        let mut scores = Vec::with_capacity(window);
        for tau in 0..window {
            let mut terms = Vec::with_capacity(d_head);
            for c in 0..d_head {
                let k_tau = if tau == 0 {
                    k[c]
                } else {
                    g.add_node(AlgebraicOp::GaloisShift { src: k[c], tau }, 0, 1, 1)
                };
                terms.push((1i64, g.add_node(AlgebraicOp::TensorMul(q[c], k_tau), 0, 1, 2)));
            }
            let s_sum = g.add_node(AlgebraicOp::PlainLinComb(terms), 0, 1, 2);
            scores.push(g.add_node(AlgebraicOp::Rescale { src: s_sum, k_drop }, k_drop, 1, 1));
        }

        // Stage 2: BPMaxP4 score sharpening across `bp_branches` (uses scores[0..bp_branches])
        let bp_cnt = bp_branches.min(window);
        let mut bp_terms = Vec::with_capacity(bp_cnt);
        for b in 0..bp_cnt {
            let sq = g.add_node(AlgebraicOp::Square(scores[b]), k_drop, 1, 2);
            let sq_rs = g.add_node(AlgebraicOp::Rescale { src: sq, k_drop }, 2 * k_drop, 1, 1);
            bp_terms.push((1i64, sq_rs));
        }
        let bp_norm = g.add_node(AlgebraicOp::PlainLinComb(bp_terms), 2 * k_drop, 1, 1);

        // Stage 3: Value aggregation + W_O (2*k_drop -> 3*k_drop)
        let mut ctx_terms = Vec::with_capacity(d_head);
        for c in 0..d_head {
            let v_drop = g.add_node(AlgebraicOp::DropLevel { src: v[c], target_level: 2 * k_drop }, 2 * k_drop, 1, 1);
            let prod = g.add_node(AlgebraicOp::TensorMul(bp_norm, v_drop), 2 * k_drop, 1, 2);
            let rs = g.add_node(AlgebraicOp::Rescale { src: prod, k_drop }, 3 * k_drop, 1, 1);
            ctx_terms.push((1i64, rs));
        }
        let mut h_mid = Vec::with_capacity(d_model);
        for _ in 0..d_model {
            h_mid.push(g.add_node(AlgebraicOp::PlainLinComb(ctx_terms.clone()), 3 * k_drop, 1, 1));
        }

        // Stage 4: BilinearGLU (3*k_drop -> 4*k_drop)
        let mut glu_terms = Vec::with_capacity(d_ff);
        let mid_lin: Vec<(i64, usize)> = h_mid.iter().map(|&id| (1i64, id)).collect();
        for _ in 0..d_ff {
            let u = g.add_node(AlgebraicOp::PlainLinComb(mid_lin.clone()), 3 * k_drop, 1, 1);
            let w = g.add_node(AlgebraicOp::PlainLinComb(mid_lin.clone()), 3 * k_drop, 1, 1);
            let prod = g.add_node(AlgebraicOp::TensorMul(u, w), 3 * k_drop, 1, 2);
            let rs = g.add_node(AlgebraicOp::Rescale { src: prod, k_drop }, 4 * k_drop, 1, 1);
            glu_terms.push((1i64, rs));
        }
        for c in 0..d_model {
            let down = g.add_node(AlgebraicOp::PlainLinComb(glu_terms.clone()), 4 * k_drop, 1, 1);
            let out = g.add_node(AlgebraicOp::Add(down, h_mid[c]), 4 * k_drop, 1, 1);
            g.mark_output(out);
        }
        g
    }
}

/// Exact Dinic's max-flow / minimum $s$-$t$ cut solver (scaled integer capacities for determinism).
#[derive(Clone, Debug)]
struct FlowEdge {
    to: usize,
    rev: usize,
    cap: i128,
}

pub struct DinicMaxFlow {
    adj: Vec<Vec<FlowEdge>>,
    level: Vec<i32>,
    ptr: Vec<usize>,
}

const INF_CAP: i128 = 1_000_000_000_000_000_000;

impl DinicMaxFlow {
    pub fn new(n: usize) -> Self {
        Self { adj: vec![Vec::new(); n], level: vec![-1; n], ptr: vec![0; n] }
    }

    pub fn add_edge(&mut self, u: usize, v: usize, cap: i128) {
        if cap <= 0 {
            return;
        }
        let rev_u = self.adj[v].len();
        let rev_v = self.adj[u].len();
        self.adj[u].push(FlowEdge { to: v, rev: rev_u, cap });
        self.adj[v].push(FlowEdge { to: u, rev: rev_v, cap: 0 });
    }

    fn bfs(&mut self, s: usize, t: usize) -> bool {
        self.level.fill(-1);
        let mut q = VecDeque::new();
        self.level[s] = 0;
        q.push_back(s);
        while let Some(u) = q.pop_front() {
            for e in &self.adj[u] {
                if e.cap > 0 && self.level[e.to] < 0 {
                    self.level[e.to] = self.level[u] + 1;
                    q.push_back(e.to);
                }
            }
        }
        self.level[t] >= 0
    }

    fn dfs(&mut self, u: usize, t: usize, pushed: i128) -> i128 {
        if pushed == 0 || u == t {
            return pushed;
        }
        while self.ptr[u] < self.adj[u].len() {
            let idx = self.ptr[u];
            let to = self.adj[u][idx].to;
            let cap = self.adj[u][idx].cap;
            if self.level[to] == self.level[u] + 1 && cap > 0 {
                let tr = self.dfs(to, t, pushed.min(cap));
                if tr > 0 {
                    self.adj[u][idx].cap -= tr;
                    let rev = self.adj[u][idx].rev;
                    self.adj[to][rev].cap += tr;
                    return tr;
                }
            }
            self.ptr[u] += 1;
        }
        0
    }

    /// Compute exact max flow and return `(max_flow, in_s_cut)` where `in_s_cut[v]` is true iff
    /// `v` is reachable from `s` in the final residual graph.
    pub fn min_cut(&mut self, s: usize, t: usize) -> (i128, Vec<bool>) {
        let mut flow = 0i128;
        while self.bfs(s, t) {
            self.ptr.fill(0);
            loop {
                let pushed = self.dfs(s, t, INF_CAP);
                if pushed == 0 {
                    break;
                }
                flow += pushed;
            }
        }
        let mut vis = vec![false; self.adj.len()];
        let mut q = VecDeque::new();
        vis[s] = true;
        q.push_back(s);
        while let Some(u) = q.pop_front() {
            for e in &self.adj[u] {
                if e.cap > 0 && !vis[e.to] {
                    vis[e.to] = true;
                    q.push_back(e.to);
                }
            }
        }
        (flow, vis)
    }
}

/// Output of [`argand_mincut_relinearize`].
#[derive(Clone, Debug)]
pub struct MinCutRelinPlan {
    /// SSA node IDs where a shared `Relin(v)` is inserted (`v in V_s` and `y_v in V_t`).
    pub relin_nodes: Vec<usize>,
    /// Nodes remaining in 3-component (`c = 3`) representation (`v in V_s`).
    pub three_term_nodes: Vec<usize>,
    /// Linearly dependent relinearization rewrites `(target_node, lhs_relin, rhs_relin, is_sub)`.
    pub shared_lin_dep_rewrites: Vec<(usize, usize, usize, bool)>,
    pub eager_relin_channels: usize,
    pub mincut_relin_channels: usize,
    pub eager_relin_limbs: usize,
    pub mincut_relin_limbs: usize,
    pub eager_relin_us: f64,
    pub mincut_total_us: f64,
}

impl MinCutRelinPlan {
    pub fn relin_reduction_ratio(&self) -> f64 {
        self.eager_relin_channels as f64 / self.mincut_relin_channels.max(1) as f64
    }

    pub fn active_limb_reduction_pct(&self) -> f64 {
        if self.eager_relin_limbs == 0 {
            0.0
        } else {
            100.0 * (1.0 - self.mincut_relin_limbs as f64 / self.eager_relin_limbs as f64)
        }
    }
}

/// Run Argand's directed $s$-$t$ min-cut relinearization placement (`ePrint 2026/3271`, Algorithm 1)
/// with final-level precision guard `depth <= l_max - 1` (guaranteeing at least two active limbs at
/// every relinearization) and key-switching weight `lambda` (default `1.25`).
pub fn argand_mincut_relinearize(
    dag: &AlgebraicDag,
    timings: &LevelTimings,
    l_max: usize,
    lambda: f64,
) -> MinCutRelinPlan {
    let n = dag.nodes.len();
    let consumers = dag.consumers();
    // Network vertices: `vs = 0`, `vt = 1`, for each node `v`: `node_v = 2 + 2*v`, `aux_yv = 2 + 2*v + 1`.
    let vs = 0usize;
    let vt = 1usize;
    let mut dinic = DinicMaxFlow::new(2 + 2 * n);
    let scale = 1_000.0f64;

    let mut eager_relin_channels = 0usize;
    let mut eager_relin_limbs = 0usize;
    let mut eager_relin_us = 0.0f64;

    for v in &dag.nodes {
        let nv = 2 + 2 * v.id;
        let yv = nv + 1;
        if AlgebraicDag::is_mul_producer(&v.op) {
            eager_relin_channels += v.channels;
            let t_act = timings.l_total.saturating_sub(v.depth).max(1);
            eager_relin_limbs += v.channels * t_act;
            eager_relin_us += timings.relin_cost(v.depth, v.channels);
        }
        if !AlgebraicDag::is_three_term_capable(&v.op) {
            continue;
        }
        // Step 5: Mul producers are forced into c = 3 (`vs -> v` capacity INF).
        if AlgebraicDag::is_mul_producer(&v.op) {
            dinic.add_edge(vs, nv, INF_CAP);
        }
        // Step 7: Cut edge `v -> y_v` with capacity `r_v = lambda * kappa_relin(depth)` if
        // `depth <= l_max - 1` (Argand final-level guard), else `INF`!
        let r_cap = if v.depth + 1 <= l_max {
            ((lambda * timings.relin_cost(v.depth, v.channels) * scale).round() as i128).max(1)
        } else {
            INF_CAP
        };
        dinic.add_edge(nv, yv, r_cap);

        // Step 8: Linear/rescaling 3-term overhead edge `v -> vt` with capacity `delta_v`.
        if !AlgebraicDag::is_mul_producer(&v.op) {
            let delta = timings.three_term_overhead(&v.op, v.depth, v.channels);
            if delta > 0.0 {
                dinic.add_edge(nv, vt, ((delta * scale).round() as i128).max(1));
            }
        }

        // Step 10: Graph output ports require c = 2 (`y_v -> vt` capacity INF).
        if dag.outputs.contains(&v.id) {
            dinic.add_edge(yv, vt, INF_CAP);
        }

        // Step 12-16: Direct consumers.
        for &u in &consumers[v.id] {
            if AlgebraicDag::requires_deg1_inputs(&dag.nodes[u].op) {
                dinic.add_edge(yv, vt, INF_CAP);
            } else if AlgebraicDag::is_three_term_capable(&dag.nodes[u].op) {
                dinic.add_edge(yv, 2 + 2 * u, INF_CAP);
            } else {
                dinic.add_edge(yv, vt, INF_CAP);
            }
        }
    }

    let (_flow, in_s) = dinic.min_cut(vs, vt);

    let mut relin_nodes = Vec::new();
    let mut three_term_nodes = Vec::new();
    let mut mincut_relin_channels = 0usize;
    let mut mincut_relin_limbs = 0usize;
    let mut mincut_total_us = 0.0f64;

    for v in &dag.nodes {
        if !AlgebraicDag::is_three_term_capable(&v.op) {
            continue;
        }
        let nv = 2 + 2 * v.id;
        let yv = nv + 1;
        if in_s[nv] {
            three_term_nodes.push(v.id);
            if !AlgebraicDag::is_mul_producer(&v.op) {
                mincut_total_us += timings.three_term_overhead(&v.op, v.depth, v.channels);
            }
            if !in_s[yv] {
                relin_nodes.push(v.id);
                mincut_relin_channels += v.channels;
                let t_act = timings.l_total.saturating_sub(v.depth).max(1);
                mincut_relin_limbs += v.channels * t_act;
                mincut_total_us += timings.relin_cost(v.depth, v.channels);
            }
        }
    }

    // Pass 3 (Argand §4.3): Linear-dependence shared relinearization elimination (`U3 = U1 +/- U2`).
    let shared_lin_dep_rewrites = eliminate_linearly_dependent_relins(dag, &relin_nodes);
    if !shared_lin_dep_rewrites.is_empty() {
        let eliminated: Vec<usize> = shared_lin_dep_rewrites.iter().map(|&(t, _, _, _)| t).collect();
        relin_nodes.retain(|id| !eliminated.contains(id));
        for &id in &eliminated {
            let v = &dag.nodes[id];
            mincut_relin_channels = mincut_relin_channels.saturating_sub(v.channels);
            let t_act = timings.l_total.saturating_sub(v.depth).max(1);
            mincut_relin_limbs = mincut_relin_limbs.saturating_sub(v.channels * t_act);
            mincut_total_us = (mincut_total_us - timings.relin_cost(v.depth, v.channels)).max(0.0);
        }
    }

    MinCutRelinPlan {
        relin_nodes,
        three_term_nodes,
        shared_lin_dep_rewrites,
        eager_relin_channels,
        mincut_relin_channels,
        eager_relin_limbs,
        mincut_relin_limbs,
        eager_relin_us,
        mincut_total_us,
    }
}

/// Expand a node into an exact signed-integer linear combination of opaque SSA symbols
/// (treating `TensorMul`, `Square`, `Rescale`, `DropLevel`, `GaloisShift`, `Input` as opaque so no
/// CKKS rounding order is ever commuted; Argand §4.3).
fn linear_expansion(dag: &AlgebraicDag, id: usize, memo: &mut BTreeMap<usize, BTreeMap<usize, i64>>) -> BTreeMap<usize, i64> {
    if let Some(m) = memo.get(&id) {
        return m.clone();
    }
    let mut map = BTreeMap::new();
    match &dag.nodes[id].op {
        AlgebraicOp::Add(a, b) => {
            let ma = linear_expansion(dag, *a, memo);
            let mb = linear_expansion(dag, *b, memo);
            map = ma;
            for (k, v) in mb {
                let e = map.entry(k).or_insert(0);
                *e += v;
                if *e == 0 {
                    map.remove(&k);
                }
            }
        }
        AlgebraicOp::Sub(a, b) => {
            let ma = linear_expansion(dag, *a, memo);
            let mb = linear_expansion(dag, *b, memo);
            map = ma;
            for (k, v) in mb {
                let e = map.entry(k).or_insert(0);
                *e -= v;
                if *e == 0 {
                    map.remove(&k);
                }
            }
        }
        AlgebraicOp::PlainLinComb(terms) => {
            for &(coeff, src) in terms {
                if coeff == 0 {
                    continue;
                }
                let ms = linear_expansion(dag, src, memo);
                for (k, v) in ms {
                    let e = map.entry(k).or_insert(0);
                    *e += coeff * v;
                    if *e == 0 {
                        map.remove(&k);
                    }
                }
            }
        }
        _ => {
            map.insert(id, 1);
        }
    }
    memo.insert(id, map.clone());
    map
}

fn lin_add(a: &BTreeMap<usize, i64>, b: &BTreeMap<usize, i64>, sign: i64) -> BTreeMap<usize, i64> {
    let mut out = a.clone();
    for (&k, &v) in b {
        let e = out.entry(k).or_insert(0);
        *e += sign * v;
        if *e == 0 {
            out.remove(&k);
        }
    }
    out
}

/// Argand §4.3 shared relinearization via linear dependence: among relinearizations at the same
/// `(depth, scale_deg, channels)`, detect any `U3 = U1 + U2` or `U3 = U1 - U2` and reconstruct
/// `Relin(U3) = Relin(U1) +/- Relin(U2)` with zero key switch!
pub fn eliminate_linearly_dependent_relins(
    dag: &AlgebraicDag,
    relin_nodes: &[usize],
) -> Vec<(usize, usize, usize, bool)> {
    let mut memo = BTreeMap::new();
    let mut groups: BTreeMap<(usize, usize, usize), Vec<usize>> = BTreeMap::new();
    for &id in relin_nodes {
        let v = &dag.nodes[id];
        groups.entry((v.depth, v.scale_deg, v.channels)).or_default().push(id);
    }
    let mut rewrites = Vec::new();
    for (_key, ids) in groups {
        if ids.len() < 3 {
            continue;
        }
        let exps: Vec<(usize, BTreeMap<usize, i64>)> =
            ids.iter().map(|&id| (id, linear_expansion(dag, id, &mut memo))).collect();
        let mut basis: Vec<(usize, BTreeMap<usize, i64>)> = Vec::new();
        for (id, exp) in exps {
            if exp.len() > 16 || exp.values().any(|&c| c.abs() > 16) {
                basis.push((id, exp));
                continue;
            }
            let mut found = None;
            'outer: for i in 0..basis.len() {
                for j in (i + 1)..basis.len() {
                    if lin_add(&basis[i].1, &basis[j].1, 1) == exp {
                        found = Some((basis[i].0, basis[j].0, false));
                        break 'outer;
                    }
                    if lin_add(&basis[i].1, &basis[j].1, -1) == exp {
                        found = Some((basis[i].0, basis[j].0, true));
                        break 'outer;
                    }
                    if lin_add(&basis[j].1, &basis[i].1, -1) == exp {
                        found = Some((basis[j].0, basis[i].0, true));
                        break 'outer;
                    }
                }
            }
            if let Some((u1, u2, is_sub)) = found {
                rewrites.push((id, u1, u2, is_sub));
            } else {
                basis.push((id, exp));
            }
        }
    }
    rewrites
}

/// Verify that a [`MinCutRelinPlan`] guarantees bounded ciphertext degree `<= 2` at every
/// multiplication gate (`c <= 3`), restores every output port to degree `1` (`c = 2`), and respects
/// Argand's final-level guard `depth <= l_max - 1` at every placed relinearization.
pub fn verify_bounded_degree(dag: &AlgebraicDag, plan: &MinCutRelinPlan, l_max: usize) -> Result<(), String> {
    let mut deg = vec![1usize; dag.nodes.len()];
    let mut is_relin = vec![false; dag.nodes.len()];
    for &id in &plan.relin_nodes {
        if dag.nodes[id].depth + 1 > l_max {
            return Err(format!("node {id} relinearized at final level {} > l_max - 1 ({})", dag.nodes[id].depth, l_max.saturating_sub(1)));
        }
        is_relin[id] = true;
    }
    for &(id, u1, u2, _) in &plan.shared_lin_dep_rewrites {
        if !is_relin[u1] || !is_relin[u2] {
            return Err(format!("linear-dependence rewrite for {id} depends on non-relinearized ({u1}, {u2})"));
        }
        is_relin[id] = true;
    }
    for v in &dag.nodes {
        let in_deg = |src: usize| if is_relin[src] { 1 } else { deg[src] };
        let d = match &v.op {
            AlgebraicOp::Input { .. } => 1,
            AlgebraicOp::TensorMul(a, b) => {
                let (da, db) = (in_deg(*a), in_deg(*b));
                if da != 1 || db != 1 {
                    return Err(format!("TensorMul {} received non-deg1 inputs ({da}, {db})", v.id));
                }
                2
            }
            AlgebraicOp::Square(a) => {
                let da = in_deg(*a);
                if da != 1 {
                    return Err(format!("Square {} received non-deg1 input ({da})", v.id));
                }
                2
            }
            AlgebraicOp::GaloisShift { src, .. } => {
                let ds = in_deg(*src);
                if ds != 1 {
                    return Err(format!("GaloisShift {} received non-deg1 input ({ds})", v.id));
                }
                1
            }
            AlgebraicOp::Add(a, b) | AlgebraicOp::Sub(a, b) => in_deg(*a).max(in_deg(*b)),
            AlgebraicOp::PlainLinComb(terms) => {
                let mut mx = 1usize;
                for &(_, src) in terms {
                    // Consumers in V_s read the raw c=3 ciphertext unless the producer is outside V_s.
                    let d_src = if plan.three_term_nodes.contains(&v.id) && plan.three_term_nodes.contains(&src) {
                        deg[src]
                    } else {
                        in_deg(src)
                    };
                    mx = mx.max(d_src);
                }
                mx
            }
            AlgebraicOp::ConstAdd(s) | AlgebraicOp::Rescale { src: s, .. } | AlgebraicOp::DropLevel { src: s, .. } => {
                if plan.three_term_nodes.contains(&v.id) && plan.three_term_nodes.contains(s) {
                    deg[*s]
                } else {
                    in_deg(*s)
                }
            }
        };
        if d > 2 {
            return Err(format!("node {} exceeded degree 2 (got {d})", v.id));
        }
        deg[v.id] = d;
    }
    for &out in &dag.outputs {
        let out_deg = if is_relin[out] { 1 } else { deg[out] };
        if out_deg != 1 {
            return Err(format!("output node {out} not restored to degree 1 (got {out_deg})"));
        }
    }
    Ok(())
}

// ================================================================================================
// Section 3: Live C127 3-Component (`CkksChannelCt3`) Deferred Relinearization Execution Engine
// ================================================================================================

/// Three-component `(d_0, d_1, d_2)` C127 RNS-CKKS channel ciphertext (`phase = d_0 + d_1 s + d_2 s^2`),
/// supporting deferred plaintext linear projections (`W_down`, `W_O`), additions, bias, and
/// componentwise RNS rescaling before a single cut-point relinearization!
#[derive(Clone)]
pub struct CkksChannelCt3 {
    pub k: usize,
    pub d0: Vec<Vec<u64>>,
    pub d1: Vec<Vec<u64>>,
    pub d2: Vec<Vec<u64>>,
    pub meta: CtMeta,
}

impl CkksChannelCt3 {
    pub fn level(&self) -> usize {
        self.d0.len()
    }
}

/// Live key-switching and latency metrics comparing Eager vs Argand Min-Cut execution on C127.
#[derive(Clone, Copy, Debug)]
pub struct EvalRelinMetrics {
    pub relin_channels: usize,
    pub relin_active_limbs: usize,
    pub wall_ms: f64,
}

/// Unrelinearized C127 Hadamard tensor product `u ⊗ v -> (d_0, d_1, d_2)` (`0` key switches!).
pub fn tensor_ct3(eng: &CkksEngine<'_>, u: &CkksChannelCt, v: &CkksChannelCt) -> CkksChannelCt3 {
    let lvl = u.level().min(v.level());
    assert_eq!(u.ct.k, v.ct.k);
    let (k, rl) = (u.ct.k, eng.ring.rlen());
    let triples: Vec<(Vec<u64>, Vec<u64>, Vec<u64>)> = par_map(lvl, |j| {
        let pr = &eng.ring.pr[j];
        let mut dj0 = vec![0u64; k * rl];
        let mut dj1 = vec![0u64; k * rl];
        let mut dj2 = vec![0u64; k * rl];
        for i in 0..k * rl {
            let (b1, a1, b2, a2) = (u.ct.b[j][i], u.ct.a[j][i], v.ct.b[j][i], v.ct.a[j][i]);
            dj0[i] = pr.ctx().mul(b1, b2);
            let c1 = pr.ctx().mul(b1, a2) + pr.ctx().mul(a1, b2);
            dj1[i] = if c1 >= pr.p { c1 - pr.p } else { c1 };
            dj2[i] = pr.ctx().mul(a1, a2);
        }
        (dj0, dj1, dj2)
    });
    let (mut d0, mut d1, mut d2) = (Vec::with_capacity(lvl), Vec::with_capacity(lvl), Vec::with_capacity(lvl));
    for (x0, x1, x2) in triples {
        d0.push(x0);
        d1.push(x1);
        d2.push(x2);
    }
    let s_can = u.s_can_bound.max(v.s_can_bound);
    let raw_slot_err = (u.scale * u.slot_msg_bound) * v.slot_err_bound
        + (v.scale * v.slot_msg_bound) * u.slot_err_bound
        + u.slot_err_bound * v.slot_err_bound;
    let c_fac = (eng.ring.n as f64) * eng.enc.phi_inf_norm() * eng.enc.phi_inv_inf_norm();
    let coeff_direct = c_fac * ((u.scale * u.slot_msg_bound) * v.err_bound + (v.scale * v.slot_msg_bound) * u.err_bound)
        + eng.ring.mul_factor() * u.err_bound * v.err_bound;
    let meta = CtMeta {
        k,
        level: lvl,
        seq_len: u.seq_len.min(v.seq_len),
        scale: u.scale * v.scale,
        slot_msg_bound: u.slot_msg_bound * v.slot_msg_bound,
        slot_err_bound: raw_slot_err,
        err_bound: coeff_direct.min(eng.enc.phi_inv_inf_norm() * raw_slot_err),
        s_can_bound: s_can,
    };
    CkksChannelCt3 { k, d0, d1, d2, meta }
}

/// Add two 3-component ciphertexts at the same level & scale (`0` key switches).
pub fn add_ct3(eng: &CkksEngine<'_>, x: &CkksChannelCt3, y: &CkksChannelCt3) -> CkksChannelCt3 {
    assert_eq!(x.k, y.k);
    let lvl = x.level().min(y.level());
    let len = x.k * eng.ring.rlen();
    let add_vec = |a: &[Vec<u64>], b: &[Vec<u64>]| -> Vec<Vec<u64>> {
        par_map(lvl, |j| {
            let p = eng.ring.pr[j].p;
            let mut out = vec![0u64; len];
            for i in 0..len {
                let s = a[j][i] + b[j][i];
                out[i] = if s >= p { s - p } else { s };
            }
            out
        })
    };
    let mut meta = x.meta;
    meta.level = lvl;
    meta.slot_msg_bound = x.meta.slot_msg_bound + y.meta.slot_msg_bound;
    meta.slot_err_bound = x.meta.slot_err_bound + y.meta.slot_err_bound;
    meta.err_bound = x.meta.err_bound + y.meta.err_bound;
    CkksChannelCt3 {
        k: x.k,
        d0: add_vec(&x.d0, &y.d0),
        d1: add_vec(&x.d1, &y.d1),
        d2: add_vec(&x.d2, &y.d2),
        meta,
    }
}

/// Fixed-width unsigned multi-limb integer (little-endian `u64` limbs, zero external dependencies).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BigUint<const NL: usize>(pub [u64; NL]);

/// Exact 512-bit unsigned big-integer (`[u64; 8]`) for overflow-free RNS CRT scale grafting.
pub type U512 = BigUint<8>;

impl<const NL: usize> BigUint<NL> {
    pub const ZERO: Self = Self([0u64; NL]);

    #[inline]
    pub const fn from_u64(v: u64) -> Self {
        let mut out = [0u64; NL];
        out[0] = v;
        Self(out)
    }

    #[inline]
    pub const fn from_u128(v: u128) -> Self {
        let mut out = [0u64; NL];
        out[0] = v as u64;
        if NL > 1 {
            out[1] = (v >> 64) as u64;
        }
        Self(out)
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.0.iter().all(|&x| x == 0)
    }

    #[inline]
    pub fn bit_len(&self) -> usize {
        for i in (0..NL).rev() {
            if self.0[i] != 0 {
                return i * 64 + (64 - self.0[i].leading_zeros() as usize);
            }
        }
        0
    }

    #[inline]
    pub fn test_bit(&self, b: usize) -> bool {
        if b >= NL * 64 {
            false
        } else {
            ((self.0[b / 64] >> (b % 64)) & 1) == 1
        }
    }

    #[inline]
    fn set_bit(&mut self, b: usize) {
        assert!(b < NL * 64, "BigUint::set_bit out of range");
        self.0[b / 64] |= 1u64 << (b % 64);
    }

    pub fn mul_u64(&self, rhs: u64) -> Self {
        let mut out = [0u64; NL];
        let mut carry = 0u128;
        for i in 0..NL {
            let prod = (self.0[i] as u128) * (rhs as u128) + carry;
            out[i] = prod as u64;
            carry = prod >> 64;
        }
        assert!(carry == 0, "BigUint::mul_u64 overflow");
        Self(out)
    }

    pub fn add_u64(&self, rhs: u64) -> Self {
        let mut out = self.0;
        let mut carry = rhs as u128;
        for limb in &mut out {
            if carry == 0 {
                break;
            }
            let s = (*limb as u128) + carry;
            *limb = s as u64;
            carry = s >> 64;
        }
        assert!(carry == 0, "BigUint::add_u64 overflow");
        Self(out)
    }

    pub fn shl_bits(&self, shift: usize) -> Self {
        if shift == 0 || self.is_zero() {
            return *self;
        }
        assert!(self.bit_len() + shift <= NL * 64, "BigUint::shl_bits overflow");
        let word_shift = shift / 64;
        let bit_shift = shift % 64;
        let mut out = [0u64; NL];
        for i in 0..(NL - word_shift) {
            out[i + word_shift] |= self.0[i] << bit_shift;
            if bit_shift > 0 && i + word_shift + 1 < NL {
                out[i + word_shift + 1] |= self.0[i] >> (64 - bit_shift);
            }
        }
        Self(out)
    }

    #[inline]
    pub fn shr_low64(&self, shift: usize) -> u64 {
        let word_shift = shift / 64;
        let bit_shift = shift % 64;
        if word_shift >= NL {
            return 0;
        }
        let lo = self.0[word_shift] >> bit_shift;
        let hi = if bit_shift > 0 && word_shift + 1 < NL {
            self.0[word_shift + 1] << (64 - bit_shift)
        } else {
            0
        };
        lo | hi
    }

    pub fn cmp_big(&self, other: &Self) -> core::cmp::Ordering {
        for i in (0..NL).rev() {
            if self.0[i] != other.0[i] {
                return self.0[i].cmp(&other.0[i]);
            }
        }
        core::cmp::Ordering::Equal
    }

    fn sub_assign_big(&mut self, rhs: &Self) {
        let mut borrow = 0u64;
        for i in 0..NL {
            let (d1, b1) = self.0[i].overflowing_sub(rhs.0[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            self.0[i] = d2;
            borrow = (b1 as u64) + (b2 as u64);
        }
        debug_assert_eq!(borrow, 0);
    }

    /// Exact unsigned integer division `(quotient, remainder)` with `0 <= remainder < den`.
    pub fn div_rem(&self, den: &Self) -> (Self, Self) {
        assert!(!den.is_zero(), "BigUint division by zero");
        if self.cmp_big(den) == core::cmp::Ordering::Less {
            return (Self::ZERO, *self);
        }
        let mut quot = Self::ZERO;
        let mut rem = Self::ZERO;
        let nb = self.bit_len();
        for b in (0..nb).rev() {
            let mut carry = self.test_bit(b) as u64;
            for limb in &mut rem.0 {
                let next_carry = *limb >> 63;
                *limb = (*limb << 1) | carry;
                carry = next_carry;
            }
            debug_assert_eq!(carry, 0);
            if rem.cmp_big(den) != core::cmp::Ordering::Less {
                rem.sub_assign_big(den);
                quot.set_bit(b);
            }
        }
        (quot, rem)
    }

    /// Exact nearest-even integer division `(round_ties_even(self / den), is_exact)`.
    pub fn div_nearest_even(&self, den: &Self) -> (Self, bool) {
        let (mut q, r) = self.div_rem(den);
        let exact = r.is_zero();
        if !exact {
            let twice_r = r.shl_bits(1);
            match twice_r.cmp_big(den) {
                core::cmp::Ordering::Greater => q = q.add_u64(1),
                core::cmp::Ordering::Equal => {
                    if (q.0[0] & 1) == 1 {
                        q = q.add_u64(1);
                    }
                }
                core::cmp::Ordering::Less => {}
            }
        }
        (q, exact)
    }

    pub fn to_u512(&self) -> U512 {
        assert!(NL >= 8);
        for i in 8..NL {
            assert!(self.0[i] == 0, "scale graft integer exceeds 512-bit U512 capacity");
        }
        let mut out = [0u64; 8];
        out.copy_from_slice(&self.0[..8]);
        BigUint(out)
    }

    /// Exact `u128` Horner limb reduction `self mod p` (overflow-free for every `1 <= p <= u64::MAX`).
    #[inline]
    pub fn mod_u64(&self, p: u64) -> u64 {
        assert!(p > 0, "mod_u64 modulus must be positive");
        let p128 = p as u128;
        let mut rem = 0u128;
        for &limb in self.0.iter().rev() {
            rem = ((rem << 64) | (limb as u128)) % p128;
        }
        rem as u64
    }
}

impl U512 {
    /// IEEE-754 round-to-nearest-even conversion from 512-bit unsigned integer to `f64`.
    pub fn to_f64(&self) -> f64 {
        let bl = self.bit_len();
        if bl == 0 {
            return 0.0;
        }
        if bl <= 53 {
            return self.0[0] as f64;
        }
        let shift = bl - 53;
        let mut sig = self.shr_low64(shift);
        let guard = self.test_bit(shift - 1);
        let mut sticky = false;
        let full_words = (shift - 1) / 64;
        for w in 0..full_words {
            if self.0[w] != 0 {
                sticky = true;
                break;
            }
        }
        let rem_bits = (shift - 1) % 64;
        if !sticky && rem_bits > 0 && (self.0[full_words] & ((1u64 << rem_bits) - 1)) != 0 {
            sticky = true;
        }
        if guard && (sticky || (sig & 1) == 1) {
            sig += 1;
        }
        let mut exp = (bl - 1) as u64;
        if sig == (1u64 << 53) {
            sig >>= 1;
            exp += 1;
        }
        let bits = ((exp + 1023) << 52) | (sig & ((1u64 << 52) - 1));
        f64::from_bits(bits)
    }
}

/// Decompose a positive finite IEEE-754 `f64` into an exact odd mantissa and binary exponent
/// `x == (mant as f64) * 2^{exp}` (`1 <= mant < 2^{53}`).
#[inline]
pub fn decompose_dyadic_f64(x: f64) -> (u64, i32) {
    assert!(x.is_finite() && x > 0.0, "scale must be positive and finite, got {x}");
    let bits = x.to_bits();
    let eb = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    let (raw_mant, raw_exp) = if eb == 0 {
        (frac, -1074i32)
    } else {
        ((1u64 << 52) | frac, eb - 1075)
    };
    let tz = raw_mant.trailing_zeros();
    (raw_mant >> tz, raw_exp + tz as i32)
}

/// Exact big-integer RNS CRT scale graft replacing `f64 as i64` across arbitrary `k_drop >= 1`
/// (including `k_drop >= 2` where `s_big ~ 2^{70}..2^{180} >> i64::MAX`).
#[derive(Clone, Debug)]
pub struct ExactRnsScaleGraft {
    pub s_big: U512,
    pub s_f64: f64,
    pub is_exact: bool,
    pub rns_residues: Vec<u64>,
    pub rns_mont: Vec<u64>,
}

impl ExactRnsScaleGraft {
    pub fn compute(
        ring: &C127Ring,
        lvl: usize,
        k_drop: usize,
        in_scale: f64,
        w_quant: f64,
        target_scale: f64,
    ) -> Self {
        assert!(k_drop >= 1 && lvl > k_drop && lvl <= ring.pr.len(), "invalid (lvl={lvl}, k_drop={k_drop})");
        let (in_m, in_e) = decompose_dyadic_f64(in_scale);
        let (wq_m, wq_e) = decompose_dyadic_f64(w_quant);
        let (tg_m, tg_e) = decompose_dyadic_f64(target_scale);

        let mut q_div_wide = BigUint::<36>::from_u64(1);
        for j in (lvl - k_drop)..lvl {
            q_div_wide = q_div_wide.mul_u64(ring.pr[j].p);
        }
        let mut num = q_div_wide.mul_u64(tg_m);
        let mut den = BigUint::<36>::from_u128((in_m as u128) * (wq_m as u128));
        let shift = (tg_e as i64) - (in_e as i64 + wq_e as i64);
        if shift >= 0 {
            num = num.shl_bits(shift as usize);
        } else {
            den = den.shl_bits((-shift) as usize);
        }
        let (mut q_wide, mut is_exact) = num.div_nearest_even(&den);
        if q_wide.is_zero() {
            q_wide = BigUint::<36>::from_u64(1);
            is_exact = false;
        }
        let s_big = q_wide.to_u512();
        let s_f64 = s_big.to_f64();
        let mut rns_residues = Vec::with_capacity(lvl);
        let mut rns_mont = Vec::with_capacity(lvl);
        for j in 0..lvl {
            let pr = &ring.pr[j];
            let rem = s_big.mod_u64(pr.p);
            rns_residues.push(rem);
            rns_mont.push(pr.ctx().to_mont(rem));
        }
        Self { s_big, s_f64, is_exact, rns_residues, rns_mont }
    }
}

/// Bookkeeping of [`rescale_ct3_limbs`] on a 3-component ciphertext `(d_0, d_1, d_2)`
/// evaluating `d_0 + d_1 s + d_2 s^2`: accounts for the quadratic `\delta_2 s^2` RNS rounding
/// error (`(1 + mf + mf^2)` in coefficients and `(1 + s_can + s_can^2)` in canonical slots).
pub fn rescale_ct3_meta(eng: &CkksEngine<'_>, x: &CtMeta, k_drop: usize) -> CtMeta {
    let lvl = x.level;
    assert!(k_drop >= 1 && lvl > k_drop, "cannot drop {k_drop} limbs from level {lvl}");
    let q_div: f64 = (lvl - k_drop..lvl).map(|j| eng.ring.pr[j].p as f64).product();
    let c_round = if k_drop == 1 { 0.5 } else { 0.5 * (1.0 + k_drop as f64) };
    let mf = eng.ring.mul_factor();
    let round_coeff_err = c_round * (1.0 + mf + mf * mf);
    let sc = x.s_can_bound;
    let round_slot_err = c_round * (eng.ring.n as f64) * eng.enc.phi_inf_norm() * (1.0 + sc + sc * sc);
    let slot_err = x.slot_err_bound / q_div + round_slot_err;
    let coeff_err = (x.err_bound / q_div + round_coeff_err).min(eng.enc.phi_inv_inf_norm() * slot_err);
    CtMeta {
        k: x.k,
        level: lvl - k_drop,
        seq_len: x.seq_len,
        scale: x.scale / q_div,
        slot_msg_bound: x.slot_msg_bound,
        slot_err_bound: slot_err,
        err_bound: coeff_err,
        s_can_bound: x.s_can_bound,
    }
}

/// Componentwise `k_drop`-limb RNS rescale on a 3-component ciphertext `(d_0, d_1, d_2)` (`0` key switches!).
pub fn rescale_ct3_limbs(eng: &CkksEngine<'_>, x: &CkksChannelCt3, k_drop: usize) -> CkksChannelCt3 {
    let lvl = x.level();
    assert!(k_drop >= 1 && lvl > k_drop, "cannot drop {k_drop} limbs from level {lvl}");
    let drop_idx: Vec<usize> = (lvl - k_drop..lvl).collect();
    let sh = Shape::RVec(x.k);
    let d0 = eng.ring.mod_down(x.d0.clone(), sh, 1, &drop_idx);
    let d1 = eng.ring.mod_down(x.d1.clone(), sh, 1, &drop_idx);
    let d2 = eng.ring.mod_down(x.d2.clone(), sh, 1, &drop_idx);
    let meta = rescale_ct3_meta(eng, &x.meta, k_drop);
    CkksChannelCt3 { k: x.k, d0, d1, d2, meta }
}

/// Exact big-integer RNS CRT scale-grafted metadata helper for `matmul_plain_ct{2,3}_grafted`.
fn plain_gemm_meta_exact(
    eng: &CkksEngine<'_>,
    x: &CtMeta,
    l1: u64,
    n_out: usize,
    w_quant: f64,
    rescale_spec: Option<(usize, f64)>,
) -> (Option<ExactRnsScaleGraft>, CtMeta) {
    assert!(w_quant.is_finite() && w_quant > 0.0);
    let lvl = x.level;
    let l1_f = l1.max(1) as f64;
    let out_slot_msg = x.slot_msg_bound * (l1_f / w_quant);
    if let Some((k_drop, target_scale)) = rescale_spec {
        assert!(k_drop >= 1 && lvl > k_drop, "plain_gemm_meta_exact needs lvl > {k_drop}");
        let graft = ExactRnsScaleGraft::compute(eng.ring, lvl, k_drop, x.scale, w_quant, target_scale);
        let sf = graft.s_f64;
        let raw_slot_err = x.slot_err_bound * l1_f * sf;
        let raw = CtMeta {
            k: n_out,
            level: lvl,
            seq_len: x.seq_len,
            scale: x.scale * sf * w_quant,
            slot_msg_bound: out_slot_msg,
            slot_err_bound: raw_slot_err,
            err_bound: (x.err_bound * l1_f * sf).min(eng.enc.phi_inv_inf_norm() * raw_slot_err),
            s_can_bound: x.s_can_bound,
        };
        (Some(graft), raw)
    } else {
        let out_slot_err = x.slot_err_bound * l1_f;
        let out = CtMeta {
            k: n_out,
            level: lvl,
            seq_len: x.seq_len,
            scale: x.scale * w_quant,
            slot_msg_bound: out_slot_msg,
            slot_err_bound: out_slot_err,
            err_bound: (x.err_bound * l1_f).min(eng.enc.phi_inv_inf_norm() * out_slot_err),
            s_can_bound: x.s_can_bound,
        };
        (None, out)
    }
}

/// Apply an exact 512-bit RNS CRT scale graft (`w_quant = 1.0`) to a 2-component ciphertext and
/// rescale `k_drop` limbs without `i64` truncation.
fn graft_ct2_and_rescale_exact(
    eng: &CkksEngine<'_>,
    x: &CkksChannelCt,
    k_drop: usize,
    target_scale: f64,
) -> CkksChannelCt {
    let lvl = x.level();
    let graft = ExactRnsScaleGraft::compute(eng.ring, lvl, k_drop, x.scale, 1.0, target_scale);
    let sf = graft.s_f64;
    let mut b = x.ct.b.clone();
    let mut a = x.ct.a.clone();
    for j in 0..lvl {
        let pr = &eng.ring.pr[j];
        let sm = graft.rns_mont[j];
        for part in [&mut b[j], &mut a[j]] {
            par_chunks_mut(part, 1 << 14, |_, ch| {
                for val in ch {
                    *val = pr.ctx().mul(*val, sm);
                }
            });
        }
    }
    let mut m = x.meta();
    m.scale *= sf;
    m.slot_err_bound *= sf;
    m.err_bound = (m.err_bound * sf).min(eng.enc.phi_inv_inf_norm() * m.slot_err_bound);
    let grafted = CkksChannelCt::with_meta(RVecCt { k: x.ct.k, b, a, seed_a: None }, m);
    eng.rescale_limbs(&grafted, k_drop)
}

/// Plaintext `int8` matrix projection `Y = X W` on a 2-component ciphertext using exact 512-bit
/// RNS CRT scale grafting (`0` key switches, overflow-free for arbitrary `k_drop >= 2`).
pub fn matmul_plain_ct2_grafted_exact(
    eng: &CkksEngine<'_>,
    x: &CkksChannelCt,
    w_i8: &[i8],
    n_out: usize,
    w_quant: f64,
    rescale_spec: Option<(usize, f64)>,
) -> CkksChannelCt {
    eng.check_modulus_budget(x).expect("matmul_plain_ct2_grafted_exact input overflowed Q_lvl / 2");
    let (k, rl, lvl) = (x.ct.k, eng.ring.rlen(), x.level());
    assert_eq!(w_i8.len(), k * n_out);
    let l1 = max_col_l1(w_i8, k, n_out);
    let (graft, raw_meta) = plain_gemm_meta_exact(eng, &x.meta(), l1, n_out, w_quant, rescale_spec);
    let gemm_part = |part: &[Vec<u64>]| -> Vec<Vec<u64>> {
        par_map(lvl, |j| {
            let pr = &eng.ring.pr[j];
            coeff_gemm_residues(pr.ctx(), pr.p, &part[j], k, rl, w_i8, n_out)
        })
    };
    let mut b = gemm_part(&x.ct.b);
    let mut a = gemm_part(&x.ct.a);
    if let (Some((k_drop, _)), Some(g)) = (rescale_spec, graft) {
        for j in 0..lvl {
            let pr = &eng.ring.pr[j];
            let sm = g.rns_mont[j];
            for part in [&mut b[j], &mut a[j]] {
                par_chunks_mut(part, 1 << 14, |_, ch| {
                    for v in ch {
                        *v = pr.ctx().mul(*v, sm);
                    }
                });
            }
        }
        let raw = CkksChannelCt::with_meta(RVecCt { k: n_out, b, a, seed_a: None }, raw_meta);
        eng.rescale_limbs(&raw, k_drop)
    } else {
        let out = CkksChannelCt::with_meta(RVecCt { k: n_out, b, a, seed_a: None }, raw_meta);
        eng.check_modulus_budget(&out).expect("unrescaled matmul_plain_ct2 overflowed Q_lvl / 2");
        out
    }
}

/// Plaintext `int8` matrix projection `Y = X W` directly on a 3-component `(d_0, d_1, d_2)`
/// ciphertext with optional exact 512-bit RNS CRT scale-grafted `k_drop`-limb rescale (`0` key switches!).
///
/// When `n_out < x.k` (e.g. `BilinearGLU` `W_down: d_ff -> d_model`, `d_ff = 2 * d_model` or
/// `4 * d_model`), running `W_down` on `c = 3` BEFORE relinearizing slashes key switches by `d_ff / d_model`!
pub fn matmul_plain_ct3_grafted(
    eng: &CkksEngine<'_>,
    x: &CkksChannelCt3,
    w_i8: &[i8],
    n_out: usize,
    w_quant: f64,
    rescale_spec: Option<(usize, f64)>,
) -> CkksChannelCt3 {
    let (k, rl, lvl) = (x.k, eng.ring.rlen(), x.level());
    assert_eq!(w_i8.len(), k * n_out);
    let l1 = max_col_l1(w_i8, k, n_out);
    let (graft, raw_meta) = plain_gemm_meta_exact(eng, &x.meta, l1, n_out, w_quant, rescale_spec);
    let gemm_part = |part: &[Vec<u64>]| -> Vec<Vec<u64>> {
        par_map(lvl, |j| {
            let pr = &eng.ring.pr[j];
            coeff_gemm_residues(pr.ctx(), pr.p, &part[j], k, rl, w_i8, n_out)
        })
    };
    let mut d0 = gemm_part(&x.d0);
    let mut d1 = gemm_part(&x.d1);
    let mut d2 = gemm_part(&x.d2);
    if let (Some((k_drop, _)), Some(g)) = (rescale_spec, graft) {
        for j in 0..lvl {
            let pr = &eng.ring.pr[j];
            let sm = g.rns_mont[j];
            for part in [&mut d0[j], &mut d1[j], &mut d2[j]] {
                par_chunks_mut(part, 1 << 14, |_, ch| {
                    for v in ch {
                        *v = pr.ctx().mul(*v, sm);
                    }
                });
            }
        }
        let raw = CkksChannelCt3 { k: n_out, d0, d1, d2, meta: raw_meta };
        rescale_ct3_limbs(eng, &raw, k_drop)
    } else {
        CkksChannelCt3 { k: n_out, d0, d1, d2, meta: raw_meta }
    }
}

/// Add a 2-component ciphertext into a 3-component ciphertext (`d_2` unchanged, `0` key switches).
pub fn add_ct2_into_ct3(eng: &CkksEngine<'_>, x3: &CkksChannelCt3, x2: &CkksChannelCt) -> CkksChannelCt3 {
    assert_eq!(x3.k, x2.ct.k);
    let lvl = x3.level().min(x2.level());
    let len = x3.k * eng.ring.rlen();
    let add_vec = |a: &[Vec<u64>], b: &[Vec<u64>]| -> Vec<Vec<u64>> {
        par_map(lvl, |j| {
            let p = eng.ring.pr[j].p;
            let mut out = vec![0u64; len];
            for i in 0..len {
                let s = a[j][i] + b[j][i];
                out[i] = if s >= p { s - p } else { s };
            }
            out
        })
    };
    let mut meta = x3.meta;
    meta.level = lvl;
    meta.slot_msg_bound += x2.slot_msg_bound;
    meta.slot_err_bound += x2.slot_err_bound;
    meta.err_bound += x2.err_bound;
    CkksChannelCt3 {
        k: x3.k,
        d0: add_vec(&x3.d0, &x2.ct.b),
        d1: add_vec(&x3.d1, &x2.ct.a),
        d2: x3.d2[..lvl].to_vec(),
        meta,
    }
}

/// Execute ONE cut-point relinearization on a 3-component ciphertext `(d_0, d_1, d_2) -> (b, a)`,
/// returning `(ct2, relin_channels, relin_active_limbs)`.
pub fn relinearize_ct3(
    eng: &CkksEngine<'_>,
    x: &CkksChannelCt3,
    keys: &CkksServerKeys,
) -> (CkksChannelCt, usize, usize) {
    let lvl = x.level();
    let sh = Shape::RVec(x.k);
    let digits = eng.ring.mod_up(&x.d2, sh, &keys.layout);
    let mut acc = eng.ring.zero_qp(sh, lvl, keys.layout.specials.len());
    eng.ring.ks_acc_rkey(&digits, sh, (1, 0), |_| Some(&keys.relin), &mut acc);
    let [u0, u1] = acc;
    let ks0 = eng.ring.mod_down(u0, sh, 1, &keys.layout.specials);
    let ks1 = eng.ring.mod_down(u1, sh, 1, &keys.layout.specials);
    let mut b = x.d0.clone();
    let mut a = x.d1.clone();
    for j in 0..lvl {
        let pr = &eng.ring.pr[j];
        par_chunks_mut(&mut b[j], 1 << 14, |cidx, ch| {
            let off = cidx << 14;
            for (t, dst) in ch.iter_mut().enumerate() {
                let s0 = *dst + ks0[j][off + t];
                *dst = if s0 >= pr.p { s0 - pr.p } else { s0 };
            }
        });
        par_chunks_mut(&mut a[j], 1 << 14, |cidx, ch| {
            let off = cidx << 14;
            for (t, dst) in ch.iter_mut().enumerate() {
                let s1 = *dst + ks1[j][off + t];
                *dst = if s1 >= pr.p { s1 - pr.p } else { s1 };
            }
        });
    }
    let ks_coeff_err = 2f64.powf(eng.ring.ks_bound(&keys.relin, lvl, 1, 1));
    let ks_slot_err = switch_slot_error(eng.ring, &keys.relin, eng.enc.phi_inf_norm(), x.meta.s_can_bound, lvl);
    let mut meta = x.meta;
    meta.slot_err_bound += ks_slot_err;
    meta.err_bound = (meta.err_bound + ks_coeff_err).min(eng.enc.phi_inv_inf_norm() * meta.slot_err_bound);
    let ct = CkksChannelCt::with_meta(RVecCt { k: x.k, b, a, seed_a: None }, meta);
    (ct, x.k, x.k * lvl)
}

/// Evaluate one `BilinearGLU` block `h + W_down ((W_gate h) ⊙ (W_up h))` with **Eager**
/// relinearization (`d_ff` key switches at shallow level `lvl_in`).
pub fn eval_bilinear_glu_eager(
    eng: &CkksEngine<'_>,
    keys: &CkksServerKeys,
    x: &CkksChannelCt,
    w: &GatedFfnWeights,
    k_drop: usize,
) -> Result<(CkksChannelCt, EvalRelinMetrics), String> {
    let t0 = Instant::now();
    let lvl_in = x.level();
    let target_scale = x.scale;
    let mut u = eng.matmul_plain_grafted(x, &w.w1_i8, w.d_ff, w.w_quant, None);
    if let Some(b1) = &w.b1 {
        u = eng.add_bias_plain(&u, b1);
    }
    let mut v = eng.matmul_plain_grafted(x, &w.w2_i8, w.d_ff, w.w_quant, None);
    if let Some(b2) = &w.b2 {
        v = eng.add_bias_plain(&v, b2);
    }
    let g = eng.bilinear_gate_limbs(&u, &v, keys, k_drop);
    let mut p = matmul_plain_ct2_grafted_exact(eng, &g, &w.w_out_i8, w.d_model, w.w_quant, Some((k_drop, target_scale)));
    if let Some(bo) = &w.b_out {
        p = eng.add_bias_plain(&p, bo);
    }
    let x_aligned = eng.drop_level_to(x, p.level());
    let out = eng.try_add_channels(&p, &x_aligned)?;
    Ok((
        out,
        EvalRelinMetrics {
            relin_channels: w.d_ff,
            relin_active_limbs: w.d_ff * lvl_in,
            wall_ms: t0.elapsed().as_secs_f64() * 1e3,
        },
    ))
}

/// Evaluate one `BilinearGLU` block `h + W_down ((W_gate h) ⊙ (W_up h))` under **Argand $s$-$t$
/// Min-Cut Deferred Relinearization**:
/// keeps `(W_gate h) ⊗ (W_up h)` in 3-component `(d_0, d_1, d_2)` form through the first rescale AND
/// the `W_down` (`d_ff -> d_model`) linear projection, then executes ONE shared relinearization on
/// ONLY `d_model` channels at deeper level `lvl_in - k_drop` (when `lvl_in - k_drop >= 2`, honoring
/// Argand's final-level precision guard)!
pub fn eval_bilinear_glu_argand(
    eng: &CkksEngine<'_>,
    keys: &CkksServerKeys,
    x: &CkksChannelCt,
    w: &GatedFfnWeights,
    k_drop: usize,
) -> Result<(CkksChannelCt, EvalRelinMetrics), String> {
    let t0 = Instant::now();
    let target_scale = x.scale;
    let mut u = eng.matmul_plain_grafted(x, &w.w1_i8, w.d_ff, w.w_quant, None);
    if let Some(b1) = &w.b1 {
        u = eng.add_bias_plain(&u, b1);
    }
    let mut v = eng.matmul_plain_grafted(x, &w.w2_i8, w.d_ff, w.w_quant, None);
    if let Some(b2) = &w.b2 {
        v = eng.add_bias_plain(&v, b2);
    }
    // 1. Unrelinearized 3-component tensor product + componentwise rescale (lvl_in -> lvl_in - k_drop).
    let g3_raw = tensor_ct3(eng, &u, &v);
    let g3 = rescale_ct3_limbs(eng, &g3_raw, k_drop);
    // 2. Defer relinearization across `W_down` (`d_ff -> d_model`) on `c = 3`!
    //    If `g3.level() - k_drop >= 2`, we can even rescale before relin (honoring Argand's guard
    //    `active_limbs >= 2`); otherwise relinearize at `g3.level()` immediately after `W_down`!
    let (mut p, relin_ch, relin_limbs) = if g3.level() > k_drop + 1 {
        let p3 = matmul_plain_ct3_grafted(eng, &g3, &w.w_out_i8, w.d_model, w.w_quant, Some((k_drop, target_scale)));
        relinearize_ct3(eng, &p3, keys)
    } else {
        // Guarded: project W_down in c=3, relinearize at `g3.level() >= 2`, then apply exact U512 RNS scale graft + rescale!
        let p3_unscaled = matmul_plain_ct3_grafted(eng, &g3, &w.w_out_i8, w.d_model, w.w_quant, None);
        let (p2_unscaled, r_ch, r_limbs) = relinearize_ct3(eng, &p3_unscaled, keys);
        (graft_ct2_and_rescale_exact(eng, &p2_unscaled, k_drop, target_scale), r_ch, r_limbs)
    };
    if let Some(bo) = &w.b_out {
        p = eng.add_bias_plain(&p, bo);
    }
    let x_aligned = eng.drop_level_to(x, p.level());
    let out = eng.try_add_channels(&p, &x_aligned)?;
    Ok((
        out,
        EvalRelinMetrics {
            relin_channels: relin_ch,
            relin_active_limbs: relin_limbs,
            wall_ms: t0.elapsed().as_secs_f64() * 1e3,
        },
    ))
}

/// Evaluate `BPMaxP4` weighted degree-4 combination `sum_{b=0}^{k-1} w_b * (x_b^2 + 1)^2` on `k`
/// channels: Eager (`2 k` relinearizations) vs Argand Min-Cut (`k + 1` relinearizations, merging all
/// `k` outer squarings in `c = 3` through the weighted sum + rescale into ONE shared relin!).
pub fn eval_bpmax_p4_compare(
    eng: &CkksEngine<'_>,
    keys: &CkksServerKeys,
    x: &CkksChannelCt,
    weights_i8: &[i8],
    k_drop: usize,
) -> Result<(CkksChannelCt, EvalRelinMetrics, CkksChannelCt, EvalRelinMetrics), String> {
    let k = x.ct.k;
    assert_eq!(weights_i8.len(), k);
    let ones = vec![1.0f64; k];

    // --- Eager baseline: relinearize all k channels after inner square AND all k channels after outer square ---
    let t_eager = Instant::now();
    let lvl0 = x.level();
    let x2_e = eng.bilinear_gate_limbs(x, x, keys, k_drop);
    let x2_e_p1 = eng.add_bias_plain(&x2_e, &ones);
    let lvl1 = x2_e_p1.level();
    let x4_e = eng.bilinear_gate_limbs(&x2_e_p1, &x2_e_p1, keys, k_drop);
    let out_eager = eng.matmul_plain_grafted(&x4_e, weights_i8, 1, 1.0, None);
    let m_eager = EvalRelinMetrics {
        relin_channels: 2 * k,
        relin_active_limbs: k * lvl0 + k * lvl1,
        wall_ms: t_eager.elapsed().as_secs_f64() * 1e3,
    };

    // --- Argand min-cut: inner square must relinearize (feeds outer square), outer square stays in c=3
    //     through weighted linear merge `k -> 1` and rescale, then ONE shared relinearization! ---
    let t_argand = Instant::now();
    let x2_a = eng.bilinear_gate_limbs(x, x, keys, k_drop);
    let x2_a_p1 = eng.add_bias_plain(&x2_a, &ones);
    let x4_a3 = tensor_ct3(eng, &x2_a_p1, &x2_a_p1);
    let merged3 = matmul_plain_ct3_grafted(eng, &x4_a3, weights_i8, 1, 1.0, None);
    let (out_argand, r_ch, r_limbs) = if merged3.level() > k_drop + 1 {
        let rs3 = rescale_ct3_limbs(eng, &merged3, k_drop);
        relinearize_ct3(eng, &rs3, keys)
    } else {
        let (rel2, rc, rl) = relinearize_ct3(eng, &merged3, keys);
        (eng.rescale_limbs(&rel2, k_drop), rc, rl)
    };
    let m_argand = EvalRelinMetrics {
        relin_channels: k + r_ch,
        relin_active_limbs: k * lvl0 + r_limbs,
        wall_ms: t_argand.elapsed().as_secs_f64() * 1e3,
    };
    Ok((out_eager, m_eager, out_argand, m_argand))
}

/// Evaluate a full `ChunkedPowerRetentionP2` block (`(Q K^T) V W_O`) comparing **Eager**
/// (relinearizing every `Q_c ⊙ K_c` and `S_tau ⊙ V_c` before `W_O`, or hoisting scores + eager `V`
/// before `W_O`) against **Argand Min-Cut** (deferring relinearization across `sum_c`, `sum_tau`,
/// AND `W_O: d_head -> d_model`!).
pub fn eval_power_retention_p2_compare(
    eng: &CkksEngine<'_>,
    keys: &CkksServerKeys,
    x: &CkksChannelCt,
    w: &CausalAttnWeights,
    k_drop: usize,
) -> Result<(CkksChannelCt, EvalRelinMetrics, CkksChannelCt, EvalRelinMetrics), String> {
    let target_scale = x.scale;
    let w_o_eff_quant = w.w_quant * (w.d_head as f64).sqrt();
    let q = eng.matmul_plain_grafted(x, &w.w_q_i8, w.d_head, w.w_quant, None);
    let k = eng.matmul_plain_grafted(x, &w.w_k_i8, w.d_head, w.w_quant, None);
    let v = eng.matmul_plain_grafted(x, &w.w_v_i8, w.d_head, w.w_quant, None);
    let lvl0 = q.level();

    // --- Eager: relinearize all `d_head` channels of `Q ⊙ K_tau`, sum to 1 score; relinearize
    //     all `d_head` channels of `S_tau ⊙ V_tau` for each tau, sum, then apply `W_O`! ---
    let t_eager = Instant::now();
    let mut scores_e = Vec::with_capacity(w.window);
    let ones_h = vec![1i8; w.d_head];
    let mut eager_relins = 0usize;
    let mut eager_limbs = 0usize;
    for tau in 0..w.window {
        let k_tau = eng.shift_causal_zero_level(&k, tau, keys);
        let prod = eng.bilinear_gate_limbs(&q, &k_tau, keys, k_drop);
        eager_relins += w.d_head;
        eager_limbs += w.d_head * lvl0;
        scores_e.push(eng.matmul_plain_grafted(&prod, &ones_h, 1, 1.0, None));
    }
    let lvl_s = scores_e[0].level();
    let v_drop = eng.drop_level_to(&v, lvl_s);
    let mut ctx_e: Option<CkksChannelCt> = None;
    for tau in 0..w.window {
        let v_tau = eng.shift_causal_zero_level(&v_drop, tau, keys);
        // Broadcast single score channel across `d_head` channels.
        let s_broad = broadcast_single_channel(&scores_e[tau], w.d_head);
        let sv = eng.bilinear_gate_limbs(&s_broad, &v_tau, keys, k_drop);
        eager_relins += w.d_head;
        eager_limbs += w.d_head * lvl_s;
        ctx_e = Some(match ctx_e {
            None => sv,
            Some(acc) => eng.try_add_channels(&acc, &sv)?,
        });
    }
    let attn_e = matmul_plain_ct2_grafted_exact(
        eng,
        ctx_e.as_ref().unwrap(),
        &w.w_o_i8,
        w.d_model,
        w_o_eff_quant,
        Some((k_drop, target_scale)),
    );
    let x_al_e = eng.drop_level_to(x, attn_e.level());
    let out_eager = eng.try_add_channels(&attn_e, &x_al_e)?;
    let m_eager = EvalRelinMetrics {
        relin_channels: eager_relins,
        relin_active_limbs: eager_limbs,
        wall_ms: t_eager.elapsed().as_secs_f64() * 1e3,
    };

    // --- Argand min-cut: defer relin across `sum_c Q_c ⊗ K_c` (1 relin per tau instead of `d_head`),
    //     and defer relin across `sum_tau S_tau ⊗ V_tau` AND `W_O` (`d_model` relins at deeper level
    //     instead of `window * d_head` at shallow level)! ---
    let t_argand = Instant::now();
    let mut scores_a = Vec::with_capacity(w.window);
    let mut argand_relins = 0usize;
    let mut argand_limbs = 0usize;
    for tau in 0..w.window {
        let k_tau = eng.shift_causal_zero_level(&k, tau, keys);
        let prod3 = tensor_ct3(eng, &q, &k_tau);
        let sum3 = matmul_plain_ct3_grafted(eng, &prod3, &ones_h, 1, 1.0, None);
        let rs3 = rescale_ct3_limbs(eng, &sum3, k_drop);
        let (sc, rc, rl) = relinearize_ct3(eng, &rs3, keys);
        argand_relins += rc;
        argand_limbs += rl;
        scores_a.push(sc);
    }
    let v_drop_a = eng.drop_level_to(&v, scores_a[0].level());
    let mut ctx3_acc: Option<CkksChannelCt3> = None;
    for tau in 0..w.window {
        let v_tau = eng.shift_causal_zero_level(&v_drop_a, tau, keys);
        let s_broad = broadcast_single_channel(&scores_a[tau], w.d_head);
        let sv3 = tensor_ct3(eng, &s_broad, &v_tau);
        ctx3_acc = Some(match ctx3_acc {
            None => sv3,
            Some(acc) => add_ct3(eng, &acc, &sv3),
        });
    }
    let ctx3_rs = rescale_ct3_limbs(eng, ctx3_acc.as_ref().unwrap(), k_drop);
    let (attn_a, rc_o, rl_o) = if ctx3_rs.level() > k_drop + 1 {
        let out3 = matmul_plain_ct3_grafted(eng, &ctx3_rs, &w.w_o_i8, w.d_model, w_o_eff_quant, Some((k_drop, target_scale)));
        relinearize_ct3(eng, &out3, keys)
    } else {
        let out3 = matmul_plain_ct3_grafted(eng, &ctx3_rs, &w.w_o_i8, w.d_model, w_o_eff_quant, None);
        let (out2, rc, rl) = relinearize_ct3(eng, &out3, keys);
        (graft_ct2_and_rescale_exact(eng, &out2, k_drop, target_scale), rc, rl)
    };
    argand_relins += rc_o;
    argand_limbs += rl_o;
    let x_al_a = eng.drop_level_to(x, attn_a.level());
    let out_argand = eng.try_add_channels(&attn_a, &x_al_a)?;
    let m_argand = EvalRelinMetrics {
        relin_channels: argand_relins,
        relin_active_limbs: argand_limbs,
        wall_ms: t_argand.elapsed().as_secs_f64() * 1e3,
    };
    Ok((out_eager, m_eager, out_argand, m_argand))
}

fn broadcast_single_channel(s: &CkksChannelCt, k: usize) -> CkksChannelCt {
    assert_eq!(s.ct.k, 1);
    let lvl = s.level();
    let b: Vec<Vec<u64>> = (0..lvl)
        .map(|j| {
            let mut v = Vec::with_capacity(k * s.ct.b[j].len());
            for _ in 0..k {
                v.extend_from_slice(&s.ct.b[j]);
            }
            v
        })
        .collect();
    let a: Vec<Vec<u64>> = (0..lvl)
        .map(|j| {
            let mut v = Vec::with_capacity(k * s.ct.a[j].len());
            for _ in 0..k {
                v.extend_from_slice(&s.ct.a[j]);
            }
            v
        })
        .collect();
    let mut m = s.meta();
    m.k = k;
    CkksChannelCt::with_meta(RVecCt { k, b, a, seed_a: None }, m)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::c127_ctct_lora::Chain;
    use crate::c127_glu_leapfrog::BilinearGlu;
    use crate::single_server_fhe::{SingleServerProfile};
    use crate::xof::SeedSource;

    fn pseudo_vec(n: usize, p: u64, seed: u64) -> Vec<u64> {
        let mut s = seed;
        (0..n)
            .map(|_| {
                s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                s % p
            })
            .collect()
    }

    #[test]
    fn celeritas_30bit_and_54bit_ntt_bit_exact_across_all_modes_and_shader_parity() {
        // 1. 30-bit RNS C127 ring (`n = 16, 256, 1024`) across all 3 Celeritas modes + SPIR-V shader parity!
        for n in [16usize, 256, 1024] {
            let chain = Chain::rns30(n, 3, 1);
            let ring = C127Ring::with_chain(n, &chain);
            let tab32 = celeritas_tables32(&ring);
            assert_eq!(tab32.len(), ring.pr.len() * celeritas_table_block32(n));
            for j in 0..ring.pr.len() {
                let pr = &ring.pr[j];
                let p = pr.p;
                let input64 = pseudo_vec(n, p, 0xCE1E_0000 + (n as u64) * 17 + j as u64);
                let input32: Vec<u32> = input64.iter().map(|&v| v as u32).collect();

                let mut ref_fwd = input64.clone();
                pr.fntt.forward(&mut ref_fwd);
                let mut ref_inv = ref_fwd.clone();
                pr.fntt.inverse(&mut ref_inv);
                assert_eq!(ref_inv, input64, "FastNtt roundtrip sanity");

                for mode in [
                    CeleritasMode::CompressedShoup50,
                    CeleritasMode::ParityFactored75,
                    CeleritasMode::Radix4Stepped87,
                ] {
                    // 30-bit u32 Celeritas NTT
                    let c32 = CeleritasNtt32::for_ring_prime(&ring, j, mode);
                    let mut got_fwd32 = input32.clone();
                    c32.forward(&mut got_fwd32);
                    for i in 0..n {
                        assert_eq!(got_fwd32[i] as u64, ref_fwd[i], "30-bit fwd mismatch n={n} j={j} mode={mode:?} i={i}");
                    }
                    let mut got_inv32 = got_fwd32.clone();
                    c32.inverse(&mut got_inv32);
                    assert_eq!(got_inv32, input32, "30-bit inv mismatch n={n} j={j} mode={mode:?}");

                    // Horizontally fused batch (`S = 8` lines sharing one twiddle reconstruction!)
                    let batch = 8usize;
                    let mut fused = vec![0u32; n * batch];
                    for b in 0..batch {
                        let line = pseudo_vec(n, p, 0xF05E + (b as u64) * 31 + j as u64);
                        for i in 0..n {
                            fused[i * batch + b] = line[i] as u32;
                        }
                    }
                    c32.forward_fused_batch(&mut fused, batch);
                    for b in 0..batch {
                        let mut line_ref = pseudo_vec(n, p, 0xF05E + (b as u64) * 31 + j as u64);
                        pr.fntt.forward(&mut line_ref);
                        for i in 0..n {
                            assert_eq!(fused[i * batch + b] as u64, line_ref[i]);
                        }
                    }

                    // 64-bit Celeritas NTT on same 30-bit prime
                    let c64 = CeleritasNtt64::for_ring_prime(&ring, j, mode);
                    let mut got_fwd64 = input64.clone();
                    c64.forward(&mut got_fwd64);
                    assert_eq!(got_fwd64, ref_fwd);
                    c64.inverse(&mut got_fwd64);
                    assert_eq!(got_fwd64, input64);

                    // Verify traffic reduction thresholds (>= 50%, >= 74%, >= 85% at n = 1024).
                    let rep = c32.traffic_report();
                    if n == 1024 {
                        match mode {
                            CeleritasMode::CompressedShoup50 => assert!(rep.table_reduction_pct >= 50.0),
                            CeleritasMode::ParityFactored75 => assert!(rep.table_reduction_pct >= 74.5),
                            CeleritasMode::Radix4Stepped87 => assert!(rep.table_reduction_pct >= 86.5),
                        }
                    }
                }

                // CPU/shader parity: emulate `shaders/fhe/celeritas_ntt32.comp` against `FastNtt`!
                let mut sh_fwd = input32.clone();
                celeritas_ntt32_shader_emulate(&mut sh_fwd, &tab32, j, n, false);
                for i in 0..n {
                    assert_eq!(sh_fwd[i] as u64, ref_fwd[i], "shader fwd parity mismatch n={n} j={j} i={i}");
                }
                let mut sh_inv = sh_fwd.clone();
                celeritas_ntt32_shader_emulate(&mut sh_inv, &tab32, j, n, true);
                assert_eq!(sh_inv, input32, "shader inv parity mismatch n={n} j={j}");
            }
        }

        // 2. Deployed 54-bit/60-bit RNS primes (`Chain::deployed()`, `n = 512`):
        let ring64 = C127Ring::with_chain(512, &Chain::deployed());
        for j in 0..ring64.pr.len() {
            let pr = &ring64.pr[j];
            let inp = pseudo_vec(512, pr.p, 0x54B1_0000 + j as u64);
            let mut ref_fwd = inp.clone();
            pr.fntt.forward(&mut ref_fwd);
            for mode in [
                CeleritasMode::CompressedShoup50,
                CeleritasMode::ParityFactored75,
                CeleritasMode::Radix4Stepped87,
            ] {
                let c64 = CeleritasNtt64::for_ring_prime(&ring64, j, mode);
                let mut got = inp.clone();
                c64.forward(&mut got);
                assert_eq!(got, ref_fwd, "54-bit Celeritas fwd mismatch j={j} mode={mode:?}");
                c64.inverse(&mut got);
                assert_eq!(got, inp, "54-bit Celeritas inv mismatch j={j} mode={mode:?}");
            }
        }
        // SPIR-V magic word check (0x07230203 little-endian) on compiled `celeritas_ntt32.spv`.
        #[cfg(feature = "gpu")]
        {
            assert!(SPV_CELERITAS_NTT32.len() >= 20 && SPV_CELERITAS_NTT32.len() % 4 == 0);
            assert_eq!(u32::from_le_bytes(SPV_CELERITAS_NTT32[0..4].try_into().unwrap()), 0x0723_0203);
        }
    }

    #[test]
    fn argand_mincut_planner_cuts_relins_across_bilinear_glu_power_retention_bpmax_and_algebraic3() {
        let timings = LevelTimings::c127_default(10);

        // 1. BilinearGLU (`d_model = 8, d_ff = 16`): eager = 16 relins -> min-cut = 8 relins (2.0x fewer!)
        let glu_dag = AlgebraicDag::bilinear_glu(8, 16, 1);
        let glu_plan = argand_mincut_relinearize(&glu_dag, &timings, 9, 1.25);
        verify_bounded_degree(&glu_dag, &glu_plan, 9).unwrap();
        assert_eq!(glu_plan.eager_relin_channels, 16);
        assert_eq!(glu_plan.mincut_relin_channels, 8);
        assert!(glu_plan.relin_reduction_ratio() >= 2.0 - 1e-9);

        // 2. ChunkedPowerRetentionP2 (`d_model = 4, d_head = 8, window = 4`):
        //    Eager = 4*8 + 4*8 = 64 -> Min-cut = 4 (scores) + 4 (W_O outs) = 8 (8.0x fewer!!)
        let pr_dag = AlgebraicDag::chunked_power_retention_p2(4, 8, 4, 1);
        let pr_plan = argand_mincut_relinearize(&pr_dag, &timings, 9, 1.25);
        verify_bounded_degree(&pr_dag, &pr_plan, 9).unwrap();
        assert_eq!(pr_plan.eager_relin_channels, 64);
        assert_eq!(pr_plan.mincut_relin_channels, 8);

        // 3. BPMaxP4 (`branches = 8`): eager = 16 -> min-cut = 9 (8 inner + 1 merged outer = 1.78x fewer!)
        let bp_dag = AlgebraicDag::bpmax_p4(8, 1);
        let bp_plan = argand_mincut_relinearize(&bp_dag, &timings, 9, 1.25);
        verify_bounded_degree(&bp_dag, &bp_plan, 9).unwrap();
        assert_eq!(bp_plan.eager_relin_channels, 16);
        assert_eq!(bp_plan.mincut_relin_channels, 9);

        // 4. Composed Algebraic3 block (`PowerRetentionP2 + BPMaxP4 + BilinearGLU`):
        let a3_dag = AlgebraicDag::algebraic3_block(8, 8, 4, 4, 16, 1);
        let a3_plan = argand_mincut_relinearize(&a3_dag, &timings, 9, 1.25);
        verify_bounded_degree(&a3_dag, &a3_plan, 9).unwrap();
        assert!(
            a3_plan.relin_reduction_ratio() >= 2.0,
            "Algebraic3 relin ratio {:.2}x < 2.0x (eager={}, mincut={})",
            a3_plan.relin_reduction_ratio(),
            a3_plan.eager_relin_channels,
            a3_plan.mincut_relin_channels
        );

        // 5. Argand §4.3 Linear-dependence shared relinearization:
        //    4 products W, X, Y, Z combine into 3 demands U1 = W + X + Y, U2 = W + X + Z,
        //    U3 = Y - Z = U1 - U2: min-cut merges 4 -> 3 at {U1, U2, U3}, then linear-dependence
        //    elimination detects U3 = U1 - U2 and reconstructs Relin(U3) = Relin(U1) - Relin(U2),
        //    cutting 4 -> 3 -> 2 relinearizations!
        let mut ld = AlgebraicDag::new();
        let a = ld.add_node(AlgebraicOp::Input { name: "a".into() }, 0, 1, 1);
        let b = ld.add_node(AlgebraicOp::Input { name: "b".into() }, 0, 1, 1);
        let c = ld.add_node(AlgebraicOp::Input { name: "c".into() }, 0, 1, 1);
        let d = ld.add_node(AlgebraicOp::Input { name: "d".into() }, 0, 1, 1);
        let w = ld.add_node(AlgebraicOp::Square(a), 0, 1, 2);
        let x = ld.add_node(AlgebraicOp::Square(b), 0, 1, 2);
        let y = ld.add_node(AlgebraicOp::Square(c), 0, 1, 2);
        let z = ld.add_node(AlgebraicOp::Square(d), 0, 1, 2);
        let u1 = ld.add_node(AlgebraicOp::PlainLinComb(vec![(1, w), (1, x), (1, y)]), 0, 1, 2);
        let u2 = ld.add_node(AlgebraicOp::PlainLinComb(vec![(1, w), (1, x), (1, z)]), 0, 1, 2);
        let u3 = ld.add_node(AlgebraicOp::PlainLinComb(vec![(1, y), (-1, z)]), 0, 1, 2);
        // Each U_i feeds a downstream squaring (`V_req2`), forcing c = 2 at u1, u2, u3.
        let s1 = ld.add_node(AlgebraicOp::Square(u1), 0, 1, 2);
        let s2 = ld.add_node(AlgebraicOp::Square(u2), 0, 1, 2);
        let s3 = ld.add_node(AlgebraicOp::Square(u3), 0, 1, 2);
        ld.mark_output(s1);
        ld.mark_output(s2);
        ld.mark_output(s3);
        let ld_plan = argand_mincut_relinearize(&ld, &timings, 6, 1.25);
        verify_bounded_degree(&ld, &ld_plan, 6).unwrap();
        assert_eq!(ld_plan.shared_lin_dep_rewrites.len(), 1, "must detect U3 = U1 - U2");
        assert_eq!(ld_plan.mincut_relin_channels, 5, "7 eager -> 6 mincut -> 5 after linear-dependence elimination");

        // 6. Argand final-level guard (`depth <= l_max - 1`):
        let guarded = argand_mincut_relinearize(&glu_dag, &timings, 2, 1.25);
        verify_bounded_degree(&glu_dag, &guarded, 2).unwrap();
        assert!(guarded.relin_nodes.iter().all(|&id| glu_dag.nodes[id].depth <= 1));

        eprintln!(
            "Argand Min-Cut DAG summary:\n  BilinearGLU(8,16): eager={} -> mincut={} ({:.2}x, active limbs -{:.1}%)\n  PowerRetentionP2(4,8,w=4): eager={} -> mincut={} ({:.2}x, active limbs -{:.1}%)\n  BPMaxP4(8): eager={} -> mincut={} ({:.2}x, active limbs -{:.1}%)\n  Algebraic3(8,8,w=4,bp=4,ff=16): eager={} -> mincut={} ({:.2}x, active limbs -{:.1}%)",
            glu_plan.eager_relin_channels, glu_plan.mincut_relin_channels, glu_plan.relin_reduction_ratio(), glu_plan.active_limb_reduction_pct(),
            pr_plan.eager_relin_channels, pr_plan.mincut_relin_channels, pr_plan.relin_reduction_ratio(), pr_plan.active_limb_reduction_pct(),
            bp_plan.eager_relin_channels, bp_plan.mincut_relin_channels, bp_plan.relin_reduction_ratio(), bp_plan.active_limb_reduction_pct(),
            a3_plan.eager_relin_channels, a3_plan.mincut_relin_channels, a3_plan.relin_reduction_ratio(), a3_plan.active_limb_reduction_pct(),
        );
    }

    #[test]
    fn live_c127_deferred_relinearization_matches_eager_and_measures_speedup() {
        // Test on real C127 30-bit RNS-CKKS engine (`ring_n = 64`, 8 data + 2 special primes = 10 limbs).
        let profile = SingleServerProfile::SmokeTestOnly {
            ring_n: 64,
            l_data: 8,
            l_special: 2,
            limbs_per_rescale: 1,
        };
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"celeritas-argand-live-c127");
        let sk = crate::c127_ctct_lora::SecretKey::keygen(&ring, &seeds);
        let keys = CkksServerKeys::gen(&ring, &sk, 4, &seeds);

        let sc = eng.enc.slot_count();
        let d_model = 4usize;
        let d_ff = 12usize;
        let glu = BilinearGlu::sparse_ternary(d_model, d_ff, 2, b"argand-glu");
        let ffn_w = GatedFfnWeights {
            d_model,
            d_ff,
            w1_i8: glu.w_gate.clone(),
            b1: None,
            w2_i8: glu.w_up.clone(),
            b2: None,
            w_out_i8: glu.w_down.clone(),
            b_out: None,
            w_quant: 1.0,
        };
        let h0: Vec<i64> = (0..d_model * sc).map(|i| ((i as i64 * 7 + 3) % 3) - 1).collect();
        let h0_f64: Vec<f64> = h0.iter().map(|&v| v as f64).collect();
        let scale = ring.pr[ring.l - 1].p as f64;
        let ct_x = eng.encrypt_channels(&sk, &h0_f64, d_model, eng.enc.seq_cap(), scale, ring.l, &seeds);

        // 1. Live BilinearGLU: Eager (12 relins @ 8 limbs) vs Argand Min-Cut (4 relins @ 6 limbs = 3.0x fewer relins!)
        let (out_e, m_e) = eval_bilinear_glu_eager(&eng, &keys, &ct_x, &ffn_w, 1).unwrap();
        let (out_a, m_a) = eval_bilinear_glu_argand(&eng, &keys, &ct_x, &ffn_w, 1).unwrap();
        let dec_e = eng.decrypt_channels(&sk, &out_e);
        let dec_a = eng.decrypt_channels(&sk, &out_a);
        let want_i64 = glu.forward_exact(&h0, sc).unwrap();
        let max_err_e = dec_e.iter().zip(&want_i64).map(|(a, &b)| (a - b as f64).abs()).fold(0.0f64, f64::max);
        let max_err_a = dec_a.iter().zip(&want_i64).map(|(a, &b)| (a - b as f64).abs()).fold(0.0f64, f64::max);
        let max_diff = dec_e.iter().zip(&dec_a).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        assert!(max_err_e < 1e-2, "eager BilinearGLU error {max_err_e}");
        assert!(max_err_a < 1e-2, "argand BilinearGLU error {max_err_a}");
        assert!(max_diff < 1e-2, "eager vs argand diff {max_diff}");
        assert_eq!(m_e.relin_channels, d_ff);
        assert_eq!(m_a.relin_channels, d_model);
        assert!(m_a.relin_active_limbs < m_e.relin_active_limbs / 3);

        // 2. Live BPMaxP4 (`k = 6` channels): Eager (12 relins) vs Argand Min-Cut (7 relins = 1.71x fewer!)
        let bp_x_vals: Vec<f64> = (0..6 * sc).map(|i| (((i % 7) as f64) - 3.0) * 0.15).collect();
        let bp_ct = eng.encrypt_channels(&sk, &bp_x_vals, 6, eng.enc.seq_cap(), scale, ring.l, &seeds);
        let bp_w = [1i8, -1, 2, -1, 1, 2];
        let (bp_e, bm_e, bp_a, bm_a) = eval_bpmax_p4_compare(&eng, &keys, &bp_ct, &bp_w, 1).unwrap();
        let bp_de = eng.decrypt_channels(&sk, &bp_e);
        let bp_da = eng.decrypt_channels(&sk, &bp_a);
        let bp_diff = bp_de.iter().zip(&bp_da).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        assert!(bp_diff < 1e-3, "BPMaxP4 eager vs argand diff {bp_diff}");
        assert_eq!(bm_e.relin_channels, 12);
        assert_eq!(bm_a.relin_channels, 7);

        // 3. Live ChunkedPowerRetentionP2 (`d_model = 4, d_head = 6, window = 3`):
        //    Eager (`36` relins) vs Argand (`3 + 4 = 7` relins = 5.14x fewer!)
        let attn_w = CausalAttnWeights::deterministic(4, 6, 3, 8.0, 2, b"argand-pr2");
        let pr_vals: Vec<f64> = (0..4 * sc).map(|i| (((i % 5) as f64) - 2.0) * 0.1).collect();
        let pr_ct = eng.encrypt_channels(&sk, &pr_vals, 4, eng.enc.seq_cap(), scale, ring.l, &seeds);
        let (pr_e, pm_e, pr_a, pm_a) = eval_power_retention_p2_compare(&eng, &keys, &pr_ct, &attn_w, 1).unwrap();
        let pr_de = eng.decrypt_channels(&sk, &pr_e);
        let pr_da = eng.decrypt_channels(&sk, &pr_a);
        let pr_clear = attn_w.forward_clear(&pr_vals, eng.enc.seq_cap());
        let pr_err_e = pr_de.iter().zip(&pr_clear).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        let pr_err_a = pr_da.iter().zip(&pr_clear).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        let pr_diff = pr_de.iter().zip(&pr_da).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        assert!(pr_err_e < 5e-3, "PowerRetentionP2 eager vs clear err {pr_err_e}");
        assert!(pr_err_a < 5e-3, "PowerRetentionP2 argand vs clear err {pr_err_a}");
        assert!(pr_diff < 5e-3, "PowerRetentionP2 eager vs argand diff {pr_diff}");
        assert_eq!(pm_e.relin_channels, 36);
        assert_eq!(pm_a.relin_channels, 7);

        eprintln!(
            "Live C127 Eager vs Argand Min-Cut (ring_n=64, 8+2 primes):\n  BilinearGLU(4->12->4): relins {} -> {} ({:.2}x), limbs {} -> {}, wall {:.2}ms -> {:.2}ms ({:.2}x), err_e={:.2e}, err_a={:.2e}\n  BPMaxP4(6ch):          relins {} -> {} ({:.2}x), limbs {} -> {}, wall {:.2}ms -> {:.2}ms ({:.2}x), max_diff={:.2e}\n  PowerRetentionP2(4,6,w3): relins {} -> {} ({:.2}x), limbs {} -> {}, wall {:.2}ms -> {:.2}ms ({:.2}x), err_e={:.2e}, err_a={:.2e}, diff={:.2e}",
            m_e.relin_channels, m_a.relin_channels, m_e.relin_channels as f64 / m_a.relin_channels as f64,
            m_e.relin_active_limbs, m_a.relin_active_limbs, m_e.wall_ms, m_a.wall_ms, m_e.wall_ms / m_a.wall_ms.max(1e-6), max_err_e, max_err_a,
            bm_e.relin_channels, bm_a.relin_channels, bm_e.relin_channels as f64 / bm_a.relin_channels as f64,
            bm_e.relin_active_limbs, bm_a.relin_active_limbs, bm_e.wall_ms, bm_a.wall_ms, bm_e.wall_ms / bm_a.wall_ms.max(1e-6), bp_diff,
            pm_e.relin_channels, pm_a.relin_channels, pm_e.relin_channels as f64 / pm_a.relin_channels as f64,
            pm_e.relin_active_limbs, pm_a.relin_active_limbs, pm_e.wall_ms, pm_a.wall_ms, pm_e.wall_ms / pm_a.wall_ms.max(1e-6), pr_err_e, pr_err_a, pr_diff,
        );
    }

    #[test]
    fn celeritas_ntt_throughput_and_traffic_benchmark() {
        let n = 2048usize;
        let chain = Chain::rns30(n, 4, 1);
        let ring = C127Ring::with_chain(n, &chain);
        let pr = &ring.pr[0];
        let base_in = pseudo_vec(n, pr.p, 0xBEEF_2048);
        let base_in32: Vec<u32> = base_in.iter().map(|&v| v as u32).collect();

        let iters = 200usize;
        let t_std = Instant::now();
        let mut buf64 = base_in.clone();
        for _ in 0..iters {
            buf64.copy_from_slice(&base_in);
            pr.fntt.forward(&mut buf64);
        }
        let std_us = t_std.elapsed().as_secs_f64() * 1e6 / iters as f64;
        std::hint::black_box(&buf64);

        for mode in [
            CeleritasMode::CompressedShoup50,
            CeleritasMode::ParityFactored75,
            CeleritasMode::Radix4Stepped87,
        ] {
            let c32 = CeleritasNtt32::for_ring_prime(&ring, 0, mode);
            let rep = c32.traffic_report();
            let t0 = Instant::now();
            let mut buf32 = base_in32.clone();
            for _ in 0..iters {
                buf32.copy_from_slice(&base_in32);
                c32.forward(&mut buf32);
            }
            let c32_us = t0.elapsed().as_secs_f64() * 1e6 / iters as f64;
            for i in 0..n {
                assert_eq!(buf32[i] as u64, buf64[i]);
            }
            eprintln!(
                "CeleritasNtt32 n={n} {mode:?}: table {}B -> {}B (-{:.1}%), reads {}B -> {}B (-{:.1}%), std64={std_us:.1}us vs cel32={c32_us:.1}us",
                rep.standard_table_bytes,
                rep.celeritas_table_bytes,
                rep.table_reduction_pct,
                rep.standard_stage_read_bytes,
                rep.celeritas_stage_read_bytes,
                rep.read_traffic_reduction_pct,
            );
        }
    }

    #[cfg(feature = "gpu")]
    #[test]
    fn celeritas_ntt32_vulkan_gpu_parity_if_present() {
        let spv_cel: Vec<u32> = SPV_CELERITAS_NTT32
            .chunks_exact(4)
            .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
            .collect();
        let Ok(mut vk) = crate::vulkan_ffi::VkCompute::new(&spv_cel, 2, 32, false) else {
            eprintln!("celeritas_ntt32 Vulkan GPU test skipped: no Vulkan compute device on host");
            return;
        };
        let p_cel = vk.add_pipeline(&spv_cel, 2, 32).expect("compile celeritas_ntt32.spv pipeline");
        let n = 2048usize;
        let chain = Chain::rns30(n, 3, 1);
        let ring = C127Ring::with_chain(n, &chain);
        let tab = celeritas_tables32(&ring);
        let lines = 18usize;
        let p0 = ring.pr[0].p;
        let inp64 = pseudo_vec(lines * n, p0, 0x6750_0001);
        let inp32: Vec<u32> = inp64.iter().map(|&v| v as u32).collect();
        let mut cpu_fwd = inp64.clone();
        ring.pr[0].ntt_rows(&mut cpu_fwd, false);

        let b_data = vk.alloc((inp32.len() * 4) as u64).unwrap();
        let b_tab = vk.alloc((tab.len() * 4) as u64).unwrap();
        let inp_bytes: Vec<u8> = inp32.iter().flat_map(|w| w.to_le_bytes()).collect();
        let tab_bytes: Vec<u8> = tab.iter().flat_map(|w| w.to_le_bytes()).collect();
        vk.upload(&b_data, &inp_bytes).unwrap();
        vk.upload(&b_tab, &tab_bytes).unwrap();

        let ms_fwd = dispatch_celeritas_ntt32_vk(
            &mut vk,
            p_cel,
            &b_data,
            &b_tab,
            n as u32,
            0,
            0,
            0,
            lines as u32,
            lines as u32,
            0,
        )
        .unwrap();
        let mut out_bytes = vec![0u8; inp_bytes.len()];
        vk.download(&b_data, &mut out_bytes).unwrap();
        let gpu_fwd: Vec<u32> = out_bytes.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
        for i in 0..inp32.len() {
            assert_eq!(gpu_fwd[i] as u64, cpu_fwd[i], "Vulkan celeritas_ntt32.spv fwd mismatch at {i}");
        }

        let ms_inv = dispatch_celeritas_ntt32_vk(
            &mut vk,
            p_cel,
            &b_data,
            &b_tab,
            n as u32,
            1,
            0,
            0,
            lines as u32,
            lines as u32,
            0,
        )
        .unwrap();
        vk.download(&b_data, &mut out_bytes).unwrap();
        let gpu_inv: Vec<u32> = out_bytes.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
        assert_eq!(gpu_inv, inp32, "Vulkan celeritas_ntt32.spv roundtrip mismatch");
        vk.free(b_data);
        vk.free(b_tab);
        eprintln!(
            "Vulkan GPU celeritas_ntt32.spv BIT-EXACT PASS ({lines}x{n}, 75% twiddle table cut): fwd={ms_fwd:.3} ms, inv={ms_inv:.3} ms"
        );
    }

    #[test]
    fn celeritas_ntt32_vulkan_guard_rejects_sm8192_overflow() {
        // 1. Over-capacity LDS configurations (`logn + logs > 13` / `(n << logs) > 8192`) MUST reject:
        //    (N = 4096, s = 4 -> logn = 12, logs = 2 -> 12 + 2 = 14 > 13, 16384 > 8192)
        assert!(CeleritasVkPush::checked_new(4096, 0, 0, 0, 1, 1, 2).is_err());
        assert!(CeleritasVkPush::checked_new(4096, 1, 0, 0, 1, 1, 2).is_err());
        //    (N = 8192, s = 2 -> logn = 13, logs = 1 -> 13 + 1 = 14 > 13, 16384 > 8192)
        assert!(CeleritasVkPush::checked_new(8192, 0, 0, 0, 1, 1, 1).is_err());
        assert!(CeleritasVkPush::checked_new(8192, 1, 0, 0, 1, 1, 1).is_err());
        //    Shift-overflow `logs = 32`
        assert!(CeleritasVkPush::checked_new(1024, 0, 0, 0, 1, 1, 32).is_err());

        // 2. Invalid `n` (non-power-of-two, `< 4`, `> 8192`) and zero `gx` when `groups > 0` MUST reject:
        for bad_n in [0u32, 1, 2, 3, 5, 6, 1000, 4097, 16384, u32::MAX] {
            assert!(CeleritasVkPush::checked_new(bad_n, 0, 0, 0, 1, 1, 0).is_err(), "bad_n={bad_n}");
        }
        assert!(CeleritasVkPush::checked_new(1024, 0, 0, 0, 0, 4, 0).is_err(), "gx=0 with groups=4");

        // 3. Column-mode (`mode & 2 != 0`) divide-by-zero (`logs > logn` => `per = n >> logs == 0`) MUST reject:
        //    At N = 4 (logn = 2), logs = 3 satisfies `logn + logs = 5 <= 13` (row mode OK: 32 words),
        //    but column mode `per = 4 >> 3 = 0` MUST reject!
        assert!(CeleritasVkPush::checked_new(4, 0, 0, 0, 1, 1, 3).is_ok());
        assert!(CeleritasVkPush::checked_new(4, 2, 0, 0, 1, 1, 3).is_err());
        assert!(CeleritasVkPush::checked_new(4, 3, 0, 0, 1, 1, 3).is_err());

        // 4. Exact boundary valid configurations (`logn + logs == 13`, `(n << logs) == 8192`) MUST succeed:
        let p_4096_s2 = CeleritasVkPush::checked_new(4096, 0, 0, 0, 8, 8, 1).expect("4096 x 2 = 8192 fits sm[8192]");
        assert_eq!((p_4096_s2.logn, p_4096_s2.logs), (12, 1));
        let p_8192_s1 = CeleritasVkPush::checked_new(8192, 1, 0, 0, 4, 4, 0).expect("8192 x 1 = 8192 fits sm[8192]");
        assert_eq!((p_8192_s1.logn, p_8192_s1.logs), (13, 0));
    }

    #[test]
    fn ct3_rescale_quadratic_noise_and_exact_u512_rns_scale_graft_kdrop2() {
        // 1. Verify `rescale_ct3_meta` strictly includes quadratic `s_can^2` and `mf^2` noise terms
        //    over `eng.rescale_meta` across `k_drop in [1, 2]`.
        let profile = SingleServerProfile::SmokeTestOnly {
            ring_n: 64,
            l_data: 10,
            l_special: 2,
            limbs_per_rescale: 2,
        };
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"f17a-ct3-rescale-u512-graft");
        let sk = crate::c127_ctct_lora::SecretKey::keygen(&ring, &seeds);
        let keys = CkksServerKeys::gen(&ring, &sk, 4, &seeds);

        let sc_slots = eng.enc.slot_count();
        let d_model = 4usize;
        let d_ff = 8usize;
        let glu = BilinearGlu::sparse_ternary(d_model, d_ff, 2, b"f17a-glu-kdrop2");
        let ffn_w = GatedFfnWeights {
            d_model,
            d_ff,
            w1_i8: glu.w_gate.clone(),
            b1: None,
            w2_i8: glu.w_up.clone(),
            b2: None,
            w_out_i8: glu.w_down.clone(),
            b_out: None,
            w_quant: 0.25,
        };

        let h0_i64: Vec<i64> = (0..d_model * sc_slots).map(|i| ((i as i64 * 5 + 1) % 3) - 1).collect();
        // With `w_quant = 0.25`, clear output is `(W_gate h * 4) * (W_up h * 4) * (W_down * 4) + h = 64 * ffn(h) + h`.
        // For `k_drop = 2` (`Flooded60`, `q_div ~ 2^60`), `scale = 2^52` keeps `g3.scale ~ 2^100 / 2^60 = 2^40`
        // after the first 2-limb rescale while requiring `s_big ~ 2^74 >> i64::MAX` on the `W_down` graft!
        let h0_f64: Vec<f64> = h0_i64.iter().map(|&v| v as f64).collect();
        let scale = (1u64 << 52) as f64;
        let ct_x = eng.encrypt_channels(&sk, &h0_f64, d_model, eng.enc.seq_cap(), scale, ring.l, &seeds);

        let g3_raw = tensor_ct3(&eng, &ct_x, &ct_x);
        for k_drop in [1usize, 2] {
            let m2 = eng.rescale_meta(&g3_raw.meta, k_drop);
            let m3 = rescale_ct3_meta(&eng, &g3_raw.meta, k_drop);
            let rs3 = rescale_ct3_limbs(&eng, &g3_raw, k_drop);
            let c_round = if k_drop == 1 { 0.5 } else { 0.5 * (1.0 + k_drop as f64) };
            let sc_bound = g3_raw.meta.s_can_bound;
            assert!(sc_bound > 0.0);
            let expected_quad_slot_delta =
                c_round * (ring.n as f64) * eng.enc.phi_inf_norm() * sc_bound * sc_bound;
            let got_delta = m3.slot_err_bound - m2.slot_err_bound;
            assert!(
                (got_delta - expected_quad_slot_delta).abs() <= 1e-9 * expected_quad_slot_delta,
                "k_drop={k_drop}: quadratic slot delta mismatch: got {got_delta}, want {expected_quad_slot_delta}"
            );
            assert!(m3.slot_err_bound > m2.slot_err_bound);
            assert_eq!(rs3.meta.slot_err_bound, m3.slot_err_bound);
            assert_eq!(rs3.meta.err_bound, m3.err_bound);
        }

        // 2. Verify exact `U512` RNS CRT scale graft at `k_drop = 2` where `s_big ~ 2^83 >> i64::MAX`!
        //    (Previously panicked/saturated on `as i64`!)
        let dyadic_target = (1u64 << 40) as f64;
        let graft_check = ExactRnsScaleGraft::compute(
            &ring,
            8,
            2,
            (1u64 << 18) as f64,
            0.5,
            dyadic_target,
        );
        assert!(
            graft_check.s_big.bit_len() >= 82,
            "s_big must exceed 2^81 >> i64::MAX, got bit_len={}",
            graft_check.s_big.bit_len()
        );
        // Check exact divisibility (`D | N` since `in_scale * w_quant = 2^17` divides `dyadic_target = 2^40`!):
        assert!(graft_check.is_exact, "dyadic power-of-two scale graft must be exact (`D | N`)");
        let p6 = ring.pr[6].p as u128;
        let p7 = ring.pr[7].p as u128;
        let want_s128 = (p6 * p7) << (40 - 17);
        assert_eq!(
            (graft_check.s_big.0[0] as u128) | ((graft_check.s_big.0[1] as u128) << 64),
            want_s128
        );
        for j in 0..8 {
            let pj = ring.pr[j].p;
            assert_eq!(graft_check.rns_residues[j], (want_s128 % (pj as u128)) as u64);
        }

        // Also check the live `W_down` graft factor (`s_big ~ 2^74 >> i64::MAX`) used in Step 3 below:
        let q_div_89 = (ring.pr[8].p as f64) * (ring.pr[9].p as f64);
        let live_in_scale = ((scale * 0.25) * (scale * 0.25)) / q_div_89;
        let live_graft = ExactRnsScaleGraft::compute(&ring, 8, 2, live_in_scale, 0.25, scale);
        assert!(
            live_graft.s_big.bit_len() >= 73,
            "live W_down s_big must exceed 2^72 >> i64::MAX, got bit_len={}",
            live_graft.s_big.bit_len()
        );

        // 3. End-to-end live `matmul_plain_ct3_grafted`, `graft_ct2_and_rescale_exact`, and
        //    `eval_bilinear_glu_argand` at `k_drop = 2` (`s_big ~ 2^74..2^82 >> i64::MAX`)!
        let ct_small = eng.encrypt_channels(&sk, &h0_f64, d_model, eng.enc.seq_cap(), (1u64 << 30) as f64, 6, &seeds);
        let ct_grafted2 = graft_ct2_and_rescale_exact(&eng, &ct_small, 2, scale);
        assert_eq!(ct_grafted2.level(), 4);
        assert!((ct_grafted2.scale - scale).abs() <= 1e-6 * scale);
        let dec_g2 = eng.decrypt_channels(&sk, &ct_grafted2);
        for (idx, &want) in h0_f64.iter().enumerate() {
            assert!((dec_g2[idx] - want).abs() < 1e-4, "graft_ct2_and_rescale_exact mismatch at {idx}");
        }

        let want_clear = ffn_w.forward_clear(&h0_f64, sc_slots);
        let glu_unscaled_out = glu.forward_exact(&h0_i64, sc_slots).unwrap();
        for (idx, &wc) in want_clear.iter().enumerate() {
            let ffn_int = glu_unscaled_out[idx] - h0_i64[idx];
            let exact_want = (h0_i64[idx] as f64) + (ffn_int as f64) * 64.0;
            assert!((wc - exact_want).abs() < 1e-9);
        }

        for start_lvl in [ring.l, 7usize] {
            let ct_in = eng.drop_level_to(&ct_x, start_lvl);
            let (out_e, m_e) = eval_bilinear_glu_eager(&eng, &keys, &ct_in, &ffn_w, 2).unwrap();
            let (out_a, m_a) = eval_bilinear_glu_argand(&eng, &keys, &ct_in, &ffn_w, 2).unwrap();
            let dec_e = eng.decrypt_channels(&sk, &out_e);
            let dec_a = eng.decrypt_channels(&sk, &out_a);
            for (idx, &want) in want_clear.iter().enumerate() {
                assert!(
                    (dec_a[idx] - want).abs() < 1e-3,
                    "Argand k_drop=2 (start_lvl={start_lvl}) U512 graft mismatch at {idx}: got {}, want {want}",
                    dec_a[idx]
                );
                assert!(
                    (dec_e[idx] - dec_a[idx]).abs() < 1e-3,
                    "Eager vs Argand k_drop=2 (start_lvl={start_lvl}) mismatch at {idx}: {} vs {}",
                    dec_e[idx],
                    dec_a[idx]
                );
            }
            assert_eq!(m_e.relin_channels, d_ff);
            assert_eq!(m_a.relin_channels, d_model);
        }
    }
}
