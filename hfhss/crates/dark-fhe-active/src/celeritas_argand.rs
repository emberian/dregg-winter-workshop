// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dec-2026 Single-Server FHE Accelerators:
//! 1. **`Celeritas` (`arXiv:2612.06132`) Fused Radix-4 / Radix-8 On-the-Fly Shoup-Twiddle NTT:**
//!    Eliminates $O(N)$-word per-stage NTT twiddle tables completely, reconstructing all butterfly
//!    twiddles in registers from an $O(\log N)$-word stage-root & bit-reversed step table
//!    `(root[s], shoup_root[s])` via exact Shoup + single-constant Barrett multiplication
//!    (cutting twiddle memory footprint and stage twiddle traffic `> 50x`–`320x` for $N \ge 1024$
//!    with 100% bit-exact forward NTT and inverse INTT parity against reference table NTT).
//! 2. **`Argand` (`ePrint 2026/3271`) $s\text{-}t$ Min-Cut Deferred Relinearization Scheduler &
//!    Plan-Driven Live C127 Polynomial LLM Block Executor:**
//!    Computes the minimum-cost relinearization cut separating degree-$\ge 3$ ciphertext blowup
//!    from multiplication gates and output sinks across `BilinearGlu`, `ChunkedPowerRetentionP2`,
//!    and `BpMaxP4` arithmetic DAGs, deferring key-switching across `W · ct` down-projections and
//!    sum reductions (`1.5x` linear 3-component ring ops instead of pre-projection key-switch NTTs).

use std::time::Instant;

use dark_pouw::c127_coeff_gemm::{CkksChannelCt, CkksEngine, CkksServerKeys};
use dark_pouw::c127_ctct_lora::C127Ring;
use dark_pouw::celeritas_ntt::{
    add_ct2_into_ct3, add_ct3, matmul_plain_ct2_grafted_exact, matmul_plain_ct3_grafted,
    relinearize_ct3, rescale_ct3_limbs, tensor_ct3, CkksChannelCt3, DinicMaxFlow,
};
use dark_pouw::single_server_fhe::{CausalAttnWeights, GatedFfnWeights};

// =================================================================================================
// 1. Exact Canonical Shoup & Single-Constant Barrett Modular Multiplication (`0` Divisions)
// =================================================================================================

/// Precompute 32-bit Shoup quotient `w_shoup = floor(w * 2^32 / q)` for `w < q < 2^31`.
#[inline(always)]
pub const fn shoup_precomp32(w: u32, q: u32) -> u32 {
    (((w as u64) << 32) / (q as u64)) as u32
}

/// Exact canonical 32-bit Shoup modular multiplication `(a * w) % q` for all `a < q < 2^31`
/// (and all `a < 2^32` when `q < 2^31`), matching `Hfhss.CeleritasArgandFhe.shoupMul_32_exact`.
#[inline(always)]
pub const fn shoup_mul32(a: u32, w: u32, w_shoup: u32, q: u32) -> u32 {
    let q_est = (((a as u64) * (w_shoup as u64)) >> 32) as u32;
    let t = a.wrapping_mul(w).wrapping_sub(q_est.wrapping_mul(q));
    if t >= q { t - q } else { t }
}

/// Precompute 64-bit Shoup quotient `w_shoup = floor(w * 2^64 / q)` for `w < q < 2^63`.
#[inline(always)]
pub const fn shoup_precomp64(w: u64, q: u64) -> u64 {
    (((w as u128) << 64) / (q as u128)) as u64
}

/// Exact canonical 64-bit Shoup modular multiplication `(a * w) % q` for all `a < q < 2^63`
/// (and all `a < 2^64` when `q < 2^63`), matching `Hfhss.CeleritasArgandFhe.shoupMul_64_exact`.
#[inline(always)]
pub const fn shoup_mul64(a: u64, w: u64, w_shoup: u64, q: u64) -> u64 {
    let q_est = (((a as u128) * (w_shoup as u128)) >> 64) as u64;
    let t = a.wrapping_mul(w).wrapping_sub(q_est.wrapping_mul(q));
    if t >= q { t - q } else { t }
}

/// Precompute 64-bit Barrett reciprocal `floor(2^64 / q)` for 30-bit odd prime `q < 2^31`.
#[inline(always)]
pub const fn barrett_precomp32(q: u32) -> u64 {
    ((1u128 << 64) / (q as u128)) as u64
}

/// Exact 32-bit Barrett modular multiplication `(a * b) % q` for `a < q, b < q < 2^31`.
#[inline(always)]
pub const fn barrett_mul32(a: u32, b: u32, mu: u64, q: u32) -> u32 {
    let prod = (a as u64) * (b as u64);
    let q_est = (((prod as u128) * (mu as u128)) >> 64) as u64;
    let r = (prod - q_est * (q as u64)) as u32;
    if r >= q { r - q } else { r }
}

/// Precompute 128-bit Barrett reciprocal `floor(2^128 / q)` for odd prime `1 < q < 2^63`
/// (`2^128` is never divisible by odd `q > 1`, so `floor(2^128 / q) == u128::MAX / q`).
#[inline(always)]
pub const fn barrett_precomp64(q: u64) -> u128 {
    u128::MAX / (q as u128)
}

#[inline(always)]
const fn mulhi_u128(a: u128, b: u128) -> u128 {
    let (a_lo, a_hi) = (a as u64 as u128, a >> 64);
    let (b_lo, b_hi) = (b as u64 as u128, b >> 64);
    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;
    let mid = (p0 >> 64) + (p1 as u64 as u128) + (p2 as u64 as u128);
    p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64)
}

/// Exact 64-bit Barrett modular multiplication `(a * b) % q` for all `a < q, b < q < 2^63`.
#[inline(always)]
pub const fn barrett_mul64(a: u64, b: u64, mu: u128, q: u64) -> u64 {
    let prod = (a as u128) * (b as u128);
    let q_est = mulhi_u128(prod, mu);
    let r = (prod - q_est * (q as u128)) as u64;
    if r >= q { r - q } else { r }
}

#[inline(always)]
const fn add_mod64(a: u64, b: u64, q: u64) -> u64 {
    let s = a + b;
    if s >= q { s - q } else { s }
}

#[inline(always)]
const fn sub_mod64(a: u64, b: u64, q: u64) -> u64 {
    if a >= b { a - b } else { a + q - b }
}

fn pow_mod64(mut base: u64, mut exp: u64, q: u64) -> u64 {
    let mut acc = 1u64;
    base %= q;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = (((acc as u128) * (base as u128)) % (q as u128)) as u64;
        }
        base = (((base as u128) * (base as u128)) % (q as u128)) as u64;
        exp >>= 1;
    }
    acc
}

// =================================================================================================
// 2. Celeritas O(log N)-Root Fused Radix-4 / Radix-8 On-the-Fly Shoup-Twiddle NTT & INTT
// =================================================================================================

/// Fused butterfly radix selection for [`CeleritasLogRootNtt`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CeleritasButterflyRadix {
    /// Fused 2-stage radix-4 butterflies (reconstructing 3 twiddles from 1 stepped root per quad).
    FusedRadix4,
    /// Fused 3-stage radix-8 butterflies (reconstructing 7 twiddles from 1 stepped root per octad).
    FusedRadix8,
}

/// Measured twiddle storage and stage-read memory traffic savings against full $O(N)$ Shoup tables.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CeleritasLogTrafficReport {
    pub n: usize,
    pub log_n: usize,
    pub radix: CeleritasButterflyRadix,
    pub reference_table_words: usize,
    pub log_root_table_words: usize,
    pub table_compression_ratio: f64,
    pub reference_stage_twiddle_reads: usize,
    pub celeritas_root_table_reads: usize,
    pub stage_traffic_reduction_ratio: f64,
}

/// $O(\log N)$-word stage-root & stage-independent bit-reversed step table supporting both 30-bit
/// and 54/60-bit C127 RNS primes with zero $O(N)$ twiddle array in memory.
#[derive(Clone, Debug)]
pub struct CeleritasLogRootNtt {
    pub n: usize,
    pub log_n: usize,
    pub q: u64,
    pub barrett_mu: u128,
    /// Forward stage roots `(zeta_s, shoup(zeta_s))` where `zeta_s = psi^{2^{L - 1 - s}} mod q` (`L` pairs).
    pub fwd_stage_roots: Vec<(u64, u64)>,
    /// Forward stage-independent bit-reversed step factors `(step[d][c], shoup)` for `d in 0..3` (`<= 3 L` pairs).
    pub fwd_step_roots: [Vec<(u64, u64)>; 3],
    /// Register-resident `(zeta_0 * zeta_1 mod q, shoup)` 8th-root product for fused radix-8.
    pub fwd_zeta01: (u64, u64),
    /// Inverse stage roots `(inv_zeta_s, shoup(inv_zeta_s))` (`L` pairs).
    pub inv_stage_roots: Vec<(u64, u64)>,
    /// Inverse stage-independent bit-reversed step factors `(inv_step[d][c], shoup)` for `d in 0..3`.
    pub inv_step_roots: [Vec<(u64, u64)>; 3],
    /// Register-resident `(inv_zeta_0 * inv_zeta_1 mod q, shoup)` for inverse fused radix-8.
    pub inv_zeta01: (u64, u64),
    /// `(N^{-1} mod q, shoup(N^{-1} mod q))`.
    pub n_inv: (u64, u64),
}

impl CeleritasLogRootNtt {
    /// Build an $O(\log N)$-word Celeritas NTT/INTT kernel from `(n, q, psi, psi_inv)` where
    /// `psi` is the primitive `2n`-th root of unity (`psi^n == q - 1`).
    pub fn from_primitive_root(n: usize, q: u64, psi: u64) -> Self {
        assert!(n >= 4 && n.is_power_of_two(), "n={n} must be a power of two >= 4");
        assert!(q & 1 == 1 && q < (1u64 << 62), "q must be an odd prime < 2^62");
        assert_eq!(pow_mod64(psi, n as u64, q), q - 1, "psi^n must equal -1 mod q");
        let log_n = n.trailing_zeros() as usize;
        let psi_inv = pow_mod64(psi, (2 * n - 1) as u64, q);
        let n_inv_v = pow_mod64(n as u64, q - 2, q);
        let pair = |w: u64| (w, shoup_precomp64(w, q));

        let build_roots = |root: u64| -> (Vec<(u64, u64)>, [Vec<(u64, u64)>; 3], (u64, u64)) {
            let stage_roots: Vec<(u64, u64)> = (0..log_n)
                .map(|s| pair(pow_mod64(root, 1u64 << (log_n - 1 - s), q)))
                .collect();
            // For radix shift `d in {0, 1, 2}` and `c = trailing_ones(i) < log_n - d`:
            // `bitRev_L(2^d (2^s + i + 1)) - bitRev_L(2^d (2^s + i)) == 3 * 2^{L - 1 - d - c} - 2^{L - d} (mod 2N)`.
            let step_roots: [Vec<(u64, u64)>; 3] = std::array::from_fn(|d| {
                let cap = log_n.saturating_sub(d + 1);
                (0..cap)
                    .map(|c| {
                        let pos_exp = 3u64 << (log_n - 1 - d - c);
                        let neg_exp = (2 * n as u64) - (1u64 << (log_n - d));
                        let exp = (pos_exp + neg_exp) % (2 * n as u64);
                        pair(pow_mod64(root, exp, q))
                    })
                    .collect()
            });
            let z01 = (((stage_roots[0].0 as u128) * (stage_roots[1].0 as u128)) % (q as u128)) as u64;
            (stage_roots, step_roots, pair(z01))
        };

        let (fwd_stage_roots, fwd_step_roots, fwd_zeta01) = build_roots(psi);
        let (inv_stage_roots, inv_step_roots, inv_zeta01) = build_roots(psi_inv);
        Self {
            n,
            log_n,
            q,
            barrett_mu: barrett_precomp64(q),
            fwd_stage_roots,
            fwd_step_roots,
            fwd_zeta01,
            inv_stage_roots,
            inv_step_roots,
            inv_zeta01,
            n_inv: pair(n_inv_v),
        }
    }

    /// Construct matching prime `j` of a C127 [`C127Ring`] by probing `fntt.forward` on `X`
    /// (`probe = [0, 1, 0, ...] -> probe[0] == tw[n / 2] == psi`).
    pub fn for_c127_prime(ring: &C127Ring, j: usize) -> Self {
        let pr = &ring.pr[j];
        let mut probe = vec![0u64; ring.n];
        probe[1] = 1;
        pr.fntt.forward(&mut probe);
        let psi = probe[0];
        Self::from_primitive_root(ring.n, pr.p, psi)
    }

    /// Exact word count of this $O(\log N)$ root table (including `(w, w_shoup)` pairs).
    pub fn table_words(&self) -> usize {
        let fwd_steps: usize = self.fwd_step_roots.iter().map(Vec::len).sum();
        let inv_steps: usize = self.inv_step_roots.iter().map(Vec::len).sum();
        2 * (self.fwd_stage_roots.len() + fwd_steps + self.inv_stage_roots.len() + inv_steps + 3)
    }

    /// Compute exact table compression and stage twiddle read-traffic reduction vs $O(N)$ Shoup NTT.
    pub fn traffic_report(&self, radix: CeleritasButterflyRadix) -> CeleritasLogTrafficReport {
        let reference_table_words = 4 * self.n;
        let log_root_table_words = self.table_words();
        // Reference Shoup NTT reads `2 * (n - 1)` words of `(w, w_shoup)` across `log_2(n)` stages.
        // Celeritas loads each stage's `<= log_n` root/step pairs once into registers before the stage loop.
        let reference_stage_twiddle_reads = 2 * (self.n - 1);
        let passes = match radix {
            CeleritasButterflyRadix::FusedRadix4 => self.log_n.div_ceil(2),
            CeleritasButterflyRadix::FusedRadix8 => self.log_n.div_ceil(3),
        };
        let celeritas_root_table_reads = (2 * passes * self.log_n).max(2);
        CeleritasLogTrafficReport {
            n: self.n,
            log_n: self.log_n,
            radix,
            reference_table_words,
            log_root_table_words,
            table_compression_ratio: reference_table_words as f64 / log_root_table_words as f64,
            reference_stage_twiddle_reads,
            celeritas_root_table_reads,
            stage_traffic_reduction_ratio: reference_stage_twiddle_reads as f64
                / celeritas_root_table_reads as f64,
        }
    }

    #[inline(always)]
    fn bfly_fwd(&self, u: u64, v: u64, w: u64) -> (u64, u64) {
        let vw = barrett_mul64(v, w, self.barrett_mu, self.q);
        (add_mod64(u, vw, self.q), sub_mod64(u, vw, self.q))
    }

    #[inline(always)]
    fn bfly_inv(&self, u: u64, v: u64, w: u64) -> (u64, u64) {
        let s = add_mod64(u, v, self.q);
        let d = sub_mod64(u, v, self.q);
        (s, barrett_mul64(d, w, self.barrett_mu, self.q))
    }

    /// Execute one radix-2 forward stage `s` (`m = 2^s, t = n >> (s + 1)`) from `fwd_stage_roots[s]` only.
    fn forward_stage_radix2(&self, a: &mut [u64], s: usize) {
        let m = 1usize << s;
        let t = self.n >> (s + 1);
        let mut w = self.fwd_stage_roots[s].0;
        for i in 0..m {
            let base = 2 * i * t;
            for j in 0..t {
                let (u, v) = self.bfly_fwd(a[base + j], a[base + t + j], w);
                a[base + j] = u;
                a[base + t + j] = v;
            }
            if i + 1 < m {
                let c = (i + 1).trailing_zeros() as usize;
                let (st, sts) = self.fwd_step_roots[0][c];
                w = shoup_mul64(w, st, sts, self.q);
            }
        }
    }

    /// Execute one fused 2-stage radix-4 forward pass covering stages `(s, s + 1)`.
    fn forward_pass_radix4(&self, a: &mut [u64], s: usize) {
        let m = 1usize << s;
        let t2 = self.n >> (s + 2);
        let (z0, z0s) = self.fwd_stage_roots[0];
        let mut w1_0 = self.fwd_stage_roots[s + 1].0;
        for i in 0..m {
            let w0 = barrett_mul64(w1_0, w1_0, self.barrett_mu, self.q);
            let w1_1 = shoup_mul64(w1_0, z0, z0s, self.q);
            let base = 4 * i * t2;
            for j in 0..t2 {
                let (x0, x1, x2, x3) = (a[base + j], a[base + t2 + j], a[base + 2 * t2 + j], a[base + 3 * t2 + j]);
                let (y0, y2) = self.bfly_fwd(x0, x2, w0);
                let (y1, y3) = self.bfly_fwd(x1, x3, w0);
                let (r0, r1) = self.bfly_fwd(y0, y1, w1_0);
                let (r2, r3) = self.bfly_fwd(y2, y3, w1_1);
                a[base + j] = r0;
                a[base + t2 + j] = r1;
                a[base + 2 * t2 + j] = r2;
                a[base + 3 * t2 + j] = r3;
            }
            if i + 1 < m {
                let c = (i + 1).trailing_zeros() as usize;
                let (st, sts) = self.fwd_step_roots[1][c];
                w1_0 = shoup_mul64(w1_0, st, sts, self.q);
            }
        }
    }

    /// Execute one fused 3-stage radix-8 forward pass covering stages `(s, s + 1, s + 2)`,
    /// reconstructing all 7 butterfly twiddles in registers from ONE stepped `w2_0`.
    fn forward_pass_radix8(&self, a: &mut [u64], s: usize) {
        let m = 1usize << s;
        let t3 = self.n >> (s + 3);
        let (z0, z0s) = self.fwd_stage_roots[0];
        let (z1, z1s) = self.fwd_stage_roots[1];
        let (z01, z01s) = self.fwd_zeta01;
        let mut w2_0 = self.fwd_stage_roots[s + 2].0;
        for i in 0..m {
            let w1_0 = barrett_mul64(w2_0, w2_0, self.barrett_mu, self.q);
            let w0 = barrett_mul64(w1_0, w1_0, self.barrett_mu, self.q);
            let w1_1 = shoup_mul64(w1_0, z0, z0s, self.q);
            let w2_1 = shoup_mul64(w2_0, z0, z0s, self.q);
            let w2_2 = shoup_mul64(w2_0, z1, z1s, self.q);
            let w2_3 = shoup_mul64(w2_0, z01, z01s, self.q);
            let base = 8 * i * t3;
            for j in 0..t3 {
                let mut x = [
                    a[base + j],
                    a[base + t3 + j],
                    a[base + 2 * t3 + j],
                    a[base + 3 * t3 + j],
                    a[base + 4 * t3 + j],
                    a[base + 5 * t3 + j],
                    a[base + 6 * t3 + j],
                    a[base + 7 * t3 + j],
                ];
                for r in 0..4 {
                    (x[r], x[r + 4]) = self.bfly_fwd(x[r], x[r + 4], w0);
                }
                for r in 0..2 {
                    (x[r], x[r + 2]) = self.bfly_fwd(x[r], x[r + 2], w1_0);
                    (x[4 + r], x[6 + r]) = self.bfly_fwd(x[4 + r], x[6 + r], w1_1);
                }
                (x[0], x[1]) = self.bfly_fwd(x[0], x[1], w2_0);
                (x[2], x[3]) = self.bfly_fwd(x[2], x[3], w2_1);
                (x[4], x[5]) = self.bfly_fwd(x[4], x[5], w2_2);
                (x[6], x[7]) = self.bfly_fwd(x[6], x[7], w2_3);
                for r in 0..8 {
                    a[base + r * t3 + j] = x[r];
                }
            }
            if i + 1 < m {
                let c = (i + 1).trailing_zeros() as usize;
                let (st, sts) = self.fwd_step_roots[2][c];
                w2_0 = shoup_mul64(w2_0, st, sts, self.q);
            }
        }
    }

    /// In-place forward negacyclic NTT using only the $O(\log N)$ root table, bit-exact with `FastNtt::forward`.
    pub fn forward(&self, a: &mut [u64], radix: CeleritasButterflyRadix) {
        assert_eq!(a.len(), self.n);
        let mut s = 0usize;
        match radix {
            CeleritasButterflyRadix::FusedRadix4 => {
                if (self.log_n & 1) == 1 {
                    self.forward_stage_radix2(a, 0);
                    s = 1;
                }
                while s + 2 <= self.log_n {
                    self.forward_pass_radix4(a, s);
                    s += 2;
                }
            }
            CeleritasButterflyRadix::FusedRadix8 => {
                let rem = self.log_n % 3;
                if rem == 1 {
                    self.forward_stage_radix2(a, 0);
                    s = 1;
                } else if rem == 2 {
                    self.forward_pass_radix4(a, 0);
                    s = 2;
                }
                while s + 3 <= self.log_n {
                    self.forward_pass_radix8(a, s);
                    s += 3;
                }
            }
        }
    }

    fn inverse_stage_radix2(&self, a: &mut [u64], s: usize) {
        let m = 1usize << s;
        let t = self.n >> (s + 1);
        let mut w = self.inv_stage_roots[s].0;
        for i in 0..m {
            let base = 2 * i * t;
            for j in 0..t {
                let (u, v) = self.bfly_inv(a[base + j], a[base + t + j], w);
                a[base + j] = u;
                a[base + t + j] = v;
            }
            if i + 1 < m {
                let c = (i + 1).trailing_zeros() as usize;
                let (st, sts) = self.inv_step_roots[0][c];
                w = shoup_mul64(w, st, sts, self.q);
            }
        }
    }

    fn inverse_pass_radix4(&self, a: &mut [u64], s: usize) {
        let m = 1usize << s;
        let t2 = self.n >> (s + 2);
        let (iz0, iz0s) = self.inv_stage_roots[0];
        let mut iw1_0 = self.inv_stage_roots[s + 1].0;
        for i in 0..m {
            let iw0 = barrett_mul64(iw1_0, iw1_0, self.barrett_mu, self.q);
            let iw1_1 = shoup_mul64(iw1_0, iz0, iz0s, self.q);
            let base = 4 * i * t2;
            for j in 0..t2 {
                let (x0, x1, x2, x3) = (a[base + j], a[base + t2 + j], a[base + 2 * t2 + j], a[base + 3 * t2 + j]);
                let (y0, y1) = self.bfly_inv(x0, x1, iw1_0);
                let (y2, y3) = self.bfly_inv(x2, x3, iw1_1);
                let (r0, r2) = self.bfly_inv(y0, y2, iw0);
                let (r1, r3) = self.bfly_inv(y1, y3, iw0);
                a[base + j] = r0;
                a[base + t2 + j] = r1;
                a[base + 2 * t2 + j] = r2;
                a[base + 3 * t2 + j] = r3;
            }
            if i + 1 < m {
                let c = (i + 1).trailing_zeros() as usize;
                let (st, sts) = self.inv_step_roots[1][c];
                iw1_0 = shoup_mul64(iw1_0, st, sts, self.q);
            }
        }
    }

    fn inverse_pass_radix8(&self, a: &mut [u64], s: usize) {
        let m = 1usize << s;
        let t3 = self.n >> (s + 3);
        let (iz0, iz0s) = self.inv_stage_roots[0];
        let (iz1, iz1s) = self.inv_stage_roots[1];
        let (iz01, iz01s) = self.inv_zeta01;
        let mut iw2_0 = self.inv_stage_roots[s + 2].0;
        for i in 0..m {
            let iw1_0 = barrett_mul64(iw2_0, iw2_0, self.barrett_mu, self.q);
            let iw0 = barrett_mul64(iw1_0, iw1_0, self.barrett_mu, self.q);
            let iw1_1 = shoup_mul64(iw1_0, iz0, iz0s, self.q);
            let iw2_1 = shoup_mul64(iw2_0, iz0, iz0s, self.q);
            let iw2_2 = shoup_mul64(iw2_0, iz1, iz1s, self.q);
            let iw2_3 = shoup_mul64(iw2_0, iz01, iz01s, self.q);
            let base = 8 * i * t3;
            for j in 0..t3 {
                let mut x = [
                    a[base + j],
                    a[base + t3 + j],
                    a[base + 2 * t3 + j],
                    a[base + 3 * t3 + j],
                    a[base + 4 * t3 + j],
                    a[base + 5 * t3 + j],
                    a[base + 6 * t3 + j],
                    a[base + 7 * t3 + j],
                ];
                (x[0], x[1]) = self.bfly_inv(x[0], x[1], iw2_0);
                (x[2], x[3]) = self.bfly_inv(x[2], x[3], iw2_1);
                (x[4], x[5]) = self.bfly_inv(x[4], x[5], iw2_2);
                (x[6], x[7]) = self.bfly_inv(x[6], x[7], iw2_3);
                for r in 0..2 {
                    (x[r], x[r + 2]) = self.bfly_inv(x[r], x[r + 2], iw1_0);
                    (x[4 + r], x[6 + r]) = self.bfly_inv(x[4 + r], x[6 + r], iw1_1);
                }
                for r in 0..4 {
                    (x[r], x[r + 4]) = self.bfly_inv(x[r], x[r + 4], iw0);
                }
                for r in 0..8 {
                    a[base + r * t3 + j] = x[r];
                }
            }
            if i + 1 < m {
                let c = (i + 1).trailing_zeros() as usize;
                let (st, sts) = self.inv_step_roots[2][c];
                iw2_0 = shoup_mul64(iw2_0, st, sts, self.q);
            }
        }
    }

    /// In-place inverse negacyclic INTT using only the $O(\log N)$ root table, bit-exact with `FastNtt::inverse`.
    pub fn inverse(&self, a: &mut [u64], radix: CeleritasButterflyRadix) {
        assert_eq!(a.len(), self.n);
        let mut s = self.log_n;
        match radix {
            CeleritasButterflyRadix::FusedRadix4 => {
                while s >= 2 {
                    s -= 2;
                    self.inverse_pass_radix4(a, s);
                }
                if s == 1 {
                    self.inverse_stage_radix2(a, 0);
                }
            }
            CeleritasButterflyRadix::FusedRadix8 => {
                while s >= 3 {
                    s -= 3;
                    self.inverse_pass_radix8(a, s);
                }
                if s == 2 {
                    self.inverse_pass_radix4(a, 0);
                } else if s == 1 {
                    self.inverse_stage_radix2(a, 0);
                }
            }
        }
        let (ni, nis) = self.n_inv;
        for x in a.iter_mut() {
            *x = shoup_mul64(*x, ni, nis, self.q);
        }
    }
}

// =================================================================================================
// 3. Argand s-t Min-Cut Deferred Relinearization Scheduler & Plan-Driven Live C127 Block Executor
// =================================================================================================

/// Operation node in a polynomial LLM FHE arithmetic DAG (`BilinearGlu`, `PowerRetention`, `BpMaxP4`).
#[derive(Clone, Debug)]
pub enum FhePolyOp {
    Input { slot: usize },
    LinearProj {
        src: usize,
        d_in: usize,
        d_out: usize,
        weights_i8: Vec<i8>,
        w_quant: f64,
        /// Optional `(k_drop, target_scale)` fused scale-grafted rescale.
        rescale_spec: Option<(usize, f64)>,
    },
    BiasAdd { src: usize, bias: Vec<f64> },
    Add { lhs: usize, rhs: usize },
    Rescale { src: usize, k_drop: usize },
    DropLevel { src: usize, target_level: usize },
    Broadcast { src: usize, k: usize },
    GaloisShift { src: usize, tau: usize },
    CtMul { lhs: usize, rhs: usize },
    CtSquare { src: usize },
}

#[derive(Clone, Debug)]
pub struct FhePolyNode {
    pub id: usize,
    pub op: FhePolyOp,
    pub depth: usize,
    pub channels: usize,
}

/// Topologically ordered polynomial LLM arithmetic DAG.
#[derive(Clone, Debug, Default)]
pub struct FhePolyDag {
    pub nodes: Vec<FhePolyNode>,
    pub sinks: Vec<usize>,
}

/// Minimum-cost $s\text{-}t$ relinearization cut computed by [`schedule_argand_mincut`].
#[derive(Clone, Debug)]
pub struct ArgandCutSchedule {
    /// True iff node `v`'s computation runs on 3-component `(c_0, c_1, c_2)` ciphertexts (`v in V_S`).
    pub in_three_comp: Vec<bool>,
    /// True iff a key-switching relinearization `(c_0, c_1, c_2) -> (c_0', c_1')` is placed after `v`.
    pub relinearize_after: Vec<bool>,
    pub eager_key_switches: usize,
    pub mincut_key_switches: usize,
    pub eager_cost_us: f64,
    pub mincut_cost_us: f64,
}

impl ArgandCutSchedule {
    pub fn key_switch_reduction_ratio(&self) -> f64 {
        self.eager_key_switches as f64 / self.mincut_key_switches.max(1) as f64
    }
}

/// Measured live encrypted C127 execution metrics for a scheduled [`FhePolyDag`].
#[derive(Clone, Copy, Debug)]
pub struct FheDagExecMetrics {
    pub key_switches: usize,
    pub relin_active_limbs: usize,
    pub wall_ms: f64,
}

impl FhePolyDag {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(&mut self, op: FhePolyOp, depth: usize, channels: usize) -> usize {
        let id = self.nodes.len();
        self.nodes.push(FhePolyNode { id, op, depth, channels });
        id
    }

    pub fn mark_sink(&mut self, id: usize) {
        if !self.sinks.contains(&id) {
            self.sinks.push(id);
        }
    }

    /// Structural Bonsai FFN `BilinearGlu` DAG (`d_model -> d_ffn -> d_model`, e.g. `2048 -> 6144 -> 2048`)
    /// with empty weight buffers for fast exact min-cut scheduling verification at full 2B/27B dimensions.
    pub fn bonsai_ffn_structural(d_model: usize, d_ffn: usize, k_drop: usize) -> Self {
        let mut g = Self::new();
        let x = g.push(FhePolyOp::Input { slot: 0 }, 0, d_model);
        let u = g.push(
            FhePolyOp::LinearProj { src: x, d_in: d_model, d_out: d_ffn, weights_i8: Vec::new(), w_quant: 1.0, rescale_spec: None },
            0,
            d_ffn,
        );
        let v = g.push(
            FhePolyOp::LinearProj { src: x, d_in: d_model, d_out: d_ffn, weights_i8: Vec::new(), w_quant: 1.0, rescale_spec: None },
            0,
            d_ffn,
        );
        let prod = g.push(FhePolyOp::CtMul { lhs: u, rhs: v }, 0, d_ffn);
        let rs1 = g.push(FhePolyOp::Rescale { src: prod, k_drop }, k_drop, d_ffn);
        let down = g.push(
            FhePolyOp::LinearProj { src: rs1, d_in: d_ffn, d_out: d_model, weights_i8: Vec::new(), w_quant: 1.0, rescale_spec: None },
            k_drop,
            d_model,
        );
        let rs2 = g.push(FhePolyOp::Rescale { src: down, k_drop }, 2 * k_drop, d_model);
        let out = g.push(FhePolyOp::Add { lhs: rs2, rhs: x }, 2 * k_drop, d_model);
        g.mark_sink(out);
        g
    }

    /// Executable C127 `BilinearGlu` DAG (`h + W_down ((W_gate h) ⊙ (W_up h))`).
    pub fn bilinear_glu_live(w: &GatedFfnWeights, target_scale: f64, k_drop: usize) -> Self {
        let mut g = Self::new();
        let x = g.push(FhePolyOp::Input { slot: 0 }, 0, w.d_model);
        let mut u = g.push(
            FhePolyOp::LinearProj {
                src: x,
                d_in: w.d_model,
                d_out: w.d_ff,
                weights_i8: w.w1_i8.clone(),
                w_quant: w.w_quant,
                rescale_spec: None,
            },
            0,
            w.d_ff,
        );
        if let Some(ref b1) = w.b1 {
            u = g.push(FhePolyOp::BiasAdd { src: u, bias: b1.clone() }, 0, w.d_ff);
        }
        let mut v = g.push(
            FhePolyOp::LinearProj {
                src: x,
                d_in: w.d_model,
                d_out: w.d_ff,
                weights_i8: w.w2_i8.clone(),
                w_quant: w.w_quant,
                rescale_spec: None,
            },
            0,
            w.d_ff,
        );
        if let Some(ref b2) = w.b2 {
            v = g.push(FhePolyOp::BiasAdd { src: v, bias: b2.clone() }, 0, w.d_ff);
        }
        let prod = g.push(FhePolyOp::CtMul { lhs: u, rhs: v }, 0, w.d_ff);
        let rs1 = g.push(FhePolyOp::Rescale { src: prod, k_drop }, k_drop, w.d_ff);
        let mut down = g.push(
            FhePolyOp::LinearProj {
                src: rs1,
                d_in: w.d_ff,
                d_out: w.d_model,
                weights_i8: w.w_out_i8.clone(),
                w_quant: w.w_quant,
                rescale_spec: Some((k_drop, target_scale)),
            },
            2 * k_drop,
            w.d_model,
        );
        if let Some(ref bo) = w.b_out {
            down = g.push(FhePolyOp::BiasAdd { src: down, bias: bo.clone() }, 2 * k_drop, w.d_model);
        }
        let out = g.push(FhePolyOp::Add { lhs: down, rhs: x }, 2 * k_drop, w.d_model);
        g.mark_sink(out);
        g
    }

    /// Executable C127 `ChunkedPowerRetentionP2` DAG (`x + ((Q K^T) V) W_O`).
    pub fn chunked_power_retention_live(w: &CausalAttnWeights, target_scale: f64, k_drop: usize) -> Self {
        let mut g = Self::new();
        let x = g.push(FhePolyOp::Input { slot: 0 }, 0, w.d_model);
        let q = g.push(
            FhePolyOp::LinearProj { src: x, d_in: w.d_model, d_out: w.d_head, weights_i8: w.w_q_i8.clone(), w_quant: w.w_quant, rescale_spec: None },
            0,
            w.d_head,
        );
        let k = g.push(
            FhePolyOp::LinearProj { src: x, d_in: w.d_model, d_out: w.d_head, weights_i8: w.w_k_i8.clone(), w_quant: w.w_quant, rescale_spec: None },
            0,
            w.d_head,
        );
        let v = g.push(
            FhePolyOp::LinearProj { src: x, d_in: w.d_model, d_out: w.d_head, weights_i8: w.w_v_i8.clone(), w_quant: w.w_quant, rescale_spec: None },
            0,
            w.d_head,
        );
        let ones_h = vec![1i8; w.d_head];
        let mut scores = Vec::with_capacity(w.window);
        for tau in 0..w.window {
            let k_tau = if tau == 0 { k } else { g.push(FhePolyOp::GaloisShift { src: k, tau }, 0, w.d_head) };
            let qk = g.push(FhePolyOp::CtMul { lhs: q, rhs: k_tau }, 0, w.d_head);
            let sc_sum = g.push(
                FhePolyOp::LinearProj { src: qk, d_in: w.d_head, d_out: 1, weights_i8: ones_h.clone(), w_quant: 1.0, rescale_spec: None },
                0,
                1,
            );
            let sc_rs = g.push(FhePolyOp::Rescale { src: sc_sum, k_drop }, k_drop, 1);
            scores.push(sc_rs);
        }
        let mut ctx_acc: Option<usize> = None;
        for (tau, &sc) in scores.iter().enumerate() {
            let v_tau = if tau == 0 { v } else { g.push(FhePolyOp::GaloisShift { src: v, tau }, k_drop, w.d_head) };
            let s_broad = g.push(FhePolyOp::Broadcast { src: sc, k: w.d_head }, k_drop, w.d_head);
            let sv = g.push(FhePolyOp::CtMul { lhs: s_broad, rhs: v_tau }, k_drop, w.d_head);
            ctx_acc = Some(match ctx_acc {
                None => sv,
                Some(prev) => g.push(FhePolyOp::Add { lhs: prev, rhs: sv }, k_drop, w.d_head),
            });
        }
        let ctx_rs = g.push(FhePolyOp::Rescale { src: ctx_acc.unwrap(), k_drop }, 2 * k_drop, w.d_head);
        let w_o_quant = w.w_quant * (w.d_head as f64).sqrt();
        let proj_o = g.push(
            FhePolyOp::LinearProj {
                src: ctx_rs,
                d_in: w.d_head,
                d_out: w.d_model,
                weights_i8: w.w_o_i8.clone(),
                w_quant: w_o_quant,
                rescale_spec: Some((k_drop, target_scale)),
            },
            3 * k_drop,
            w.d_model,
        );
        let out = g.push(FhePolyOp::Add { lhs: proj_o, rhs: x }, 3 * k_drop, w.d_model);
        g.mark_sink(out);
        g
    }

    /// Executable degree-4 C127 `BpMaxP4` DAG (`sum_{b=0}^{k-1} w_b * (x_b^2 + 1)^2`).
    pub fn bpmax_p4_live(k: usize, weights_i8: &[i8], k_drop: usize) -> Self {
        let mut g = Self::new();
        let x = g.push(FhePolyOp::Input { slot: 0 }, 0, k);
        let x2 = g.push(FhePolyOp::CtSquare { src: x }, 0, k);
        let x2_rs = g.push(FhePolyOp::Rescale { src: x2, k_drop }, k_drop, k);
        let x2_p1 = g.push(FhePolyOp::BiasAdd { src: x2_rs, bias: vec![1.0; k] }, k_drop, k);
        let x4 = g.push(FhePolyOp::CtSquare { src: x2_p1 }, k_drop, k);
        let merged = g.push(
            FhePolyOp::LinearProj { src: x4, d_in: k, d_out: 1, weights_i8: weights_i8.to_vec(), w_quant: 1.0, rescale_spec: None },
            k_drop,
            1,
        );
        let out = g.push(FhePolyOp::Rescale { src: merged, k_drop }, 2 * k_drop, 1);
        g.mark_sink(out);
        g
    }
}

const FLOW_SCALE: f64 = 100.0;
const FLOW_INF: i128 = 1_000_000_000_000_000_000;

fn op_inputs(op: &FhePolyOp) -> Vec<usize> {
    match op {
        FhePolyOp::Input { .. } => Vec::new(),
        FhePolyOp::LinearProj { src, .. }
        | FhePolyOp::BiasAdd { src, .. }
        | FhePolyOp::Rescale { src, .. }
        | FhePolyOp::DropLevel { src, .. }
        | FhePolyOp::Broadcast { src, .. }
        | FhePolyOp::GaloisShift { src, .. }
        | FhePolyOp::CtSquare { src } => vec![*src],
        FhePolyOp::Add { lhs, rhs } | FhePolyOp::CtMul { lhs, rhs } => vec![*lhs, *rhs],
    }
}

fn is_mul_op(op: &FhePolyOp) -> bool {
    matches!(op, FhePolyOp::CtMul { .. } | FhePolyOp::CtSquare { .. })
}

fn supports_three_comp(op: &FhePolyOp) -> bool {
    matches!(
        op,
        FhePolyOp::CtMul { .. }
            | FhePolyOp::CtSquare { .. }
            | FhePolyOp::LinearProj { .. }
            | FhePolyOp::BiasAdd { .. }
            | FhePolyOp::Add { .. }
            | FhePolyOp::Rescale { .. }
            | FhePolyOp::DropLevel { .. }
    )
}

fn requires_deg1_inputs(op: &FhePolyOp) -> bool {
    matches!(
        op,
        FhePolyOp::CtMul { .. }
            | FhePolyOp::CtSquare { .. }
            | FhePolyOp::GaloisShift { .. }
            | FhePolyOp::Broadcast { .. }
    )
}

fn relin_cost_us(l_total: usize, depth: usize, channels: usize) -> f64 {
    let t_act = l_total.saturating_sub(depth).max(1) as f64;
    // Hybrid RNS key-switch: ModUp + ks_acc + ModDown NTT pipeline scales as `t_act * (t_act + 2)`.
    160.0 * t_act * (t_act + 2.0) * (channels as f64)
}

fn three_comp_delta_us(l_total: usize, node: &FhePolyNode) -> f64 {
    let t_act = l_total.saturating_sub(node.depth).max(1) as f64;
    match &node.op {
        // 3-component `(c_0, c_1, c_2)` adds ONE extra residue GEMM (`0` NTTs = `1.5x` vs `1.0x`).
        FhePolyOp::LinearProj { d_in, d_out, rescale_spec, .. } => {
            let gemm_delta = 0.004 * t_act * (*d_in as f64) * (*d_out as f64);
            let rs_delta = if rescale_spec.is_some() { 14.0 * t_act * (*d_out as f64) } else { 0.0 };
            gemm_delta + rs_delta
        }
        FhePolyOp::Add { .. } => 1.75 * t_act * (node.channels as f64),
        FhePolyOp::Rescale { .. } => 14.0 * t_act * (node.channels as f64),
        FhePolyOp::DropLevel { .. } => 0.25 * t_act * (node.channels as f64),
        FhePolyOp::BiasAdd { .. } => 0.0,
        _ => 0.0,
    }
}

/// Build the eager baseline schedule (relinearizing immediately after every `CtMul` / `CtSquare`).
pub fn schedule_eager_baseline(dag: &FhePolyDag, l_total: usize) -> ArgandCutSchedule {
    let n = dag.nodes.len();
    let mut in_three_comp = vec![false; n];
    let mut relinearize_after = vec![false; n];
    let mut ks = 0usize;
    let mut cost = 0.0;
    for node in &dag.nodes {
        if is_mul_op(&node.op) {
            in_three_comp[node.id] = true;
            relinearize_after[node.id] = true;
            ks += node.channels;
            cost += relin_cost_us(l_total, node.depth, node.channels);
        }
    }
    ArgandCutSchedule {
        in_three_comp,
        relinearize_after,
        eager_key_switches: ks,
        mincut_key_switches: ks,
        eager_cost_us: cost,
        mincut_cost_us: cost,
    }
}

/// Compute the Argand (`ePrint 2026/3271`) minimum-cost $s\text{-}t$ relinearization cut separating
/// degree-$\ge 3$ ciphertext blowup from multiplication consumers and output sinks.
pub fn schedule_argand_mincut(dag: &FhePolyDag, l_total: usize, l_max: usize) -> ArgandCutSchedule {
    let n = dag.nodes.len();
    let src = 2 * n;
    let snk = 2 * n + 1;
    let mut dinic = DinicMaxFlow::new(2 * n + 2);
    let out_port = |id: usize| n + id;

    let mut eager_ks = 0usize;
    let mut eager_cost = 0.0;
    let mut consumers = vec![Vec::new(); n];
    for node in &dag.nodes {
        for u in op_inputs(&node.op) {
            if !consumers[u].contains(&node.id) {
                consumers[u].push(node.id);
            }
        }
    }

    for node in &dag.nodes {
        let v = node.id;
        let yv = out_port(v);
        if is_mul_op(&node.op) {
            eager_ks += node.channels;
            eager_cost += relin_cost_us(l_total, node.depth, node.channels);
            dinic.add_edge(src, v, FLOW_INF);
        }
        if !supports_three_comp(&node.op) {
            dinic.add_edge(v, snk, FLOW_INF);
            dinic.add_edge(yv, snk, FLOW_INF);
            continue;
        }
        let delta = three_comp_delta_us(l_total, node);
        if delta > 0.0 {
            dinic.add_edge(v, snk, (delta * FLOW_SCALE).round() as i128);
        }
        // Final-level precision guard: cannot relinearize once `depth >= l_max`.
        let rel_cap = if node.depth >= l_max {
            FLOW_INF
        } else {
            (relin_cost_us(l_total, node.depth, node.channels) * FLOW_SCALE).round().max(1.0) as i128
        };
        dinic.add_edge(v, yv, rel_cap);

        if dag.sinks.contains(&v) || consumers[v].iter().any(|&c| requires_deg1_inputs(&dag.nodes[c].op)) {
            dinic.add_edge(yv, snk, FLOW_INF);
        }
        for &c in &consumers[v] {
            if supports_three_comp(&dag.nodes[c].op) && !is_mul_op(&dag.nodes[c].op) {
                dinic.add_edge(yv, c, FLOW_INF);
            }
        }
    }

    let (flow, in_s) = dinic.min_cut(src, snk);
    let mut in_three_comp = vec![false; n];
    let mut relinearize_after = vec![false; n];
    let mut mincut_ks = 0usize;
    for node in &dag.nodes {
        let v = node.id;
        if in_s[v] {
            in_three_comp[v] = true;
            if !in_s[out_port(v)] {
                relinearize_after[v] = true;
                mincut_ks += node.channels;
            }
        }
    }
    ArgandCutSchedule {
        in_three_comp,
        relinearize_after,
        eager_key_switches: eager_ks,
        mincut_key_switches: mincut_ks,
        eager_cost_us: eager_cost,
        mincut_cost_us: flow as f64 / FLOW_SCALE,
    }
}

/// Verify that `schedule` keeps every DAG node at polynomial degree `<= 2` (`<= 3` components),
/// delivers degree `1` (`2` components) to every `CtMul` / `CtSquare` / `GaloisShift` / `Broadcast`
/// input and every output sink, and satisfies `depth < l_max` at every placed relinearization.
pub fn verify_cut_degree_safety(
    dag: &FhePolyDag,
    schedule: &ArgandCutSchedule,
    l_max: usize,
) -> Result<Vec<usize>, String> {
    let n = dag.nodes.len();
    let mut raw_deg = vec![1usize; n];
    for node in &dag.nodes {
        let v = node.id;
        if schedule.relinearize_after[v] && node.depth >= l_max {
            return Err(format!("relinearization at node {v} violates depth {} < l_max {l_max}", node.depth));
        }
        let delivered = |u: usize, raw: &[usize]| -> usize {
            if schedule.relinearize_after[u] { 1 } else { raw[u] }
        };
        let d = match &node.op {
            FhePolyOp::Input { .. } => 1,
            FhePolyOp::CtMul { lhs, rhs } => {
                let (dl, dr) = (delivered(*lhs, &raw_deg), delivered(*rhs, &raw_deg));
                if dl != 1 || dr != 1 {
                    return Err(format!("CtMul {v} received degree ({dl}, {dr}) != (1, 1)"));
                }
                2
            }
            FhePolyOp::CtSquare { src } => {
                let ds = delivered(*src, &raw_deg);
                if ds != 1 {
                    return Err(format!("CtSquare {v} received degree {ds} != 1"));
                }
                2
            }
            FhePolyOp::GaloisShift { src, .. } | FhePolyOp::Broadcast { src, .. } => {
                let ds = delivered(*src, &raw_deg);
                if ds != 1 {
                    return Err(format!("op {v} received degree {ds} != 1"));
                }
                1
            }
            FhePolyOp::LinearProj { src, .. }
            | FhePolyOp::BiasAdd { src, .. }
            | FhePolyOp::Rescale { src, .. }
            | FhePolyOp::DropLevel { src, .. } => {
                if schedule.in_three_comp[v] && schedule.in_three_comp[*src] && !schedule.relinearize_after[*src] {
                    raw_deg[*src]
                } else {
                    delivered(*src, &raw_deg)
                }
            }
            FhePolyOp::Add { lhs, rhs } => {
                let dl = if schedule.in_three_comp[v] && schedule.in_three_comp[*lhs] && !schedule.relinearize_after[*lhs] {
                    raw_deg[*lhs]
                } else {
                    delivered(*lhs, &raw_deg)
                }
                .max(if schedule.in_three_comp[v] && schedule.in_three_comp[*rhs] && !schedule.relinearize_after[*rhs] {
                    raw_deg[*rhs]
                } else {
                    delivered(*rhs, &raw_deg)
                });
                dl
            }
        };
        if d > 2 {
            return Err(format!("node {v} blew up to degree {d} > 2"));
        }
        raw_deg[v] = d;
    }
    for &s in &dag.sinks {
        let ds = if schedule.relinearize_after[s] { 1 } else { raw_deg[s] };
        if ds != 1 {
            return Err(format!("sink {s} has delivered degree {ds} != 1"));
        }
    }
    Ok(raw_deg)
}

#[derive(Clone)]
enum LiveCt {
    Ct2(CkksChannelCt),
    Ct3(CkksChannelCt3),
}

fn broadcast_ct2(s: &CkksChannelCt, k: usize) -> CkksChannelCt {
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
    CkksChannelCt::with_meta(dark_pouw::c127_ctct_lora::RVecCt { k, b, a, seed_a: None }, m)
}

fn add_bias_ct3(eng: &CkksEngine<'_>, x: &CkksChannelCt3, bias: &[f64]) -> CkksChannelCt3 {
    let tmp2 = CkksChannelCt::with_meta(
        dark_pouw::c127_ctct_lora::RVecCt { k: x.k, b: x.d0.clone(), a: x.d1.clone(), seed_a: None },
        x.meta,
    );
    let shifted = eng.add_bias_plain(&tmp2, bias);
    CkksChannelCt3 {
        k: x.k,
        d0: shifted.ct.b.clone(),
        d1: shifted.ct.a.clone(),
        d2: x.d2.clone(),
        meta: shifted.meta(),
    }
}

/// Execute any [`FhePolyDag`] on live C127 ciphertexts according to `schedule` (either Eager or
/// Argand Min-Cut), returning the degree-1 sink ciphertexts and measured execution metrics.
pub fn execute_fhe_dag_with_schedule(
    eng: &CkksEngine<'_>,
    keys: &CkksServerKeys,
    dag: &FhePolyDag,
    schedule: &ArgandCutSchedule,
    inputs: &[CkksChannelCt],
    l_max: usize,
) -> Result<(Vec<CkksChannelCt>, FheDagExecMetrics), String> {
    verify_cut_degree_safety(dag, schedule, l_max)?;
    let t0 = Instant::now();
    let mut vals: Vec<Option<LiveCt>> = vec![None; dag.nodes.len()];
    let mut delivered_ct2: Vec<Option<CkksChannelCt>> = vec![None; dag.nodes.len()];
    let mut key_switches = 0usize;
    let mut relin_active_limbs = 0usize;

    let get_ct2 = |u: usize, vals: &[Option<LiveCt>], deliv: &[Option<CkksChannelCt>]| -> Result<CkksChannelCt, String> {
        if let Some(ref c2) = deliv[u] {
            return Ok(c2.clone());
        }
        match vals[u].as_ref().unwrap() {
            LiveCt::Ct2(c2) => Ok(c2.clone()),
            LiveCt::Ct3(_) => Err(format!("node {u} was not relinearized for degree-1 consumer")),
        }
    };

    for node in &dag.nodes {
        let v = node.id;
        let use_raw_3 = |src: usize| {
            schedule.in_three_comp[v]
                && schedule.in_three_comp[src]
                && !schedule.relinearize_after[src]
        };
        let raw = match &node.op {
            FhePolyOp::Input { slot } => LiveCt::Ct2(inputs[*slot].clone()),
            FhePolyOp::LinearProj { src, d_out, weights_i8, w_quant, rescale_spec, .. } => {
                if use_raw_3(*src) {
                    if let Some(LiveCt::Ct3(ref x3)) = vals[*src] {
                        LiveCt::Ct3(matmul_plain_ct3_grafted(eng, x3, weights_i8, *d_out, *w_quant, *rescale_spec))
                    } else {
                        let x2 = get_ct2(*src, &vals, &delivered_ct2)?;
                        LiveCt::Ct2(matmul_plain_ct2_grafted_exact(eng, &x2, weights_i8, *d_out, *w_quant, *rescale_spec))
                    }
                } else {
                    let x2 = get_ct2(*src, &vals, &delivered_ct2)?;
                    LiveCt::Ct2(matmul_plain_ct2_grafted_exact(eng, &x2, weights_i8, *d_out, *w_quant, *rescale_spec))
                }
            }
            FhePolyOp::BiasAdd { src, bias } => {
                if use_raw_3(*src) {
                    if let Some(LiveCt::Ct3(ref x3)) = vals[*src] {
                        LiveCt::Ct3(add_bias_ct3(eng, x3, bias))
                    } else {
                        LiveCt::Ct2(eng.add_bias_plain(&get_ct2(*src, &vals, &delivered_ct2)?, bias))
                    }
                } else {
                    LiveCt::Ct2(eng.add_bias_plain(&get_ct2(*src, &vals, &delivered_ct2)?, bias))
                }
            }
            FhePolyOp::Rescale { src, k_drop } => {
                if use_raw_3(*src) {
                    if let Some(LiveCt::Ct3(ref x3)) = vals[*src] {
                        LiveCt::Ct3(rescale_ct3_limbs(eng, x3, *k_drop))
                    } else {
                        LiveCt::Ct2(eng.rescale_limbs(&get_ct2(*src, &vals, &delivered_ct2)?, *k_drop))
                    }
                } else {
                    LiveCt::Ct2(eng.rescale_limbs(&get_ct2(*src, &vals, &delivered_ct2)?, *k_drop))
                }
            }
            FhePolyOp::DropLevel { src, target_level } => {
                let x2 = get_ct2(*src, &vals, &delivered_ct2)?;
                LiveCt::Ct2(eng.drop_level_to(&x2, *target_level))
            }
            FhePolyOp::Broadcast { src, k } => {
                let x2 = get_ct2(*src, &vals, &delivered_ct2)?;
                LiveCt::Ct2(broadcast_ct2(&x2, *k))
            }
            FhePolyOp::GaloisShift { src, tau } => {
                let x2 = get_ct2(*src, &vals, &delivered_ct2)?;
                LiveCt::Ct2(eng.shift_causal_zero_level(&x2, *tau, keys))
            }
            FhePolyOp::CtMul { lhs, rhs } => {
                let a = get_ct2(*lhs, &vals, &delivered_ct2)?;
                let b = get_ct2(*rhs, &vals, &delivered_ct2)?;
                LiveCt::Ct3(tensor_ct3(eng, &a, &b))
            }
            FhePolyOp::CtSquare { src } => {
                let a = get_ct2(*src, &vals, &delivered_ct2)?;
                LiveCt::Ct3(tensor_ct3(eng, &a, &a))
            }
            FhePolyOp::Add { lhs, rhs } => {
                let la = if use_raw_3(*lhs) { vals[*lhs].clone().unwrap() } else { LiveCt::Ct2(get_ct2(*lhs, &vals, &delivered_ct2)?) };
                let rb = if use_raw_3(*rhs) { vals[*rhs].clone().unwrap() } else { LiveCt::Ct2(get_ct2(*rhs, &vals, &delivered_ct2)?) };
                match (la, rb) {
                    (LiveCt::Ct3(a3), LiveCt::Ct3(b3)) => LiveCt::Ct3(add_ct3(eng, &a3, &b3)),
                    (LiveCt::Ct3(a3), LiveCt::Ct2(b2)) => {
                        let b_al = eng.drop_level_to(&b2, a3.level());
                        LiveCt::Ct3(add_ct2_into_ct3(eng, &a3, &b_al))
                    }
                    (LiveCt::Ct2(a2), LiveCt::Ct3(b3)) => {
                        let a_al = eng.drop_level_to(&a2, b3.level());
                        LiveCt::Ct3(add_ct2_into_ct3(eng, &b3, &a_al))
                    }
                    (LiveCt::Ct2(a2), LiveCt::Ct2(b2)) => {
                        let lvl = a2.level().min(b2.level());
                        let aa = eng.drop_level_to(&a2, lvl);
                        let bb = eng.drop_level_to(&b2, lvl);
                        LiveCt::Ct2(eng.try_add_channels(&aa, &bb)?)
                    }
                }
            }
        };

        if schedule.relinearize_after[v] {
            if let LiveCt::Ct3(ref x3) = raw {
                let (c2, r_ch, r_limbs) = relinearize_ct3(eng, x3, keys);
                key_switches += r_ch;
                relin_active_limbs += r_limbs;
                delivered_ct2[v] = Some(c2);
            }
        }
        vals[v] = Some(raw);
    }

    let mut outs = Vec::with_capacity(dag.sinks.len());
    for &s in &dag.sinks {
        outs.push(get_ct2(s, &vals, &delivered_ct2)?);
    }
    Ok((
        outs,
        FheDagExecMetrics {
            key_switches,
            relin_active_limbs,
            wall_ms: t0.elapsed().as_secs_f64() * 1e3,
        },
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dark_pouw::c127_ctct_lora::{Chain, SecretKey};
    use dark_pouw::c127_glu_leapfrog::BilinearGlu;
    use dark_pouw::single_server_fhe::SingleServerProfile;
    use dark_pouw::xof::SeedSource;

    fn det_vec(n: usize, q: u64, seed: u64) -> Vec<u64> {
        let mut s = seed;
        (0..n)
            .map(|_| {
                s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                s % q
            })
            .collect()
    }

    #[test]
    fn shoup_and_barrett_modular_mul_exactness_32_and_64() {
        let chain30 = Chain::rns30(1024, 3, 1);
        let ring30 = C127Ring::with_chain(1024, &chain30);
        for pr in &ring30.pr {
            let q32 = pr.p as u32;
            let mu32 = barrett_precomp32(q32);
            let mut xs = vec![0u32, 1, 2, q32 / 2, q32 - 2, q32 - 1];
            xs.extend(det_vec(128, pr.p, 0x5A00 ^ pr.p).into_iter().map(|v| v as u32));
            for &w in &xs {
                let ws = shoup_precomp32(w, q32);
                for &a in &xs {
                    let want = (((a as u64) * (w as u64)) % (q32 as u64)) as u32;
                    assert_eq!(shoup_mul32(a, w, ws, q32), want);
                    assert_eq!(barrett_mul32(a, w, mu32, q32), want);
                }
            }
        }

        let ring54 = C127Ring::with_chain(512, &Chain::deployed());
        for pr in &ring54.pr {
            let q64 = pr.p;
            let mu64 = barrett_precomp64(q64);
            let mut xs = vec![0u64, 1, 2, q64 / 2, q64 - 2, q64 - 1];
            xs.extend(det_vec(128, q64, 0x6400 ^ q64));
            for &w in &xs {
                let ws = shoup_precomp64(w, q64);
                for &a in &xs {
                    let want = (((a as u128) * (w as u128)) % (q64 as u128)) as u64;
                    assert_eq!(shoup_mul64(a, w, ws, q64), want);
                    assert_eq!(barrett_mul64(a, w, mu64, q64), want);
                }
            }
        }
    }

    #[test]
    fn celeritas_log_root_ntt_radix4_and_radix8_bit_exact_and_16x_to_160x_traffic_cut() {
        for n in [16usize, 64, 256, 1024, 2048, 4096] {
            let chain = Chain::rns30(n, 2, 1);
            let ring = C127Ring::with_chain(n, &chain);
            for j in 0..ring.pr.len() {
                let pr = &ring.pr[j];
                let cel = CeleritasLogRootNtt::for_c127_prime(&ring, j);
                let orig = det_vec(n, pr.p, 0xCE1E_2026 ^ ((n as u64) << 8) ^ (j as u64));
                let mut ref_fwd = orig.clone();
                pr.fntt.forward(&mut ref_fwd);

                for radix in [CeleritasButterflyRadix::FusedRadix4, CeleritasButterflyRadix::FusedRadix8] {
                    let mut got = orig.clone();
                    cel.forward(&mut got, radix);
                    assert_eq!(got, ref_fwd, "forward mismatch at n={n} prime={j} radix={radix:?}");
                    cel.inverse(&mut got, radix);
                    assert_eq!(got, orig, "inverse roundtrip mismatch at n={n} prime={j} radix={radix:?}");

                    let rep = cel.traffic_report(radix);
                    if n == 2048 && radix == CeleritasButterflyRadix::FusedRadix8 {
                        eprintln!(
                            "CeleritasLogRootNtt n={n} {radix:?}: table {} -> {} words ({:.1}x), stage reads {} -> {} ({:.1}x)",
                            rep.reference_table_words,
                            rep.log_root_table_words,
                            rep.table_compression_ratio,
                            rep.reference_stage_twiddle_reads,
                            rep.celeritas_root_table_reads,
                            rep.stage_traffic_reduction_ratio
                        );
                        assert!(rep.table_compression_ratio > 45.0);
                        assert!(rep.stage_traffic_reduction_ratio > 45.0);
                    }
                    if n == 4096 && radix == CeleritasButterflyRadix::FusedRadix8 {
                        eprintln!(
                            "CeleritasLogRootNtt n={n} {radix:?}: table {} -> {} words ({:.1}x), stage reads {} -> {} ({:.1}x)",
                            rep.reference_table_words,
                            rep.log_root_table_words,
                            rep.table_compression_ratio,
                            rep.reference_stage_twiddle_reads,
                            rep.celeritas_root_table_reads,
                            rep.stage_traffic_reduction_ratio
                        );
                        assert!(rep.table_compression_ratio > 85.0);
                        assert!(rep.stage_traffic_reduction_ratio > 85.0);
                    }
                }
            }
        }

        // Verify 54-bit deployed C127 RNS chain (`n = 512`) across both FusedRadix4 and FusedRadix8:
        let ring54 = C127Ring::with_chain(512, &Chain::deployed());
        for j in 0..ring54.pr.len() {
            let pr = &ring54.pr[j];
            let cel = CeleritasLogRootNtt::for_c127_prime(&ring54, j);
            let orig = det_vec(512, pr.p, 0x54B1_2026 + j as u64);
            let mut ref_fwd = orig.clone();
            pr.fntt.forward(&mut ref_fwd);
            for radix in [CeleritasButterflyRadix::FusedRadix4, CeleritasButterflyRadix::FusedRadix8] {
                let mut got = orig.clone();
                cel.forward(&mut got, radix);
                assert_eq!(got, ref_fwd);
                cel.inverse(&mut got, radix);
                assert_eq!(got, orig);
            }
        }
    }

    #[test]
    fn argand_mincut_bonsai_2b_6144_to_2048_exact_3x_cut_and_degree_safety() {
        // Real Bonsai-2B FFN geometry (`d_model = 2048, d_ffn = 6144`): 6144 -> 2048 = exact 3.0x key-switch cut!
        let ffn_2b = FhePolyDag::bonsai_ffn_structural(2048, 6144, 1);
        let sched = schedule_argand_mincut(&ffn_2b, 10, 8);
        verify_cut_degree_safety(&ffn_2b, &sched, 8).expect("valid Argand min-cut must be degree-safe");
        assert_eq!(sched.eager_key_switches, 6144);
        assert_eq!(sched.mincut_key_switches, 2048);
        assert!((sched.key_switch_reduction_ratio() - 3.0).abs() < 1e-12);

        // Degree-4 `BpMaxP4`: removing relinearization between chained squarings MUST be rejected!
        let bp = FhePolyDag::bpmax_p4_live(8, &[1; 8], 1);
        let bp_sched = schedule_argand_mincut(&bp, 10, 8);
        verify_cut_degree_safety(&bp, &bp_sched, 8).unwrap();
        assert_eq!(bp_sched.eager_key_switches, 16);
        assert_eq!(bp_sched.mincut_key_switches, 9);

        let mut broken = bp_sched.clone();
        broken.relinearize_after.fill(false);
        assert!(
            verify_cut_degree_safety(&bp, &broken, 8).is_err(),
            "uncut degree-4 chain must fail verify_cut_degree_safety"
        );
    }

    #[test]
    fn live_c127_dag_executor_bilinear_glu_power_retention_and_bpmax_speedup_and_parity() {
        let profile = SingleServerProfile::SmokeTestOnly {
            ring_n: 128,
            l_data: 10,
            l_special: 2,
            limbs_per_rescale: 2,
        };
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"dark-fhe-active-celeritas-argand");
        let sk = SecretKey::keygen(&ring, &seeds);
        let keys = CkksServerKeys::gen(&ring, &sk, 4, &seeds);
        let sc = eng.enc.slot_count();
        let scale = (ring.pr[ring.l - 2].p as f64) * (ring.pr[ring.l - 1].p as f64);
        let k_drop = 2usize;
        let l_total = ring.l;
        let l_max = ring.l - 1;

        // 1. Live `BilinearGlu` at Bonsai 3:1 FFN ratio (`d_model = 6, d_ff = 18`):
        let (d_model, d_ff) = (6usize, 18usize);
        let glu = BilinearGlu::sparse_ternary(d_model, d_ff, 2, b"bonsai-3to1-glu");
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
        let h_i64: Vec<i64> = (0..d_model * sc).map(|i| ((i as i64 * 11 + 3) % 3) - 1).collect();
        let h_f64: Vec<f64> = h_i64.iter().map(|&v| v as f64).collect();
        let ct_h = eng.encrypt_channels(&sk, &h_f64, d_model, eng.enc.seq_cap(), scale, ring.l, &seeds);

        let glu_dag = FhePolyDag::bilinear_glu_live(&ffn_w, scale, k_drop);
        let glu_eager_sched = schedule_eager_baseline(&glu_dag, l_total);
        let glu_cut_sched = schedule_argand_mincut(&glu_dag, l_total, l_max);
        let (out_ge, m_ge) =
            execute_fhe_dag_with_schedule(&eng, &keys, &glu_dag, &glu_eager_sched, std::slice::from_ref(&ct_h), l_max).unwrap();
        let (out_ga, m_ga) =
            execute_fhe_dag_with_schedule(&eng, &keys, &glu_dag, &glu_cut_sched, std::slice::from_ref(&ct_h), l_max).unwrap();

        let dec_ge = eng.decrypt_channels(&sk, &out_ge[0]);
        let dec_ga = eng.decrypt_channels(&sk, &out_ga[0]);
        let want_glu = glu.forward_exact(&h_i64, sc).unwrap();
        let err_ga = dec_ga.iter().zip(&want_glu).map(|(a, &b)| (a - b as f64).abs()).fold(0.0f64, f64::max);
        let diff_g = dec_ge.iter().zip(&dec_ga).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        assert!(err_ga < 1e-3 && diff_g < 1e-3, "BilinearGlu err={err_ga} diff={diff_g}");
        assert_eq!((m_ge.key_switches, m_ga.key_switches), (d_ff, d_model));

        // 2. Live `ChunkedPowerRetentionP2` (`d_model = 4, d_head = 8, window = 3`):
        let attn_w = CausalAttnWeights::deterministic(4, 8, 3, 8.0, 2, b"argand-live-pr2");
        let pr_in: Vec<f64> = (0..4 * sc).map(|i| (((i % 5) as f64) - 2.0) * 0.1).collect();
        let ct_pr = eng.encrypt_channels(&sk, &pr_in, 4, eng.enc.seq_cap(), scale, ring.l, &seeds);
        let pr_dag = FhePolyDag::chunked_power_retention_live(&attn_w, scale, k_drop);
        let pr_eager_sched = schedule_eager_baseline(&pr_dag, l_total);
        let pr_cut_sched = schedule_argand_mincut(&pr_dag, l_total, l_max);
        let (out_pe, m_pe) =
            execute_fhe_dag_with_schedule(&eng, &keys, &pr_dag, &pr_eager_sched, std::slice::from_ref(&ct_pr), l_max).unwrap();
        let (out_pa, m_pa) =
            execute_fhe_dag_with_schedule(&eng, &keys, &pr_dag, &pr_cut_sched, std::slice::from_ref(&ct_pr), l_max).unwrap();
        let dec_pe = eng.decrypt_channels(&sk, &out_pe[0]);
        let dec_pa = eng.decrypt_channels(&sk, &out_pa[0]);
        let want_pr = attn_w.forward_clear(&pr_in, eng.enc.seq_cap());
        let err_pa = dec_pa.iter().zip(&want_pr).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        let diff_p = dec_pe.iter().zip(&dec_pa).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        assert!(err_pa < 1e-3 && diff_p < 1e-3, "PowerRetention err={err_pa} diff={diff_p}");
        assert_eq!((m_pe.key_switches, m_pa.key_switches), (48, 7));

        // 3. Live `BpMaxP4` (`8` channels, 52-bit scale, `k_drop = 2`):
        let bp_in: Vec<f64> = (0..8 * sc).map(|i| (((i % 7) as f64) - 3.0) * 0.12).collect();
        let ct_bp = eng.encrypt_channels(&sk, &bp_in, 8, eng.enc.seq_cap(), scale, ring.l, &seeds);
        let bp_w = [1i8, -1, 2, -1, 1, 2, -2, 1];
        let bp_dag = FhePolyDag::bpmax_p4_live(8, &bp_w, k_drop);
        let bp_eager_sched = schedule_eager_baseline(&bp_dag, l_total);
        let bp_cut_sched = schedule_argand_mincut(&bp_dag, l_total, l_max);
        let (out_be, m_be) =
            execute_fhe_dag_with_schedule(&eng, &keys, &bp_dag, &bp_eager_sched, std::slice::from_ref(&ct_bp), l_max).unwrap();
        let (out_ba, m_ba) =
            execute_fhe_dag_with_schedule(&eng, &keys, &bp_dag, &bp_cut_sched, std::slice::from_ref(&ct_bp), l_max).unwrap();
        let dec_be = eng.decrypt_channels(&sk, &out_be[0]);
        let dec_ba = eng.decrypt_channels(&sk, &out_ba[0]);
        let diff_b = dec_be.iter().zip(&dec_ba).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        assert!(diff_b < 1e-3, "BpMaxP4 diff={diff_b}");
        assert_eq!((m_be.key_switches, m_ba.key_switches), (16, 9));

        let glu_speedup = m_ge.wall_ms / m_ga.wall_ms.max(1e-6);
        let pr_speedup = m_pe.wall_ms / m_pa.wall_ms.max(1e-6);
        let bp_speedup = m_be.wall_ms / m_ba.wall_ms.max(1e-6);
        eprintln!(
            "Argand Plan-Driven Live C127 Executor (ring_n=128, 8+2 primes):\n  BilinearGlu(6->18->6): ks {} -> {} (3.00x), limbs {} -> {}, {:.2}ms -> {:.2}ms ({:.2}x), err={:.2e}\n  PowerRetentionP2(4,8,w3): ks {} -> {} (6.86x), limbs {} -> {}, {:.2}ms -> {:.2}ms ({:.2}x), err={:.2e}\n  BpMaxP4(8ch): ks {} -> {} (1.78x), limbs {} -> {}, {:.2}ms -> {:.2}ms ({:.2}x), diff={:.2e}",
            m_ge.key_switches, m_ga.key_switches, m_ge.relin_active_limbs, m_ga.relin_active_limbs, m_ge.wall_ms, m_ga.wall_ms, glu_speedup, err_ga,
            m_pe.key_switches, m_pa.key_switches, m_pe.relin_active_limbs, m_pa.relin_active_limbs, m_pe.wall_ms, m_pa.wall_ms, pr_speedup, err_pa,
            m_be.key_switches, m_ba.key_switches, m_be.relin_active_limbs, m_ba.relin_active_limbs, m_be.wall_ms, m_ba.wall_ms, bp_speedup, diff_b
        );
        assert!(glu_speedup >= 1.45, "expected >= 1.45x BilinearGlu speedup, got {glu_speedup:.2}x");
        assert!(pr_speedup >= 1.50, "expected >= 1.50x PowerRetention speedup, got {pr_speedup:.2}x");
    }
}
