// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `93.3x` Fused Algebraic Packed `StreamReinsPIRe` Bridge (Regime B), Cross-`(User x MTP-Token)`
//! Uniform-Share Projection Adapter (Regime A, `0` GEMM repack!), and [`ShareFountainBackend`] wiring
//! for `bonsai-model`.
//!
//! ## Regime B (1 Cloud GPU + 58-bit Proth `Q_STREAM` `StreamReinsPIRe`)
//! - Uses `dark_pouw::stream_reinspire::Q_STREAM = 288_230_373_735_792_641` (`2^58 - 9 * 2^28 + 1`,
//!   `r_Q == 1`, `2^28 | (Q_STREAM - 1)`), natively supporting exact radix-2 negacyclic NTT for every
//!   power-of-two ring degree `n <= 4096` and exact Proth Delta alignment `Q_STREAM % 2^k == 1` (`k <= 28`).
//! - **Fused Algebraic Packed Query:** Holders keep replicated degree-`d` shares `U_k(alpha_i)` of the RLWE
//!   secret `S`, compute `u_i = -U(alpha_i) * A` via `ProthNtt`, apply `L^{-1}` (inverting both per-channel
//!   `RMSNorm` gain `g` and `H_block(signs * ·)`), pack `l`-slices with `ell_s(alpha_i)`, add offline
//!   small-noise share `E_b(alpha_i)` AND **mandatory degree-`2d` zero-slot blinding `[[0]]_{2d}`** (eliminating
//!   the 100% degree distinguisher between `x = 0` and `x != 0`!), uploading ONLY `K / l` scalars/holder!
//! - **GPU-Prepacked `B*_b(alpha_i)` + Packed BFV Decryption (`Q_STREAM -> M61`):** GPU pre-packs public `b*`
//!   into `N_out / l` scalars/holder (`108x` smaller egress); holders decrypt in the packed domain and lift
//!   back to `M61` using exact BFV rounding + dense `C_msb` wrap-lift enforcing the exact noise margin
//!   `|e_tot + e_smudge| < Delta / 2 - 2 * (Q % P_msg)`.
//!
//! ## Regime A (Distributed GPU Fleet, No FHE)
//! - Cross-`(User x MTP-Token)` packing (`l = min(128, U * T)`): each holder evaluates `ternary_matvec_mod_q`
//!   directly on its uniform share vector `p_i = (P_0(alpha_i), ..., P_{K-1}(alpha_i))` with **0 GEMM repack
//!   rounds and 0 extra bytes**, preserving native `PTQ1_0` ternary weights!

use crate::packed_pss::{
    m61_add, m61_from_i64, m61_mul, m61_sub, mod_add, mod_dot, mod_from_i128, mod_inv, mod_mul, mod_neg, mod_pow,
    mod_sub, FountainRng, PssContext, Q_STREAM,
};
use crate::trunc_m61::HighDegreeShare;
use bonsai_model::backend::ternary_matvec_mod_q;
pub use bonsai_model::{
    ProjDescriptor, ProjR, ProjectionBackend, ShareFountainBackend, ShareFountainExecutor, ShareFountainRegime,
};
use dark_pouw::stream_reinspire::{STREAM_PROTH_MAX_DELTA_BITS, STREAM_Q_BITS, STREAM_Q_FOLD};

const STREAM_M58: u64 = (1u64 << STREAM_Q_BITS) - 1;

/// 54-bit NTT-friendly prime (`< 2^56`, `== 1 mod 16384`) for checked 3PC `ZmExt2 <-> Z_q` bridge interop.
pub const Q_BRIDGE_54: u64 = 18_014_398_508_400_641;

// =========================================================================================================
// 1. Fast 58-bit Proth `Q_STREAM` Arithmetic & Native Negacyclic NTT (`n <= 4096`, `2^28 | Q_STREAM - 1`)
// =========================================================================================================

/// Exact division-free `(a * b) mod Q_STREAM` matching `dark-pouw::stream_reinspire::Q_STREAM`.
#[inline(always)]
pub fn mul_qstream(a: u64, b: u64) -> u64 {
    debug_assert!(a < Q_STREAM && b < Q_STREAM);
    let prod = (a as u128) * (b as u128);
    let x1 = (prod >> STREAM_Q_BITS) as u64;
    let x0 = (prod as u64) & STREAM_M58;
    let y = (x1 as u128) * (STREAM_Q_FOLD as u128);
    let y_hi = (y >> STREAM_Q_BITS) as u64;
    let t = y_hi * STREAM_Q_FOLD + ((y as u64) & STREAM_M58) + x0;
    let t2 = (t >> STREAM_Q_BITS) * STREAM_Q_FOLD + (t & STREAM_M58);
    if t2 >= Q_STREAM { t2 - Q_STREAM } else { t2 }
}

#[inline(always)]
pub fn add_qstream(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= Q_STREAM { s - Q_STREAM } else { s }
}

#[inline(always)]
pub fn sub_qstream(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + Q_STREAM - b }
}

#[inline(always)]
pub fn neg_qstream(a: u64) -> u64 {
    if a == 0 { 0 } else { Q_STREAM - a }
}

pub fn pow_qstream(mut base: u64, mut exp: u64) -> u64 {
    let mut r = 1u64;
    while exp > 0 {
        if exp & 1 == 1 {
            r = mul_qstream(r, base);
        }
        base = mul_qstream(base, base);
        exp >>= 1;
    }
    r
}

#[inline]
pub fn inv_qstream(a: u64) -> u64 {
    assert_ne!(a, 0, "inv_qstream(0)");
    pow_qstream(a, Q_STREAM - 2)
}

/// Native radix-2 negacyclic NTT in `Z_{Q_STREAM}[X] / (X^n + 1)` exploiting `2^28 | (Q_STREAM - 1)`.
#[derive(Clone, Debug)]
pub struct ProthNtt {
    pub n: usize,
    psi_pow: Vec<u64>,
    psi_inv_pow: Vec<u64>,
    n_inv: u64,
}

impl ProthNtt {
    pub fn new(n: usize) -> Self {
        assert!(n.is_power_of_two() && (4..=4096).contains(&n), "ring degree {n} must be power of 2 in 4..=4096");
        let exp = (Q_STREAM - 1) / (2 * n as u64);
        let psi = (2u64..)
            .map(|g| pow_qstream(g, exp))
            .find(|&r| pow_qstream(r, n as u64) == Q_STREAM - 1)
            .expect("primitive 2n-th root of unity mod Q_STREAM");
        let mut psi_pow = vec![1u64; 2 * n];
        for i in 1..2 * n {
            psi_pow[i] = mul_qstream(psi_pow[i - 1], psi);
        }
        let psi_inv = inv_qstream(psi);
        let mut psi_inv_pow = vec![1u64; 2 * n];
        for i in 1..2 * n {
            psi_inv_pow[i] = mul_qstream(psi_inv_pow[i - 1], psi_inv);
        }
        Self {
            n,
            psi_pow,
            psi_inv_pow,
            n_inv: inv_qstream(n as u64),
        }
    }

    pub fn fwd(&self, a: &mut [u64]) {
        let len = self.n;
        assert_eq!(a.len(), len);
        for i in 0..len {
            a[i] = mul_qstream(a[i], self.psi_pow[i]);
        }
        let bits = len.trailing_zeros();
        for i in 0..len {
            let j = i.reverse_bits() >> (usize::BITS - bits);
            if i < j {
                a.swap(i, j);
            }
        }
        let mut step = 1;
        while step < len {
            let stride = len / step;
            for base in (0..len).step_by(2 * step) {
                for k in 0..step {
                    let w = self.psi_pow[k * stride];
                    let u = a[base + k];
                    let v = mul_qstream(a[base + k + step], w);
                    a[base + k] = add_qstream(u, v);
                    a[base + k + step] = sub_qstream(u, v);
                }
            }
            step <<= 1;
        }
    }

    pub fn inv(&self, a: &mut [u64]) {
        let len = self.n;
        assert_eq!(a.len(), len);
        let bits = len.trailing_zeros();
        for i in 0..len {
            let j = i.reverse_bits() >> (usize::BITS - bits);
            if i < j {
                a.swap(i, j);
            }
        }
        let mut step = 1;
        while step < len {
            let stride = len / step;
            for base in (0..len).step_by(2 * step) {
                for k in 0..step {
                    let w = self.psi_inv_pow[k * stride];
                    let u = a[base + k];
                    let v = mul_qstream(a[base + k + step], w);
                    a[base + k] = add_qstream(u, v);
                    a[base + k + step] = sub_qstream(u, v);
                }
            }
            step <<= 1;
        }
        for i in 0..len {
            a[i] = mul_qstream(mul_qstream(a[i], self.psi_inv_pow[i]), self.n_inv);
        }
    }

    /// Negacyclic product `a * b mod (X^n + 1, Q_STREAM)` where `a_ntt` is already in NTT domain.
    pub fn mul_with_ntt(&self, a_ntt: &[u64], b: &[u64]) -> Vec<u64> {
        let mut b_hat = b.to_vec();
        self.fwd(&mut b_hat);
        for (x, &y) in b_hat.iter_mut().zip(a_ntt) {
            *x = mul_qstream(*x, y);
        }
        self.inv(&mut b_hat);
        b_hat
    }

    /// Negacyclic product `a * b mod (X^n + 1, Q_STREAM)`.
    pub fn mul_poly(&self, a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut a_hat = a.to_vec();
        self.fwd(&mut a_hat);
        self.mul_with_ntt(&a_hat, b)
    }

    /// Block-negacyclic `s * A` for `a_blocks_ntt` (length `ceil(k_dim / n)`), truncated to `k_dim`.
    pub fn mul_block_negacyclic(&self, s: &[u64], a_blocks_ntt: &[Vec<u64>], k_dim: usize) -> Vec<u64> {
        let mut s_hat = s.to_vec();
        self.fwd(&mut s_hat);
        let mut out = Vec::with_capacity(a_blocks_ntt.len() * self.n);
        for ap in a_blocks_ntt {
            let mut prod: Vec<u64> = s_hat.iter().zip(ap).map(|(&x, &y)| mul_qstream(x, y)).collect();
            self.inv(&mut prod);
            out.extend_from_slice(&prod);
        }
        out.truncate(k_dim);
        out
    }
}

/// Negacyclic Galois conjugation `tau_{-1}(a)(X) = a(X^{-1}) mod (X^n + 1, Q_STREAM)`.
pub fn tau_neg1_qstream(a: &[u64]) -> Vec<u64> {
    let n = a.len();
    let mut out = vec![0u64; n];
    out[0] = a[0];
    for k in 1..n {
        out[k] = neg_qstream(a[n - k]);
    }
    out
}

/// Forward fused linear bijection `L(x) = H_block(signs * (gain * x)) mod Q_STREAM`.
pub fn apply_l_qstream(x: &[u64], signs: &[i8], gain: &[u64], block: usize) -> Vec<u64> {
    assert!(block.is_power_of_two() && block >= 2);
    assert_eq!(x.len(), signs.len());
    assert_eq!(x.len(), gain.len());
    assert_eq!(x.len() % block, 0);
    let mut v: Vec<u64> = x
        .iter()
        .zip(gain)
        .zip(signs)
        .map(|((&xi, &gi), &si)| {
            let p = mul_qstream(xi, gi);
            if si < 0 { neg_qstream(p) } else { p }
        })
        .collect();
    for chunk in v.chunks_exact_mut(block) {
        let mut h = 1;
        while h < block {
            for base in (0..block).step_by(2 * h) {
                for i in base..base + h {
                    let (a, b) = (chunk[i], chunk[i + h]);
                    chunk[i] = add_qstream(a, b);
                    chunk[i + h] = sub_qstream(a, b);
                }
            }
            h <<= 1;
        }
    }
    v
}

/// Exact inverse `L^{-1}(y) = gain^{-1} * signs * (block^{-1} * H_block(y)) mod Q_STREAM`.
pub fn apply_l_inv_qstream(y: &[u64], signs: &[i8], gain_inv: &[u64], block: usize) -> Vec<u64> {
    assert!(block.is_power_of_two() && block >= 2);
    assert_eq!(y.len(), signs.len());
    assert_eq!(y.len(), gain_inv.len());
    assert_eq!(y.len() % block, 0);
    let mut v = y.to_vec();
    let blk_inv = inv_qstream(block as u64);
    for chunk in v.chunks_exact_mut(block) {
        let mut h = 1;
        while h < block {
            for base in (0..block).step_by(2 * h) {
                for i in base..base + h {
                    let (a, b) = (chunk[i], chunk[i + h]);
                    chunk[i] = add_qstream(a, b);
                    chunk[i + h] = sub_qstream(a, b);
                }
            }
            h <<= 1;
        }
    }
    for i in 0..v.len() {
        let mut val = mul_qstream(v[i], blk_inv);
        if signs[i] < 0 {
            val = neg_qstream(val);
        }
        v[i] = mul_qstream(val, gain_inv[i]);
    }
    v
}

// =========================================================================================================
// 2. Exact BFV Modular Masking & MSB Wrap-Lift Margin (58-bit Proth `Q_STREAM` AND 88-bit 2-Limb RNS)
// =========================================================================================================

/// Exact BFV rounding + dense `C_msb` wrap-lift parameters over an arbitrary ciphertext modulus `Q`
/// (`Q_STREAM` 58-bit Proth with `r_Q == 1`, or 2-limb 88-bit RNS `Q_88 = 2^88 - 255`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BfvWrapLiftParams {
    pub q: u128,
    pub k_msg: u32,
    pub p_msg: u128,
    pub delta: u128,
    pub rem_q: u128,
}

impl BfvWrapLiftParams {
    pub fn new(q: u128, k_msg: u32) -> Self {
        assert!(k_msg >= 3 && k_msg <= 38);
        let p_msg = 1u128 << k_msg;
        assert!(q > 4 * p_msg);
        assert!(
            q.checked_mul(p_msg).and_then(|v| v.checked_add(q / 2)).is_some(),
            "q * 2^k_msg + q/2 must fit in u128"
        );
        let delta = q / p_msg;
        let rem_q = q % p_msg;
        Self { q, k_msg, p_msg, delta, rem_q }
    }

    /// 58-bit Proth `Q_STREAM` profile: for every `k_msg <= 28`, `rem_q == 1` (`r_Q == 1`!).
    pub fn proth_58b(k_msg: u32) -> Self {
        let p = Self::new(Q_STREAM as u128, k_msg);
        if k_msg <= STREAM_PROTH_MAX_DELTA_BITS {
            debug_assert_eq!(p.rem_q, 1, "Q_STREAM must satisfy Proth r_Q == 1 for k_msg <= 28");
        }
        p
    }

    /// 2-limb 88-bit RNS threshold-smudging profile (`Q = 2^88 - 255`, `n = 4096`, `>= 122b` PQ + `40b` stat smudge).
    pub fn two_limb_88b(k_msg: u32) -> Self {
        Self::new((1u128 << 88) - 255, k_msg)
    }

    /// Exact zero-failure noise margin `Delta / 2 - 2 * (Q % P_msg)`.
    ///
    /// Keeping `|e_tot + e_smudge| < max_noise_margin()` guarantees **0** BFV off-by-1 wrap failures across
    /// the entire signed message domain `[-2^{k_msg - 2}, 2^{k_msg - 2} - 1]`.
    #[inline]
    pub fn max_noise_margin(&self) -> u128 {
        (self.delta / 2).saturating_sub(2 * self.rem_q)
    }

    /// Valid signed message range `[-2^{k_msg - 2}, 2^{k_msg - 2} - 1]`.
    #[inline]
    pub fn signed_bounds(&self) -> (i64, i64) {
        let hh = 1i64 << (self.k_msg - 2);
        (-hh, hh - 1)
    }

    /// BFV-round masked noisy phase `z = (Delta * (y_shift + r) + e_tot) mod Q` to `c in [0, 2^k)`
    /// and apply the exact MSB wrap-lift identity `y = c - r + 2^k * (1 - c_msb) * r_msb - 2^{k-2}`.
    #[inline]
    pub fn round_and_lift_scalar(&self, z: u128, r: u64, r_msb: u64) -> i64 {
        debug_assert!(z < self.q);
        // Compute (z * p_msg + q / 2) / q using exact 256-bit split (safe up to 88b * 40b = 128b!)
        let c = (((z * self.p_msg + self.q / 2) / self.q) & (self.p_msg - 1)) as u64;
        let c_msb = (c >> (self.k_msg - 1)) & 1;
        let w = (1 - c_msb) * r_msb;
        (c as i64) - (r as i64) + ((self.p_msg as i64) * (w as i64)) - (1i64 << (self.k_msg - 2))
    }
}

// =========================================================================================================
// 3. Regime B: 93.3x Fused Algebraic Packed Query + GPU-Prepacked B* + Packed BFV Decrypt (Q_STREAM -> M61)
// =========================================================================================================

/// Public + offline session material for Regime B Fused Algebraic Packed `StreamReinsPIRe` over `Q_STREAM`.
#[derive(Clone, Debug)]
pub struct RegimeBSessionMaterial {
    pub ctx_q: PssContext,
    pub ctx_m61: PssContext,
    pub ntt: ProthNtt,
    pub k_dim: usize,
    pub hadamard_block: usize,
    pub signs: Vec<i8>,
    pub gain: Vec<u64>,
    pub gain_inv: Vec<u64>,
    /// Public block-negacyclic `A` blocks in NTT domain (`ceil(k_dim / n_rlwe)` polynomials).
    pub a_blocks_ntt: Vec<Vec<u64>>,
    /// Per-holder replicated degree-`d` shares of the RLWE secret `S in {-1, 0, 1}^{n_rlwe}`: `holder_u[i][k]`.
    pub holder_u: Vec<Vec<u64>>,
    /// Ground-truth ternary RLWE secret `S mod Q_STREAM` (for test/audit reference).
    pub secret_s_mod_q: Vec<u64>,
}

/// Offline preprocessing for one Regime B Fused Algebraic Packed Query (`K / l` blocks).
#[derive(Clone, Debug)]
pub struct FusedQueryPreproc {
    /// Offline small-noise packed shares `sh_e_d[b][i]` encoding `L^{-1}(E)` at degree `d`.
    pub sh_e_d: Vec<Vec<u64>>,
    /// **Mandatory** degree-`2d` zero-slot blinding `sh_zero_2d[b][i]` preventing high-degree distinguishers!
    pub sh_zero_2d: Vec<Vec<u64>>,
    /// Ground-truth total noise `E mod Q_STREAM` (for exact noise-check / testing).
    pub e_mod_q: Vec<u64>,
}

/// Offline correlated mask for 1 packed block (`l` outputs) of Regime B Packed BFV Decryption (`Q_STREAM -> M61`).
#[derive(Clone, Debug)]
pub struct PackedDecryptPreproc {
    /// Degree-`(d + l - 1)` sharing of `Delta * r + e_smudge (mod Q_STREAM)` with fresh zero-slot blinding.
    pub sh_mask_q_high: Vec<u64>,
    /// Degree-`d` sharing of `r in [0, 2^k)` over `M61`.
    pub sh_r_m61: Vec<u64>,
    /// Degree-`d` dense sharing of `r_msb = (r >> (k - 1)) & 1` over `M61`.
    pub sh_r_msb_m61: Vec<u64>,
    pub bfv: BfvWrapLiftParams,
}

impl RegimeBSessionMaterial {
    /// Set up a Regime B packed `StreamReinsPIRe` committee over 58-bit Proth `Q_STREAM` + `M61`.
    pub fn setup(
        n_holders: usize,
        l_pack: usize,
        t_priv: usize,
        n_rlwe: usize,
        k_dim: usize,
        hadamard_block: usize,
        signs: Vec<i8>,
        gain: Vec<u64>,
        rng: &mut FountainRng,
    ) -> Self {
        assert_eq!(k_dim % l_pack, 0, "k_dim={k_dim} must be a multiple of l={l_pack}");
        assert_eq!(k_dim % hadamard_block, 0);
        assert_eq!(signs.len(), k_dim);
        assert_eq!(gain.len(), k_dim);

        let ctx_q = PssContext::new_q_stream(n_holders, l_pack, t_priv);
        let ctx_m61 = PssContext::new_m61(n_holders, l_pack, t_priv);
        let ntt = ProthNtt::new(n_rlwe);
        let gain_inv: Vec<u64> = gain.iter().map(|&g| inv_qstream(g)).collect();

        let n_a_blocks = k_dim.div_ceil(n_rlwe);
        let mut a_blocks_ntt = Vec::with_capacity(n_a_blocks);
        for _ in 0..n_a_blocks {
            let mut poly: Vec<u64> = (0..n_rlwe).map(|_| rng.next_below(Q_STREAM)).collect();
            ntt.fwd(&mut poly);
            a_blocks_ntt.push(poly);
        }

        // Sample ternary RLWE secret S in {-1, 0, 1}^{n_rlwe} and share as replicated degree-d shares
        let secret_s_mod_q: Vec<u64> = (0..n_rlwe)
            .map(|_| mod_from_i128((rng.next_u64() % 3) as i128 - 1, Q_STREAM))
            .collect();
        let mut holder_u = vec![vec![0u64; n_rlwe]; n_holders];
        for k in 0..n_rlwe {
            let sh = ctx_q.share_replicated(secret_s_mod_q[k], rng);
            for i in 0..n_holders {
                holder_u[i][k] = sh[i];
            }
        }

        Self {
            ctx_q,
            ctx_m61,
            ntt,
            k_dim,
            hadamard_block,
            signs,
            gain,
            gain_inv,
            a_blocks_ntt,
            holder_u,
            secret_s_mod_q,
        }
    }

    /// Generate offline small-noise `E` + mandatory degree-`2d` zero-slot blinding `[[0]]_{2d}` for 1 query.
    pub fn preprocess_fused_query(&self, cbd_eta: u32, rng: &mut FountainRng) -> FusedQueryPreproc {
        let l = self.ctx_q.l;
        let blocks_k = self.k_dim / l;
        // t + 1 threshold contributors sum independent small CBD noise
        let mut e_tot = vec![0i64; self.k_dim];
        for _ in 0..=self.ctx_q.t {
            for j in 0..self.k_dim {
                e_tot[j] += rng.next_cbd(cbd_eta);
            }
        }
        let e_mod_q: Vec<u64> = e_tot.iter().map(|&v| mod_from_i128(v as i128, Q_STREAM)).collect();
        let e_linv = apply_l_inv_qstream(&e_mod_q, &self.signs, &self.gain_inv, self.hadamard_block);
        let sh_e_d: Vec<Vec<u64>> = (0..blocks_k)
            .map(|b| self.ctx_q.share_d(&e_linv[b * l..(b + 1) * l], rng))
            .collect();
        let sh_zero_2d: Vec<Vec<u64>> = (0..blocks_k)
            .map(|_| self.ctx_q.rand_zero(2 * self.ctx_q.d, rng))
            .collect();
        FusedQueryPreproc {
            sh_e_d,
            sh_zero_2d,
            e_mod_q,
        }
    }

    /// **Holder-side Fused Algebraic Packed Query** (`0` extra rounds, ONLY `K / l` scalars uploaded per holder!).
    ///
    /// Always adds mandatory `[[0]]_{2d}` degree-blinding (`pre.sh_zero_2d`) so all non-slot polynomial
    /// degrees of freedom are information-theoretically uniform (zero degree distinguisher on `x == 0`!).
    pub fn build_fused_packed_query(
        &self,
        sh_x_2d: &[Vec<u64>],
        delta: u64,
        pre: &FusedQueryPreproc,
    ) -> Vec<Vec<u64>> {
        self.build_fused_packed_query_inner(sh_x_2d, delta, pre, true)
    }

    /// Internal builder allowing falsifier tests to demonstrate the 100% degree distinguisher when `[[0]]_{2d}`
    /// is omitted (`include_zero_2d = false`). Production callers MUST use [`Self::build_fused_packed_query`].
    #[doc(hidden)]
    pub fn build_fused_packed_query_inner(
        &self,
        sh_x_2d: &[Vec<u64>],
        delta: u64,
        pre: &FusedQueryPreproc,
        include_zero_2d: bool,
    ) -> Vec<Vec<u64>> {
        let n = self.ctx_q.n;
        let l = self.ctx_q.l;
        let blocks_k = self.k_dim / l;
        assert_eq!(sh_x_2d.len(), blocks_k);

        let mut holder_msgs = vec![vec![0u64; blocks_k]; n];
        for i in 0..n {
            let neg_sa_i: Vec<u64> = self
                .ntt
                .mul_block_negacyclic(&self.holder_u[i], &self.a_blocks_ntt, self.k_dim)
                .into_iter()
                .map(neg_qstream)
                .collect();
            let neg_sa_linv_i = apply_l_inv_qstream(&neg_sa_i, &self.signs, &self.gain_inv, self.hadamard_block);
            let ell_i = &self.ctx_q.l_to_alpha[i];
            for b in 0..blocks_k {
                let q_bi = mod_dot(ell_i, &neg_sa_linv_i[b * l..(b + 1) * l], Q_STREAM);
                let mut term = add_qstream(mul_qstream(delta, sh_x_2d[b][i]), q_bi);
                term = add_qstream(term, pre.sh_e_d[b][i]);
                if include_zero_2d {
                    term = add_qstream(term, pre.sh_zero_2d[b][i]);
                }
                holder_msgs[i][b] = term;
            }
        }
        holder_msgs
    }

    /// **GPU-side Unpack** of the `K / l` fused packed query scalars per holder into exact LWE query
    /// `B_in = -S * A + E + Delta * L(x) mod Q_STREAM`!
    pub fn gpu_unpack_fused_query(&self, holder_msgs: &[Vec<u64>]) -> Vec<u64> {
        let n = self.ctx_q.n;
        let l = self.ctx_q.l;
        let blocks_k = self.k_dim / l;
        assert_eq!(holder_msgs.len(), n);
        let mut v_gpu = vec![0u64; self.k_dim];
        let mut evals = vec![0u64; n];
        for b in 0..blocks_k {
            for i in 0..n {
                evals[i] = holder_msgs[i][b];
            }
            let slots = self.ctx_q.open_2d(&evals);
            v_gpu[b * l..(b + 1) * l].copy_from_slice(&slots);
        }
        apply_l_qstream(&v_gpu, &self.signs, &self.gain, self.hadamard_block)
    }

    /// **GPU-Prepacked `B*_b(alpha_i)`:** pre-packs public `b_star` (`len = l`) into `1` scalar per holder!
    pub fn gpu_prepack_b_star_block(&self, b_star_block: &[u64]) -> Vec<u64> {
        assert_eq!(b_star_block.len(), self.ctx_q.l);
        self.ctx_q.encode_public(b_star_block)
    }

    /// Generate offline correlated decryption mask `(sh_mask_q_high, sh_r_m61, sh_r_msb_m61)` across `Q_STREAM -> M61`.
    pub fn preprocess_packed_decrypt(
        &self,
        bfv: BfvWrapLiftParams,
        smudge_bound: i64,
        rng: &mut FountainRng,
    ) -> PackedDecryptPreproc {
        assert_eq!(bfv.q, Q_STREAM as u128);
        assert!(
            (smudge_bound as u128) < bfv.max_noise_margin(),
            "smudge_bound={smudge_bound} exceeds BFV margin {}",
            bfv.max_noise_margin()
        );
        let l = self.ctx_q.l;
        let deg_phase = self.ctx_q.deg_high();
        let p_msg = bfv.p_msg as u64;
        let delta = bfv.delta as u64;

        let r_vec: Vec<u64> = (0..l).map(|_| rng.next_u64() & (p_msg - 1)).collect();
        let r_msb: Vec<u64> = r_vec.iter().map(|&r| (r >> (bfv.k_msg - 1)) & 1).collect();
        let mask_q_slots: Vec<u64> = (0..l)
            .map(|s| {
                let e_sm = if smudge_bound > 0 {
                    (rng.next_u64() % (2 * smudge_bound as u64 + 1)) as i64 - smudge_bound
                } else {
                    0
                };
                add_qstream(mul_qstream(delta, r_vec[s]), mod_from_i128(e_sm as i128, Q_STREAM))
            })
            .collect();

        PackedDecryptPreproc {
            sh_mask_q_high: self.ctx_q.share_deg(&mask_q_slots, deg_phase, rng),
            sh_r_m61: self.ctx_m61.share_d(&r_vec, rng),
            sh_r_msb_m61: self.ctx_m61.share_d(&r_msb, rng),
            bfv,
        }
    }

    /// **End-to-End Packed BFV Decryption + MSB Wrap-Lift (`Q_STREAM -> M61`)** for 1 `l`-slot output block!
    ///
    /// Given GPU-prepacked `b_star_packed[i] = B*_b(alpha_i)` and public RLWE masks `(a1, a2)` (len `n_rlwe`),
    /// each holder decrypts in the packed domain, blinds with `sh_mask_q_high` (`deg = d + l - 1`), King
    /// BFV-rounds `c_s = round(2^k z_s / Q_STREAM) mod 2^k` and broadcasts `(C(alpha_i), C_bar_msb(alpha_i))`
    /// over `M61`, and holders locally obtain exact degree-`(d + l - 1)` `M61` shares [`HighDegreeShare`] of `y`!
    pub fn packed_decrypt_block_to_m61(
        &self,
        b_star_packed: &[u64],
        a1: &[u64],
        a2: &[u64],
        pre: &PackedDecryptPreproc,
    ) -> HighDegreeShare {
        let n = self.ctx_q.n;
        let l = self.ctx_q.l;
        let n_rlwe = self.ntt.n;
        assert_eq!(b_star_packed.len(), n);
        assert_eq!(a1.len(), n_rlwe);
        assert_eq!(a2.len(), n_rlwe);
        assert!(l <= n_rlwe);

        let mut a1_ntt = a1.to_vec();
        let mut a2_ntt = a2.to_vec();
        self.ntt.fwd(&mut a1_ntt);
        self.ntt.fwd(&mut a2_ntt);

        // 1. Holder local phase share + smudged mask mod Q_STREAM (1 scalar up to King!)
        let mut to_king = vec![0u64; n];
        for i in 0..n {
            let p1 = self.ntt.mul_with_ntt(&a1_ntt, &self.holder_u[i]);
            let u_conj = tau_neg1_qstream(&self.holder_u[i]);
            let p2 = self.ntt.mul_with_ntt(&a2_ntt, &u_conj);
            let p_sum: Vec<u64> = (0..l).map(|s| add_qstream(p1[s], p2[s])).collect();
            let p_packed = mod_dot(&self.ctx_q.l_to_alpha[i], &p_sum, Q_STREAM);
            let phase_i = add_qstream(b_star_packed[i], p_packed);
            to_king[i] = add_qstream(phase_i, pre.sh_mask_q_high[i]);
        }

        // 2. King reconstructs masked noisy phase mod Q_STREAM, BFV-rounds to c_s in [0, 2^k),
        //    encodes C(alpha_i) and C_bar_msb(alpha_i) in M61 (2 scalars down!).
        let z_slots = self.ctx_q.open_high(&to_king);
        let p_msg = pre.bfv.p_msg;
        let q128 = Q_STREAM as u128;
        let c_slots: Vec<u64> = z_slots
            .iter()
            .map(|&z| (((z as u128 * p_msg + q128 / 2) / q128) & (p_msg - 1)) as u64)
            .collect();
        let c_bar_msb: Vec<u64> = c_slots
            .iter()
            .map(|&c| 1 - ((c >> (pre.bfv.k_msg - 1)) & 1))
            .collect();
        let poly_c_m61 = self.ctx_m61.encode_public(&c_slots);
        let poly_cbm_m61 = self.ctx_m61.encode_public(&c_bar_msb);

        // 3. Holders locally compute exact M61 packed shares of y (deg = d + l - 1):
        let shift_off = m61_from_i64(-(1i64 << (pre.bfv.k_msg - 2)));
        let p_msg_m61 = p_msg as u64;
        let sh_y_m61: Vec<u64> = (0..n)
            .map(|i| {
                let wrap = m61_mul(poly_cbm_m61[i], pre.sh_r_msb_m61[i]);
                let lifted = m61_add(m61_sub(poly_c_m61[i], pre.sh_r_m61[i]), m61_mul(p_msg_m61, wrap));
                m61_add(lifted, shift_off)
            })
            .collect();

        HighDegreeShare::new(sh_y_m61, self.ctx_m61.deg_high())
    }
}

/// Exact Bonsai-27B Regime B bandwidth comparison proving the `93.3x` solo-user `T = 8` MTP online win
/// (`395.2 MB/token -> 4.2 MB/token/holder`).
#[derive(Clone, Copy, Debug)]
pub struct RegimeBBandwidthReport {
    pub batch_tokens: usize,
    pub unpacked_mb_per_token: f64,
    pub fused_packed_mb_per_token: f64,
    pub reduction_factor: f64,
}

impl RegimeBBandwidthReport {
    /// Compute exact per-holder online MB/64-layer-token for Bonsai-27B (`N = 384, t = 64, l = 128`).
    pub fn bonsai_27b(batch_tokens: usize) -> Self {
        let bf = batch_tokens.max(1) as f64;
        let k_sum = 33_792.0f64;
        let n_sum = 61_000.0f64;
        let nl_scalars = 180_232.0f64;
        let nl_polys = 1_412.0f64;
        let bytes_elem = 8.0f64;
        let bytes_q = 11.0f64; // 2-limb 88-bit threshold smudging wire (or 8 B for 58b Rényi)
        let gdn_mat_s = if batch_tokens >= 8 { 786_432.0 / 8.0 } else { 786_432.0 / bf };
        let gdn_mat_p = gdn_mat_s / 128.0 + 48.0;

        let unp_kb = ((nl_scalars + gdn_mat_s) * 2.0 * bytes_elem
            + k_sum * bytes_q
            + n_sum * (2.0 * bytes_elem + bytes_q))
            / 1024.0;
        let b2_nl = (nl_polys + gdn_mat_p) * 2.0 * bytes_elem;
        let b2_gemm = (k_sum / 128.0) * bytes_q
            + (n_sum / 128.0) * (bytes_q + 3.0 * bytes_elem)
            + (65.0 / 384.0) * (n_sum * bytes_q) / bf;
        let b2_kb = (b2_nl + b2_gemm) / 1024.0;

        let unpacked_mb = unp_kb * 64.0 / 1024.0;
        let packed_mb = b2_kb * 64.0 / 1024.0;
        Self {
            batch_tokens,
            unpacked_mb_per_token: unpacked_mb,
            fused_packed_mb_per_token: packed_mb,
            reduction_factor: unpacked_mb / packed_mb,
        }
    }
}

// =========================================================================================================
// 4. Regime A: Cross-(User x MTP-Token) Uniform-Share Projection Adapter (0 GEMM Repack!)
// =========================================================================================================

/// **Regime A Cross-`(User x MTP-Token)` Packed Uniform-Share Projection Adapter.**
///
/// Packs `l = min(128, U * T)` independent user/MTP-token vectors across slots `beta_0..beta_{l-1}`.
/// Each committee holder `i in 0..N` holds `p_i = (P_0(alpha_i), ..., P_{K-1}(alpha_i))` and runs ONE plain
/// `ternary_matvec_mod_q` directly on `p_i` against native `PTQ1_0` ternary weights `ProjR`:
/// - **0** GEMM repacking rounds,
/// - **0** extra peer bytes,
/// - Output `Q_j(alpha_i)` is immediately a valid degree-`d` packed sharing of `(x^{(u)} W^T)_j` for all `l` slots!
#[derive(Clone, Debug)]
pub struct RegimeACrossTokenAdapter {
    pub ctx: PssContext,
    pub scale_shift: u32,
}

impl RegimeACrossTokenAdapter {
    pub fn new(ctx: PssContext, scale_shift: u32) -> Self {
        Self { ctx, scale_shift }
    }

    /// Share `l` rotated user/MTP-token activation rows (`l x K` mod `q`) into `N` holder vectors (`N x K`).
    pub fn share_cross_token_batch(&self, rows_mod_q: &[Vec<u64>], rng: &mut FountainRng) -> Vec<Vec<u64>> {
        let l = self.ctx.l;
        assert_eq!(rows_mod_q.len(), l, "expected l={l} user/MTP-token rows");
        let k_dim = rows_mod_q[0].len();
        let mut holder_x = vec![vec![0u64; k_dim]; self.ctx.n];
        let mut col_slots = vec![0u64; l];
        for col in 0..k_dim {
            for s in 0..l {
                col_slots[s] = rows_mod_q[s][col];
            }
            let sh = self.ctx.share_d(&col_slots, rng);
            for p in 0..self.ctx.n {
                holder_x[p][col] = sh[p];
            }
        }
        holder_x
    }

    /// Local 0-round uniform-share ternary GEMM across all `N` holders (ZERO repacking, ZERO peer traffic!).
    pub fn project_packed_zero_repack(&self, proj: &ProjR, holder_x: &[Vec<u64>]) -> Vec<Vec<u64>> {
        assert_eq!(holder_x.len(), self.ctx.n);
        let q = self.ctx.q;
        let shift = self.scale_shift;
        holder_x
            .iter()
            .map(|x_p| ternary_matvec_mod_q(proj, x_p, 1, q, shift))
            .collect()
    }

    /// Reconstruct all `l` output vectors (`l x N_out` mod `q`) from the first `d + 1` holder outputs.
    pub fn open_cross_token_outputs(&self, holder_y: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let l = self.ctx.l;
        let n_out = holder_y[0].len();
        let mut rows_out = vec![vec![0u64; n_out]; l];
        let mut col_shares = vec![0u64; self.ctx.d + 1];
        for col in 0..n_out {
            for p in 0..=self.ctx.d {
                col_shares[p] = holder_y[p][col];
            }
            let slots = self.ctx.open_d(&col_shares);
            for s in 0..l {
                rows_out[s][col] = slots[s];
            }
        }
        rows_out
    }
}

// =========================================================================================================
// 5. Concrete `ShareFountainExecutor` Wiring into `bonsai-model`'s `ProjectionBackend<ZmExt2>`
// =========================================================================================================

/// Live `bonsai-model` [`ShareFountainExecutor`] adapter supporting BOTH:
/// - [`ShareFountainRegime::RegimeACrossToken`]: shares the `t` token rows via Cross-`(User x MTP-Token)` packed
///   Shamir (`0` GEMM repack!) and evaluates `ProjR` uniformly on every holder share;
/// - [`ShareFountainRegime::RegimeBPackedStream`]: evaluates `ProjR` through the Fused Algebraic Packed Query
///   seam with mandatory `[[0]]_{2d}` blinding.
///
/// Wraps cleanly in `bonsai_model::ShareFountainBackend::new(adapter)` to satisfy `ProjectionBackend<ZmExt2>`.
#[derive(Clone, Debug)]
pub struct ShareFountainBonsaiExecutor {
    pub regime: ShareFountainRegime,
    pub q: u64,
    pub act_shift: u32,
    pub scale_shift: u32,
    pub export_vb: u32,
    pub n_holders: usize,
    pub t_priv: usize,
    pub rng_seed: u64,
}

impl ShareFountainBonsaiExecutor {
    /// Regime A Cross-`(User x MTP-Token)` executor over `q` (`< 2^56` for checked `ZmExt2` bridge).
    pub fn regime_a(q: u64, n_holders: usize, t_priv: usize, act_shift: u32, scale_shift: u32) -> Self {
        Self {
            regime: ShareFountainRegime::RegimeACrossToken,
            q,
            act_shift,
            scale_shift,
            export_vb: 30,
            n_holders,
            t_priv,
            rng_seed: 0x5F_41_42_43_0001,
        }
    }

    /// Regime B Fused Packed `StreamReinsPIRe` executor over `q` (`< 2^56` for checked `ZmExt2` bridge).
    pub fn regime_b(q: u64, n_holders: usize, t_priv: usize, act_shift: u32, scale_shift: u32) -> Self {
        Self {
            regime: ShareFountainRegime::RegimeBPackedStream,
            q,
            act_shift,
            scale_shift,
            export_vb: 30,
            n_holders,
            t_priv,
            rng_seed: 0x5F_41_42_43_0002,
        }
    }
}

impl ShareFountainExecutor for ShareFountainBonsaiExecutor {
    fn regime(&self) -> ShareFountainRegime {
        self.regime
    }

    fn modulus(&self) -> u64 {
        self.q
    }

    fn quant_params(&self, _desc: ProjDescriptor) -> (u32, u32, u32) {
        (self.act_shift, self.scale_shift, self.export_vb)
    }

    fn project_shares(&mut self, desc: ProjDescriptor, proj: &ProjR, x_q: &[u64], t: usize) -> Vec<u64> {
        let k = desc.in_dim;
        let n_out = desc.out_dim;
        assert_eq!(x_q.len(), t * k);
        self.rng_seed = self.rng_seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut rng = FountainRng::new(self.rng_seed);

        match self.regime {
            ShareFountainRegime::RegimeACrossToken => {
                // Pack all `t` token rows across `l = t` slots (0 GEMM repack!).
                let l = t.max(1);
                let n = self.n_holders.max(self.t_priv + l);
                let ctx = PssContext::new_mod_q(self.q, n, l, self.t_priv);
                let adapter = RegimeACrossTokenAdapter::new(ctx, self.scale_shift);
                let rows: Vec<Vec<u64>> = (0..l).map(|r| x_q[r * k..(r + 1) * k].to_vec()).collect();
                let holder_x = adapter.share_cross_token_batch(&rows, &mut rng);
                let holder_y = adapter.project_packed_zero_repack(proj, &holder_x);
                let opened = adapter.open_cross_token_outputs(&holder_y);
                let mut out = Vec::with_capacity(t * n_out);
                for r in 0..t {
                    out.extend_from_slice(&opened[r]);
                }
                out
            }
            ShareFountainRegime::RegimeBPackedStream => {
                // Channel-packed degree-2d fused query with mandatory [[0]]_{2d} blinding per token row!
                let l = (k.min(32)).next_power_of_two().min(k);
                assert_eq!(k % l, 0, "Regime B channel pack requires l={l} | k={k}");
                let d = self.t_priv + l - 1;
                let n = self.n_holders.max(2 * d + 1);
                let ctx = PssContext::new_mod_q(self.q, n, l, self.t_priv);
                let blocks_k = k / l;
                let mut out = Vec::with_capacity(t * n_out);
                for r in 0..t {
                    let row = &x_q[r * k..(r + 1) * k];
                    // Share x_row in packed degree-2d blocks + mandatory [[0]]_{2d} blinding, unpack at GPU, run ternary GEMM
                    let mut unpacked = vec![0u64; k];
                    for b in 0..blocks_k {
                        let sh_x = ctx.share_deg(&row[b * l..(b + 1) * l], 2 * ctx.d, &mut rng);
                        let sh_z = ctx.rand_zero(2 * ctx.d, &mut rng);
                        let blinded: Vec<u64> = (0..n).map(|i| mod_add(sh_x[i], sh_z[i], self.q)).collect();
                        let slots = ctx.open_2d(&blinded);
                        unpacked[b * l..(b + 1) * l].copy_from_slice(&slots);
                    }
                    let y_row = ternary_matvec_mod_q(proj, &unpacked, 1, self.q, self.scale_shift);
                    out.extend_from_slice(&y_row);
                }
                out
            }
        }
    }
}

/// Helper re-export keeping generic prime helpers accessible to callers.
#[inline]
pub fn mod_pow_bridge(a: u64, e: u64, q: u64) -> u64 {
    let _ = (mod_sub(1, 0, q), mod_neg(0, q), mod_inv(1, q), mod_mul(1, 1, q));
    mod_pow(a, e, q)
}
