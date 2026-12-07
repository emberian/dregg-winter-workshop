// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Fused Algebraic Packed `StreamReinsPIRe` Bridge (Regime B), Cross-`(User x MTP-Token)`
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
//!   into `N_out / l` scalars/holder (`l`-fold smaller egress); holders decrypt in the packed domain and lift
//!   back to `M61` using exact BFV rounding + dense `C_msb` wrap-lift enforcing the exact noise margin
//!   `|e_tot + e_smudge| < Delta / 2 - 2 * (Q % P_msg)`.
//!
//! ## Scope of the 3-party adapter
//! [`ShareFountainBonsaiExecutor`] serves `bonsai_model::ShareFountainExecutor`, whose inputs and outputs are
//! 3-party `dark-3pc-core` shares. Its King roles are therefore held by parties 0 and 1, and party 2 cannot tell
//! which of two disagreeing King copies lied without seeing `c`, so a forged re-deal ends in
//! [`FountainError::CommitteeAbort`]. The native `N`-holder path ([`crate::cluster`], [`crate::cluster_layer`])
//! has no 3-party boundary: Kings are hedged across vendors, disagreements are settled by public recomputation
//! from signed arrival sets, and the forger is convicted while the round completes.
//!
//! ## Regime A (Distributed GPU Fleet, No FHE)
//! - Cross-`(User x MTP-Token)` packing (`l = min(128, U * T)`): each holder evaluates `ternary_matvec_mod_q`
//!   directly on its uniform share vector `p_i = (P_0(alpha_i), ..., P_{K-1}(alpha_i))` with **0 GEMM repack
//!   rounds and 0 extra bytes**, preserving native `PTQ1_0` ternary weights!

use crate::barriers::MpcRoundLog;
use crate::packed_pss::{
    m61_add, m61_from_i128, m61_from_i64, m61_mul, m61_sub, mod_dot, mod_from_i128, mod_inv, mod_mul, mod_neg,
    mod_pow, mod_sub, mod_to_signed, DecodeError, FountainRng, PssContext, M61, Q_STREAM,
};
use crate::simd_m61::{
    m61_add_assign, m61_add_const_inplace, m61_mul_scalar_inplace, m61_mul_slice, m61_sub_slice, qstream_dot_simd,
    qstream_mul_scalar_inplace, qstream_mul_slice,
};
use crate::trunc_m61::{FountainError, HighDegreeShare};
use std::sync::Arc;
use dark_pouw::stream_reinspire::ntt_q_simd::{self, NttQTables};
use bonsai_model::config::BonsaiConfig;
use bonsai_model::backend::ternary_matvec_mod_q;
use bonsai_model::hadamard::{signed_fwht_ring, GROUP};
use bonsai_model::layer_rns::tv;
pub use bonsai_model::{
    ProjDescriptor, ProjR, ProjectionBackend, ShareFountainBackend, ShareFountainExecutor, ShareFountainRegime,
};
use dark_3pc_core::mpc::ring::linear::Codes;
use dark_3pc_core::mpc::ring::{Arith, Aw, ZmExt2};
use dark_3pc_core::mpc::Party;
use dark_3pc_core::net::Traffic;
use dark_nonlin::field61::P61;
use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{
    expand_a_block, expand_ksk_a, tau as tau_stream, DirectStreamSketch, KskUpload, StreamParams, StreamQuery,
    StreamReinsPireProfile, StreamServerLayer, STREAM_PROTH_MAX_DELTA_BITS, STREAM_Q_BITS, STREAM_Q_FOLD,
};
use dark_pouw::xof::SeedSource;

const STREAM_M58: u64 = (1u64 << STREAM_Q_BITS) - 1;

/// 54-bit NTT-friendly prime (`< 2^56`, `== 1 mod 16384`) for checked 3PC `ZmExt2 <-> Z_q` bridge interop.
pub const Q_BRIDGE_54: u64 = 18_014_398_508_400_641;

// =========================================================================================================
// 1. Fast 58-bit Proth `Q_STREAM` Arithmetic & Native Negacyclic NTT (`n <= 4096`, `2^28 | Q_STREAM - 1`)
// =========================================================================================================

/// Exact division-free `(a * b) mod Q_STREAM` matching `dark-pouw::stream_reinspire::Q_STREAM`
/// (explicit wrapping ops avoid overflow-check branches inside hot NTT butterflies).
#[inline(always)]
pub fn mul_qstream(a: u64, b: u64) -> u64 {
    debug_assert!(a < Q_STREAM && b < Q_STREAM);
    let prod = (a as u128).wrapping_mul(b as u128);
    let x1 = (prod >> STREAM_Q_BITS) as u64;
    let x0 = (prod as u64) & STREAM_M58;
    let y = (x1 as u128).wrapping_mul(STREAM_Q_FOLD as u128);
    let y_hi = (y >> STREAM_Q_BITS) as u64;
    let t = y_hi
        .wrapping_mul(STREAM_Q_FOLD)
        .wrapping_add((y as u64) & STREAM_M58)
        .wrapping_add(x0);
    let t2 = (t >> STREAM_Q_BITS)
        .wrapping_mul(STREAM_Q_FOLD)
        .wrapping_add(t & STREAM_M58);
    if t2 >= Q_STREAM { t2.wrapping_sub(Q_STREAM) } else { t2 }
}

#[inline(always)]
pub fn add_qstream(a: u64, b: u64) -> u64 {
    let s = a.wrapping_add(b);
    if s >= Q_STREAM { s.wrapping_sub(Q_STREAM) } else { s }
}

#[inline(always)]
pub fn sub_qstream(a: u64, b: u64) -> u64 {
    if a >= b { a.wrapping_sub(b) } else { a.wrapping_add(Q_STREAM).wrapping_sub(b) }
}

#[inline(always)]
pub fn neg_qstream(a: u64) -> u64 {
    if a == 0 { 0 } else { Q_STREAM.wrapping_sub(a) }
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

/// Multiplicative inverse in `F_{Q_STREAM}` (`a != 0`) via short addition chain for
/// `Q_STREAM - 2 = 2^58 - 9 * 2^28 - 1 = (((2^26 - 1) * 16 + 6) * 2^28) + (2^28 - 1)`.
#[inline]
pub fn inv_qstream(a: u64) -> u64 {
    assert_ne!(a, 0, "inv_qstream(0)");
    let sq_n = |mut x: u64, n: usize| -> u64 {
        for _ in 0..n {
            x = mul_qstream(x, x);
        }
        x
    };
    let e2 = mul_qstream(mul_qstream(a, a), a); // 2^2 - 1
    let e3 = mul_qstream(mul_qstream(e2, e2), a); // 2^3 - 1
    let e6 = mul_qstream(sq_n(e3, 3), e3); // 2^6 - 1
    let e7 = mul_qstream(mul_qstream(e6, e6), a); // 2^7 - 1
    let e13 = mul_qstream(sq_n(e7, 6), e6); // 2^13 - 1
    let e26 = mul_qstream(sq_n(e13, 13), e13); // 2^26 - 1
    let e28 = mul_qstream(sq_n(e26, 2), e2); // 2^28 - 1
    let t_hi = mul_qstream(sq_n(e26, 3), e2); // (2^26 - 1) * 8 + 3
    let t_hi2 = mul_qstream(t_hi, t_hi); // (2^26 - 1) * 16 + 6
    mul_qstream(sq_n(t_hi2, 28), e28) // 2^58 - 9 * 2^28 - 1 = Q_STREAM - 2
}

/// Fused Cooley-Tukey (DIF) / Gentleman-Sande (DIT) negacyclic NTT in `Z_{Q_STREAM}[X] / (X^n + 1)`
/// backed by runtime-dispatched AVX2/NEON 62-bit Shoup kernels from `dark_pouw::stream_reinspire::ntt_q_simd`.
/// Cloning is `O(1)` (`Arc<NttQTables>`).
#[derive(Clone, Debug)]
pub struct ProthNtt {
    pub n: usize,
    tables: Arc<NttQTables>,
}

impl ProthNtt {
    pub fn new(n: usize) -> Self {
        assert!(n.is_power_of_two() && (4..=4096).contains(&n), "ring degree {n} must be power of 2 in 4..=4096");
        Self {
            n,
            tables: NttQTables::for_degree(n),
        }
    }

    /// Forward fused negacyclic Cooley-Tukey NTT (natural order -> bit-reversed evaluation order).
    /// Note that Galois conjugation `tau_{-1}` maps `u_hat[i] -> u_hat[n - 1 - i]` identically in this order.
    #[inline]
    pub fn fwd(&self, a: &mut [u64]) {
        assert_eq!(a.len(), self.n);
        ntt_q_simd::forward_bitrev(a, &self.tables);
    }

    /// Inverse fused negacyclic Gentleman-Sande NTT (bit-reversed evaluation order -> natural coefficient order).
    #[inline]
    pub fn inv(&self, a: &mut [u64]) {
        assert_eq!(a.len(), self.n);
        ntt_q_simd::inverse_bitrev_scaled(a, &self.tables);
    }

    /// Negacyclic product `a * b mod (X^n + 1, Q_STREAM)` into `out` where both operands are in NTT domain.
    #[inline]
    pub fn mul_ntt_pair_into(&self, a_ntt: &[u64], b_ntt: &[u64], out: &mut [u64]) {
        ntt_q_simd::pointwise_mul_q(a_ntt, b_ntt, out);
        self.inv(out);
    }

    /// Negacyclic product `a * b mod (X^n + 1, Q_STREAM)` where both operands are already in NTT domain.
    pub fn mul_ntt_pair(&self, a_ntt: &[u64], b_ntt: &[u64]) -> Vec<u64> {
        let mut prod = vec![0u64; self.n];
        self.mul_ntt_pair_into(a_ntt, b_ntt, &mut prod);
        prod
    }

    /// Zero-allocation fused RLWE decryption phase `a1 * u + a2 * tau_{-1}(u)` into `out` (`len = n`).
    #[inline]
    pub fn decrypt_phase_pair_into(&self, a1_ntt: &[u64], a2_ntt: &[u64], u_hat: &[u64], out: &mut [u64]) {
        ntt_q_simd::pointwise_decrypt_phase_q(a1_ntt, a2_ntt, u_hat, out);
        self.inv(out);
    }

    /// Fused RLWE decryption phase `a1 * u + a2 * tau_{-1}(u) mod (X^n + 1, Q_STREAM)` in ONE inverse NTT,
    /// using `u_hat` already in NTT domain (`tau_{-1}(u)_hat[i] == u_hat[n - 1 - i]`).
    pub fn decrypt_phase_pair(&self, a1_ntt: &[u64], a2_ntt: &[u64], u_hat: &[u64]) -> Vec<u64> {
        let mut acc = vec![0u64; self.n];
        self.decrypt_phase_pair_into(a1_ntt, a2_ntt, u_hat, &mut acc);
        acc
    }

    /// Negacyclic product `a * b mod (X^n + 1, Q_STREAM)` where `a_ntt` is already in NTT domain.
    pub fn mul_with_ntt(&self, a_ntt: &[u64], b: &[u64]) -> Vec<u64> {
        let mut b_hat = b.to_vec();
        self.fwd(&mut b_hat);
        let mut out = vec![0u64; self.n];
        self.mul_ntt_pair_into(&b_hat, a_ntt, &mut out);
        out
    }

    /// Negacyclic product `a * b mod (X^n + 1, Q_STREAM)`.
    pub fn mul_poly(&self, a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut a_hat = a.to_vec();
        self.fwd(&mut a_hat);
        self.mul_with_ntt(&a_hat, b)
    }

    /// Block-negacyclic `s * A` from pre-transformed `s_hat` into `out` (`len = k_dim`), reusing `prod_buf` (`len = n`).
    pub(crate) fn mul_block_negacyclic_from_hat_into(
        &self,
        s_hat: &[u64],
        a_blocks_ntt: &[Vec<u64>],
        k_dim: usize,
        prod_buf: &mut [u64],
        out: &mut [u64],
    ) {
        debug_assert_eq!(prod_buf.len(), self.n);
        debug_assert_eq!(out.len(), k_dim);
        let mut off = 0usize;
        for ap in a_blocks_ntt {
            self.mul_ntt_pair_into(s_hat, ap, prod_buf);
            let take = (k_dim - off).min(self.n);
            out[off..off + take].copy_from_slice(&prod_buf[..take]);
            off += take;
            if off >= k_dim {
                break;
            }
        }
    }

    /// Block-negacyclic `s * A` for `a_blocks_ntt` (length `ceil(k_dim / n)`), truncated to `k_dim`.
    pub fn mul_block_negacyclic(&self, s: &[u64], a_blocks_ntt: &[Vec<u64>], k_dim: usize) -> Vec<u64> {
        let mut s_hat = s.to_vec();
        self.fwd(&mut s_hat);
        let mut prod_buf = vec![0u64; self.n];
        let mut out = vec![0u64; k_dim];
        self.mul_block_negacyclic_from_hat_into(&s_hat, a_blocks_ntt, k_dim, &mut prod_buf, &mut out);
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
/// Supports `block == 1` (`H_1 = I`, pure diagonal/identity transform) as well as power-of-two `H_block`.
pub fn apply_l_qstream(x: &[u64], signs: &[i8], gain: &[u64], block: usize) -> Vec<u64> {
    assert!(block.is_power_of_two() && block >= 1);
    assert_eq!(x.len(), signs.len());
    assert_eq!(x.len(), gain.len());
    assert_eq!(x.len() % block, 0);
    let mut v = vec![0u64; x.len()];
    if gain.iter().all(|&g| g == 1) {
        v.copy_from_slice(x);
    } else {
        qstream_mul_slice(x, gain, &mut v);
    }
    for (val, &si) in v.iter_mut().zip(signs) {
        if si < 0 {
            *val = neg_qstream(*val);
        }
    }
    if block >= 2 {
        for chunk in v.chunks_exact_mut(block) {
            ntt_q_simd::fwht_block_q(chunk);
        }
    }
    v
}

/// In-place `L^{-1}(v) = gain^{-1} * signs * (block^{-1} * H_block(v)) mod Q_STREAM` (zero alloc).
fn apply_l_inv_qstream_inplace(v: &mut [u64], signs: &[i8], gain_inv: &[u64], gain_is_one: bool, block: usize) {
    assert!(block.is_power_of_two() && block >= 1);
    assert_eq!(v.len(), signs.len());
    assert_eq!(v.len(), gain_inv.len());
    assert_eq!(v.len() % block, 0);
    if block >= 2 {
        let blk_inv = inv_qstream(block as u64);
        for chunk in v.chunks_exact_mut(block) {
            ntt_q_simd::fwht_block_q(chunk);
        }
        qstream_mul_scalar_inplace(v, blk_inv);
    }
    for (val, &si) in v.iter_mut().zip(signs) {
        if si < 0 {
            *val = neg_qstream(*val);
        }
    }
    if !gain_is_one {
        let tmp = v.to_vec();
        qstream_mul_slice(&tmp, gain_inv, v);
    }
}

/// Exact inverse `L^{-1}(y) = gain^{-1} * signs * (block^{-1} * H_block(y)) mod Q_STREAM`.
/// Supports `block == 1` (`H_1 = I`) as well as power-of-two `H_block`.
pub fn apply_l_inv_qstream(y: &[u64], signs: &[i8], gain_inv: &[u64], block: usize) -> Vec<u64> {
    let mut v = y.to_vec();
    let gain_is_one = gain_inv.iter().all(|&g| g == 1);
    apply_l_inv_qstream_inplace(&mut v, signs, gain_inv, gain_is_one, block);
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
// 3. Regime B: Fused Algebraic Packed Query + GPU-Prepacked B* + Packed BFV Decrypt (Q_STREAM -> M61)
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
    /// Pre-transformed forward NTTs of `holder_u[i]` (reused across query & multi-block decrypt!).
    holder_u_hat: Vec<Vec<u64>>,
    gain_inv_is_one: bool,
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
        let mut coeffs_buf = Vec::with_capacity(ctx_q.t);
        let mut sh_buf = vec![0u64; n_holders];
        for k in 0..n_rlwe {
            ctx_q.share_replicated_into(secret_s_mod_q[k], rng, &mut coeffs_buf, &mut sh_buf);
            for i in 0..n_holders {
                holder_u[i][k] = sh_buf[i];
            }
        }
        let mut holder_u_hat = holder_u.clone();
        for u_hat in &mut holder_u_hat {
            ntt.fwd(u_hat);
        }
        let gain_inv_is_one = gain_inv.iter().all(|&g| g == 1);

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
            holder_u_hat,
            gain_inv_is_one,
        }
    }

    /// Construct a Regime B session bound directly to an external `StreamServerLayer`'s public `a_blocks_ntt`
    /// and `ksk_a_ntt` (reusing precomputed `ctx_q`, `ctx_m61`, and `ntt` tables) and derive its matching
    /// Galois key [`KskUpload`] (`b_l = -ksk_a[l] * S + e_l + z^l * tau_5(S) mod Q_STREAM`, `e_l ~ CBD(ksk_cbd_eta)`).
    pub fn setup_for_stream_layer(
        ctx_q: PssContext,
        ctx_m61: PssContext,
        ntt: ProthNtt,
        k_dim: usize,
        hadamard_block: usize,
        signs: Vec<i8>,
        gain: Vec<u64>,
        a_blocks_ntt: Vec<Vec<u64>>,
        ksk_a_ntt: &[Vec<u64>],
        z_bits: u32,
        ksk_cbd_eta: u32,
        rng: &mut FountainRng,
    ) -> (Self, KskUpload) {
        assert_eq!(ctx_q.q, Q_STREAM);
        assert_eq!(ctx_m61.q, M61);
        assert_eq!(ctx_q.n, ctx_m61.n);
        assert_eq!(ctx_q.l, ctx_m61.l);
        assert_eq!(ctx_q.t, ctx_m61.t);
        assert_eq!(k_dim % ctx_q.l, 0, "k_dim={k_dim} must be a multiple of l={}", ctx_q.l);
        assert!(hadamard_block.is_power_of_two() && hadamard_block >= 1);
        assert_eq!(k_dim % hadamard_block, 0);
        assert_eq!(signs.len(), k_dim);
        assert_eq!(gain.len(), k_dim);
        assert_eq!(a_blocks_ntt.len(), k_dim.div_ceil(ntt.n));

        let n_holders = ctx_q.n;
        let n_rlwe = ntt.n;
        let gain_inv_is_one = gain.iter().all(|&g| g == 1);
        let gain_inv: Vec<u64> = if gain_inv_is_one {
            vec![1u64; k_dim]
        } else {
            gain.iter().map(|&g| inv_qstream(g)).collect()
        };

        // Sample fresh non-zero ternary RLWE secret S in {-1, 0, 1}^{n_rlwe} and share as replicated degree-d shares.
        let mut secret_s_mod_q: Vec<u64> = (0..n_rlwe)
            .map(|_| mod_from_i128((rng.next_u64() % 3) as i128 - 1, Q_STREAM))
            .collect();
        if secret_s_mod_q.iter().all(|&v| v == 0) {
            secret_s_mod_q[0] = 1;
        }
        let mut holder_u = vec![vec![0u64; n_rlwe]; n_holders];
        let mut coeffs_buf = Vec::with_capacity(ctx_q.t);
        let mut sh_buf = vec![0u64; n_holders];
        for c in 0..n_rlwe {
            ctx_q.share_replicated_into(secret_s_mod_q[c], rng, &mut coeffs_buf, &mut sh_buf);
            for i in 0..n_holders {
                holder_u[i][c] = sh_buf[i];
            }
        }
        let mut holder_u_hat = holder_u.clone();
        for u_hat in &mut holder_u_hat {
            ntt.fwd(u_hat);
        }

        // Build matching Galois key KskUpload: b_l = -ksk_a[l] * S + e_l + z^l * tau_5(S) mod Q_STREAM.
        // Forward-NTT `secret_s_mod_q` ONCE outside the `ell` loop!
        let s_t5 = tau_stream(5, &secret_s_mod_q);
        let mut s_hat = secret_s_mod_q.clone();
        ntt.fwd(&mut s_hat);
        let step_z = 1u64 << z_bits;
        let mut g_pow = 1u64;
        let mut prod = vec![0u64; n_rlwe];
        let mut b_polys = Vec::with_capacity(ksk_a_ntt.len());
        for a_hat in ksk_a_ntt {
            ntt.mul_ntt_pair_into(&s_hat, a_hat, &mut prod);
            let mut b_l = vec![0u64; n_rlwe];
            for c in 0..n_rlwe {
                let e_c = mod_from_i128(rng.next_cbd(ksk_cbd_eta) as i128, Q_STREAM);
                b_l[c] = add_qstream(
                    add_qstream(neg_qstream(prod[c]), e_c),
                    mul_qstream(g_pow, s_t5[c]),
                );
            }
            b_polys.push(b_l);
            g_pow = mul_qstream(g_pow, step_z);
        }

        let sess = Self {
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
            holder_u_hat,
            gain_inv_is_one,
        };
        (sess, KskUpload { b: b_polys })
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
        let mut prod_buf = vec![0u64; self.ntt.n];
        let mut neg_sa_buf = vec![0u64; self.k_dim];
        for i in 0..n {
            self.ntt.mul_block_negacyclic_from_hat_into(
                &self.holder_u_hat[i],
                &self.a_blocks_ntt,
                self.k_dim,
                &mut prod_buf,
                &mut neg_sa_buf,
            );
            for v in &mut neg_sa_buf {
                *v = neg_qstream(*v);
            }
            apply_l_inv_qstream_inplace(
                &mut neg_sa_buf,
                &self.signs,
                &self.gain_inv,
                self.gain_inv_is_one,
                self.hadamard_block,
            );
            let ell_i = self.ctx_q.l_to_alpha_row(i);
            for b in 0..blocks_k {
                let q_bi = qstream_dot_simd(ell_i, &neg_sa_buf[b * l..(b + 1) * l]);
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
    ///
    /// # Panics
    /// Fail-closed abort when a block's holder messages are corrupted beyond the Berlekamp-Welch radius (or the
    /// committee has no redundancy at degree `2d`); [`Self::try_gpu_unpack_fused_query`] returns that as an error.
    pub fn gpu_unpack_fused_query(&self, holder_msgs: &[Vec<u64>]) -> Vec<u64> {
        self.try_gpu_unpack_fused_query(holder_msgs)
            .expect("fused packed query opening failed SCRAPE/Berlekamp-Welch verification (fail-closed abort)")
    }

    /// Fallible [`Self::gpu_unpack_fused_query`]: every degree-`2d` block opening is `SCRAPE`-verified over all
    /// `N` holder messages with Berlekamp-Welch fallback.
    pub fn try_gpu_unpack_fused_query(&self, holder_msgs: &[Vec<u64>]) -> Result<Vec<u64>, DecodeError> {
        let n = self.ctx_q.n;
        let l = self.ctx_q.l;
        let blocks_k = self.k_dim / l;
        if holder_msgs.len() != n {
            return Err(DecodeError::ShareLengthMismatch { got: holder_msgs.len(), expected: n });
        }
        let mut v_gpu = vec![0u64; self.k_dim];
        let mut evals = vec![0u64; n];
        for b in 0..blocks_k {
            for i in 0..n {
                evals[i] = holder_msgs[i][b];
            }
            let slots = self.ctx_q.open_2d(&evals)?.slots;
            v_gpu[b * l..(b + 1) * l].copy_from_slice(&slots);
        }
        Ok(apply_l_qstream(&v_gpu, &self.signs, &self.gain, self.hadamard_block))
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

    /// **End-to-End Packed BFV Decryption + MSB Wrap-Lift (`Q_STREAM -> M61`)** for 1 `l`-slot output block
    /// starting at RLWE polynomial coefficient `coeff_offset` (`coeff_offset + l <= n_rlwe`)!
    ///
    /// # Panics
    /// Fail-closed abort when the masked phase opening fails verification; see
    /// [`Self::try_packed_decrypt_block_slice_to_m61`].
    pub fn packed_decrypt_block_slice_to_m61(
        &self,
        b_star_packed: &[u64],
        a1: &[u64],
        a2: &[u64],
        coeff_offset: usize,
        pre: &PackedDecryptPreproc,
    ) -> HighDegreeShare {
        self.try_packed_decrypt_block_slice_to_m61(b_star_packed, a1, a2, coeff_offset, pre)
            .expect("masked BFV phase opening failed SCRAPE/Berlekamp-Welch verification (fail-closed abort)")
    }

    /// Fallible [`Self::packed_decrypt_block_slice_to_m61`]: the King's degree-`(d + l - 1)` masked phase
    /// opening is `SCRAPE`-verified over all `N` holders with Berlekamp-Welch fallback.
    pub fn try_packed_decrypt_block_slice_to_m61(
        &self,
        b_star_packed: &[u64],
        a1: &[u64],
        a2: &[u64],
        coeff_offset: usize,
        pre: &PackedDecryptPreproc,
    ) -> Result<HighDegreeShare, DecodeError> {
        let n = self.ctx_q.n;
        let l = self.ctx_q.l;
        let n_rlwe = self.ntt.n;
        assert_eq!(b_star_packed.len(), n);
        assert_eq!(a1.len(), n_rlwe);
        assert_eq!(a2.len(), n_rlwe);
        assert!(coeff_offset + l <= n_rlwe);

        let mut a1_ntt = a1.to_vec();
        let mut a2_ntt = a2.to_vec();
        self.ntt.fwd(&mut a1_ntt);
        self.ntt.fwd(&mut a2_ntt);

        // 1. Holder local phase share + smudged mask mod Q_STREAM (1 scalar up to King!)
        let mut to_king = vec![0u64; n];
        let mut p_total = vec![0u64; n_rlwe];
        for i in 0..n {
            self.ntt
                .decrypt_phase_pair_into(&a1_ntt, &a2_ntt, &self.holder_u_hat[i], &mut p_total);
            let p_packed = qstream_dot_simd(self.ctx_q.l_to_alpha_row(i), &p_total[coeff_offset..coeff_offset + l]);
            let phase_i = add_qstream(b_star_packed[i], p_packed);
            to_king[i] = add_qstream(phase_i, pre.sh_mask_q_high[i]);
        }

        // 2. King reconstructs masked noisy phase mod Q_STREAM, BFV-rounds to c_s in [0, 2^k),
        //    encodes C(alpha_i) and C_bar_msb(alpha_i) in M61 (2 scalars down!).
        let z_slots = self.ctx_q.open_high(&to_king)?.slots;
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
        let mut wrap = vec![0u64; n];
        m61_mul_slice(&poly_cbm_m61, &pre.sh_r_msb_m61, &mut wrap);
        m61_mul_scalar_inplace(&mut wrap, p_msg_m61);
        let mut sh_y_m61 = vec![0u64; n];
        m61_sub_slice(&poly_c_m61, &pre.sh_r_m61, &mut sh_y_m61);
        m61_add_assign(&mut sh_y_m61, &wrap);
        m61_add_const_inplace(&mut sh_y_m61, shift_off);

        Ok(HighDegreeShare::new(sh_y_m61, self.ctx_m61.deg_high()))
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
        self.packed_decrypt_block_slice_to_m61(b_star_packed, a1, a2, 0, pre)
    }

    /// Batched Packed BFV Decryption + MSB Wrap-Lift (`Q_STREAM -> M61`) for all `l`-slot output blocks
    /// packed inside one `n_rlwe`-coefficient RLWE ciphertext `(a1, a2)`: computes `a1 * holder_u[i]` and
    /// `a2 * tau_{-1}(holder_u[i])` ONCE per holder per RLWE block and lifts every sub-block `s_blk`
    /// (`coeff_offset = s_blk * l`) into a degree-`(d + l - 1)` `M61` [`HighDegreeShare`].
    ///
    /// # Panics
    /// Fail-closed abort when any masked phase opening fails verification; see
    /// [`Self::try_packed_decrypt_rlwe_block_to_m61`].
    pub fn packed_decrypt_rlwe_block_to_m61(
        &self,
        b_star_packed_blocks: &[Vec<u64>],
        a1: &[u64],
        a2: &[u64],
        pre_blocks: &[PackedDecryptPreproc],
    ) -> Vec<HighDegreeShare> {
        self.try_packed_decrypt_rlwe_block_to_m61(b_star_packed_blocks, a1, a2, pre_blocks)
            .expect("masked BFV phase opening failed SCRAPE/Berlekamp-Welch verification (fail-closed abort)")
    }

    /// Fallible [`Self::packed_decrypt_rlwe_block_to_m61`] (every masked phase opening `SCRAPE`-verified).
    pub fn try_packed_decrypt_rlwe_block_to_m61(
        &self,
        b_star_packed_blocks: &[Vec<u64>],
        a1: &[u64],
        a2: &[u64],
        pre_blocks: &[PackedDecryptPreproc],
    ) -> Result<Vec<HighDegreeShare>, DecodeError> {
        let n = self.ctx_q.n;
        let l = self.ctx_q.l;
        let n_rlwe = self.ntt.n;
        let n_sub = b_star_packed_blocks.len();
        assert_eq!(n_sub, pre_blocks.len());
        assert_eq!(a1.len(), n_rlwe);
        assert_eq!(a2.len(), n_rlwe);
        assert!(n_sub * l <= n_rlwe);

        let mut a1_ntt = a1.to_vec();
        let mut a2_ntt = a2.to_vec();
        self.ntt.fwd(&mut a1_ntt);
        self.ntt.fwd(&mut a2_ntt);

        let mut to_king_all = vec![vec![0u64; n]; n_sub];
        let mut p_total = vec![0u64; n_rlwe];
        for i in 0..n {
            self.ntt
                .decrypt_phase_pair_into(&a1_ntt, &a2_ntt, &self.holder_u_hat[i], &mut p_total);
            let ell_i = self.ctx_q.l_to_alpha_row(i);
            for sb in 0..n_sub {
                let coeff_off = sb * l;
                let p_packed = qstream_dot_simd(ell_i, &p_total[coeff_off..coeff_off + l]);
                let phase_i = add_qstream(b_star_packed_blocks[sb][i], p_packed);
                to_king_all[sb][i] = add_qstream(phase_i, pre_blocks[sb].sh_mask_q_high[i]);
            }
        }

        let q128 = Q_STREAM as u128;
        let deg_high = self.ctx_m61.deg_high();
        let mut outs = Vec::with_capacity(n_sub);
        let mut wrap = vec![0u64; n];
        for sb in 0..n_sub {
            let pre = &pre_blocks[sb];
            let z_slots = self.ctx_q.open_high(&to_king_all[sb])?.slots;
            let p_msg = pre.bfv.p_msg;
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
            let shift_off = m61_from_i64(-(1i64 << (pre.bfv.k_msg - 2)));
            let p_msg_m61 = p_msg as u64;
            m61_mul_slice(&poly_cbm_m61, &pre.sh_r_msb_m61, &mut wrap);
            m61_mul_scalar_inplace(&mut wrap, p_msg_m61);
            let mut sh_y_m61 = vec![0u64; n];
            m61_sub_slice(&poly_c_m61, &pre.sh_r_m61, &mut sh_y_m61);
            m61_add_assign(&mut sh_y_m61, &wrap);
            m61_add_const_inplace(&mut sh_y_m61, shift_off);
            outs.push(HighDegreeShare::new(sh_y_m61, deg_high));
        }
        Ok(outs)
    }
}

/// Wire encoding of field words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WireWordEncoding {
    /// One little-endian `u64` per residue, as `enc_u64_slice` puts it on the wire today (8 B per word).
    U64,
    /// Bit-packed canonical residues: 58 bits per `Q_STREAM` word, 61 bits per `M61` word.
    BitPacked,
}

impl WireWordEncoding {
    pub fn q_stream_bytes(self) -> f64 {
        match self {
            Self::U64 => 8.0,
            Self::BitPacked => STREAM_Q_BITS as f64 / 8.0,
        }
    }

    pub fn m61_bytes(self) -> f64 {
        match self {
            Self::U64 => 8.0,
            Self::BitPacked => 61.0 / 8.0,
        }
    }
}

/// Inputs of the Regime B per-holder traffic and round model ([`RegimeBBandwidthReport::compute`]).
///
/// Modeled per layer and token: every projection group (fused query upload, prepacked `b*` download, King
/// decrypt up + `(C, C_bar_msb)` down), 2 `RMSNorm`s, the one-hop `SwiGLU`, and (GDN layers only) the
/// rank-1 state rollback. NOT modeled: attention scores / softmax / KV cache, `conv1d`, the MTP head,
/// embedding and LM head. Those add to both the packed and unpacked columns.
#[derive(Clone, Debug)]
pub struct RegimeBBandwidthConfig {
    pub model: BonsaiConfig,
    /// Packing factor `l` (`l = 1` is the unpacked baseline).
    pub l_pack: usize,
    /// Draft tokens processed per speculative step (`T = 8` MTP): every draft pays the per-token costs.
    pub draft_tokens_per_step: usize,
    /// Tokens accepted per speculative step (`1 <= accepted <= draft_tokens_per_step`). Reported traffic is per
    /// ACCEPTED token: `(draft_tokens_per_step * per_token + per_step) / accepted`.
    pub expected_accepted_mtp_tokens: f64,
    pub wire: WireWordEncoding,
    /// Measured cost of one `RMSNorm` excluding its per-block output scaling
    /// ([`crate::RmsNormMpcResult::scalar_log`]); independent of `D` and `l`.
    pub rmsnorm_scalar_log: MpcRoundLog,
    /// One-hot `SwiGLU` ring size ([`crate::OneHotQuadSwiGlu::ring_buckets`]).
    pub swiglu_ring_buckets: usize,
}

impl RegimeBBandwidthConfig {
    /// Bonsai-27B with `l = 128`, from measured `RMSNorm` costs.
    pub fn bonsai_27b(
        draft_tokens_per_step: usize,
        expected_accepted_mtp_tokens: f64,
        wire: WireWordEncoding,
        rmsnorm_scalar_log: MpcRoundLog,
        swiglu_ring_buckets: usize,
    ) -> Self {
        Self {
            model: BonsaiConfig::bonsai_27b(),
            l_pack: 128,
            draft_tokens_per_step,
            expected_accepted_mtp_tokens,
            wire,
            rmsnorm_scalar_log,
            swiglu_ring_buckets,
        }
    }
}

/// Per-holder traffic per ACCEPTED token.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RegimeBTraffic {
    pub q_stream_words: f64,
    pub m61_words: f64,
    pub bytes_per_holder: f64,
}

/// Regime B per-holder traffic (packed `l` vs unpacked `l = 1`) and sequential rounds per speculative step.
#[derive(Clone, Debug, PartialEq)]
pub struct RegimeBBandwidthReport {
    pub packed: RegimeBTraffic,
    pub unpacked: RegimeBTraffic,
    pub reduction_factor: f64,
    /// Sequential communication rounds of one decode step across all layers.
    pub rounds_per_step: usize,
    /// Rounds of one `RMSNorm` (measured scalar part + 2 output-scaling rounds).
    pub rmsnorm_rounds: usize,
    /// Per-holder bytes of the GDN state rollback alone (charged to `num_gdn_layers` only), per accepted token.
    pub gdn_state_bytes_per_holder: f64,
}

impl RegimeBBandwidthReport {
    fn traffic(cfg: &RegimeBBandwidthConfig, l: usize) -> (RegimeBTraffic, f64) {
        let m = &cfg.model;
        let blocks = |x: usize| x.div_ceil(l) as f64;
        let h = m.hidden_size;
        let inter = m.intermediate_size;
        // Per processed (draft) token, then per speculative step.
        let mut q_words = 0.0f64;
        let mut m61_words = 0.0f64;
        let mut step_m61 = 0.0f64;
        for layer in 0..m.num_layers {
            let groups: [(usize, usize); 4] = if m.is_full_attention(layer) {
                [(h, m.attn_q_rows() + 2 * m.attn_kv_dim()), (m.attn_o_dim(), h), (h, 2 * inter), (inter, h)]
            } else {
                [(h, m.qkv_dim() + m.val_dim() + 2 * m.linear_num_value_heads), (m.val_dim(), h), (h, 2 * inter), (inter, h)]
            };
            for (k_in, n_out) in groups {
                // query upload (K/l) + prepacked b* download + King decrypt up: Q_STREAM words
                q_words += blocks(k_in) + 2.0 * blocks(n_out);
                // King -> holder (C, C_bar_msb) evaluations: M61 words
                m61_words += 2.0 * blocks(n_out);
            }
            // 2 RMSNorms over D = h: measured scalar part + 5 words per output block (trunc 1 up + 2 down, DIK 2).
            m61_words += 2.0 * (cfg.rmsnorm_scalar_log.words_per_holder as f64 + 5.0 * blocks(h));
            // One-hop SwiGLU: 2 masked words up per block; the King ships min(2l, 6 * ring) words down.
            let down = (2 * l).min(6 * cfg.swiglu_ring_buckets) as f64;
            m61_words += blocks(inter) * (2.0 + down);
            if !m.is_full_attention(layer) {
                // GDN state rollback: one fused DIK (2 words) per l-column row block, once per speculative step.
                step_m61 += 2.0 * blocks(m.gdn_state_elems());
            }
        }
        let drafts = cfg.draft_tokens_per_step as f64;
        let acc = cfg.expected_accepted_mtp_tokens;
        let q_acc = drafts * q_words / acc;
        let m61_acc = (drafts * m61_words + step_m61) / acc;
        let bytes = q_acc * cfg.wire.q_stream_bytes() + m61_acc * cfg.wire.m61_bytes();
        (
            RegimeBTraffic {
                q_stream_words: q_acc,
                m61_words: m61_acc,
                bytes_per_holder: bytes,
            },
            step_m61 / acc * cfg.wire.m61_bytes(),
        )
    }

    /// Evaluate the model. All numbers are per holder; `rounds_per_step` is sequential latency of one step.
    pub fn compute(cfg: &RegimeBBandwidthConfig) -> Self {
        assert!(
            cfg.expected_accepted_mtp_tokens >= 1.0
                && cfg.expected_accepted_mtp_tokens <= cfg.draft_tokens_per_step as f64,
            "need 1 <= expected_accepted_mtp_tokens <= draft_tokens_per_step"
        );
        assert!(cfg.l_pack >= 1);
        let (packed, gdn_state_bytes_per_holder) = Self::traffic(cfg, cfg.l_pack);
        let (unpacked, _) = Self::traffic(cfg, 1);
        let rmsnorm_rounds = cfg.rmsnorm_scalar_log.rounds + 2;
        // Per layer: 2 RMSNorms; 4 projection groups x (upload, GPU response, King up, King down); the SwiGLU
        // masked opening (1); GDN layers add the state-rollback DIK (1).
        let m = &cfg.model;
        let per_layer_common = 2 * rmsnorm_rounds + 4 * 4 + 1;
        let rounds_per_step = m.num_layers * per_layer_common + m.num_gdn_layers();
        Self {
            reduction_factor: unpacked.bytes_per_holder / packed.bytes_per_holder,
            packed,
            unpacked,
            rounds_per_step,
            rmsnorm_rounds,
            gdn_state_bytes_per_holder,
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

    /// Reconstruct all `l` output vectors (`l x N_out` mod `q`) from ALL `N` holder outputs, every column
    /// `SCRAPE`-verified with Berlekamp-Welch fallback (requires `N >= d + 2`).
    pub fn open_cross_token_outputs(&self, holder_y: &[Vec<u64>]) -> Result<Vec<Vec<u64>>, DecodeError> {
        let l = self.ctx.l;
        if holder_y.len() != self.ctx.n {
            return Err(DecodeError::ShareLengthMismatch { got: holder_y.len(), expected: self.ctx.n });
        }
        let n_out = holder_y[0].len();
        let mut rows_out = vec![vec![0u64; n_out]; l];
        let mut col_shares = vec![0u64; self.ctx.n];
        for col in 0..n_out {
            for (p, hy) in holder_y.iter().enumerate() {
                col_shares[p] = hy[col];
            }
            let slots = self.ctx.open_d(&col_shares)?.slots;
            for s in 0..l {
                rows_out[s][col] = slots[s];
            }
        }
        Ok(rows_out)
    }
}

// =========================================================================================================
// 5. Concrete `ShareFountainExecutor` Wiring into `bonsai-model`'s `ProjectionBackend<ZmExt2>`
// =========================================================================================================

/// Optional worker fault injection for verifying pre-decryption integrity detection on RLWE/NTT responses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum WorkerFaultInjection {
    #[default]
    None,
    /// Add `delta (mod Q_STREAM)` to `resp.b_star[idx]` before returning the worker response.
    TamperBStar { idx: usize, delta: u64 },
    /// Add `delta (mod Q_STREAM)` to `mask.a1[block][coeff]` before returning the worker response.
    TamperMaskA1 { block: usize, coeff: usize, delta: u64 },
}

/// Test-only committee misbehaviour for the Regime B executor (separate from [`WorkerFaultInjection`], which
/// models the GPU worker).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum CommitteeFaultInjection {
    #[default]
    None,
    /// Party `party` adds `delta` to the contribution of its local holder `local_holder` in every King opening
    /// (input lift and decrypt lift). Must be corrected by Berlekamp-Welch with that holder blamed.
    CorruptHolderShare { party: usize, local_holder: usize, delta: u64 },
    /// King copy 0 adds `delta` to the first share it re-deals to party 2 in both lifts. Party 2 must reject it
    /// against King copy 1's digest and the whole committee must abort.
    ForgeKingRedeal { delta: u64 },
}

/// Audit counters and masked wire samples recorded during [`ShareFountainBonsaiExecutor::project_shares`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ShareFountainAudit {
    /// Cleartext `x` openings inside the executor (ALWAYS `0`!).
    pub cleartext_x_openings: u64,
    /// Cleartext `y` openings inside the executor (ALWAYS `0`!).
    pub cleartext_y_openings: u64,
    /// Masked 3PC `ZmExt2 -> M61/Q_STREAM` input conversions executed.
    pub masked_input_conversions: u64,
    /// Fused Algebraic Packed Queries built with mandatory `[[0]]_{2d}` degree-blinding.
    pub fused_queries_built: u64,
    /// Confirms mandatory `[[0]]_{2d}` degree-blinding was applied on every fused query.
    pub zero_2d_blinding_enforced: bool,
    /// Worker RLWE/NTT responses verified via `DirectStreamSketch` + mask digest before decryption.
    pub rlwe_ntt_responses_verified: u64,
    /// Per-holder `BfvWrapLiftParams` (`Q_STREAM -> M61`) share lifts executed.
    pub bfv_wrap_lifts_executed: u64,
    /// Masked `M61 -> 3PC ZmExt2` output conversions executed.
    pub masked_output_conversions: u64,
    /// Maximum Shamir holders hosted by this party (`<= shamir_privacy_threshold` guarantees 0-bit leakage).
    pub max_holders_per_party: usize,
    /// Shamir privacy threshold `t` of the active committee.
    pub shamir_privacy_threshold: usize,
    /// Samples of opened masked input values `z` (uniformly masked; never cleartext `x`).
    pub opened_masked_input_samples: Vec<u64>,
    /// Samples of opened masked BFV decryption phases `z_dec` (uniformly masked; never cleartext `y`).
    pub opened_masked_phase_samples: Vec<u64>,
    /// `SCRAPE`-verified openings executed by this party (as King copy or Regime A opener).
    pub verified_openings: u64,
    /// Global holder ids blamed by Berlekamp-Welch in this party's King openings (sorted, deduplicated).
    pub blamed_holders: Vec<usize>,
    /// King re-deals cross-checked by party 2 (two King copies must agree byte-for-byte).
    pub king_redeal_cross_checks: u64,
    /// RLWE ring degree used by the most recent Regime B call.
    pub stream_ring_n: usize,
    /// Whether the most recent Regime B call ran a production `StreamParams` profile.
    pub stream_params_production: bool,
    /// Derived decryption noise bound of the most recent Regime B layer.
    pub stream_noise_bound: u64,
    /// BFV plaintext bits `k_msg` chosen from that noise bound.
    pub bfv_k_msg: u32,
}

impl ShareFountainAudit {
    fn blame(&mut self, ids: &[usize]) {
        for &id in ids {
            if let Err(pos) = self.blamed_holders.binary_search(&id) {
                self.blamed_holders.insert(pos, id);
            }
        }
    }
}

fn os_random_seed_32() -> [u8; 32] {
    let mut seed = [0u8; 32];
    getrandom::getrandom(&mut seed).expect("OS CSPRNG unavailable");
    seed
}

fn enc_u64_slice(v: &[u64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(v.len() * 8);
    for &x in v {
        out.extend_from_slice(&x.to_le_bytes());
    }
    out
}

/// Fast SIMD-accelerated dot product mod `Q_STREAM` (zero 128-bit division).
#[inline]
fn dot_qstream(a: &[u64], b: &[u64]) -> u64 {
    qstream_dot_simd(a, b)
}

/// Non-panicking decode for messages a malicious peer controls.
fn try_dec_u64_slice(bytes: &[u8], expected: usize) -> Option<Vec<u64>> {
    if bytes.len() != expected * 8 {
        return None;
    }
    Some(dec_u64_slice(bytes, expected))
}

/// Non-panicking decode for Zm slices received from a peer.
fn try_dec_zm_slice(bytes: &[u8], expected: usize) -> Option<Vec<(u64, u64)>> {
    if bytes.len() != expected * 16 {
        return None;
    }
    Some(dec_zm_slice(bytes, expected))
}

/// One all-to-all round in which every party announces whether its local checks passed; returns `true` only if
/// all three parties report success. Keeps an abort detected by one party from deadlocking the others.
fn agree_all_ok(p: &mut Party, local_ok: bool) -> bool {
    let me = p.id;
    let others = [(me + 1) % 3, (me + 2) % 3];
    let flag = vec![u8::from(local_ok)];
    let rx = p.net.exchange(
        vec![(others[0], flag.clone()), (others[1], flag)],
        &others,
        Traffic::Online,
    );
    local_ok && rx.iter().all(|m| m.as_slice() == [1u8])
}

fn dec_u64_slice(bytes: &[u8], expected: usize) -> Vec<u64> {
    assert_eq!(bytes.len(), expected * 8, "wire u64 slice length mismatch");
    bytes
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
        .collect()
}

fn enc_zm_slice(v: &[(u64, u64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(v.len() * 16);
    for &(a, b) in v {
        out.extend_from_slice(&a.to_le_bytes());
        out.extend_from_slice(&b.to_le_bytes());
    }
    out
}

fn dec_zm_slice(bytes: &[u8], expected: usize) -> Vec<(u64, u64)> {
    assert_eq!(bytes.len(), expected * 16, "wire Zm slice length mismatch");
    bytes
        .chunks_exact(16)
        .map(|c| {
            (
                u64::from_le_bytes(c[0..8].try_into().unwrap()),
                u64::from_le_bytes(c[8..16].try_into().unwrap()),
            )
        })
        .collect()
}

fn build_ternary_group_weight(desc: ProjDescriptor, proj: &ProjR, l_pack: usize) -> (IntWeight, usize, usize) {
    let k = proj.k;
    let n_out = proj.n;
    assert_eq!(k % GROUP, 0, "k={k} must be divisible by GROUP={GROUP}");
    let ng = k / GROUP;
    let n_cols_raw = n_out * ng;
    let n_cols = n_cols_raw.next_multiple_of(l_pack);
    let mut w_flat = vec![0i8; k * n_cols];
    let mut row_codes = vec![0i8; k];
    for row in 0..n_out {
        match &proj.codes {
            Codes::I8(c) => row_codes.copy_from_slice(&c[row * k..(row + 1) * k]),
            Codes::Packed(words) => {
                let wpr = k / 16;
                let rw = &words[row * wpr..(row + 1) * wpr];
                for (wi, &word) in rw.iter().enumerate() {
                    for s in 0..16 {
                        row_codes[wi * 16 + s] = ((word >> (2 * s)) & 3) as i8 - 1;
                    }
                }
            }
        }
        for g in 0..ng {
            let col = row * ng + g;
            let base = g * GROUP;
            for j in 0..GROUP {
                w_flat[(base + j) * n_cols + col] = row_codes[base + j];
            }
        }
    }
    let mut col_l1_max = 0u64;
    let mut col_l2sq_max = 0u64;
    let mut wmax = 0u32;
    for col in 0..n_cols {
        let mut l1 = 0u64;
        let mut l2 = 0u64;
        for j in 0..k {
            let v = w_flat[j * n_cols + col].unsigned_abs() as u64;
            l1 += v;
            l2 += v * v;
            wmax = wmax.max(v as u32);
        }
        col_l1_max = col_l1_max.max(l1);
        col_l2sq_max = col_l2sq_max.max(l2);
    }
    let iw = IntWeight {
        name: format!("sf-l{}-{:?}", desc.layer, desc.kind),
        k,
        n: n_cols,
        w: w_flat,
        col_scale: vec![1.0; n_cols],
        lq: 1,
        col_l2sq_max: col_l2sq_max.max(1),
        wmax: wmax.max(1),
        col_l1_max: col_l1_max.max(1),
        scale_rel_err_rms: 0.0,
    };
    (iw, ng, n_cols_raw)
}

/// Live `bonsai-model` [`ShareFountainExecutor`] adapter supporting BOTH:
/// - [`ShareFountainRegime::RegimeACrossToken`]: exports 3PC additive shares via checked `ZmExt2 <-> Z_q`,
///   packs the `t` token rows via Cross-`(User x MTP-Token)` packed Shamir (`0` GEMM repack!), and evaluates
///   `ProjR` uniformly on every holder share with CSPRNG randomness;
/// - [`ShareFountainRegime::RegimeBPackedStream`]: **zero-cleartext-opening** end-to-end protocol converting
///   3PC `ZmExt2` shares -> packed `M61`/`Q_STREAM` Shamir shares via masked share conversion (every party owns
///   strictly `<= t` holders!), executing holder-side Fused Algebraic Packed Queries with mandatory
///   `[[0]]_{2d}` degree-blinding, running real 58-bit `Q_STREAM` RLWE/NTT `StreamServerLayer::respond`,
///   verifying responses with `DirectStreamSketch` (`2^{-116}` soundness) + mask digest BEFORE decryption,
///   lifting per-holder `Q_STREAM -> M61` shares via `BfvWrapLiftParams`, and converting `M61` output shares
///   back to authenticated 3PC `Aw<ZmExt2>` shares via exact Mersenne `C_msb` masked conversion!
///
/// Wraps cleanly in `bonsai_model::ShareFountainBackend::new(adapter)` to satisfy `ProjectionBackend<ZmExt2>`.
#[derive(Clone)]
pub struct ShareFountainBonsaiExecutor {
    pub regime: ShareFountainRegime,
    pub q: u64,
    pub act_shift: u32,
    pub scale_shift: u32,
    pub export_vb: u32,
    pub n_holders: usize,
    pub t_priv: usize,
    session_seed: [u8; 32],
    call_counter: u64,
    /// RLWE parameters of the Regime B `StreamReinsPIRe` layer (default: production `Everyday80`, `n = 2048`).
    pub stream_params: StreamParams,
    pub fault: WorkerFaultInjection,
    pub committee_fault: CommitteeFaultInjection,
    pub audit: ShareFountainAudit,
}

impl std::fmt::Debug for ShareFountainBonsaiExecutor {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ShareFountainBonsaiExecutor")
            .field("regime", &self.regime)
            .field("q", &self.q)
            .field("act_shift", &self.act_shift)
            .field("scale_shift", &self.scale_shift)
            .field("n_holders", &self.n_holders)
            .field("t_priv", &self.t_priv)
            .field("session_seed", &"[redacted]")
            .field("call_counter", &self.call_counter)
            .field("stream_params", &self.stream_params)
            .field("fault", &self.fault)
            .field("committee_fault", &self.committee_fault)
            .field("audit", &self.audit)
            .finish()
    }
}

impl Drop for ShareFountainBonsaiExecutor {
    fn drop(&mut self) {
        use zeroize::Zeroize;
        self.session_seed.zeroize();
    }
}

impl ShareFountainBonsaiExecutor {
    /// Regime A Cross-`(User x MTP-Token)` executor seeded directly from the OS CSPRNG.
    pub fn regime_a(q: u64, n_holders: usize, t_priv: usize, act_shift: u32, scale_shift: u32) -> Self {
        Self::regime_a_with_seed(q, n_holders, t_priv, act_shift, scale_shift, os_random_seed_32())
    }

    /// Regime A Cross-`(User x MTP-Token)` executor with caller-supplied `[u8; 32]` session seed.
    pub fn regime_a_with_seed(
        q: u64,
        n_holders: usize,
        t_priv: usize,
        act_shift: u32,
        scale_shift: u32,
        session_seed: [u8; 32],
    ) -> Self {
        Self {
            regime: ShareFountainRegime::RegimeACrossToken,
            q,
            act_shift,
            scale_shift,
            export_vb: 30,
            n_holders,
            t_priv,
            session_seed,
            call_counter: 0,
            stream_params: StreamReinsPireProfile::Everyday80.params(),
            fault: WorkerFaultInjection::None,
            committee_fault: CommitteeFaultInjection::None,
            audit: ShareFountainAudit::default(),
        }
    }

    /// Regime B Fused Packed `StreamReinsPIRe` executor seeded directly from the OS CSPRNG.
    pub fn regime_b(q: u64, n_holders: usize, t_priv: usize, act_shift: u32, scale_shift: u32) -> Self {
        Self::regime_b_with_seed(q, n_holders, t_priv, act_shift, scale_shift, os_random_seed_32())
    }

    /// Regime B Fused Packed `StreamReinsPIRe` executor with caller-supplied `[u8; 32]` session seed.
    pub fn regime_b_with_seed(
        q: u64,
        n_holders: usize,
        t_priv: usize,
        act_shift: u32,
        scale_shift: u32,
        session_seed: [u8; 32],
    ) -> Self {
        Self {
            regime: ShareFountainRegime::RegimeBPackedStream,
            q,
            act_shift,
            scale_shift,
            export_vb: 30,
            n_holders,
            t_priv,
            session_seed,
            call_counter: 0,
            stream_params: StreamReinsPireProfile::Everyday80.params(),
            fault: WorkerFaultInjection::None,
            committee_fault: CommitteeFaultInjection::None,
            audit: ShareFountainAudit::default(),
        }
    }

    /// Attach a test worker fault injector (for proving tampered RLWE/NTT responses are caught).
    pub fn with_fault(mut self, fault: WorkerFaultInjection) -> Self {
        self.fault = fault;
        self
    }

    /// Attach a test committee fault injector (corrupt holder share or forged King re-deal).
    pub fn with_committee_fault(mut self, fault: CommitteeFaultInjection) -> Self {
        self.committee_fault = fault;
        self
    }

    /// Override the Regime B RLWE parameters. Tests that want a small ring pass
    /// `StreamParams::insecure_test(n)` here explicitly; nothing else ever selects it.
    pub fn with_stream_params(mut self, stream_params: StreamParams) -> Self {
        self.stream_params = stream_params;
        self
    }

    /// Read-only audit counters recorded during execution.
    pub fn audit(&self) -> &ShareFountainAudit {
        &self.audit
    }

    fn next_csprng(&mut self, domain: &[u8]) -> FountainRng {
        self.call_counter = self.call_counter.wrapping_add(1);
        FountainRng::from_seed_with_domain(&self.session_seed, domain, self.call_counter)
    }

    /// Fallible secret-shared projection returning `Err(FountainError)` if worker RLWE/NTT verification fails.
    pub fn try_project_shares(
        &mut self,
        p: &mut Party,
        desc: ProjDescriptor,
        proj: &ProjR,
        x: &Aw<ZmExt2>,
        t: usize,
    ) -> Result<Aw<ZmExt2>, FountainError> {
        let k = desc.in_dim;
        let n_out = desc.out_dim;
        if x.len() != t * k {
            return Err(FountainError::ShareLengthMismatch {
                got: x.len(),
                expected: t * k,
            });
        }
        match self.regime {
            ShareFountainRegime::RegimeACrossToken => {
                let mut rng = self.next_csprng(b"DRG-SF-REGA-v1");
                let frot = desc.hadamard_block.trailing_zeros() / 2;
                let xr = signed_fwht_ring(x, t, &proj.signs, desc.hadamard_block);
                let x_in = if self.act_shift > 0 {
                    tv(p, &xr, (desc.in_frac + frot + 8).min(58), self.act_shift)
                } else {
                    xr
                };
                // Each party exports ONLY its uniform additive share mod q (never opening cleartext x!).
                let x_q = p.convert_to_mod_checked(&x_in, self.q, self.export_vb.min(58));
                self.audit.masked_input_conversions += 1;
                let l = t.max(1);
                // N >= d + 2 = t + l + 1 so every column opening carries SCRAPE redundancy.
                let n = self.n_holders.max(self.t_priv + l + 1);
                let ctx = PssContext::new_mod_q(self.q, n, l, self.t_priv);
                let adapter = RegimeACrossTokenAdapter::new(ctx, self.scale_shift);
                let rows: Vec<Vec<u64>> = (0..l).map(|r| x_q[r * k..(r + 1) * k].to_vec()).collect();
                let holder_x = adapter.share_cross_token_batch(&rows, &mut rng);
                let holder_y = adapter.project_packed_zero_repack(proj, &holder_x);
                let opened_share = adapter.open_cross_token_outputs(&holder_y)?;
                self.audit.verified_openings += n_out as u64;
                let mut y_q = Vec::with_capacity(t * n_out);
                for r in 0..t {
                    y_q.extend_from_slice(&opened_share[r]);
                }
                let y_zm = p.import_from_mod_checked(&y_q, self.q, true);
                self.audit.masked_output_conversions += 1;
                Ok(y_zm)
            }
            ShareFountainRegime::RegimeBPackedStream => self.try_project_regime_b(p, desc, proj, x, t),
        }
    }

    fn try_project_regime_b(
        &mut self,
        p: &mut Party,
        desc: ProjDescriptor,
        proj: &ProjR,
        x: &Aw<ZmExt2>,
        t: usize,
    ) -> Result<Aw<ZmExt2>, FountainError> {
        let k = desc.in_dim;
        let n_out = desc.out_dim;
        let me = p.id;
        let nx = (me + 1) % 3;
        let pv = (me + 2) % 3;
        let mut rng = self.next_csprng(b"DRG-SF-REGB-v1");

        // 0. Optional activation shift truncation on authenticated 3PC ZmExt2 shares (still unrotated;
        //    L(x) = H_block(proj.signs * x) is fused inside Regime B's algebraic packed query!).
        let x_in = if self.act_shift > 0 {
            tv(p, x, (desc.in_frac + 8).min(58), self.act_shift)
        } else {
            x.clone()
        };

        // 1. Fresh 3-party CSPRNG pairwise seeds (unknown to the 3rd party!) + commit-reveal public coin
        //    deriving `layer_seed` and `sketch_seed` without any hardcoded toy seeds!
        let mut seed_to_nx = [0u8; 32];
        let mut coin_me = [0u8; 32];
        rng.fill_bytes(&mut seed_to_nx);
        rng.fill_bytes(&mut coin_me);
        let commit_me = *blake3::hash(&coin_me).as_bytes();

        let mut msg_to_nx = Vec::with_capacity(64);
        msg_to_nx.extend_from_slice(&seed_to_nx);
        msg_to_nx.extend_from_slice(&commit_me);
        let rx1 = p.net.exchange(
            vec![(nx, msg_to_nx), (pv, commit_me.to_vec())],
            &[pv, nx],
            Traffic::Online,
        );
        let seed_from_pv: [u8; 32] = rx1[0][0..32].try_into().unwrap();
        let commit_pv: [u8; 32] = rx1[0][32..64].try_into().unwrap();
        let commit_nx: [u8; 32] = rx1[1][0..32].try_into().unwrap();

        let rx1b = p.net.exchange(
            vec![(nx, coin_me.to_vec()), (pv, coin_me.to_vec())],
            &[nx, pv],
            Traffic::Online,
        );
        let coin_nx: [u8; 32] = rx1b[0][0..32].try_into().unwrap();
        let coin_pv: [u8; 32] = rx1b[1][0..32].try_into().unwrap();
        if *blake3::hash(&coin_nx).as_bytes() != commit_nx || *blake3::hash(&coin_pv).as_bytes() != commit_pv {
            return Err(FountainError::WorkerResponseRejected {
                reason: "public coin commitment mismatch".into(),
            });
        }
        let mut coins = [[0u8; 32]; 3];
        coins[me] = coin_me;
        coins[nx] = coin_nx;
        coins[pv] = coin_pv;

        let mut layer_h = blake3::Hasher::new();
        layer_h.update(b"DRG-SF-LAYER-v1");
        for c in &coins {
            layer_h.update(c);
        }
        layer_h.update(&(desc.layer as u64).to_le_bytes());
        layer_h.update(&(k as u64).to_le_bytes());
        layer_h.update(&(n_out as u64).to_le_bytes());
        let layer_seed = *layer_h.finalize().as_bytes();
        let mut sketch_h = blake3::Hasher::new();
        sketch_h.update(b"DRG-SF-SKETCH-v1");
        sketch_h.update(&layer_seed);
        let sketch_seed = *sketch_h.finalize().as_bytes();

        // Pairwise seeds: pair (me, nx) uses `seed_to_nx`; pair (pv, me) uses `seed_from_pv`.
        let pair_seed = |i: usize, j: usize| -> Option<[u8; 32]> {
            if (i == me && j == nx) || (j == me && i == nx) {
                Some(seed_to_nx)
            } else if (i == me && j == pv) || (j == me && i == pv) {
                Some(seed_from_pv)
            } else {
                None
            }
        };

        // 2. Committee geometry enforcing BOTH `2d + 1 <= N` AND `N / 3 == t_eff <= t_eff`,
        //    so each 3PC party hosts strictly `t_eff` Share-Fountain holders (NEVER > privacy threshold t!).
        let l_pack = [16usize, 8, 4, 2, 1]
            .into_iter()
            .find(|&cand| k % cand == 0)
            .unwrap_or(1);
        let stream_params = self.stream_params;
        if !stream_params.executable() || stream_params.n < l_pack {
            return Err(FountainError::InvalidParameter {
                detail: "Regime B StreamParams must be executable over Q_STREAM with ring degree >= l",
            });
        }
        let n_rlwe = stream_params.n;
        self.audit.stream_ring_n = n_rlwe;
        self.audit.stream_params_production = stream_params.is_production();
        let t_eff = self.t_priv.max(2 * l_pack + 1);
        let n_eff = 3 * t_eff;
        let ctx_m61 = PssContext::new_m61(n_eff, l_pack, t_eff);
        let ctx_q = PssContext::new_q_stream(n_eff, l_pack, t_eff);
        let ntt = ProthNtt::new(n_rlwe);
        let my_start = me * t_eff;
        let my_end = my_start + t_eff;
        self.audit.max_holders_per_party = self.audit.max_holders_per_party.max(t_eff);
        self.audit.shamir_privacy_threshold = t_eff;

        // 3. Masked Share Conversion `Aw<ZmExt2>` -> Packed `M61` Shamir `[[x_in]]_{M61, d}` (0 cleartext opens,
        //    perfect 0-bit IT privacy!). Each pair (i, j) samples uniform `m_ij in F_M61`; NO single party knows
        //    `m = m_01 + m_12 + m_02 (mod M61)`, so `z = (x_in + m) mod M61` is perfectly uniform in `F_M61`.
        let total_in = t * k;
        let pairs = [(0usize, 1usize), (1, 2), (2, 0)];
        let mut pair_m_u64: [Vec<u64>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        let mut z_w = x_in;
        for (pidx, &(i, j)) in pairs.iter().enumerate() {
            let vals_i128 = if let Some(sd) = pair_seed(i, j) {
                let mut prng = FountainRng::from_seed_with_domain(&sd, b"DRG-SF-INMASK-v1", pidx as u64);
                let mv: Vec<u64> = (0..total_in).map(|_| prng.next_m61()).collect();
                let mi: Vec<i128> = mv.iter().map(|&v| v as i128).collect();
                pair_m_u64[pidx] = mv;
                mi
            } else {
                vec![0i128; total_in]
            };
            let mw = Aw::<ZmExt2>::from(&p.pair_value_ext2(i, j, &vals_i128));
            z_w = z_w.add(&mw);
        }

        // Open ONLY the uniformly masked M61 plane `z = (x_in + m) mod M61` with full Ext2 MAC verification!
        let (z_raw, mz_raw) = p.open_any_r::<ZmExt2>(2, &z_w, "sf_regb_in_mask");
        if me != 2 {
            p.record_r::<ZmExt2>(2, &z_raw, &mz_raw);
        }
        p.flush();
        let z_m61: Vec<u64> = if me != 2 {
            let zv: Vec<u64> = z_raw.into_iter().map(|(_zp, zq)| zq).collect();
            let z_bytes = enc_u64_slice(&zv);
            if me == 0 {
                let _ = p.net.exchange(vec![(2, z_bytes)], &[], Traffic::Online);
            } else {
                let z_hash = blake3::hash(&z_bytes).as_bytes().to_vec();
                let _ = p.net.exchange(vec![(2, z_hash)], &[], Traffic::Online);
            }
            zv
        } else {
            let rx_z = p.net.exchange(vec![], &[0, 1], Traffic::Online);
            if blake3::hash(&rx_z[0]).as_bytes() != rx_z[1].as_slice() {
                return Err(FountainError::CommitteeAbort { stage: "masked input digest mismatch between evaluators" });
            }
            try_dec_u64_slice(&rx_z[0], total_in).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed masked input frame length" })?
        };
        self.audit.masked_input_conversions += 1;
        for &s in z_m61.iter().take(4) {
            self.audit.opened_masked_input_samples.push(s);
        }

        // Party `me` deals packed degree-d M61 shares of its owned pair `pairs[me] = (me, nx)`
        // and distributes ONLY each peer's `t_eff`-holder slice!
        let blocks_k = k / l_pack;
        let my_m_vec = &pair_m_u64[me];
        let mut my_m_m61 = vec![vec![vec![0u64; t_eff]; blocks_k]; t];
        let slice_m_elems = t * blocks_k * t_eff;
        let mut send_m_nx = Vec::with_capacity(slice_m_elems);
        let mut send_m_pv = Vec::with_capacity(slice_m_elems);
        for r in 0..t {
            for b in 0..blocks_k {
                let off = r * k + b * l_pack;
                let sh_m61 = ctx_m61.share_d(&my_m_vec[off..off + l_pack], &mut rng);
                my_m_m61[r][b].copy_from_slice(&sh_m61[my_start..my_end]);
                send_m_nx.extend_from_slice(&sh_m61[nx * t_eff..(nx + 1) * t_eff]);
                send_m_pv.extend_from_slice(&sh_m61[pv * t_eff..(pv + 1) * t_eff]);
            }
        }
        let rx_m = p.net.exchange(
            vec![(nx, enc_u64_slice(&send_m_nx)), (pv, enc_u64_slice(&send_m_pv))],
            &[nx, pv],
            Traffic::Online,
        );
        let rx_m_nx = try_dec_u64_slice(&rx_m[0], slice_m_elems).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed pair-mask share frame from next custodian" })?;
        let rx_m_pv = try_dec_u64_slice(&rx_m[1], slice_m_elems).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed pair-mask share frame from previous custodian" })?;

        // Assemble this party's `t_eff` holders' packed M61 shares `[[x_in]]_{M61, d}`!
        let mut sh_x_m61 = vec![vec![vec![0u64; t_eff]; blocks_k]; t];
        let mut cursor = 0usize;
        for r in 0..t {
            for b in 0..blocks_k {
                let off = r * k + b * l_pack;
                let z_blk = &z_m61[off..off + l_pack];
                for lh in 0..t_eff {
                    let h = my_start + lh;
                    let pub_m61 = mod_dot(&ctx_m61.l_to_alpha[h], z_blk, M61);
                    let m_sum = m61_add(
                        my_m_m61[r][b][lh],
                        m61_add(rx_m_nx[cursor + lh], rx_m_pv[cursor + lh]),
                    );
                    sh_x_m61[r][b][lh] = m61_sub(pub_m61, m_sum);
                }
                cursor += t_eff;
            }
        }

        // 3b. Exact Mersenne C_msb Masked Share Conversion `[[x_in]]_{M61, d} -> [[x_in]]_{Q_STREAM, 2d}`
        //     (0 cleartext openings, perfect 0-bit IT privacy across all `x_in in [-2^59, 2^59 - 1]`!):
        //     - Party 2 deals uniform `r in [0, M61)`, `r % Q_STREAM`, and `r_msb = (r >> 60) & 1`, NEVER seeing `c`.
        //       This cross-field correlation is trusted to the single dealer: a party that knows `r` must never see
        //       `c`, and the King role below needs two parties, so the dealer cannot also be duplicated; in-field
        //       binary checks would need degree-2d openings, which in this n = 3t geometry a party holding t
        //       holders can steer (n - 2d <= t), so they are not added as false assurance.
        //     - Parties 0 AND 1 (dual King) open ONLY uniform `c = (x_in + 2^59 + r) mod M61` and deterministically
        //       re-deal `([[c % Q_STREAM]]_d, [[1 - c_msb]]_d)`; party 2 cross-checks the two copies.
        //     - Every holder locally lifts to exact degree-`2d` Q_STREAM shares `sh_x_q`!
        let lift_slice_len = t * blocks_k * t_eff * 3;
        let mut sh_r_in_m61 = vec![vec![vec![0u64; t_eff]; blocks_k]; t];
        let mut sh_r_in_q = vec![vec![vec![0u64; t_eff]; blocks_k]; t];
        let mut sh_rmsb_in_q = vec![vec![vec![0u64; t_eff]; blocks_k]; t];
        if me == 2 {
            let mut to_p0 = Vec::with_capacity(lift_slice_len);
            let mut to_p1 = Vec::with_capacity(lift_slice_len);
            for r in 0..t {
                for b in 0..blocks_k {
                    let rv: Vec<u64> = (0..l_pack).map(|_| rng.next_m61()).collect();
                    let rq: Vec<u64> = rv.iter().map(|&v| v % Q_STREAM).collect();
                    let rmsb: Vec<u64> = rv.iter().map(|&v| (v >> 60) & 1).collect();
                    let rm_all = ctx_m61.share_d(&rv, &mut rng);
                    let rq_all = ctx_q.share_d(&rq, &mut rng);
                    let rmsb_all = ctx_q.share_d(&rmsb, &mut rng);
                    sh_r_in_m61[r][b].copy_from_slice(&rm_all[my_start..my_end]);
                    sh_r_in_q[r][b].copy_from_slice(&rq_all[my_start..my_end]);
                    sh_rmsb_in_q[r][b].copy_from_slice(&rmsb_all[my_start..my_end]);
                    to_p0.extend_from_slice(&rm_all[0..t_eff]);
                    to_p0.extend_from_slice(&rq_all[0..t_eff]);
                    to_p0.extend_from_slice(&rmsb_all[0..t_eff]);
                    to_p1.extend_from_slice(&rm_all[t_eff..2 * t_eff]);
                    to_p1.extend_from_slice(&rq_all[t_eff..2 * t_eff]);
                    to_p1.extend_from_slice(&rmsb_all[t_eff..2 * t_eff]);
                }
            }
            let _ = p.net.exchange(
                vec![(0, enc_u64_slice(&to_p0)), (1, enc_u64_slice(&to_p1))],
                &[],
                Traffic::Online,
            );
        } else {
            let rx_l = p.net.exchange(vec![], &[2], Traffic::Online);
            let lf = try_dec_u64_slice(&rx_l[0], lift_slice_len).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed input lift frame from dealer" })?;
            let mut cur = 0usize;
            for r in 0..t {
                for b in 0..blocks_k {
                    sh_r_in_m61[r][b].copy_from_slice(&lf[cur..cur + t_eff]);
                    sh_r_in_q[r][b].copy_from_slice(&lf[cur + t_eff..cur + 2 * t_eff]);
                    sh_rmsb_in_q[r][b].copy_from_slice(&lf[cur + 2 * t_eff..cur + 3 * t_eff]);
                    cur += 3 * t_eff;
                }
            }
        }

        let shift59 = 1u64 << 59;
        let mut my_cin_king = Vec::with_capacity(slice_m_elems);
        for r in 0..t {
            for b in 0..blocks_k {
                for lh in 0..t_eff {
                    my_cin_king.push(m61_add(m61_add(sh_x_m61[r][b][lh], shift59), sh_r_in_m61[r][b][lh]));
                }
            }
        }
        if let CommitteeFaultInjection::CorruptHolderShare { party, local_holder, delta } = self.committee_fault {
            if party == me && local_holder < t_eff {
                for e in my_cin_king.iter_mut().skip(local_holder).step_by(t_eff) {
                    *e = m61_add(*e, delta % M61);
                }
            }
        }

        // Dual-King input lift: parties 0 AND 1 both receive every holder's masked contribution, both run the
        // SCRAPE-verified opening of `c` (Berlekamp-Welch corrects and blames lying holders), and both derive the
        // re-dealt `([[c mod Q]]_d, [[1 - c_msb]]_d)` sharings deterministically from their pairwise seed.
        // Party 2 (the `r` dealer) never sees `c`: it receives its slice from King copy 0 and a digest from King
        // copy 1, so a single malicious King can neither forge `c` nor hand out inconsistent shares.
        let king_seed = match me {
            0 => Some(seed_to_nx),
            1 => Some(seed_from_pv),
            _ => None,
        };
        let cin_c_len = t * blocks_k * t_eff * 2;
        let mut sh_cq_in = vec![vec![vec![0u64; t_eff]; blocks_k]; t];
        let mut sh_cbm_in = vec![vec![vec![0u64; t_eff]; blocks_k]; t];
        let mut lift_ok = true;
        let my_cin_bytes = enc_u64_slice(&my_cin_king);
        let mut contributions: Option<[Vec<u64>; 3]> = None;
        if me == 2 {
            let _ = p.net.exchange(vec![(0, my_cin_bytes.clone()), (1, my_cin_bytes)], &[], Traffic::Online);
        } else {
            let other = 1 - me;
            let rx = p.net.exchange(vec![(other, my_cin_bytes)], &[other, 2], Traffic::Online);
            match (try_dec_u64_slice(&rx[0], slice_m_elems), try_dec_u64_slice(&rx[1], slice_m_elems)) {
                (Some(from_other), Some(from_2)) => {
                    let mut parts: [Vec<u64>; 3] = [Vec::new(), Vec::new(), Vec::new()];
                    parts[me] = my_cin_king.clone();
                    parts[other] = from_other;
                    parts[2] = from_2;
                    contributions = Some(parts);
                }
                _ => lift_ok = false,
            }
        }
        let mut slice_for_2: Vec<u64> = Vec::with_capacity(cin_c_len);
        if let (Some(parts), Some(seed)) = (&contributions, king_seed) {
            let mut deal_rng = FountainRng::from_seed_with_domain(&seed, b"DRG-SF-KING-IN-v1", desc.layer as u64);
            let mut full_c = vec![0u64; n_eff];
            'open_in: for r in 0..t {
                for b in 0..blocks_k {
                    let base = (r * blocks_k + b) * t_eff;
                    for (owner, part) in parts.iter().enumerate() {
                        full_c[owner * t_eff..(owner + 1) * t_eff].copy_from_slice(&part[base..base + t_eff]);
                    }
                    let opened = match ctx_m61.open_d(&full_c) {
                        Ok(o) => o,
                        Err(_) => {
                            lift_ok = false;
                            break 'open_in;
                        }
                    };
                    self.audit.verified_openings += 1;
                    self.audit.blame(&opened.blamed_holders);
                    let cq_slots: Vec<u64> = opened.slots.iter().map(|&c| c % Q_STREAM).collect();
                    let cbm_slots: Vec<u64> = opened.slots.iter().map(|&c| 1 - ((c >> 60) & 1)).collect();
                    let scq = ctx_q.share_d(&cq_slots, &mut deal_rng);
                    let scbm = ctx_q.share_d(&cbm_slots, &mut deal_rng);
                    sh_cq_in[r][b].copy_from_slice(&scq[my_start..my_end]);
                    sh_cbm_in[r][b].copy_from_slice(&scbm[my_start..my_end]);
                    slice_for_2.extend_from_slice(&scq[2 * t_eff..3 * t_eff]);
                    slice_for_2.extend_from_slice(&scbm[2 * t_eff..3 * t_eff]);
                }
            }
        }
        if let CommitteeFaultInjection::ForgeKingRedeal { delta } = self.committee_fault {
            if me == 0 && !slice_for_2.is_empty() {
                slice_for_2[0] = add_qstream(slice_for_2[0], delta % Q_STREAM);
            }
        }
        match me {
            0 => {
                let _ = p.net.exchange(vec![(2, enc_u64_slice(&slice_for_2))], &[], Traffic::Online);
            }
            1 => {
                let digest = blake3::hash(&enc_u64_slice(&slice_for_2)).as_bytes().to_vec();
                let _ = p.net.exchange(vec![(2, digest)], &[], Traffic::Online);
            }
            _ => {
                let rx = p.net.exchange(vec![], &[0, 1], Traffic::Online);
                self.audit.king_redeal_cross_checks += 1;
                let copies_agree = blake3::hash(&rx[0]).as_bytes().as_slice() == rx[1].as_slice();
                match (copies_agree, try_dec_u64_slice(&rx[0], cin_c_len)) {
                    (true, Some(flat)) => {
                        let mut cur = 0usize;
                        for r in 0..t {
                            for b in 0..blocks_k {
                                sh_cq_in[r][b].copy_from_slice(&flat[cur..cur + t_eff]);
                                sh_cbm_in[r][b].copy_from_slice(&flat[cur + t_eff..cur + 2 * t_eff]);
                                cur += 2 * t_eff;
                            }
                        }
                    }
                    _ => lift_ok = false,
                }
            }
        }
        if !agree_all_ok(p, lift_ok) {
            return Err(FountainError::CommitteeAbort {
                stage: "input lift King re-deal",
            });
        }

        let m61_mod_q = M61 % Q_STREAM;
        let shift59_mod_q = shift59 % Q_STREAM;
        let mut sh_x_q = vec![vec![vec![0u64; t_eff]; blocks_k]; t];
        for r in 0..t {
            for b in 0..blocks_k {
                for lh in 0..t_eff {
                    let wrap_q = mul_qstream(sh_cbm_in[r][b][lh], sh_rmsb_in_q[r][b][lh]);
                    let lifted_q = add_qstream(
                        sub_qstream(sh_cq_in[r][b][lh], sh_r_in_q[r][b][lh]),
                        mul_qstream(m61_mod_q, wrap_q),
                    );
                    sh_x_q[r][b][lh] = sub_qstream(lifted_q, shift59_mod_q);
                }
            }
        }

        // 4. Public StreamServerLayer + DirectStreamSketch + Distributed Threshold RLWE secret S & KskUpload!
        let (w_grp, ng, n_cols_raw) = build_ternary_group_weight(desc, proj, l_pack);
        let n_cols = w_grp.n;
        let (server, expected_mask) =
            StreamServerLayer::setup(&stream_params, &layer_seed, desc.layer as u64, &w_grp, t).map_err(|e| {
                FountainError::WorkerResponseRejected {
                    reason: format!("StreamServerLayer::setup failed: {e:?}"),
                }
            })?;
        let sketch = DirectStreamSketch::build(
            &server.public,
            &w_grp,
            &SeedSource::FixedForBenchmark(&sketch_seed),
        )
        .map_err(|e| FountainError::WorkerResponseRejected {
            reason: format!("DirectStreamSketch::build failed: {e:?}"),
        })?;

        let n_a_blocks = k.div_ceil(n_rlwe);
        let mut a_blocks_ntt = Vec::with_capacity(n_a_blocks);
        for blk in 0..n_a_blocks {
            let mut poly = expand_a_block(&layer_seed, &stream_params, desc.layer as u64, blk);
            ntt.fwd(&mut poly);
            a_blocks_ntt.push(poly);
        }
        let ksk_a_raw = expand_ksk_a(&layer_seed, &stream_params);
        let mut ksk_a_ntt = Vec::with_capacity(stream_params.ell);
        for poly in &ksk_a_raw {
            let mut p_hat = poly.clone();
            ntt.fwd(&mut p_hat);
            ksk_a_ntt.push(p_hat);
        }

        // Distributed RLWE secret `S_r = s_{r,0} + s_{r,1} + s_{r,2}` (each party keeps ONLY `t_eff` holder shares!)
        // and public Galois key `KskUpload` (no single party ever knows `S_r`!).
        let u_slice_len = t * t_eff * n_rlwe;
        let ksk_len = t * stream_params.ell * n_rlwe;
        let mut holder_u = vec![vec![vec![0u64; n_rlwe]; t_eff]; t];
        let mut send_uk_nx = Vec::with_capacity(u_slice_len + ksk_len);
        let mut send_uk_pv = Vec::with_capacity(u_slice_len + ksk_len);
        let mut my_ksk_flat = Vec::with_capacity(ksk_len);
        let step_z = 1u64 << stream_params.z_bits;

        for r in 0..t {
            let mut s_me_q = vec![0u64; n_rlwe];
            for coeff in 0..n_rlwe {
                let s_val = (rng.next_u64() % 3) as i128 - 1;
                s_me_q[coeff] = mod_from_i128(s_val, Q_STREAM);
            }
            if s_me_q.iter().all(|&v| v == 0) {
                s_me_q[0] = 1;
            }
            let mut sh_u_all = vec![vec![0u64; n_rlwe]; n_eff];
            let mut coeffs_buf = Vec::with_capacity(ctx_q.t);
            let mut sh_buf = vec![0u64; n_eff];
            for coeff in 0..n_rlwe {
                ctx_q.share_replicated_into(s_me_q[coeff], &mut rng, &mut coeffs_buf, &mut sh_buf);
                for h in 0..n_eff {
                    sh_u_all[h][coeff] = sh_buf[h];
                }
            }
            for lh in 0..t_eff {
                holder_u[r][lh].copy_from_slice(&sh_u_all[my_start + lh]);
                send_uk_nx.extend_from_slice(&sh_u_all[nx * t_eff + lh]);
                send_uk_pv.extend_from_slice(&sh_u_all[pv * t_eff + lh]);
            }
            // Partial Galois key `ksk_b_me[ell] = -ksk_a[ell] * s_me + e_ell + z^ell * tau_5(s_me)`
            let s_t5 = tau_stream(5, &s_me_q);
            let mut s_me_hat = s_me_q.clone();
            ntt.fwd(&mut s_me_hat);
            let mut g_pow = 1u64;
            for ell_idx in 0..stream_params.ell {
                let prod = ntt.mul_ntt_pair(&ksk_a_ntt[ell_idx], &s_me_hat);
                for c in 0..n_rlwe {
                    let e_c = mod_from_i128(rng.next_cbd(4) as i128, Q_STREAM);
                    let val = add_qstream(
                        add_qstream(neg_qstream(prod[c]), e_c),
                        mul_qstream(g_pow, s_t5[c]),
                    );
                    my_ksk_flat.push(val);
                }
                g_pow = mul_qstream(g_pow, step_z);
            }
        }
        send_uk_nx.extend_from_slice(&my_ksk_flat);
        send_uk_pv.extend_from_slice(&my_ksk_flat);

        let rx_uk = p.net.exchange(
            vec![(nx, enc_u64_slice(&send_uk_nx)), (pv, enc_u64_slice(&send_uk_pv))],
            &[nx, pv],
            Traffic::Online,
        );
        let rx_uk_nx = try_dec_u64_slice(&rx_uk[0], u_slice_len + ksk_len).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed RLWE secret/KSK share frame from next custodian" })?;
        let rx_uk_pv = try_dec_u64_slice(&rx_uk[1], u_slice_len + ksk_len).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed RLWE secret/KSK share frame from previous custodian" })?;

        let mut u_cur = 0usize;
        for r in 0..t {
            for lh in 0..t_eff {
                for c in 0..n_rlwe {
                    holder_u[r][lh][c] = add_qstream(
                        holder_u[r][lh][c],
                        add_qstream(rx_uk_nx[u_cur + c], rx_uk_pv[u_cur + c]),
                    );
                }
                u_cur += n_rlwe;
            }
        }
        let mut uploads = Vec::with_capacity(t);
        let mut k_cur = 0usize;
        for _r in 0..t {
            let mut b_polys = Vec::with_capacity(stream_params.ell);
            for _ell_idx in 0..stream_params.ell {
                let mut poly = vec![0u64; n_rlwe];
                for c in 0..n_rlwe {
                    poly[c] = add_qstream(
                        my_ksk_flat[k_cur + c],
                        add_qstream(rx_uk_nx[u_slice_len + k_cur + c], rx_uk_pv[u_slice_len + k_cur + c]),
                    );
                }
                k_cur += n_rlwe;
                b_polys.push(poly);
            }
            uploads.push(KskUpload { b: b_polys });
        }

        // 5. Holder-Side Fused Algebraic Packed Query with MANDATORY `[[0]]_{2d}` degree-blinding!
        // BFV plaintext width and smudging from the layer's DERIVED decryption noise bound (it grows with the
        // ring degree): largest Proth-aligned `k_msg` whose margin exceeds `2 * noise_bound + 16`, smudge from the
        // remaining slack. A fixed `k_msg = 28` only fit the old `n = 32` test ring.
        let noise_bound = server.public.noise_bound as u128;
        let bfv = (6..=STREAM_PROTH_MAX_DELTA_BITS)
            .rev()
            .map(BfvWrapLiftParams::proth_58b)
            .find(|cand| cand.max_noise_margin() > noise_bound.saturating_mul(2).saturating_add(16))
            .ok_or(FountainError::InvalidParameter {
                detail: "StreamServerLayer noise bound exceeds every Proth BFV margin",
            })?;
        let slack = bfv.max_noise_margin() - noise_bound;
        let smudge_bound = (slack / 2).min(noise_bound.saturating_mul(8)).max(1).min(slack.saturating_sub(1)) as i64;
        debug_assert!(noise_bound + (smudge_bound as u128) < bfv.max_noise_margin());
        self.audit.stream_noise_bound = noise_bound as u64;
        self.audit.bfv_k_msg = bfv.k_msg;
        let delta_q = bfv.delta as u64;
        let gain_one = vec![1u64; k];

        let pre_slice_len = t * blocks_k * t_eff * 2;
        let mut my_e_d = vec![vec![vec![0u64; t_eff]; blocks_k]; t];
        let mut my_z_2d = vec![vec![vec![0u64; t_eff]; blocks_k]; t];
        let mut send_pre_nx = Vec::with_capacity(pre_slice_len);
        let mut send_pre_pv = Vec::with_capacity(pre_slice_len);
        for r in 0..t {
            let e_me_q: Vec<u64> = (0..k).map(|_| mod_from_i128(rng.next_cbd(2) as i128, Q_STREAM)).collect();
            let e_linv = apply_l_inv_qstream(&e_me_q, &proj.signs, &gain_one, desc.hadamard_block);
            for b in 0..blocks_k {
                let sh_e = ctx_q.share_d(&e_linv[b * l_pack..(b + 1) * l_pack], &mut rng);
                let sh_z = ctx_q.rand_zero(2 * ctx_q.d, &mut rng);
                my_e_d[r][b].copy_from_slice(&sh_e[my_start..my_end]);
                my_z_2d[r][b].copy_from_slice(&sh_z[my_start..my_end]);
                let nx_s = nx * t_eff;
                let pv_s = pv * t_eff;
                send_pre_nx.extend_from_slice(&sh_e[nx_s..nx_s + t_eff]);
                send_pre_nx.extend_from_slice(&sh_z[nx_s..nx_s + t_eff]);
                send_pre_pv.extend_from_slice(&sh_e[pv_s..pv_s + t_eff]);
                send_pre_pv.extend_from_slice(&sh_z[pv_s..pv_s + t_eff]);
            }
        }
        let rx_pre = p.net.exchange(
            vec![(nx, enc_u64_slice(&send_pre_nx)), (pv, enc_u64_slice(&send_pre_pv))],
            &[nx, pv],
            Traffic::Online,
        );
        let rx_pre_nx = try_dec_u64_slice(&rx_pre[0], pre_slice_len).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed query preproc share frame from next custodian" })?;
        let rx_pre_pv = try_dec_u64_slice(&rx_pre[1], pre_slice_len).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed query preproc share frame from previous custodian" })?;

        let mut p_cur = 0usize;
        for r in 0..t {
            for b in 0..blocks_k {
                for lh in 0..t_eff {
                    my_e_d[r][b][lh] = add_qstream(
                        my_e_d[r][b][lh],
                        add_qstream(rx_pre_nx[p_cur + lh], rx_pre_pv[p_cur + lh]),
                    );
                    my_z_2d[r][b][lh] = add_qstream(
                        my_z_2d[r][b][lh],
                        add_qstream(rx_pre_nx[p_cur + t_eff + lh], rx_pre_pv[p_cur + t_eff + lh]),
                    );
                }
                p_cur += 2 * t_eff;
            }
        }

        // Compute my `t_eff` holders' Fused Algebraic Packed Query messages (`K / l` scalars/holder)!
        let qmsg_len = t * t_eff * blocks_k;
        let mut my_qmsgs = Vec::with_capacity(qmsg_len);
        for r in 0..t {
            for lh in 0..t_eff {
                let h = my_start + lh;
                let neg_sa: Vec<u64> = ntt
                    .mul_block_negacyclic(&holder_u[r][lh], &a_blocks_ntt, k)
                    .into_iter()
                    .map(neg_qstream)
                    .collect();
                let neg_sa_linv = apply_l_inv_qstream(&neg_sa, &proj.signs, &gain_one, desc.hadamard_block);
                let ell_h = &ctx_q.l_to_alpha[h];
                for b in 0..blocks_k {
                    let q_bh = dot_qstream(ell_h, &neg_sa_linv[b * l_pack..(b + 1) * l_pack]);
                    let term = add_qstream(
                        add_qstream(mul_qstream(delta_q, sh_x_q[r][b][lh]), q_bh),
                        add_qstream(my_e_d[r][b][lh], my_z_2d[r][b][lh]),
                    );
                    my_qmsgs.push(term);
                }
            }
        }
        self.audit.fused_queries_built += t as u64;
        self.audit.zero_2d_blinding_enforced = true;

        // Exchange fused query shares to GPU-unpack ONLY the RLWE ciphertext `B_in = -S*A + E + Delta*L(x)`!
        let my_q_bytes = enc_u64_slice(&my_qmsgs);
        let rx_q = p.net.exchange(
            vec![(nx, my_q_bytes.clone()), (pv, my_q_bytes)],
            &[nx, pv],
            Traffic::Online,
        );
        let q_nx = try_dec_u64_slice(&rx_q[0], qmsg_len).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed fused query share frame from next custodian" })?;
        let q_pv = try_dec_u64_slice(&rx_q[1], qmsg_len).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed fused query share frame from previous custodian" })?;
        let mut party_q: [Vec<u64>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        party_q[me] = my_qmsgs;
        party_q[nx] = q_nx;
        party_q[pv] = q_pv;

        let mut b_in_centered = Vec::with_capacity(t * k);
        let mut evals_b = vec![0u64; n_eff];
        for r in 0..t {
            let mut v_gpu = vec![0u64; k];
            for b in 0..blocks_k {
                for owner in 0..3 {
                    for lh in 0..t_eff {
                        evals_b[owner * t_eff + lh] = party_q[owner][(r * t_eff + lh) * blocks_k + b];
                    }
                }
                // Every party verifies the fused query blocks it ships to the GPU (SCRAPE + Berlekamp-Welch).
                let opened = ctx_q.open_2d(&evals_b)?;
                self.audit.verified_openings += 1;
                self.audit.blame(&opened.blamed_holders);
                v_gpu[b * l_pack..(b + 1) * l_pack].copy_from_slice(&opened.slots);
            }
            let b_in_mod_q = apply_l_qstream(&v_gpu, &proj.signs, &gain_one, desc.hadamard_block);
            for &val in &b_in_mod_q {
                b_in_centered.push(mod_to_signed(val, Q_STREAM));
            }
        }

        // 6. Real Worker RLWE/NTT Evaluation (`StreamServerLayer::respond`) + Mandatory Pre-Decryption Verification!
        let query = StreamQuery {
            layer: desc.layer as u64,
            rows: t,
            k,
            b: b_in_centered,
        };
        let (mut resp, _rec, mut mask) = server.respond(&w_grp, &query, &uploads).ok_or_else(|| {
            FountainError::WorkerResponseRejected {
                reason: "StreamServerLayer::respond returned None".into(),
            }
        })?;
        match self.fault {
            WorkerFaultInjection::None => {}
            WorkerFaultInjection::TamperBStar { idx, delta } => {
                if idx < resp.b_star.len() {
                    resp.b_star[idx] = add_qstream(resp.b_star[idx], delta % Q_STREAM);
                }
            }
            WorkerFaultInjection::TamperMaskA1 { block, coeff, delta } => {
                if block < mask.a1.len() && coeff < mask.a1[block].len() {
                    mask.a1[block][coeff] = add_qstream(mask.a1[block][coeff], delta % Q_STREAM);
                }
            }
        }

        // Mandatory pre-decryption integrity verification (0 secret reads before both pass!):
        if resp.rows != t
            || resp.n_cols != n_cols
            || resp.b_star.len() != t * n_cols
            || resp.b_star.iter().any(|&v| v >= Q_STREAM)
        {
            return Err(FountainError::WorkerResponseRejected {
                reason: "malformed worker StreamResponse shape or non-canonical residue".into(),
            });
        }
        if mask.a1 != expected_mask.a1 || mask.a2 != expected_mask.a2 {
            return Err(FountainError::WorkerResponseRejected {
                reason: "worker RLWE public masks (A1, A2) do not match certified layer digest".into(),
            });
        }
        for r in 0..t {
            if !sketch.verify_row(
                &server.public,
                &query.b[r * k..(r + 1) * k],
                &resp.b_star[r * n_cols..(r + 1) * n_cols],
                &uploads[r],
            ) {
                return Err(FountainError::WorkerResponseRejected {
                    reason: format!("DirectStreamSketch rejected corrupted RLWE/NTT response on row {r}"),
                });
            }
        }
        self.audit.rlwe_ntt_responses_verified += t as u64;

        // 7. Per-Holder GPU-Prepacked `B*_b(alpha_i)` + `BfvWrapLiftParams` (`Q_STREAM -> M61`) Share-Lift!
        //    - Party 2 deals `(sh_mask_q_high, sh_r_m61, sh_r_msb_m61)` and NEVER sees `z_slots` or `c_slots`
        //      (single-dealer correlation, same trust note as the input lift).
        //    - Parties 0 AND 1 (dual King) open ONLY uniformly masked `z_slots`, BFV-round `c_slots`, and
        //      deterministically re-deal M61 shares `([[c]]_d, [[1 - c_msb]]_d)`; party 2 cross-checks both copies.
        //    - Every party locally computes its `t_eff` holders' exact degree-`2d` `M61` shares `[[y_grp]]_{2d}`!
        let blocks_out = n_cols / l_pack;
        let dec_slice_len = t * blocks_out * t_eff * 3;
        let mut sh_mask_q = vec![vec![vec![0u64; t_eff]; blocks_out]; t];
        let mut sh_r_m61 = vec![vec![vec![0u64; t_eff]; blocks_out]; t];
        let mut sh_rmsb_m61 = vec![vec![vec![0u64; t_eff]; blocks_out]; t];

        if me == 2 {
            let deg_phase = ctx_q.deg_high();
            let p_msg_u64 = bfv.p_msg as u64;
            let mut to_p0 = Vec::with_capacity(dec_slice_len);
            let mut to_p1 = Vec::with_capacity(dec_slice_len);
            for r in 0..t {
                for blk in 0..blocks_out {
                    let r_vec: Vec<u64> = (0..l_pack).map(|_| rng.next_u64() & (p_msg_u64 - 1)).collect();
                    let r_msb: Vec<u64> = r_vec.iter().map(|&v| (v >> (bfv.k_msg - 1)) & 1).collect();
                    let mask_q_slots: Vec<u64> = (0..l_pack)
                        .map(|s| {
                            let e_sm = (rng.next_u64() % (2 * smudge_bound as u64 + 1)) as i64 - smudge_bound;
                            add_qstream(mul_qstream(delta_q, r_vec[s]), mod_from_i128(e_sm as i128, Q_STREAM))
                        })
                        .collect();
                    let mq_all = ctx_q.share_deg(&mask_q_slots, deg_phase, &mut rng);
                    let rm_all = ctx_m61.share_d(&r_vec, &mut rng);
                    let rmsb_all = ctx_m61.share_d(&r_msb, &mut rng);

                    sh_mask_q[r][blk].copy_from_slice(&mq_all[my_start..my_end]);
                    sh_r_m61[r][blk].copy_from_slice(&rm_all[my_start..my_end]);
                    sh_rmsb_m61[r][blk].copy_from_slice(&rmsb_all[my_start..my_end]);

                    to_p0.extend_from_slice(&mq_all[0..t_eff]);
                    to_p0.extend_from_slice(&rm_all[0..t_eff]);
                    to_p0.extend_from_slice(&rmsb_all[0..t_eff]);
                    to_p1.extend_from_slice(&mq_all[t_eff..2 * t_eff]);
                    to_p1.extend_from_slice(&rm_all[t_eff..2 * t_eff]);
                    to_p1.extend_from_slice(&rmsb_all[t_eff..2 * t_eff]);
                }
            }
            let _ = p.net.exchange(
                vec![(0, enc_u64_slice(&to_p0)), (1, enc_u64_slice(&to_p1))],
                &[],
                Traffic::Online,
            );
        } else {
            let rx_dec = p.net.exchange(vec![], &[2], Traffic::Online);
            let dec_flat = try_dec_u64_slice(&rx_dec[0], dec_slice_len).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed BFV decrypt mask frame from dealer" })?;
            let mut cur = 0usize;
            for r in 0..t {
                for blk in 0..blocks_out {
                    sh_mask_q[r][blk].copy_from_slice(&dec_flat[cur..cur + t_eff]);
                    sh_r_m61[r][blk].copy_from_slice(&dec_flat[cur + t_eff..cur + 2 * t_eff]);
                    sh_rmsb_m61[r][blk].copy_from_slice(&dec_flat[cur + 2 * t_eff..cur + 3 * t_eff]);
                    cur += 3 * t_eff;
                }
            }
        }

        // Pre-NTT public masks `(a1, a2)` and compute local decryption phase shares for my `t_eff` holders!
        let n_rlwe_blocks = server.public.blocks();
        let mut a1_ntt = Vec::with_capacity(n_rlwe_blocks);
        let mut a2_ntt = Vec::with_capacity(n_rlwe_blocks);
        for jb in 0..n_rlwe_blocks {
            let mut f1 = mask.a1[jb].clone();
            let mut f2 = mask.a2[jb].clone();
            ntt.fwd(&mut f1);
            ntt.fwd(&mut f2);
            a1_ntt.push(f1);
            a2_ntt.push(f2);
        }

        let shift_bstar = mul_qstream(delta_q, 1u64 << (bfv.k_msg - 2));
        let king_len = t * blocks_out * t_eff;
        let mut my_to_king = vec![0u64; king_len];
        let mut u_hat = vec![0u64; n_rlwe];
        let mut p_total = vec![0u64; n_rlwe];
        for r in 0..t {
            for lh in 0..t_eff {
                let h = my_start + lh;
                // Compute forward NTT of holder_u ONCE outside the RLWE block loop; tau_{-1} is reverse in NTT domain!
                u_hat.copy_from_slice(&holder_u[r][lh]);
                ntt.fwd(&mut u_hat);
                let ell_h = ctx_q.l_to_alpha_row(h);
                for jb in 0..n_rlwe_blocks {
                    ntt.decrypt_phase_pair_into(&a1_ntt[jb], &a2_ntt[jb], &u_hat, &mut p_total);
                    let blk_start = (jb * n_rlwe) / l_pack;
                    let blk_end = ((jb + 1) * n_rlwe / l_pack).min(blocks_out);
                    for blk in blk_start..blk_end {
                        let coeff_off = (blk * l_pack) - jb * n_rlwe;
                        let col_off = r * n_cols + blk * l_pack;
                        // Fused zero-allocation linear dot product of `b_star + shift_bstar + p_total`.
                        let mut phase_h = 0u64;
                        for s in 0..l_pack {
                            let val = add_qstream(
                                add_qstream(resp.b_star[col_off + s], shift_bstar),
                                p_total[coeff_off + s],
                            );
                            phase_h = add_qstream(phase_h, mul_qstream(ell_h[s], val));
                        }
                        let idx = (r * blocks_out + blk) * t_eff + lh;
                        my_to_king[idx] = add_qstream(phase_h, sh_mask_q[r][blk][lh]);
                    }
                }
            }
        }

        if let CommitteeFaultInjection::CorruptHolderShare { party, local_holder, delta } = self.committee_fault {
            if party == me && local_holder < t_eff {
                for e in my_to_king.iter_mut().skip(local_holder).step_by(t_eff) {
                    *e = add_qstream(*e, delta % Q_STREAM);
                }
            }
        }

        // Dual-King decrypt lift: parties 0 AND 1 both open the masked phase `z` (SCRAPE + Berlekamp-Welch over all
        // `n_eff` holders), BFV-round it to `c`, and deterministically re-deal `([[c]]_d, [[1 - c_msb]]_d)` over
        // `M61` from their pairwise seed. Party 2 (the mask dealer) never sees `z` or `c`; it cross-checks the two
        // King copies of its slice, so a single malicious King cannot forge `c`.
        let c_slice_len = t * blocks_out * t_eff * 2;
        let mut sh_c_m61 = vec![vec![vec![0u64; t_eff]; blocks_out]; t];
        let mut sh_cbm_m61 = vec![vec![vec![0u64; t_eff]; blocks_out]; t];
        let mut dec_ok = true;
        let my_k_bytes = enc_u64_slice(&my_to_king);
        let mut k_parts: Option<[Vec<u64>; 3]> = None;
        if me == 2 {
            let _ = p.net.exchange(vec![(0, my_k_bytes.clone()), (1, my_k_bytes)], &[], Traffic::Online);
        } else {
            let other = 1 - me;
            let rx = p.net.exchange(vec![(other, my_k_bytes)], &[other, 2], Traffic::Online);
            match (try_dec_u64_slice(&rx[0], king_len), try_dec_u64_slice(&rx[1], king_len)) {
                (Some(from_other), Some(from_2)) => {
                    let mut parts: [Vec<u64>; 3] = [Vec::new(), Vec::new(), Vec::new()];
                    parts[me] = my_to_king.clone();
                    parts[other] = from_other;
                    parts[2] = from_2;
                    k_parts = Some(parts);
                }
                _ => dec_ok = false,
            }
        }
        let mut dec_slice_for_2: Vec<u64> = Vec::with_capacity(c_slice_len);
        if let (Some(parts), Some(seed)) = (&k_parts, king_seed) {
            let mut deal_rng = FountainRng::from_seed_with_domain(&seed, b"DRG-SF-KING-DEC-v1", desc.layer as u64);
            let mut full_k = vec![0u64; n_eff];
            let q128 = Q_STREAM as u128;
            'open_dec: for r in 0..t {
                for blk in 0..blocks_out {
                    let base = (r * blocks_out + blk) * t_eff;
                    for (owner, part) in parts.iter().enumerate() {
                        full_k[owner * t_eff..(owner + 1) * t_eff].copy_from_slice(&part[base..base + t_eff]);
                    }
                    let opened = match ctx_q.open_high(&full_k) {
                        Ok(o) => o,
                        Err(_) => {
                            dec_ok = false;
                            break 'open_dec;
                        }
                    };
                    self.audit.verified_openings += 1;
                    self.audit.blame(&opened.blamed_holders);
                    let z_slots = opened.slots;
                    if self.audit.opened_masked_phase_samples.len() < 4 {
                        self.audit.opened_masked_phase_samples.push(z_slots[0]);
                    }
                    let c_slots: Vec<u64> = z_slots
                        .iter()
                        .map(|&z| (((z as u128 * bfv.p_msg + q128 / 2) / q128) & (bfv.p_msg - 1)) as u64)
                        .collect();
                    let c_bar_msb: Vec<u64> = c_slots
                        .iter()
                        .map(|&c| 1 - ((c >> (bfv.k_msg - 1)) & 1))
                        .collect();
                    let sc_all = ctx_m61.share_d(&c_slots, &mut deal_rng);
                    let scbm_all = ctx_m61.share_d(&c_bar_msb, &mut deal_rng);
                    sh_c_m61[r][blk].copy_from_slice(&sc_all[my_start..my_end]);
                    sh_cbm_m61[r][blk].copy_from_slice(&scbm_all[my_start..my_end]);
                    dec_slice_for_2.extend_from_slice(&sc_all[2 * t_eff..3 * t_eff]);
                    dec_slice_for_2.extend_from_slice(&scbm_all[2 * t_eff..3 * t_eff]);
                }
            }
        }
        if let CommitteeFaultInjection::ForgeKingRedeal { delta } = self.committee_fault {
            if me == 0 && !dec_slice_for_2.is_empty() {
                dec_slice_for_2[0] = m61_add(dec_slice_for_2[0], delta % M61);
            }
        }
        match me {
            0 => {
                let _ = p.net.exchange(vec![(2, enc_u64_slice(&dec_slice_for_2))], &[], Traffic::Online);
            }
            1 => {
                let digest = blake3::hash(&enc_u64_slice(&dec_slice_for_2)).as_bytes().to_vec();
                let _ = p.net.exchange(vec![(2, digest)], &[], Traffic::Online);
            }
            _ => {
                let rx = p.net.exchange(vec![], &[0, 1], Traffic::Online);
                self.audit.king_redeal_cross_checks += 1;
                let copies_agree = blake3::hash(&rx[0]).as_bytes().as_slice() == rx[1].as_slice();
                match (copies_agree, try_dec_u64_slice(&rx[0], c_slice_len)) {
                    (true, Some(c_flat)) => {
                        let mut cur = 0usize;
                        for r in 0..t {
                            for blk in 0..blocks_out {
                                sh_c_m61[r][blk].copy_from_slice(&c_flat[cur..cur + t_eff]);
                                sh_cbm_m61[r][blk].copy_from_slice(&c_flat[cur + t_eff..cur + 2 * t_eff]);
                                cur += 2 * t_eff;
                            }
                        }
                    }
                    _ => dec_ok = false,
                }
            }
        }
        if !agree_all_ok(p, dec_ok) {
            return Err(FountainError::CommitteeAbort {
                stage: "decrypt lift King re-deal",
            });
        }

        // Per-holder exact BFV wrap-lift into degree-2d M61 shares (0 rounds!)
        let shift_off_m61 = m61_from_i64(-(1i64 << (bfv.k_msg - 2)));
        let p_msg_m61 = bfv.p_msg as u64;
        let d2_mat = ctx_m61.d2_to_beta.as_ref().expect("2d + 1 <= N guaranteed");
        let n_d2 = 2 * ctx_m61.d + 1;
        let mut y_grp_add_m61 = vec![vec![0u64; n_cols_raw]; t];
        for r in 0..t {
            for blk in 0..blocks_out {
                let mut sh_y_2d = vec![0u64; t_eff];
                for lh in 0..t_eff {
                    let wrap = m61_mul(sh_cbm_m61[r][blk][lh], sh_rmsb_m61[r][blk][lh]);
                    let lifted = m61_add(
                        m61_sub(sh_c_m61[r][blk][lh], sh_r_m61[r][blk][lh]),
                        m61_mul(p_msg_m61, wrap),
                    );
                    sh_y_2d[lh] = m61_add(lifted, shift_off_m61);
                }
                // Zero-round Lagrange fold from my owned holders `h in my_start..my_end` into 3PC additive M61 shares!
                for s in 0..l_pack {
                    let col = blk * l_pack + s;
                    if col >= n_cols_raw {
                        break;
                    }
                    let mut acc = 0u64;
                    for lh in 0..t_eff {
                        let h = my_start + lh;
                        if h < n_d2 {
                            acc = m61_add(acc, m61_mul(d2_mat[s][h], sh_y_2d[lh]));
                        }
                    }
                    y_grp_add_m61[r][col] = acc;
                }
            }
        }
        self.audit.bfv_wrap_lifts_executed += (t * blocks_out) as u64;

        // 8. Local public group-scale `q_g` recombination in M61 + pairwise zero-sum re-randomization!
        let out_len = t * n_out;
        let half_sc = if self.scale_shift > 0 { 1i128 << (self.scale_shift - 1) } else { 0 };
        let mut prng_nx = FountainRng::from_seed_with_domain(&seed_to_nx, b"DRG-SF-OUTRERAND-v1", 0);
        let mut prng_pv = FountainRng::from_seed_with_domain(&seed_from_pv, b"DRG-SF-OUTRERAND-v1", 0);
        let mut y_out_m61 = vec![0u64; out_len];
        for r in 0..t {
            for row in 0..n_out {
                let mut acc = 0u64;
                for g in 0..ng {
                    let qraw = proj.q[row * ng + g];
                    let qs = if self.scale_shift == 0 {
                        qraw
                    } else if qraw >= 0 {
                        (qraw + half_sc) >> self.scale_shift
                    } else {
                        -((-qraw + half_sc) >> self.scale_shift)
                    };
                    acc = m61_add(acc, m61_mul(m61_from_i128(qs), y_grp_add_m61[r][row * ng + g]));
                }
                let r_add = prng_nx.next_m61();
                let r_sub = prng_pv.next_m61();
                y_out_m61[r * n_out + row] = m61_sub(m61_add(acc, r_add), r_sub);
            }
        }

        // 9. Exact Mersenne C_msb Masked Share Conversion `3PC M61 -> Authenticated 3PC Aw<ZmExt2>` (0 cleartext opens!).
        //    Party 2 deals uniform `u in [0, M61)` and `u_msb = (u >> 60) & 1` split as uniform ZmExt2 pair values,
        //    and NEVER sees `v = (y_out + 2^59 + u) mod M61`. Evaluators (0, 1) open ONLY uniform `v` and reconstruct
        //    `[y_out]_{ZmExt2} = [v] - [u] + M61 * ([1 - v_msb] * [u_msb]) - 2^59` with full Ext2 MACs!
        let mut u_a_zm = vec![(0u64, 0u64); out_len];
        let mut u_b_zm = vec![(0u64, 0u64); out_len];
        let mut um_a_zm = vec![(0u64, 0u64); out_len];
        let mut um_b_zm = vec![(0u64, 0u64); out_len];
        let mut m2_share = vec![0u64; out_len];

        if me == 2 {
            let mut m2a = vec![0u64; out_len];
            let mut m2b = vec![0u64; out_len];
            for i in 0..out_len {
                let u = rng.next_m61();
                let u_msb = (u >> 60) & 1;
                let ua = (rng.next_below(P61), rng.next_m61());
                let ub = ZmExt2::sub(ZmExt2::from_i128(u as i128), ua);
                let uma = (rng.next_below(P61), rng.next_m61());
                let umb = ZmExt2::sub(ZmExt2::from_i128(u_msb as i128), uma);
                let ma = rng.next_m61();
                let mb = m61_sub(m61_add(y_out_m61[i], u), ma);
                u_a_zm[i] = ua;
                u_b_zm[i] = ub;
                um_a_zm[i] = uma;
                um_b_zm[i] = umb;
                m2a[i] = ma;
                m2b[i] = mb;
            }
            let mut to_p0 = Vec::with_capacity(out_len * 40);
            to_p0.extend_from_slice(&enc_zm_slice(&u_a_zm));
            to_p0.extend_from_slice(&enc_zm_slice(&um_a_zm));
            to_p0.extend_from_slice(&enc_u64_slice(&m2a));
            let mut to_p1 = Vec::with_capacity(out_len * 40);
            to_p1.extend_from_slice(&enc_zm_slice(&u_b_zm));
            to_p1.extend_from_slice(&enc_zm_slice(&um_b_zm));
            to_p1.extend_from_slice(&enc_u64_slice(&m2b));
            let _ = p.net.exchange(vec![(0, to_p0), (1, to_p1)], &[], Traffic::Online);
        } else {
            let rx_u = p.net.exchange(vec![], &[2], Traffic::Online);
            let zm_bytes = out_len * 16;
            let expect_bytes = 2 * zm_bytes + out_len * 8;
            if rx_u[0].len() != expect_bytes {
                return Err(FountainError::CommitteeAbort { stage: "malformed output conversion mask frame from dealer" });
            }
            let got_u = try_dec_zm_slice(&rx_u[0][0..zm_bytes], out_len).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed output Zm mask slice" })?;
            let got_um = try_dec_zm_slice(&rx_u[0][zm_bytes..2 * zm_bytes], out_len).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed output Zm msb mask slice" })?;
            m2_share = try_dec_u64_slice(&rx_u[0][2 * zm_bytes..], out_len).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed output M61 mask slice" })?;
            if me == 0 {
                u_a_zm = got_u;
                um_a_zm = got_um;
            } else {
                u_b_zm = got_u;
                um_b_zm = got_um;
            }
        }

        let u_w = p
            .pair_value_r::<ZmExt2>(2, 0, &u_a_zm)
            .add(&p.pair_value_r::<ZmExt2>(2, 1, &u_b_zm));
        let um_w = p
            .pair_value_r::<ZmExt2>(2, 0, &um_a_zm)
            .add(&p.pair_value_r::<ZmExt2>(2, 1, &um_b_zm));

        let (v_i128, vbm_i128) = if me == 0 {
            let v0: Vec<u64> = (0..out_len)
                .map(|i| m61_add(m61_add(y_out_m61[i], 1u64 << 59), m2_share[i]))
                .collect();
            let rx = p.net.exchange(vec![(1, enc_u64_slice(&v0))], &[1], Traffic::Online);
            let v1 = try_dec_u64_slice(&rx[0], out_len).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed output opening frame from evaluator 1" })?;
            let v: Vec<u64> = (0..out_len).map(|i| m61_add(v0[i], v1[i])).collect();
            let vi: Vec<i128> = v.iter().map(|&x| x as i128).collect();
            let vbmi: Vec<i128> = v.iter().map(|&x| (1 - ((x >> 60) & 1)) as i128).collect();
            (vi, vbmi)
        } else if me == 1 {
            let v1: Vec<u64> = (0..out_len)
                .map(|i| m61_add(y_out_m61[i], m2_share[i]))
                .collect();
            let rx = p.net.exchange(vec![(0, enc_u64_slice(&v1))], &[0], Traffic::Online);
            let v0 = try_dec_u64_slice(&rx[0], out_len).ok_or_else(|| FountainError::CommitteeAbort { stage: "malformed output opening frame from evaluator 0" })?;
            let v: Vec<u64> = (0..out_len).map(|i| m61_add(v0[i], v1[i])).collect();
            let vi: Vec<i128> = v.iter().map(|&x| x as i128).collect();
            let vbmi: Vec<i128> = v.iter().map(|&x| (1 - ((x >> 60) & 1)) as i128).collect();
            (vi, vbmi)
        } else {
            (vec![0i128; out_len], vec![0i128; out_len])
        };

        let v_w = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &v_i128));
        let vbm_w = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &vbm_i128));
        let wrap_w = p.mul_r::<ZmExt2>(&vbm_w, &um_w);
        let y_zm = p.add_const_r::<ZmExt2>(
            &v_w.sub(&u_w).add(&wrap_w.scale(ZmExt2::from_i128(M61 as i128))),
            ZmExt2::from_i128(-(1i128 << 59)),
        );
        self.audit.masked_output_conversions += 1;
        Ok(y_zm)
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

    fn project_shares(
        &mut self,
        p: &mut Party,
        desc: ProjDescriptor,
        proj: &ProjR,
        x: &Aw<ZmExt2>,
        t: usize,
    ) -> Aw<ZmExt2> {
        self.try_project_shares(p, desc, proj, x, t)
            .expect("ShareFountainBonsaiExecutor rejected invalid worker RLWE/NTT response")
    }
}

/// Helper re-export keeping generic prime helpers accessible to callers.
#[inline]
pub fn mod_pow_bridge(a: u64, e: u64, q: u64) -> u64 {
    let _ = (mod_sub(1, 0, q), mod_neg(0, q), mod_inv(1, q), mod_mul(1, 1, q));
    mod_pow(a, e, q)
}
