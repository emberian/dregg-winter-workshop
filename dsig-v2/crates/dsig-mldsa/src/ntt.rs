// SPDX-License-Identifier: AGPL-3.0-or-later
//! Signed-Montgomery number-theoretic transform for `ML-DSA` (Seiler, ePrint 2018/039):
//! canonical `[0, q)` in and out, equal to FIPS 204 Algorithms 41, 42 and 45, with no
//! secret-dependent branch, shift or division.

use crate::fips204::{FIPS204_ZETAS_CONST, MLDSA_INV_256, MLDSA_N, MLDSA_Q, fq_mul};
use crate::wipe::volatile_fill;

/// $q^{-1} \bmod^\pm 2^{32} = 58\_728\_449$ (`8380417 * 58728449 == 1 mod 2^32`).
const MLDSA_QINV: i32 = 58_728_449;
/// $2^{64} \bmod q = 2\_365\_951$.
const MLDSA_R2_MOD_Q: i32 = 2_365_951;

/// Center `[0, q)` representative into `(-q/2, q/2)`.
const fn center_mod_q(x: u32) -> i32 {
    if x > (MLDSA_Q / 2) {
        (x as i32) - (MLDSA_Q as i32)
    } else {
        x as i32
    }
}

/// Convert `x in [0, q)` to centered signed Montgomery representative `(x * 2^32) mod^+- q`.
const fn to_mont_centered(x: u32) -> i32 {
    // `2^32 mod 8380417 = 4294967296 - 512 * 8380417 - 4193792 = 4193792`
    const R_MOD_Q: u32 = ((1u64 << 32) % (MLDSA_Q as u64)) as u32;
    center_mod_q(fq_mul(x, R_MOD_Q))
}

#[repr(C, align(64))]
struct NttMontTables {
    /// `ZETAS_MONT[i] = (1753^{BitRev_8(i)} * 2^32) mod^+- q`.
    zetas_mont: [i32; MLDSA_N],
    /// `NEG_ZETAS_MONT[i] = (-1753^{BitRev_8(i)} * 2^32) mod^+- q`.
    neg_zetas_mont: [i32; MLDSA_N],
    /// `(256^{-1} * 2^32) mod^+- q` for fused final `InvNTT` stage (`len = 128`).
    inv256_mont: i32,
    /// `(-ZETAS[1] * 256^{-1} * 2^32) mod^+- q` for fused final `InvNTT` stage (`len = 128`).
    neg_zeta1_inv256_mont: i32,
}

const fn build_ntt_mont_tables() -> NttMontTables {
    let mut zetas_mont = [0i32; MLDSA_N];
    let mut neg_zetas_mont = [0i32; MLDSA_N];
    let mut i = 0usize;
    while i < MLDSA_N {
        let z = FIPS204_ZETAS_CONST[i];
        zetas_mont[i] = to_mont_centered(z);
        let z_neg = if z == 0 { 0 } else { MLDSA_Q - z };
        neg_zetas_mont[i] = to_mont_centered(z_neg);
        i += 1;
    }
    let inv256_mont = to_mont_centered(MLDSA_INV_256);
    let neg_z1 = MLDSA_Q - FIPS204_ZETAS_CONST[1];
    let neg_zeta1_inv256_mont = to_mont_centered(fq_mul(neg_z1, MLDSA_INV_256));
    NttMontTables {
        zetas_mont,
        neg_zetas_mont,
        inv256_mont,
        neg_zeta1_inv256_mont,
    }
}

static NTT_TABLES: NttMontTables = build_ntt_mont_tables();

// Compile-time verification of Seiler signed Montgomery identity on edge values.
const _: () = {
    assert!(
        (MLDSA_Q as i32).wrapping_mul(MLDSA_QINV) == 1,
        "Q * QINV must equal 1 mod 2^32"
    );
    let a = ((MLDSA_Q - 1) as i64) * (NTT_TABLES.inv256_mont as i64);
    let t = (a as i32).wrapping_mul(MLDSA_QINV);
    let r = ((a - (t as i64) * (MLDSA_Q as i64)) >> 32) as i32;
    let canon = r + ((r >> 31) & (MLDSA_Q as i32));
    let exp = fq_mul(MLDSA_Q - 1, MLDSA_INV_256) as i32;
    assert!(canon == exp, "Seiler signed Montgomery reduction mismatch");
};

/// Constant-time portable Seiler Montgomery reduction `(a * b_mont * 2^{-32}) mod^+- q`.
#[inline(always)]
const fn mont_mul_scalar(a: i32, b_mont: i32) -> i32 {
    let prod = (a as i64) * (b_mont as i64);
    let t = (prod as i32).wrapping_mul(MLDSA_QINV);
    ((prod - (t as i64) * (MLDSA_Q as i64)) >> 32) as i32
}

/// Constant-time canonicalization of `|a| <= 250 * q` into `[0, q)`.
#[inline(always)]
const fn canon_0_q_scalar(a: i32) -> u32 {
    let t = (a + (1 << 22)) >> 23;
    let r = a - t * (MLDSA_Q as i32);
    (r + ((r >> 31) & (MLDSA_Q as i32))) as u32
}

/// Constant-time FIPS 204 forward `NTT` (`Algorithm 41`).
pub fn ntt(coeffs: &mut [u32; MLDSA_N]) {
    let mut s = [0i32; MLDSA_N];
    for (dst, &src) in s.iter_mut().zip(coeffs.iter()) {
        *dst = src as i32;
    }

    macro_rules! ct_stage {
        ($len:literal, $m_base:literal) => {{
            let mut blk = 0usize;
            while blk < (MLDSA_N / (2 * $len)) {
                let z = NTT_TABLES.zetas_mont[$m_base + blk];
                let start = blk * (2 * $len);
                let mut j = 0usize;
                while j < $len {
                    let lo = s[start + j];
                    let t = mont_mul_scalar(s[start + $len + j], z);
                    s[start + $len + j] = lo - t;
                    s[start + j] = lo + t;
                    j += 1;
                }
                blk += 1;
            }
        }};
    }

    ct_stage!(128, 1);
    ct_stage!(64, 2);
    ct_stage!(32, 4);
    ct_stage!(16, 8);
    ct_stage!(8, 16);
    ct_stage!(4, 32);
    ct_stage!(2, 64);
    ct_stage!(1, 128);

    for (dst, &val) in coeffs.iter_mut().zip(s.iter()) {
        *dst = canon_0_q_scalar(val);
    }
    volatile_fill(&mut s, 0);
}

/// Constant-time FIPS 204 inverse `InvNTT` (`Algorithm 42`).
pub fn inv_ntt(coeffs: &mut [u32; MLDSA_N]) {
    let mut s = [0i32; MLDSA_N];
    for (dst, &src) in s.iter_mut().zip(coeffs.iter()) {
        *dst = src as i32;
    }

    macro_rules! gs_stage {
        ($len:literal, $m_top:literal) => {{
            let mut blk = 0usize;
            while blk < (MLDSA_N / (2 * $len)) {
                let z_neg = NTT_TABLES.neg_zetas_mont[$m_top - blk];
                let start = blk * (2 * $len);
                let mut j = 0usize;
                while j < $len {
                    let lo = s[start + j];
                    let hi = s[start + $len + j];
                    s[start + j] = lo + hi;
                    s[start + $len + j] = mont_mul_scalar(lo - hi, z_neg);
                    j += 1;
                }
                blk += 1;
            }
        }};
    }

    gs_stage!(1, 255);
    gs_stage!(2, 127);
    gs_stage!(4, 63);
    gs_stage!(8, 31);
    gs_stage!(16, 15);
    gs_stage!(32, 7);
    for slot in &mut s {
        let t = (*slot + (1 << 22)) >> 23;
        *slot -= t * (MLDSA_Q as i32);
    }
    gs_stage!(64, 3);

    // Fused `len = 128` (`m = 1`) + `256^{-1} mod q` scaling + canonicalization into `[0, q)`
    let inv256_m = NTT_TABLES.inv256_mont;
    let neg_z1_inv256_m = NTT_TABLES.neg_zeta1_inv256_mont;
    let mut j = 0usize;
    while j < 128 {
        let lo = s[j];
        let hi = s[128 + j];
        let r0 = mont_mul_scalar(lo + hi, inv256_m);
        let r1 = mont_mul_scalar(lo - hi, neg_z1_inv256_m);
        coeffs[j] = (r0 + ((r0 >> 31) & (MLDSA_Q as i32))) as u32;
        coeffs[128 + j] = (r1 + ((r1 >> 31) & (MLDSA_Q as i32))) as u32;
        j += 1;
    }
    volatile_fill(&mut s, 0);
}

/// Constant-time FIPS 204 pointwise NTT multiplication (`Algorithm 45`).
pub fn pointwise_mul(
    out: &mut [u32; MLDSA_N],
    lhs: &[u32; MLDSA_N],
    rhs: &[u32; MLDSA_N],
) {
    for i in 0..MLDSA_N {
        let b_mont = mont_mul_scalar(rhs[i] as i32, MLDSA_R2_MOD_Q);
        let r = mont_mul_scalar(lhs[i] as i32, b_mont);
        out[i] = (r + ((r >> 31) & (MLDSA_Q as i32))) as u32;
    }
}
