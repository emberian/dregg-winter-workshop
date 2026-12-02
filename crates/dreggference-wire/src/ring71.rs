// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `Ring71 = Z_{p61}[X] / Phi_71(X)` (`DEG71 = 70`, `RING71_WIRE_BYTES = 534`, 144-slot CRT),
//! pure `#![no_std]` with compile-time precomputed NTT/CRT tables and stack-safe out-buffer
//! variants for Solana SBF's 4 KiB stack frame limit.

use alloc::boxed::Box;

use crate::fp::{Fp, P};
use crate::keccak::Transcript;

/// Degree of `Phi_71 = 1 + X + ... + X^70`.
pub const DEG71: usize = 70;
/// Cyclotomic index `71`.
pub const IDX71: usize = 71;
/// Low CRT subgroup size (`X^128 - 1`).
pub const CRT71_LO: usize = 128;
/// High CRT coset size (`X^16 - C`).
pub const CRT71_HI: usize = 16;
/// Total 144-slot CRT evaluation length.
pub const CRT71_LEN: usize = CRT71_LO + CRT71_HI;
pub const NTT71_LEN: usize = CRT71_LEN;
/// Canonical bitpacked wire size (`70 * 61 = 4270` bits = 534 bytes, top 2 bits zero).
pub const RING71_WIRE_BYTES: usize = 534;

pub const CHAL71_T1: usize = 28;
pub const CHAL71_T2: usize = 9;
pub const CHAL71_L1: u64 = (CHAL71_T1 + 2 * CHAL71_T2) as u64;
pub const CHAL71_L2_SQ: u64 = (CHAL71_T1 + 4 * CHAL71_T2) as u64;

const HALF_P: u64 = (P - 1) / 2;
const TWO_P: u64 = P << 1;

#[inline(always)]
pub const fn centered_fp(x: Fp) -> i64 {
    let v = x.value();
    if v <= HALF_P {
        v as i64
    } else {
        -((P - v) as i64)
    }
}

#[inline(always)]
pub const fn fp_from_signed(x: i64) -> Fp {
    let m = Fp::new(x.unsigned_abs());
    if x >= 0 {
        m
    } else {
        Fp::ZERO.sub_c(m)
    }
}

#[inline(always)]
pub const fn exact_decomp_params(bits: u32) -> (usize, u128) {
    let half_p = HALF_P as u128;
    let base = 1u128 << bits;
    let digit_max = (base >> 1) - 1;
    let mut d = 1usize;
    loop {
        let pow = 1u128 << (bits as usize * d);
        let cov = digit_max * (pow - 1) / (base - 1);
        if cov >= half_p {
            break;
        }
        d += 1;
    }
    let half = 1u128 << (bits - 1);
    let low_sq = (d as u128 - 1) * half * half;
    let shift = 1u128 << (bits as usize * (d - 1));
    let rem_max = half_p.div_ceil(shift);
    let top = if rem_max < half { rem_max } else { half };
    (d, low_sq + top * top)
}

#[inline(always)]
const fn shoup_precomp(w: u64) -> u64 {
    (((w as u128) << 64) / (P as u128)) as u64
}

#[inline(always)]
const fn shoup_mul_lazy(x: u64, w: u64, w_shoup: u64) -> u64 {
    let q = ((x as u128 * w_shoup as u128) >> 64) as u64;
    x.wrapping_mul(w).wrapping_sub(q.wrapping_mul(P))
}

#[inline(always)]
const fn shoup_mul_exact(x: u64, w: u64, w_shoup: u64) -> u64 {
    let r = shoup_mul_lazy(x, w, w_shoup);
    if r >= P {
        r - P
    } else {
        r
    }
}

const INV71: u64 = Fp::new(71).inverse().value();
const INV71_SHOUP: u64 = shoup_precomp(INV71);

struct Tables {
    stages: [[u64; 64]; 7],
    stages_shoup: [[u64; 64]; 7],
    inv_stages: [[u64; 64]; 7],
    inv_stages_shoup: [[u64; 64]; 7],
    bitrev128: [u8; CRT71_LO],
    bitrev16: [u8; CRT71_HI],
}

const fn build_stages(inverse: bool) -> ([[u64; 64]; 7], [[u64; 64]; 7]) {
    let mut out = [[1u64; 64]; 7];
    let mut shoup = [[shoup_precomp(1); 64]; 7];
    let mut s = 0usize;
    while s < 7 {
        let mut w = Fp::two_adic_generator(s + 1);
        if inverse {
            w = w.inverse();
        }
        let mut cur = Fp::ONE;
        let lim = 1usize << s;
        let mut j = 0usize;
        while j < lim {
            let v = cur.value();
            out[s][j] = v;
            shoup[s][j] = shoup_precomp(v);
            cur = cur.mul_c(w);
            j += 1;
        }
        s += 1;
    }
    (out, shoup)
}

const TABLES: Tables = {
    let (stages, stages_shoup) = build_stages(false);
    let (inv_stages, inv_stages_shoup) = build_stages(true);
    let mut bitrev128 = [0u8; CRT71_LO];
    let mut i = 0usize;
    while i < CRT71_LO {
        bitrev128[i] = (i.reverse_bits() >> (usize::BITS - 7)) as u8;
        i += 1;
    }
    let mut bitrev16 = [0u8; CRT71_HI];
    let mut j = 0usize;
    while j < CRT71_HI {
        bitrev16[j] = (j.reverse_bits() >> (usize::BITS - 4)) as u8;
        j += 1;
    }
    Tables {
        stages,
        stages_shoup,
        inv_stages,
        inv_stages_shoup,
        bitrev128,
        bitrev16,
    }
};

struct CrtTables {
    g_pow: [u64; CRT71_HI],
    g_pow_shoup: [u64; CRT71_HI],
    g_inv_pow: [u64; CRT71_HI],
    g_inv_pow_shoup: [u64; CRT71_HI],
    c_pow: [Fp; 8],
    inv_lo: u64,
    inv_lo_shoup: u64,
    inv_c8m1: u64,
    inv_c8m1_shoup: u64,
}

const CRT_TABLES: CrtTables = {
    let g = Fp::two_adic_generator(11);
    let c = g.pow(CRT71_HI as u64);
    let c8m1 = c.pow(8).sub_c(Fp::ONE);
    let inv_c8m1 = c8m1.inverse();
    let ginv = g.inverse();
    let inv_hi = Fp::new(CRT71_HI as u64).inverse();
    let mut g_pow = [0u64; CRT71_HI];
    let mut g_pow_shoup = [0u64; CRT71_HI];
    let mut g_inv_pow = [0u64; CRT71_HI];
    let mut g_inv_pow_shoup = [0u64; CRT71_HI];
    let mut j = 0usize;
    while j < CRT71_HI {
        let gp = g.pow(j as u64).value();
        g_pow[j] = gp;
        g_pow_shoup[j] = shoup_precomp(gp);
        let gip = ginv.pow(j as u64).mul_c(inv_hi).mul_c(inv_c8m1).value();
        g_inv_pow[j] = gip;
        g_inv_pow_shoup[j] = shoup_precomp(gip);
        j += 1;
    }
    let mut c_pow = [Fp::ZERO; 8];
    let mut k = 0usize;
    while k < 8 {
        c_pow[k] = c.pow(k as u64);
        k += 1;
    }
    let inv_lo = Fp::new(CRT71_LO as u64).inverse().value();
    let inv_c8m1_v = inv_c8m1.value();
    CrtTables {
        g_pow,
        g_pow_shoup,
        g_inv_pow,
        g_inv_pow_shoup,
        c_pow,
        inv_lo,
        inv_lo_shoup: shoup_precomp(inv_lo),
        inv_c8m1: inv_c8m1_v,
        inv_c8m1_shoup: shoup_precomp(inv_c8m1_v),
    }
};

/// Power-basis element of `Z_{p61}[X] / Phi_71(X)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ring71Coeff(pub [Fp; DEG71]);

/// Evaluation of a reduced element on the 144-slot CRT domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ring71Ntt(pub [Fp; NTT71_LEN]);

/// Unreduced 144-slot CRT sum-of-products accumulator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ring71Acc(pub [Fp; NTT71_LEN]);

#[inline(never)]
fn ntt_128_lazy(a: &mut [u64; CRT71_LO], stages: &[[u64; 64]; 7], stages_shoup: &[[u64; 64]; 7]) {
    for base in (0..CRT71_LO).step_by(2) {
        let u = a[base];
        let v = a[base + 1];
        a[base] = u + v;
        a[base + 1] = u + TWO_P - v;
    }
    for s in 1..7 {
        let half = 1usize << s;
        let step = half << 1;
        let tw = &stages[s];
        let tw_sh = &stages_shoup[s];
        for base in (0..CRT71_LO).step_by(step) {
            let mut u0 = a[base];
            let mut v0 = a[base + half];
            if u0 >= TWO_P {
                u0 -= TWO_P;
            }
            if v0 >= TWO_P {
                v0 -= TWO_P;
            }
            a[base] = u0 + v0;
            a[base + half] = u0 + TWO_P - v0;
            for j in 1..half {
                let mut u = a[base + j];
                if u >= TWO_P {
                    u -= TWO_P;
                }
                let v = shoup_mul_lazy(a[base + j + half], tw[j], tw_sh[j]);
                a[base + j] = u + v;
                a[base + j + half] = u + TWO_P - v;
            }
        }
    }
}

#[inline(never)]
fn ntt_16_lazy(a: &mut [u64; CRT71_HI], stages: &[[u64; 64]; 7], stages_shoup: &[[u64; 64]; 7]) {
    for base in (0..CRT71_HI).step_by(2) {
        let u = a[base];
        let v = a[base + 1];
        a[base] = u + v;
        a[base + 1] = u + TWO_P - v;
    }
    for s in 1..4 {
        let half = 1usize << s;
        let step = half << 1;
        let tw = &stages[s];
        let tw_sh = &stages_shoup[s];
        for base in (0..CRT71_HI).step_by(step) {
            let mut u0 = a[base];
            let mut v0 = a[base + half];
            if u0 >= TWO_P {
                u0 -= TWO_P;
            }
            if v0 >= TWO_P {
                v0 -= TWO_P;
            }
            a[base] = u0 + v0;
            a[base + half] = u0 + TWO_P - v0;
            for j in 1..half {
                let mut u = a[base + j];
                if u >= TWO_P {
                    u -= TWO_P;
                }
                let v = shoup_mul_lazy(a[base + j + half], tw[j], tw_sh[j]);
                a[base + j] = u + v;
                a[base + j + half] = u + TWO_P - v;
            }
        }
    }
}

#[inline(always)]
const fn canon_4p(mut x: u64) -> Fp {
    if x >= TWO_P {
        x -= TWO_P;
    }
    if x >= P {
        x -= P;
    }
    match Fp::from_canonical(x) {
        Some(v) => v,
        None => unreachable!(),
    }
}

/// Forward 144-slot CRT evaluation writing directly into `out` (stack-safe for SBF).
#[inline(never)]
pub fn crt_forward_into(a: &[Fp; DEG71], out: &mut [Fp; CRT71_LEN]) {
    let mut lo = [0u64; CRT71_LO];
    for i in 0..DEG71 {
        lo[TABLES.bitrev128[i] as usize] = a[i].value();
    }
    ntt_128_lazy(&mut lo, &TABLES.stages, &TABLES.stages_shoup);
    for i in 0..CRT71_LO {
        out[i] = canon_4p(lo[i]);
    }

    let mut hi = [0u64; CRT71_HI];
    let (c1, c2, c3, c4) = (
        CRT_TABLES.c_pow[1].value() as u128,
        CRT_TABLES.c_pow[2].value() as u128,
        CRT_TABLES.c_pow[3].value() as u128,
        CRT_TABLES.c_pow[4].value() as u128,
    );
    for j in 0..6 {
        let acc = a[j].value() as u128
            + a[16 + j].value() as u128 * c1
            + a[32 + j].value() as u128 * c2
            + a[48 + j].value() as u128 * c3
            + a[64 + j].value() as u128 * c4;
        hi[TABLES.bitrev16[j] as usize] = shoup_mul_exact(
            Fp::from_u128(acc).value(),
            CRT_TABLES.g_pow[j],
            CRT_TABLES.g_pow_shoup[j],
        );
    }
    for j in 6..CRT71_HI {
        let acc = a[j].value() as u128
            + a[16 + j].value() as u128 * c1
            + a[32 + j].value() as u128 * c2
            + a[48 + j].value() as u128 * c3;
        hi[TABLES.bitrev16[j] as usize] = shoup_mul_exact(
            Fp::from_u128(acc).value(),
            CRT_TABLES.g_pow[j],
            CRT_TABLES.g_pow_shoup[j],
        );
    }
    ntt_16_lazy(&mut hi, &TABLES.stages, &TABLES.stages_shoup);
    for i in 0..CRT71_HI {
        out[CRT71_LO + i] = canon_4p(hi[i]);
    }
}

/// Inverse 144-slot CRT + reduction modulo `Phi_71` writing directly into `out`
/// (zero heap allocations, `< 2 KiB` stack frame for Solana SBF).
#[inline(never)]
pub fn crt_reduce_into(v: &[Fp; CRT71_LEN], out: &mut [Fp; DEG71]) {
    let mut r1 = [0u64; CRT71_LO];
    for i in 0..CRT71_LO {
        r1[TABLES.bitrev128[i] as usize] = v[i].value();
    }
    ntt_128_lazy(&mut r1, &TABLES.inv_stages, &TABLES.inv_stages_shoup);
    for slot in &mut r1 {
        *slot = shoup_mul_exact(*slot, CRT_TABLES.inv_lo, CRT_TABLES.inv_lo_shoup);
    }

    let mut u_raw = [0u64; CRT71_HI];
    for i in 0..CRT71_HI {
        u_raw[TABLES.bitrev16[i] as usize] = v[CRT71_LO + i].value();
    }
    ntt_16_lazy(&mut u_raw, &TABLES.inv_stages, &TABLES.inv_stages_shoup);

    let mut t = [Fp::ZERO; CRT71_HI];
    for j in 0..CRT71_HI {
        let mut s = r1[j] as u128;
        for k in 1..8 {
            s += CRT_TABLES.c_pow[k].value() as u128 * r1[CRT71_HI * k + j] as u128;
        }
        let lhs = Fp::from_canonical(shoup_mul_exact(
            u_raw[j],
            CRT_TABLES.g_inv_pow[j],
            CRT_TABLES.g_inv_pow_shoup[j],
        ))
        .unwrap();
        let rhs = Fp::from_canonical(shoup_mul_exact(
            Fp::from_u128(s).value(),
            CRT_TABLES.inv_c8m1,
            CRT_TABLES.inv_c8m1_shoup,
        ))
        .unwrap();
        t[j] = lhs - rhs;
    }

    let mut h = [Fp::ZERO; IDX71];
    for i in 0..IDX71 {
        h[i] = Fp::from_canonical(r1[i]).unwrap();
    }
    for k in IDX71..CRT71_LO {
        h[k - IDX71] += Fp::from_canonical(r1[k]).unwrap();
    }
    for j in 0..CRT71_HI {
        let x = t[j];
        h[j] -= x;
        let hi_idx = CRT71_LO + j - IDX71;
        h[if hi_idx >= IDX71 {
            hi_idx - IDX71
        } else {
            hi_idx
        }] += x;
    }
    let top = h[DEG71];
    for i in 0..DEG71 {
        out[i] = h[i] - top;
    }
}

pub fn crt_forward(a: &[Fp; DEG71]) -> [Fp; CRT71_LEN] {
    let mut out = [Fp::ZERO; CRT71_LEN];
    crt_forward_into(a, &mut out);
    out
}

pub fn crt_reduce(v: &[Fp; CRT71_LEN]) -> Ring71Coeff {
    let mut out = [Fp::ZERO; DEG71];
    crt_reduce_into(v, &mut out);
    Ring71Coeff(out)
}

impl Ring71Coeff {
    pub const ZERO: Self = Self([Fp::ZERO; DEG71]);

    pub fn one() -> Self {
        let mut c = [Fp::ZERO; DEG71];
        c[0] = Fp::ONE;
        Self(c)
    }

    pub fn from_signed(coeffs: &[i64; DEG71]) -> Self {
        Self(coeffs.map(fp_from_signed))
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let mut out = [Fp::ZERO; DEG71];
        for i in 0..DEG71 {
            out[i] = self.0[i] + rhs.0[i];
        }
        Self(out)
    }

    pub fn add_assign(&mut self, rhs: &Self) {
        for i in 0..DEG71 {
            self.0[i] += rhs.0[i];
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        let mut out = [Fp::ZERO; DEG71];
        for i in 0..DEG71 {
            out[i] = self.0[i] - rhs.0[i];
        }
        Self(out)
    }

    pub fn scale_fp(&self, s: Fp) -> Self {
        let mut out = [Fp::ZERO; DEG71];
        for i in 0..DEG71 {
            out[i] = self.0[i] * s;
        }
        Self(out)
    }

    pub fn to_ntt_box(&self) -> Box<Ring71Ntt> {
        let mut out = Box::new(Ring71Ntt::ZERO);
        crt_forward_into(&self.0, &mut out.0);
        out
    }

    pub fn to_ntt(&self) -> Ring71Ntt {
        Ring71Ntt(crt_forward(&self.0))
    }

    /// Fast exact multiplication `self * chal (mod Phi_71)` exploiting sparse short challenges
    /// (`chal` in `C_{28, 9}`: 28 coeffs in `{-1, +1}`, 9 in `{-2, +2}`, zero NTTs, ~16k CU in SBF).
    /// Falls back to full CRT multiplication if `chal` has any coefficient with `|c| > 2`.
    #[inline(never)]
    pub fn mul_short_chal(&self, chal: &Self) -> Self {
        let mut h = [Fp::ZERO; IDX71];
        for j in 0..DEG71 {
            let v = centered_fp(chal.0[j]);
            match v {
                0 => continue,
                1 => {
                    for i in 0..DEG71 {
                        let dst = i + j;
                        let idx = if dst >= IDX71 { dst - IDX71 } else { dst };
                        h[idx] = h[idx].add_c(self.0[i]);
                    }
                }
                -1 => {
                    for i in 0..DEG71 {
                        let dst = i + j;
                        let idx = if dst >= IDX71 { dst - IDX71 } else { dst };
                        h[idx] = h[idx].sub_c(self.0[i]);
                    }
                }
                2 => {
                    for i in 0..DEG71 {
                        let dst = i + j;
                        let idx = if dst >= IDX71 { dst - IDX71 } else { dst };
                        let a2 = self.0[i].add_c(self.0[i]);
                        h[idx] = h[idx].add_c(a2);
                    }
                }
                -2 => {
                    for i in 0..DEG71 {
                        let dst = i + j;
                        let idx = if dst >= IDX71 { dst - IDX71 } else { dst };
                        let a2 = self.0[i].add_c(self.0[i]);
                        h[idx] = h[idx].sub_c(a2);
                    }
                }
                _ => return self.mul(chal),
            }
        }
        let top = h[DEG71];
        let mut out = [Fp::ZERO; DEG71];
        for i in 0..DEG71 {
            out[i] = h[i].sub_c(top);
        }
        Self(out)
    }

    /// Multiply two power-basis elements via 144-slot CRT (stack-safe).
    #[inline(never)]
    pub fn mul(&self, rhs: &Self) -> Self {
        let mut a = Box::new([Fp::ZERO; CRT71_LEN]);
        let mut b = Box::new([Fp::ZERO; CRT71_LEN]);
        crt_forward_into(&self.0, &mut a);
        crt_forward_into(&rhs.0, &mut b);
        for s in 0..CRT71_LEN {
            a[s] *= b[s];
        }
        let mut out = [Fp::ZERO; DEG71];
        crt_reduce_into(&a, &mut out);
        Self(out)
    }

    /// 61-bit little-endian wire encoding (534 bytes, top 2 bits zero).
    #[inline(never)]
    pub fn to_wire_bytes(&self) -> [u8; RING71_WIRE_BYTES] {
        let mut out = [0u8; RING71_WIRE_BYTES];
        let mut acc = 0u128;
        let mut bits = 0u32;
        let mut pos = 0usize;
        for c in &self.0 {
            acc |= (c.value() as u128) << bits;
            bits += 61;
            while bits >= 64 {
                out[pos..pos + 8].copy_from_slice(&(acc as u64).to_le_bytes());
                pos += 8;
                acc >>= 64;
                bits -= 64;
            }
        }
        while bits > 0 {
            out[pos] = acc as u8;
            pos += 1;
            acc >>= 8;
            bits = bits.saturating_sub(8);
        }
        debug_assert_eq!(pos, RING71_WIRE_BYTES);
        out
    }

    /// Strict canonical wire decoding; rejects `>= P` or nonzero top pad bits.
    #[inline(never)]
    pub fn from_wire_bytes(bytes: &[u8; RING71_WIRE_BYTES]) -> Option<Self> {
        if bytes[RING71_WIRE_BYTES - 1] >> 6 != 0 {
            return None;
        }
        const MASK61: u128 = (1u128 << 61) - 1;
        let mut out = [Fp::ZERO; DEG71];
        let mut acc = 0u128;
        let mut bits = 0u32;
        let mut pos = 0usize;
        for slot in &mut out {
            while bits < 61 {
                if pos + 8 <= RING71_WIRE_BYTES && bits <= 64 {
                    let w = u64::from_le_bytes(bytes[pos..pos + 8].try_into().unwrap());
                    acc |= (w as u128) << bits;
                    pos += 8;
                    bits += 64;
                } else {
                    acc |= (bytes[pos] as u128) << bits;
                    pos += 1;
                    bits += 8;
                }
            }
            let v = (acc & MASK61) as u64;
            *slot = Fp::from_canonical(v)?;
            acc >>= 61;
            bits -= 61;
        }
        if acc != 0 {
            return None;
        }
        Some(Self(out))
    }

    /// `Tr_{R / F_p}(self) = 71 c_0 - sum_{k=0..69} c_k`.
    #[inline]
    pub fn trace(&self) -> Fp {
        let mut sum = 0u128;
        for &c in &self.0 {
            sum += c.value() as u128;
        }
        self.0[0] * Fp::new(71) - Fp::from_u128(sum)
    }

    /// Unique element `c` such that `Tr(c * s) = sum_{i < 70} w[i] * s[i]` for every `s`.
    #[inline(never)]
    pub fn coeff_dual_into(w: &[Fp; DEG71], out: &mut Ring71Coeff) {
        let mut lift = [Fp::ZERO; IDX71];
        let mut total = 0u128;
        for (i, &wi) in w.iter().enumerate() {
            lift[(IDX71 - i) % IDX71] += wi;
            total += wi.value() as u128;
        }
        lift[1] -= Fp::from_u128(total);
        let top = lift[DEG71].value();
        for k in 0..DEG71 {
            let d = lift[k].value() + P - top;
            out.0[k] = Fp::from_canonical(shoup_mul_exact(d, INV71, INV71_SHOUP)).unwrap();
        }
    }

    pub fn coeff_dual(w: &[Fp; DEG71]) -> Self {
        let mut out = Self::ZERO;
        Self::coeff_dual_into(w, &mut out);
        out
    }
}

impl Ring71Ntt {
    pub const ZERO: Self = Self([Fp::ZERO; NTT71_LEN]);

    pub fn add_assign(&mut self, rhs: &Self) {
        for i in 0..NTT71_LEN {
            self.0[i] += rhs.0[i];
        }
    }

    pub fn sub_assign(&mut self, rhs: &Self) {
        for i in 0..NTT71_LEN {
            self.0[i] -= rhs.0[i];
        }
    }
}

impl Ring71Acc {
    pub const ZERO: Self = Self([Fp::ZERO; NTT71_LEN]);

    pub fn add_assign(&mut self, rhs: &Self) {
        for i in 0..NTT71_LEN {
            self.0[i] += rhs.0[i];
        }
    }

    pub fn add_mul_assign(&mut self, a: &Ring71Ntt, b: &Ring71Ntt) {
        for i in 0..NTT71_LEN {
            self.0[i] += a.0[i] * b.0[i];
        }
    }

    pub fn reduce(&self) -> Ring71Coeff {
        crt_reduce(&self.0)
    }
}

/// Sample uniformly from `C_{28, 9}` matching `dsig-v2/crates/dsig-lattice-pcs/src/ring71.rs`.
pub fn sample_chal71_28_9(tr: &mut Transcript, domain: &[u8], label: &[u8]) -> Ring71Coeff {
    tr.absorb(domain, label);
    let mut coeffs = [0i64; DEG71];
    let mut placed = 0;
    while placed < CHAL71_T1 {
        let pos = tr.challenge_index(7);
        if pos >= DEG71 || coeffs[pos] != 0 {
            continue;
        }
        coeffs[pos] = if tr.challenge_index(1) == 0 { 1 } else { -1 };
        placed += 1;
    }
    let mut placed2 = 0;
    while placed2 < CHAL71_T2 {
        let pos = tr.challenge_index(7);
        if pos >= DEG71 || coeffs[pos] != 0 {
            continue;
        }
        coeffs[pos] = if tr.challenge_index(1) == 0 { 2 } else { -2 };
        placed2 += 1;
    }
    Ring71Coeff::from_signed(&coeffs)
}

/// Sample a uniform `Ring71` element matching `ring71.rs::sample_uniform71`.
pub fn sample_uniform71(tr: &mut Transcript, label: &[u8]) -> Ring71Coeff {
    tr.absorb(b"ring71/uniform", label);
    let mut c = [Fp::ZERO; DEG71];
    for slot in &mut c {
        *slot = tr.challenge_fp();
    }
    Ring71Coeff(c)
}

/// Sample a degree-2 batching element `g[0] + g[1] X + g[2] X^2`.
pub fn sample_deg2_71(tr: &mut Transcript, domain: &[u8], label: &[u8]) -> [Fp; 3] {
    tr.absorb(domain, label);
    [tr.challenge_fp(), tr.challenge_fp(), tr.challenge_fp()]
}

/// Accumulate `(g[0] + g[1] X + g[2] X^2) * c (mod Phi_71)` into `acc`.
#[inline(never)]
pub fn add_mul_deg2_acc(acc: &mut [u128; DEG71], c: &Ring71Coeff, g: &[Fp; 3]) {
    let g0 = g[0].value() as u128;
    let g1 = g[1].value() as u128;
    let g2 = g[2].value() as u128;
    let shift = (Fp::ZERO - g[1] * c.0[DEG71 - 1] - g[2] * c.0[DEG71 - 2]).value() as u128;
    acc[0] += g0 * c.0[0].value() as u128 + g2 * c.0[DEG71 - 1].value() as u128 + shift;
    acc[1] += g0 * c.0[1].value() as u128 + g1 * c.0[0].value() as u128 + shift;
    for k in 2..DEG71 {
        acc[k] += g0 * c.0[k].value() as u128
            + g1 * c.0[k - 1].value() as u128
            + g2 * c.0[k - 2].value() as u128
            + shift;
    }
}

#[inline(never)]
pub fn mul_deg2_71(c: &Ring71Coeff, g: &[Fp; 3]) -> Ring71Coeff {
    let mut acc = [0u128; DEG71];
    add_mul_deg2_acc(&mut acc, c, g);
    let mut out = [Fp::ZERO; DEG71];
    for k in 0..DEG71 {
        out[k] = Fp::from_u128(acc[k]);
    }
    Ring71Coeff(out)
}

/// Canonical-embedding geometry factor for `Phi_71` (`71^(1/70) < 1.0629`).
pub const PHI71_SIS_GEOMETRY_SQ: (u128, u128) = (10_629, 10_000);

pub const fn ceil_log2_x8(x: u128) -> u128 {
    if x <= 1 {
        return 0;
    }
    const POW30_8: [u128; 9] = [
        1_073_741_824,
        1_170_935_903,
        1_276_926_165,
        1_392_512_008,
        1_518_500_249,
        1_655_950_055,
        1_805_841_522,
        1_969_301_135,
        2_147_483_648,
    ];
    let e = 127 - x.leading_zeros();
    let scaled = if e <= 30 {
        x << (30 - e)
    } else {
        let sh = e - 30;
        let rem_mask = (1u128 << sh) - 1;
        (x >> sh) + if (x & rem_mask) != 0 { 1 } else { 0 }
    };
    let mut f = 0usize;
    while f < 8 && scaled > POW30_8[f] {
        f += 1;
    }
    (e as u128) * 8 + f as u128
}

pub const fn geometry_scaled_71(beta_sq: u128) -> Option<u128> {
    let Some(prod) = beta_sq.checked_mul(PHI71_SIS_GEOMETRY_SQ.0) else {
        return None;
    };
    Some(prod.div_ceil(PHI71_SIS_GEOMETRY_SQ.1))
}

pub const fn sis_rank_ring71(beta_sq: u128, min_rank: usize) -> usize {
    let geo_sq = match geometry_scaled_71(beta_sq) {
        Some(v) => v,
        None => u128::MAX,
    };
    let lb8 = ceil_log2_x8(if geo_sq < 1 { 1 } else { geo_sq });
    let num = lb8 * lb8 * 100 * 10_000_000;
    let den = 256 * 4 * DEG71 as u128 * 6098 * 64_775;
    let k = num.div_ceil(den) as usize;
    if k > min_rank {
        k
    } else {
        min_rank
    }
}
