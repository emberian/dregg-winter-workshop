// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Single authoritative `Ring71 = Z_{p61}[X] / Phi_71(X)` re-exported from `dsig-lattice-pcs`,
//! with SBF-stack-safe `_into` / short-challenge extension helpers and serializable-transcript
//! samplers for `dreggference-batch-sumcheck`.

#[cfg(feature = "alloc")]
use alloc::boxed::Box;

use crate::fp::{fp_add_sbf, fp_mul_sbf, fp_sub_sbf, reduce128_sbf, Fp, P};
use crate::keccak::Transcript;

#[cfg(not(target_os = "solana"))]
pub use dsig_lattice_pcs::ring71::add_mul_deg2_acc;
pub use dsig_lattice_pcs::ring71::{
    ceil_log2_x8, centered_fp, crt_forward, crt_reduce, decompose_balanced71_into, digit_pow2,
    dot71, dot71_acc, exact_decomp_params, fp_from_signed, geometry_scaled_71, mul_deg2_71,
    sis_rank_ring71, Ring71Acc, Ring71Coeff, Ring71Ntt, CHAL71_L1, CHAL71_L2_SQ, CHAL71_OP2_CEIL,
    CHAL71_T1, CHAL71_T2, CRT71_HI, CRT71_LEN, CRT71_LO, DEG71, IDX71, NTT71_LEN,
    PHI71_SIS_GEOMETRY_SQ, RING71_WIRE_BYTES,
};

#[cfg(target_os = "solana")]
#[inline(never)]
pub fn add_mul_deg2_acc(acc: &mut [u128; DEG71], c: &Ring71Coeff, g: &[Fp; 3]) {
    use crate::fp::mul64_wide_lt62;
    let g0 = g[0].value();
    let g1 = g[1].value();
    let g2 = g[2].value();
    let shift = (Fp::ZERO - fp_mul_sbf(g[1], c.0[DEG71 - 1]) - fp_mul_sbf(g[2], c.0[DEG71 - 2]))
        .value() as u128;
    acc[0] = acc[0]
        .wrapping_add(mul64_wide_lt62(g0, c.0[0].value()))
        .wrapping_add(mul64_wide_lt62(g2, c.0[DEG71 - 1].value()))
        .wrapping_add(shift);
    acc[1] = acc[1]
        .wrapping_add(mul64_wide_lt62(g0, c.0[1].value()))
        .wrapping_add(mul64_wide_lt62(g1, c.0[0].value()))
        .wrapping_add(shift);
    for k in 2..DEG71 {
        acc[k] = acc[k]
            .wrapping_add(mul64_wide_lt62(g0, c.0[k].value()))
            .wrapping_add(mul64_wide_lt62(g1, c.0[k - 1].value()))
            .wrapping_add(mul64_wide_lt62(g2, c.0[k - 2].value()))
            .wrapping_add(shift);
    }
}

/// Unpacked aligned storage size in bytes (`70 * 8 = 560` bytes).
pub const RING71_RAW_BYTES: usize = DEG71 * 8;
/// Unpacked NTT / Acc storage size in bytes (`144 * 8 = 1152` bytes).
pub const RING71_NTT_BYTES: usize = NTT71_LEN * 8;

/// Forward 144-slot CRT evaluation writing directly into `out`.
#[cfg(not(target_os = "solana"))]
#[inline(never)]
pub fn crt_forward_into(a: &[Fp; DEG71], out: &mut [Fp; CRT71_LEN]) {
    *out = crt_forward(a);
}

/// Inverse 144-slot CRT + reduction modulo `Phi_71` writing directly into `out`.
#[cfg(not(target_os = "solana"))]
#[inline(never)]
pub fn crt_reduce_into(v: &[Fp; CRT71_LEN], out: &mut [Fp; DEG71]) {
    *out = crt_reduce(v).0;
}

/// SBF-tuned `mul64_hi` Shoup 144-slot CRT (`target_os = "solana"` only; avoids software `__multi3`
/// so multi-step `Ring71 + OuterLab` stays under Solana's `1.0M CU/tx` cap).
#[cfg(target_os = "solana")]
mod sbf_crt {
    use super::*;
    use crate::fp::{mul64_hi, mul64_wide_lt62, TWO_P};

    #[inline(always)]
    const fn shoup_precomp(w: u64) -> u64 {
        (((w as u128) << 64) / (P as u128)) as u64
    }
    #[inline(always)]
    const fn shoup_mul_lazy(x: u64, w: u64, w_shoup: u64) -> u64 {
        let q = mul64_hi(x, w_shoup);
        x.wrapping_mul(w).wrapping_sub(q.wrapping_mul(P))
    }
    #[inline(always)]
    const fn shoup_mul_exact(x: u64, w: u64, w_shoup: u64) -> u64 {
        let r = shoup_mul_lazy(x, w, w_shoup);
        if r >= P { r - P } else { r }
    }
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
            if inverse { w = w.inverse(); }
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
        Tables { stages, stages_shoup, inv_stages, inv_stages_shoup, bitrev128, bitrev16 }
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
            g_pow, g_pow_shoup, g_inv_pow, g_inv_pow_shoup, c_pow,
            inv_lo, inv_lo_shoup: shoup_precomp(inv_lo),
            inv_c8m1: inv_c8m1_v, inv_c8m1_shoup: shoup_precomp(inv_c8m1_v),
        }
    };
    #[inline(never)]
    fn ntt_lazy<const N: usize>(a: &mut [u64; N], stages: &[[u64; 64]; 7], shoup: &[[u64; 64]; 7]) {
        for pair in a.chunks_exact_mut(2) {
            let (u, v) = (pair[0], pair[1]);
            pair[0] = u.wrapping_add(v);
            pair[1] = u.wrapping_add(TWO_P).wrapping_sub(v);
        }
        let below_2p = |x: u64| if x >= TWO_P { x - TWO_P } else { x };
        for stage in 1..N.ilog2() as usize {
            let half = 1 << stage;
            for block in a.chunks_exact_mut(2 * half) {
                let (left, right) = block.split_at_mut(half);
                let u = below_2p(left[0]);
                let v = below_2p(right[0]);
                left[0] = u.wrapping_add(v);
                right[0] = u.wrapping_add(TWO_P).wrapping_sub(v);
                for (((x, y), &w), &w_shoup) in left[1..]
                    .iter_mut()
                    .zip(&mut right[1..])
                    .zip(&stages[stage][1..])
                    .zip(&shoup[stage][1..])
                {
                    let u = below_2p(*x);
                    let v = shoup_mul_lazy(*y, w, w_shoup);
                    *x = u.wrapping_add(v);
                    *y = u.wrapping_add(TWO_P).wrapping_sub(v);
                }
            }
        }
    }
    #[inline(always)]
    const fn canon_4p(mut x: u64) -> Fp {
        if x >= TWO_P { x -= TWO_P; }
        if x >= P { x -= P; }
        match Fp::from_canonical(x) {
            Some(v) => v,
            None => unreachable!(),
        }
    }
    #[inline(never)]
    pub fn crt_forward_into(a: &[Fp; DEG71], out: &mut [Fp; CRT71_LEN]) {
        let mut lo = [0u64; CRT71_LO];
        for i in 0..DEG71 {
            lo[TABLES.bitrev128[i] as usize] = a[i].value();
        }
        ntt_lazy(&mut lo, &TABLES.stages, &TABLES.stages_shoup);
        for i in 0..CRT71_LO {
            out[i] = canon_4p(lo[i]);
        }
        let mut hi = [0u64; CRT71_HI];
        let (c1, c2, c3, c4) = (
            CRT_TABLES.c_pow[1].value(),
            CRT_TABLES.c_pow[2].value(),
            CRT_TABLES.c_pow[3].value(),
            CRT_TABLES.c_pow[4].value(),
        );
        for j in 0..6 {
            let acc = (a[j].value() as u128)
                .wrapping_add(mul64_wide_lt62(a[16 + j].value(), c1))
                .wrapping_add(mul64_wide_lt62(a[32 + j].value(), c2))
                .wrapping_add(mul64_wide_lt62(a[48 + j].value(), c3))
                .wrapping_add(mul64_wide_lt62(a[64 + j].value(), c4));
            hi[TABLES.bitrev16[j] as usize] = shoup_mul_exact(
                reduce128_sbf(acc),
                CRT_TABLES.g_pow[j],
                CRT_TABLES.g_pow_shoup[j],
            );
        }
        for j in 6..CRT71_HI {
            let acc = (a[j].value() as u128)
                .wrapping_add(mul64_wide_lt62(a[16 + j].value(), c1))
                .wrapping_add(mul64_wide_lt62(a[32 + j].value(), c2))
                .wrapping_add(mul64_wide_lt62(a[48 + j].value(), c3));
            hi[TABLES.bitrev16[j] as usize] = shoup_mul_exact(
                reduce128_sbf(acc),
                CRT_TABLES.g_pow[j],
                CRT_TABLES.g_pow_shoup[j],
            );
        }
        ntt_lazy(&mut hi, &TABLES.stages, &TABLES.stages_shoup);
        for i in 0..CRT71_HI {
            out[CRT71_LO + i] = canon_4p(hi[i]);
        }
    }
    #[inline(never)]
    pub fn crt_reduce_into(v: &[Fp; CRT71_LEN], out: &mut [Fp; DEG71]) {
        let mut r1 = [0u64; CRT71_LO];
        for i in 0..CRT71_LO {
            r1[TABLES.bitrev128[i] as usize] = v[i].value();
        }
        ntt_lazy(&mut r1, &TABLES.inv_stages, &TABLES.inv_stages_shoup);
        for slot in &mut r1 {
            *slot = shoup_mul_exact(*slot, CRT_TABLES.inv_lo, CRT_TABLES.inv_lo_shoup);
        }
        let mut u_raw = [0u64; CRT71_HI];
        for i in 0..CRT71_HI {
            u_raw[TABLES.bitrev16[i] as usize] = v[CRT71_LO + i].value();
        }
        ntt_lazy(&mut u_raw, &TABLES.inv_stages, &TABLES.inv_stages_shoup);
        let mut t = [Fp::ZERO; CRT71_HI];
        for j in 0..CRT71_HI {
            let mut s = r1[j] as u128;
            for k in 1..8 {
                s = s.wrapping_add(mul64_wide_lt62(
                    CRT_TABLES.c_pow[k].value(),
                    r1[CRT71_HI * k + j],
                ));
            }
            let lhs = Fp::from_canonical(shoup_mul_exact(
                u_raw[j],
                CRT_TABLES.g_inv_pow[j],
                CRT_TABLES.g_inv_pow_shoup[j],
            ))
            .unwrap();
            let rhs = Fp::from_canonical(shoup_mul_exact(
                reduce128_sbf(s),
                CRT_TABLES.inv_c8m1,
                CRT_TABLES.inv_c8m1_shoup,
            ))
            .unwrap();
            t[j] = fp_sub_sbf(lhs, rhs);
        }
        let mut h = [Fp::ZERO; IDX71];
        for i in 0..IDX71 {
            h[i] = Fp::from_canonical(r1[i]).unwrap();
        }
        for k in IDX71..CRT71_LO {
            h[k - IDX71] = fp_add_sbf(h[k - IDX71], Fp::from_canonical(r1[k]).unwrap());
        }
        for j in 0..CRT71_HI {
            let x = t[j];
            h[j] = fp_sub_sbf(h[j], x);
            let hi_idx = CRT71_LO + j - IDX71;
            let dst = if hi_idx >= IDX71 { hi_idx - IDX71 } else { hi_idx };
            h[dst] = fp_add_sbf(h[dst], x);
        }
        let top = h[DEG71];
        for i in 0..DEG71 {
            out[i] = fp_sub_sbf(h[i], top);
        }
    }
}

#[cfg(target_os = "solana")]
pub use sbf_crt::{crt_forward_into, crt_reduce_into};

/// Zero-alloc multiplication of two power-basis elements writing into `out` using caller's NTT scratch.
#[inline(never)]
pub fn ring_mul_into(
    lhs: &Ring71Coeff,
    rhs: &Ring71Coeff,
    a_ntt: &mut [Fp; NTT71_LEN],
    b_ntt: &mut [Fp; NTT71_LEN],
    out: &mut Ring71Coeff,
) {
    crt_forward_into(&lhs.0, a_ntt);
    crt_forward_into(&rhs.0, b_ntt);
    for s in 0..NTT71_LEN {
        a_ntt[s] *= b_ntt[s];
    }
    crt_reduce_into(a_ntt, &mut out.0);
}

/// Zero-alloc multiplication `lhs * rhs_ntt` where `rhs_ntt` is already in NTT domain.
#[inline(never)]
pub fn ring_mul_ntt_into(
    lhs: &Ring71Coeff,
    rhs_ntt: &[Fp; NTT71_LEN],
    tmp_ntt: &mut [Fp; NTT71_LEN],
    out: &mut Ring71Coeff,
) {
    crt_forward_into(&lhs.0, tmp_ntt);
    for s in 0..NTT71_LEN {
        tmp_ntt[s] *= rhs_ntt[s];
    }
    crt_reduce_into(tmp_ntt, &mut out.0);
}

/// SBF-stack-safe in-place and sparse-challenge operations on `dsig_lattice_pcs::ring71::Ring71Coeff`.
pub trait Ring71CoeffSbfExt: Sized {
    fn add_assign(&mut self, rhs: &Self);
    fn sub_into(&self, rhs: &Self, out: &mut Self);
    fn neg_into(&self, out: &mut Self);
    fn add_scaled_assign(&mut self, rhs: &Self, s: Fp);
    fn scale_fp(&self, s: Fp) -> Self;
    fn mul_short_chal_into(&self, chal: &Self, out: &mut Self) -> bool;
    #[cfg(feature = "alloc")]
    fn mul_short_chal(&self, chal: &Self) -> Self;
    fn add_mul_short_chal_assign(acc: &mut Self, lhs: &Self, chal: &Self);
    fn write_wire_bytes(&self, out: &mut [u8; RING71_WIRE_BYTES]);
    fn from_wire_bytes_into(bytes: &[u8; RING71_WIRE_BYTES], out: &mut Self) -> bool;
    fn coeff_dual_into(w: &[Fp; DEG71], out: &mut Self);
    #[cfg(feature = "alloc")]
    fn to_ntt_box(&self) -> Box<Ring71Ntt>;
}

const INV71: Fp = Fp::new(71).inverse();

impl Ring71CoeffSbfExt for Ring71Coeff {
    fn add_assign(&mut self, rhs: &Self) {
        for i in 0..DEG71 {
            self.0[i] += rhs.0[i];
        }
    }

    fn sub_into(&self, rhs: &Self, out: &mut Self) {
        for i in 0..DEG71 {
            out.0[i] = self.0[i] - rhs.0[i];
        }
    }

    fn neg_into(&self, out: &mut Self) {
        for i in 0..DEG71 {
            out.0[i] = -self.0[i];
        }
    }

    fn add_scaled_assign(&mut self, rhs: &Self, s: Fp) {
        for i in 0..DEG71 {
            self.0[i] += fp_mul_sbf(rhs.0[i], s);
        }
    }

    #[inline(never)]
    fn scale_fp(&self, s: Fp) -> Self {
        let mut out = [Fp::ZERO; DEG71];
        for i in 0..DEG71 {
            out[i] = fp_mul_sbf(self.0[i], s);
        }
        Self(out)
    }

    #[inline(never)]
    fn mul_short_chal_into(&self, chal: &Self, out: &mut Self) -> bool {
        let mut h = [Fp::ZERO; 2 * DEG71 - 1];
        for (j, &coefficient) in chal.0.iter().enumerate() {
            let window = &mut h[j..j + DEG71];
            match centered_fp(coefficient) {
                0 => continue,
                1 => {
                    for (d, &v) in window.iter_mut().zip(&self.0) {
                        *d += v;
                    }
                }
                -1 => {
                    for (d, &v) in window.iter_mut().zip(&self.0) {
                        *d -= v;
                    }
                }
                2 => {
                    for (d, &v) in window.iter_mut().zip(&self.0) {
                        *d += v + v;
                    }
                }
                -2 => {
                    for (d, &v) in window.iter_mut().zip(&self.0) {
                        *d -= v + v;
                    }
                }
                _ => return false,
            }
        }
        let (low, high) = h.split_at_mut(IDX71);
        for (d, &v) in low.iter_mut().zip(high.iter()) {
            *d += v;
        }
        let top = low[DEG71];
        for i in 0..DEG71 {
            out.0[i] = low[i] - top;
        }
        true
    }

    #[cfg(feature = "alloc")]
    #[inline(never)]
    fn mul_short_chal(&self, chal: &Self) -> Self {
        let mut out = Self::ZERO;
        if self.mul_short_chal_into(chal, &mut out) {
            out
        } else {
            self.mul(chal)
        }
    }

    #[inline(never)]
    fn add_mul_short_chal_assign(acc: &mut Self, lhs: &Self, chal: &Self) {
        let mut h = [Fp::ZERO; 2 * DEG71 - 1];
        for (j, &coefficient) in chal.0.iter().enumerate() {
            let window = &mut h[j..j + DEG71];
            match centered_fp(coefficient) {
                0 => continue,
                1 => {
                    for (d, &v) in window.iter_mut().zip(&lhs.0) {
                        *d = fp_add_sbf(*d, v);
                    }
                }
                -1 => {
                    for (d, &v) in window.iter_mut().zip(&lhs.0) {
                        *d = fp_sub_sbf(*d, v);
                    }
                }
                2 => {
                    for (d, &v) in window.iter_mut().zip(&lhs.0) {
                        *d = fp_add_sbf(*d, fp_add_sbf(v, v));
                    }
                }
                -2 => {
                    for (d, &v) in window.iter_mut().zip(&lhs.0) {
                        *d = fp_sub_sbf(*d, fp_add_sbf(v, v));
                    }
                }
                _ => unreachable!("challenge must lie in C_(28,9)"),
            }
        }
        let (low, high) = h.split_at_mut(IDX71);
        for (d, &v) in low.iter_mut().zip(high.iter()) {
            *d = fp_add_sbf(*d, v);
        }
        let top = low[DEG71];
        for i in 0..DEG71 {
            acc.0[i] = fp_add_sbf(acc.0[i], fp_sub_sbf(low[i], top));
        }
    }

    #[inline(never)]
    fn write_wire_bytes(&self, out: &mut [u8; RING71_WIRE_BYTES]) {
        *out = self.to_wire_bytes();
    }

    #[inline(never)]
    fn from_wire_bytes_into(bytes: &[u8; RING71_WIRE_BYTES], out: &mut Self) -> bool {
        #[cfg(not(target_os = "solana"))]
        {
            if let Some(v) = Self::from_wire_bytes(bytes) {
                *out = v;
                return true;
            }
            return false;
        }
        #[cfg(target_os = "solana")]
        {
            if bytes[RING71_WIRE_BYTES - 1] >> 6 != 0 {
                return false;
            }
            let mut chunks = bytes.chunks_exact(8);
            let mut word = 0u64;
            let mut bits = 0u32;
            for slot in &mut out.0 {
                let v = if bits >= 61 {
                    bits -= 61;
                    let v = word;
                    word >>= 61;
                    v
                } else {
                    let next = if let Some(chunk) = chunks.next() {
                        u64::from_le_bytes(chunk.try_into().unwrap())
                    } else {
                        let mut tail = [0u8; 8];
                        tail[..chunks.remainder().len()].copy_from_slice(chunks.remainder());
                        u64::from_le_bytes(tail)
                    };
                    let v = word | (next << bits);
                    word = next >> (61 - bits);
                    bits += 3;
                    v
                };
                let Some(fp) = Fp::from_canonical(v & ((1u64 << 61) - 1)) else {
                    return false;
                };
                *slot = fp;
            }
            true
        }
    }

    #[inline(never)]
    fn coeff_dual_into(w: &[Fp; DEG71], out: &mut Self) {
        let mut lift = [Fp::ZERO; IDX71];
        let mut total = 0u128;
        for (i, &wi) in w.iter().enumerate() {
            lift[(IDX71 - i) % IDX71] += wi;
            total += wi.value() as u128;
        }
        lift[1] -= Fp::from_canonical(reduce128_sbf(total)).unwrap();
        let top = lift[DEG71].value();
        for k in 0..DEG71 {
            let d = lift[k].value().wrapping_add(P).wrapping_sub(top);
            let d_red = if d >= P { d.wrapping_sub(P) } else { d };
            out.0[k] = fp_mul_sbf(Fp::from_canonical(d_red).unwrap(), INV71);
        }
    }

    #[cfg(feature = "alloc")]
    #[inline(never)]
    fn to_ntt_box(&self) -> Box<Ring71Ntt> {
        let mut out = Box::new(Ring71Ntt::ZERO);
        crt_forward_into(&self.0, &mut out.0);
        out
    }
}

/// SBF-oriented accumulator helpers on `dsig_lattice_pcs::ring71::Ring71Acc`.
pub trait Ring71AccSbfExt {
    fn add_mul_assign(&mut self, a: &Ring71Ntt, b: &Ring71Ntt);
    fn add_mul_words(&mut self, a: &[Fp; NTT71_LEN], b: &[Fp; NTT71_LEN]);
}

impl Ring71AccSbfExt for Ring71Acc {
    fn add_mul_assign(&mut self, a: &Ring71Ntt, b: &Ring71Ntt) {
        self.add_mul_words(&a.0, &b.0);
    }

    fn add_mul_words(&mut self, a: &[Fp; NTT71_LEN], b: &[Fp; NTT71_LEN]) {
        for i in 0..NTT71_LEN {
            self.0[i] += a[i] * b[i];
        }
    }
}

/// Sample uniformly from `C_{28, 9}` into `out` using `dreggference_wire::keccak::Transcript`.
#[inline(never)]
pub fn sample_chal71_28_9_into(
    tr: &mut Transcript,
    domain: &[u8],
    label: &[u8],
    out: &mut Ring71Coeff,
) {
    tr.absorb(domain, label);
    let mut coeffs = [0i8; DEG71];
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
    for i in 0..DEG71 {
        out.0[i] = fp_from_signed(coeffs[i] as i64);
    }
}

pub fn sample_chal71_28_9(tr: &mut Transcript, domain: &[u8], label: &[u8]) -> Ring71Coeff {
    let mut out = Ring71Coeff::ZERO;
    sample_chal71_28_9_into(tr, domain, label, &mut out);
    out
}

/// Sample a uniform `Ring71` element into `out`.
#[inline(never)]
pub fn sample_uniform71_into(tr: &mut Transcript, label: &[u8], out: &mut Ring71Coeff) {
    tr.absorb(b"ring71/uniform", label);
    for slot in &mut out.0 {
        *slot = tr.challenge_fp();
    }
}

pub fn sample_uniform71(tr: &mut Transcript, label: &[u8]) -> Ring71Coeff {
    let mut out = Ring71Coeff::ZERO;
    sample_uniform71_into(tr, label, &mut out);
    out
}

/// Sample a degree-2 batching element `g[0] + g[1] X + g[2] X^2`.
pub fn sample_deg2_71(tr: &mut Transcript, domain: &[u8], label: &[u8]) -> [Fp; 3] {
    tr.absorb(domain, label);
    [tr.challenge_fp(), tr.challenge_fp(), tr.challenge_fp()]
}

#[inline(never)]
pub fn add_mul_deg2_into(dst: &mut Ring71Coeff, c: &Ring71Coeff, g: &[Fp; 3]) {
    let mut acc = [0u128; DEG71];
    add_mul_deg2_acc(&mut acc, c, g);
    for k in 0..DEG71 {
        dst.0[k] += Fp::from_canonical(reduce128_sbf(acc[k])).unwrap();
    }
}
