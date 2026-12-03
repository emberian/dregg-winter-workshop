// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Re-exports `Fp` and `Ext5` from `dsig-field` and `Q5` from `hfhss-wire`, adding SBF-oriented
//! `S_3 ⊂ Ext5` Karatsuba helpers (`mul_s3`, `mul_s3_s3`) and `from_signed`/`centered` extensions.

pub use dsig_field::ext5::{Ext5, EXT_BYTES};
pub use dsig_field::fp::{reduce122, reduce128, Fp, P, TWO_ADICITY};
pub use hfhss_wire::fp61::Q5;

pub const TWO_P: u64 = P << 1;
pub const HALF_P: u64 = (P - 1) / 2;

/// Out-of-line wrapping `reduce128` on Solana SBF (eliminates `overflow-checks = true` branches
/// in hot SBF inner loops while delegating to `dsig_field::fp::reduce128` on host/WASM).
#[cfg(target_os = "solana")]
#[inline(always)]
const fn reduce_lt_2p2_wrapping(x: u128) -> u64 {
    const MASK54: u64 = (1u64 << 54) - 1;
    let lo = x as u64;
    let c0 = lo & MASK54;
    let c1 = (lo >> 54) & 0x7f;
    let u = (x >> 61) as u64;
    let s = u.wrapping_add(c1);
    let t1 = s.wrapping_add(s >> 7);
    let t2 = t1.wrapping_add(t1 >> 14);
    let t3 = t2.wrapping_add(t2 >> 28);
    let q_sub = t3.wrapping_add(t3 >> 56) >> 7;
    let q = u.wrapping_add(q_sub);
    let r = s.wrapping_add(q_sub).wrapping_sub(q_sub << 7);
    let z = (r << 54)
        .wrapping_add(c0)
        .wrapping_add(TWO_P)
        .wrapping_sub(q);
    let z1 = if z >= TWO_P { z.wrapping_sub(TWO_P) } else { z };
    if z1 >= P { z1.wrapping_sub(P) } else { z1 }
}

#[cfg(target_os = "solana")]
#[inline(never)]
pub const fn reduce128_sbf(x: u128) -> u64 {
    const MASK61: u128 = (1u128 << 61) - 1;
    let h = x >> 61;
    reduce_lt_2p2_wrapping((x & MASK61).wrapping_add(h << 54).wrapping_sub(h))
}

#[cfg(not(target_os = "solana"))]
#[inline(always)]
pub const fn reduce128_sbf(x: u128) -> u64 {
    reduce128(x)
}

/// Exact `64 x 64 -> 128` multiplication for `a, b < 2^62` using only 4 native 64-bit muls
/// (avoids `__multi3` software calls on Solana SBF).
#[inline(always)]
pub const fn mul64_wide_lt62(a: u64, b: u64) -> u128 {
    let al = a & 0xFFFF_FFFF;
    let ah = a >> 32;
    let bl = b & 0xFFFF_FFFF;
    let bh = b >> 32;
    let ll = al.wrapping_mul(bl);
    let lh = al.wrapping_mul(bh);
    let hl = ah.wrapping_mul(bl);
    let hh = ah.wrapping_mul(bh);
    let mid = lh.wrapping_add(hl).wrapping_add(ll >> 32);
    let lo = (ll & 0xFFFF_FFFF) | (mid << 32);
    let hi = hh.wrapping_add(mid >> 32);
    ((hi as u128) << 64) | (lo as u128)
}

/// Exact high 64 bits of `a * b` for arbitrary `u64` inputs (4 native 64-bit muls).
#[inline(always)]
pub const fn mul64_hi(a: u64, b: u64) -> u64 {
    let al = a & 0xFFFF_FFFF;
    let ah = a >> 32;
    let bl = b & 0xFFFF_FFFF;
    let bh = b >> 32;
    let ll = al.wrapping_mul(bl);
    let lh = al.wrapping_mul(bh);
    let hl = ah.wrapping_mul(bl);
    let hh = ah.wrapping_mul(bh);
    let (m1, c1) = lh.overflowing_add(hl);
    let (m2, c2) = m1.overflowing_add(ll >> 32);
    hh.wrapping_add(m2 >> 32)
        .wrapping_add(((c1 as u64).wrapping_add(c2 as u64)) << 32)
}

/// SBF-optimal `Fp61` multiplication using `mul64_wide_lt62` + wrapping reduction on SBF.
#[cfg(target_os = "solana")]
#[inline(never)]
pub const fn fp_mul_raw(a: u64, b: u64) -> u64 {
    reduce_lt_2p2_wrapping(mul64_wide_lt62(a, b))
}

#[cfg(not(target_os = "solana"))]
#[inline(always)]
pub const fn fp_mul_raw(a: u64, b: u64) -> u64 {
    reduce122(mul64_wide_lt62(a, b))
}

/// SBF-optimal `Fp` multiplication (zero `__multi3` software calls on Solana SBF).
#[inline(always)]
pub const fn fp_mul_sbf(a: Fp, b: Fp) -> Fp {
    match Fp::from_canonical(fp_mul_raw(a.value(), b.value())) {
        Some(v) => v,
        None => unreachable!(),
    }
}

/// Wrapping `Fp` addition (zero `overflow-checks` panic branches in hot SBF loops).
#[inline(always)]
pub const fn fp_add_sbf(a: Fp, b: Fp) -> Fp {
    let s = a.value().wrapping_add(b.value());
    let r = if s >= P { s.wrapping_sub(P) } else { s };
    match Fp::from_canonical(r) {
        Some(v) => v,
        None => unreachable!(),
    }
}

/// Wrapping `Fp` subtraction (zero `overflow-checks` panic branches in hot SBF loops).
#[inline(always)]
pub const fn fp_sub_sbf(a: Fp, b: Fp) -> Fp {
    let av = a.value();
    let bv = b.value();
    let r = if av >= bv {
        av.wrapping_sub(bv)
    } else {
        av.wrapping_add(P).wrapping_sub(bv)
    };
    match Fp::from_canonical(r) {
        Some(v) => v,
        None => unreachable!(),
    }
}

#[inline(always)]
pub const fn reduce_lt_2p2(x: u128) -> u64 {
    reduce122(x)
}

/// Extension constants & signed helpers on `dsig_field::Fp`.
pub trait FpWireExt: Sized {
    const INV_2: Self;
    const INV_6: Self;
    fn from_signed(x: i64) -> Self;
    fn centered(self) -> i64;
}

impl FpWireExt for Fp {
    const INV_2: Self = Fp::new((P + 1) / 2);
    const INV_6: Self = Fp::new(6).inverse();

    #[inline(always)]
    fn from_signed(x: i64) -> Self {
        dsig_lattice_pcs::ring71::fp_from_signed(x)
    }

    #[inline(always)]
    fn centered(self) -> i64 {
        dsig_lattice_pcs::ring71::centered_fp(self)
    }
}

/// Extension helpers on `dsig_field::Ext5` for SBF Karatsuba (`mul_ref`, `mul_s3`, `mul_s3_s3`) and slice decoding.
pub trait Ext5WireExt: Sized {
    const BYTES: usize = EXT_BYTES;
    fn from_s3(c: [Fp; 3]) -> Self;
    fn mul_base_sbf(self, s: Fp) -> Self;
    fn mul_ref(&self, rhs: &Self) -> Self;
    fn mul_s3(&self, b: &[Fp; 3]) -> Self;
    fn mul_s3_s3(a: &[Fp; 3], b: &[Fp; 3]) -> Self;
    fn from_canonical_bytes(bytes: &[u8]) -> Option<Self>;
}

impl Ext5WireExt for Ext5 {
    #[inline(always)]
    fn from_s3(c: [Fp; 3]) -> Self {
        Self([c[0], c[1], c[2], Fp::ZERO, Fp::ZERO])
    }

    #[inline(always)]
    fn mul_base_sbf(self, s: Fp) -> Self {
        Self([
            fp_mul_sbf(self.0[0], s),
            fp_mul_sbf(self.0[1], s),
            fp_mul_sbf(self.0[2], s),
            fp_mul_sbf(self.0[3], s),
            fp_mul_sbf(self.0[4], s),
        ])
    }

    /// Zero-spill 15-product Karatsuba `Ext5` multiplication using `mul64_wide_lt62` (zero `__multi3` on SBF).
    #[inline(never)]
    fn mul_ref(&self, rhs: &Self) -> Self {
        #[cfg(not(target_os = "solana"))]
        {
            return *self * *rhs;
        }
        #[cfg(target_os = "solana")]
        {
            let a0 = self.0[0].value();
            let a1 = self.0[1].value();
            let a2 = self.0[2].value();
            let a3 = self.0[3].value();
            let a4 = self.0[4].value();
            let b0 = rhs.0[0].value();
            let b1 = rhs.0[1].value();
            let b2 = rhs.0[2].value();
            let b3 = rhs.0[3].value();
            let b4 = rhs.0[4].value();
            let xs: [u64; 15] = [
                a0,
                a1,
                a2,
                a3,
                a4,
                a0.wrapping_add(a1),
                a0.wrapping_add(a2),
                a0.wrapping_add(a3),
                a0.wrapping_add(a4),
                a1.wrapping_add(a2),
                a1.wrapping_add(a3),
                a1.wrapping_add(a4),
                a2.wrapping_add(a3),
                a2.wrapping_add(a4),
                a3.wrapping_add(a4),
            ];
            let ys: [u64; 15] = [
                b0,
                b1,
                b2,
                b3,
                b4,
                b0.wrapping_add(b1),
                b0.wrapping_add(b2),
                b0.wrapping_add(b3),
                b0.wrapping_add(b4),
                b1.wrapping_add(b2),
                b1.wrapping_add(b3),
                b1.wrapping_add(b4),
                b2.wrapping_add(b3),
                b2.wrapping_add(b4),
                b3.wrapping_add(b4),
            ];
            let mut p = [0u128; 15];
            for i in 0..15 {
                p[i] = mul64_wide_lt62(xs[i], ys[i]);
            }
            let (d0, d1, d2, d3, d4) = (p[0], p[1], p[2], p[3], p[4]);
            let k01 = p[5].wrapping_sub(d0).wrapping_sub(d1);
            let k02 = p[6].wrapping_sub(d0).wrapping_sub(d2);
            let k03 = p[7].wrapping_sub(d0).wrapping_sub(d3);
            let k04 = p[8].wrapping_sub(d0).wrapping_sub(d4);
            let k12 = p[9].wrapping_sub(d1).wrapping_sub(d2);
            let k13 = p[10].wrapping_sub(d1).wrapping_sub(d3);
            let k14 = p[11].wrapping_sub(d1).wrapping_sub(d4);
            let k23 = p[12].wrapping_sub(d2).wrapping_sub(d3);
            let k24 = p[13].wrapping_sub(d2).wrapping_sub(d4);
            let k34 = p[14].wrapping_sub(d3).wrapping_sub(d4);
            let c0 = d0;
            let c1 = k01;
            let c2 = k02.wrapping_add(d1);
            let c3 = k03.wrapping_add(k12);
            let c4 = k04.wrapping_add(k13).wrapping_add(d2);
            let c5 = k14.wrapping_add(k23);
            let c6 = k24.wrapping_add(d3);
            let c7 = k34;
            let c8 = d4;
            Self([
                Fp::from_canonical(reduce128_sbf(c0.wrapping_add(c5 << 2).wrapping_add(c5)))
                    .unwrap(),
                Fp::from_canonical(reduce128_sbf(
                    c1.wrapping_add(c5).wrapping_add(c6 << 2).wrapping_add(c6),
                ))
                .unwrap(),
                Fp::from_canonical(reduce128_sbf(
                    c2.wrapping_add(c6).wrapping_add(c7 << 2).wrapping_add(c7),
                ))
                .unwrap(),
                Fp::from_canonical(reduce128_sbf(
                    c3.wrapping_add(c7).wrapping_add(c8 << 2).wrapping_add(c8),
                ))
                .unwrap(),
                Fp::from_canonical(reduce128_sbf(c4.wrapping_add(c8))).unwrap(),
            ])
        }
    }

    /// Exact multiplication of two degree-2 `Ext5` elements `(a0 + a1 X + a2 X^2) * (b0 + b1 X + b2 X^2)`
    /// via 6-product Karatsuba (no `X^5` reduction needed).
    #[inline(never)]
    fn mul_s3_s3(a: &[Fp; 3], b: &[Fp; 3]) -> Self {
        let a0 = a[0].value();
        let a1 = a[1].value();
        let a2 = a[2].value();
        let b0 = b[0].value();
        let b1 = b[1].value();
        let b2 = b[2].value();
        let xs: [u64; 6] = [
            a0,
            a1,
            a2,
            a0.wrapping_add(a1),
            a0.wrapping_add(a2),
            a1.wrapping_add(a2),
        ];
        let ys: [u64; 6] = [
            b0,
            b1,
            b2,
            b0.wrapping_add(b1),
            b0.wrapping_add(b2),
            b1.wrapping_add(b2),
        ];
        let mut p = [0u128; 6];
        for i in 0..6 {
            p[i] = mul64_wide_lt62(xs[i], ys[i]);
        }
        let d0 = p[0];
        let d1 = p[1];
        let d2 = p[2];
        let k01 = p[3].wrapping_sub(d0).wrapping_sub(d1);
        let k02 = p[4].wrapping_sub(d0).wrapping_sub(d2);
        let k12 = p[5].wrapping_sub(d1).wrapping_sub(d2);
        Self([
            Fp::from_canonical(reduce128_sbf(d0)).unwrap(),
            Fp::from_canonical(reduce128_sbf(k01)).unwrap(),
            Fp::from_canonical(reduce128_sbf(k02.wrapping_add(d1))).unwrap(),
            Fp::from_canonical(reduce128_sbf(k12)).unwrap(),
            Fp::from_canonical(reduce128_sbf(d2)).unwrap(),
        ])
    }

    /// Exact multiplication of a full `Ext5` element by a degree-2 challenge `b = b0 + b1 X + b2 X^2`
    /// in 11 products + 5 `reduce128` calls.
    #[inline(never)]
    fn mul_s3(&self, b: &[Fp; 3]) -> Self {
        let a0 = self.0[0].value();
        let a1 = self.0[1].value();
        let a2 = self.0[2].value();
        let a3 = self.0[3].value();
        let a4 = self.0[4].value();
        let b0 = b[0].value();
        let b1 = b[1].value();
        let b2 = b[2].value();
        let xs: [u64; 11] = [
            a0,
            a1,
            a2,
            a0.wrapping_add(a1),
            a0.wrapping_add(a2),
            a1.wrapping_add(a2),
            a3,
            a4,
            a4,
            a3,
            a3.wrapping_add(a4),
        ];
        let ys: [u64; 11] = [
            b0,
            b1,
            b2,
            b0.wrapping_add(b1),
            b0.wrapping_add(b2),
            b1.wrapping_add(b2),
            b0,
            b1,
            b2,
            b2,
            b0.wrapping_add(b1),
        ];
        let mut p = [0u128; 11];
        for i in 0..11 {
            p[i] = mul64_wide_lt62(xs[i], ys[i]);
        }
        let d0 = p[0];
        let d1 = p[1];
        let d2 = p[2];
        let l0 = d0;
        let l1 = p[3].wrapping_sub(d0).wrapping_sub(d1);
        let l2 = p[4].wrapping_sub(d0).wrapping_sub(d2).wrapping_add(d1);
        let l3 = p[5].wrapping_sub(d1).wrapping_sub(d2);
        let l4 = d2;
        let h0 = p[6];
        let h1 = p[10].wrapping_sub(p[6]).wrapping_sub(p[7]);
        let h2 = p[9].wrapping_add(p[7]);
        let h3 = p[8];
        Self([
            Fp::from_canonical(reduce128_sbf(l0.wrapping_add(h2 << 2).wrapping_add(h2))).unwrap(),
            Fp::from_canonical(reduce128_sbf(
                l1.wrapping_add(h2).wrapping_add(h3 << 2).wrapping_add(h3),
            ))
            .unwrap(),
            Fp::from_canonical(reduce128_sbf(l2.wrapping_add(h3))).unwrap(),
            Fp::from_canonical(reduce128_sbf(l3.wrapping_add(h0))).unwrap(),
            Fp::from_canonical(reduce128_sbf(l4.wrapping_add(h1))).unwrap(),
        ])
    }

    #[inline]
    fn from_canonical_bytes(bytes: &[u8]) -> Option<Self> {
        hfhss_wire::fp61::ext5_from_canonical_bytes(bytes)
    }
}
