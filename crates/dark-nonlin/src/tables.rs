//! Public 4096-entry Chebyshev-centered piecewise-linear Taylor tables `(a_0, a_1)`
//! over `Fp61` (`OUT_SCALE_BITS = 40`) for `SiLU` and `rsqrt` (`RMSNorm`).
//! Achieves `< 1e-5` max abs error on `SiLU([-15.9, 15.9])` and `< 3.5e-5` on `rsqrt([0.22, 8.18])`.

use crate::field61::{fp61_from_i64, P61};
use crate::turboshake::turboshake128;

pub const K_BUCKETS: usize = 4096;
pub const BUCKET_BITS: usize = 12;
pub const FRAC_BITS: usize = 20;
pub const OUT_SCALE_BITS: u32 = 40;

#[derive(Clone, Debug)]
pub struct SplineTable4096 {
    pub x_min: f64,
    pub width: f64,
    pub a0: [u64; K_BUCKETS],
    pub a1: [u64; K_BUCKETS],
}

impl SplineTable4096 {
    /// 4096-entry `SiLU(x) = x / (1 + e^{-x})` table on `[-16.0, +16.0)` (`h = 1/128`).
    pub fn silu() -> Self {
        let x_min = -16.0f64;
        let width = 32.0f64;
        let h = width / (K_BUCKETS as f64);
        let tick = h / ((1u64 << FRAC_BITS) as f64);
        let scale = (1u64 << OUT_SCALE_BITS) as f64;
        let mut a0 = [0u64; K_BUCKETS];
        let mut a1 = [0u64; K_BUCKETS];
        for b in 0..K_BUCKETS {
            let x = x_min + (b as f64) * h;
            let sig = 1.0 / (1.0 + (-x).exp());
            let f = x * sig;
            let df = sig * (1.0 + x * (1.0 - sig));
            let ddf = sig * (1.0 - sig) * (2.0 + x * (1.0 - 2.0 * sig));
            // Chebyshev shift +0.25 * f''(x_b) * h^2 halves sup-norm error on [-h, +h] (both borrow & non-borrow).
            let c0 = ((f + 0.25 * ddf * h * h) * scale).round() as i64;
            let c1 = (df * tick * scale).round() as i64;
            a0[b] = fp61_from_i64(c0);
            a1[b] = fp61_from_i64(c1);
        }
        Self { x_min, width, a0, a1 }
    }

    /// 4096-entry `rsqrt(v) = v^{-1/2}` table on `[0.20, 8.20)` (`h = 1/512`) for `RMSNorm`.
    pub fn rsqrt() -> Self {
        Self::rsqrt_range(0.20, 8.0)
    }

    /// 4096-entry `rsqrt(v) = v^{-1/2}` table on `[x_min, x_min + width)` (`x_min > 0`).
    pub fn rsqrt_range(x_min: f64, width: f64) -> Self {
        assert!(x_min > 0.0 && width > 0.0);
        let h = width / (K_BUCKETS as f64);
        let tick = h / ((1u64 << FRAC_BITS) as f64);
        let scale = (1u64 << OUT_SCALE_BITS) as f64;
        let mut a0 = [0u64; K_BUCKETS];
        let mut a1 = [0u64; K_BUCKETS];
        for b in 0..K_BUCKETS {
            let v = (x_min + (b as f64) * h).max(x_min + 0.25 * h);
            let inv_sqrt = 1.0 / v.sqrt();
            let df = -0.5 * inv_sqrt / v;
            let ddf = 0.75 * inv_sqrt / (v * v);
            let c0 = ((inv_sqrt + 0.25 * ddf * h * h) * scale).round() as i64;
            let c1 = (df * tick * scale).round() as i64;
            a0[b] = fp61_from_i64(c0);
            a1[b] = fp61_from_i64(c1);
        }
        Self { x_min, width, a0, a1 }
    }

    /// Encode real value into `Z_{2^32}` with 1-bucket guard margin `[x_min + h, x_min + 4095*h]`.
    #[inline]
    pub fn encode_ring_u32(&self, x: f64) -> u32 {
        let h = self.width / (K_BUCKETS as f64);
        let clamped = x.clamp(self.x_min + h, self.x_min + (K_BUCKETS - 1) as f64 * h);
        let norm = (clamped - self.x_min) / self.width;
        (norm * ((1u64 << 32) as f64)).round() as u32
    }

    /// Decode `Fp61` signed fixed-point share sum (`OUT_SCALE_BITS = 40`) to `f64`.
    #[inline]
    pub fn decode_fp61_f64(y_mod_p61: u64) -> f64 {
        let half = P61 / 2;
        let signed: i64 = if y_mod_p61 <= half { y_mod_p61 as i64 } else { -((P61 - y_mod_p61) as i64) };
        (signed as f64) / ((1u64 << OUT_SCALE_BITS) as f64)
    }
}

/// Split `x_ring` into symmetric 3-of-3 `Z_{2^32}` shares `x_0 + x_1 + x_2 == x_ring (mod 2^32)`.
pub fn share_u32_3pc(x_ring: u32, seed: &[u8], tag: u64) -> [u32; 3] {
    let mut inp = Vec::with_capacity(seed.len() + 8);
    inp.extend_from_slice(seed);
    inp.extend_from_slice(&tag.to_le_bytes());
    let mut buf = [0u8; 8];
    turboshake128(&inp, 0x1F, &mut buf);
    let x0 = u32::from_le_bytes(buf[0..4].try_into().unwrap());
    let x1 = u32::from_le_bytes(buf[4..8].try_into().unwrap());
    let x2 = x_ring.wrapping_sub(x0).wrapping_sub(x1);
    [x0, x1, x2]
}

pub const K_QUAD_BUCKETS: usize = 256;
pub const QUAD_BUCKET_BITS: usize = 8;
pub const QUAD_FRAC_BITS: usize = 14;
pub const QUAD_RING_BITS: usize = QUAD_BUCKET_BITS + QUAD_FRAC_BITS; // 22-bit ring Z_{2^22}
pub const QUAD_RING_MASK: u32 = (1u32 << QUAD_RING_BITS) - 1;
pub const QUAD_OUT_SCALE_BITS: u32 = 46;

/// 256-entry Chebyshev-$T_3$-economized degree-2 quadratic Taylor table `(c_0, c_1, c_2)` over `Fp61` (`Q46`):
/// `16x` fewer buckets & `16x` fewer `DPF` `EvalFull` leaves than `SplineTable4096`, `< 1e-5` max error on `SiLU([-8, 8))`!
#[derive(Clone, Debug)]
pub struct SplineTable256Quad {
    pub x_min: f64,
    pub width: f64,
    pub c0: [u64; K_QUAD_BUCKETS],
    pub c1: [u64; K_QUAD_BUCKETS],
    pub c2: [u64; K_QUAD_BUCKETS],
}

impl SplineTable256Quad {
    /// 256-bucket degree-2 `SiLU(x) = x / (1 + e^{-x})` table on `[-8.0, +8.0)` (`h = 1/16`, `< 8e-6` sup-norm error).
    pub fn silu() -> Self {
        Self::silu_range(-8.0, 16.0)
    }

    pub fn silu_range(x_min: f64, width: f64) -> Self {
        let h = width / (K_QUAD_BUCKETS as f64);
        let tick = h / ((1u64 << QUAD_FRAC_BITS) as f64);
        let scale = (1u64 << QUAD_OUT_SCALE_BITS) as f64;
        let mut c0 = [0u64; K_QUAD_BUCKETS];
        let mut c1 = [0u64; K_QUAD_BUCKETS];
        let mut c2 = [0u64; K_QUAD_BUCKETS];
        for b in 0..K_QUAD_BUCKETS {
            let x = x_min + (b as f64) * h;
            let sig = 1.0 / (1.0 + (-x).exp());
            let q = sig * (1.0 - sig);
            let f = x * sig;
            let df = sig + x * q;
            let ddf = q * (2.0 + x * (1.0 - 2.0 * sig));
            let dddf = q * ((1.0 - 2.0 * sig) * (3.0 + x * (1.0 - 2.0 * sig)) - 2.0 * x * q);
            // Chebyshev T_3 economization `u^3 = (3/4)u + (1/4)T_3(u)` on `[-h, +h]` cuts cubic remainder 4x!
            let df_econ = df + 0.125 * dddf * h * h;
            c0[b] = fp61_from_i64((f * scale).round() as i64);
            c1[b] = fp61_from_i64((df_econ * tick * scale).round() as i64);
            c2[b] = fp61_from_i64((0.5 * ddf * tick * tick * scale).round() as i64);
        }
        Self { x_min, width, c0, c1, c2 }
    }

    #[inline]
    pub fn encode_ring_u22(&self, x: f64) -> u32 {
        let h = self.width / (K_QUAD_BUCKETS as f64);
        let clamped = x.clamp(self.x_min + h, self.x_min + (K_QUAD_BUCKETS - 1) as f64 * h);
        let norm = (clamped - self.x_min) / self.width;
        ((norm * ((1u64 << QUAD_RING_BITS) as f64)).round() as u32) & QUAD_RING_MASK
    }

    #[inline]
    pub fn decode_fp61_f64(y_mod_p61: u64) -> f64 {
        let signed: i64 = if y_mod_p61 <= P61 / 2 { y_mod_p61 as i64 } else { -((P61 - y_mod_p61) as i64) };
        (signed as f64) / ((1u64 << QUAD_OUT_SCALE_BITS) as f64)
    }
}

pub fn share_u22_3pc(x_ring: u32, seed: &[u8], tag: u64) -> [u32; 3] {
    let sh = share_u32_3pc(x_ring & QUAD_RING_MASK, seed, tag);
    let x0 = sh[0] & QUAD_RING_MASK;
    let x1 = sh[1] & QUAD_RING_MASK;
    let x2 = x_ring.wrapping_sub(x0).wrapping_sub(x1) & QUAD_RING_MASK;
    [x0, x1, x2]
}
