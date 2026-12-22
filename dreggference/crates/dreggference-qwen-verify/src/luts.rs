// SPDX-License-Identifier: AGPL-3.0-or-later
//! The public tables of the quantised model (SiLU, sigmoid, softplus, `exp(-x)`, reciprocal square
//! root, rotary angles), computed in 62-bit fixed point.
//!
//! The tables are part of the statement: a verifier that rounds one entry differently checks a
//! different model. Floating point would tie them to the platform's `libm`, so every entry here is
//! an integer computation with an error below 2^-40, and [`PublicLuts::digest`] enters the
//! policy commitment.

use crate::ext10::{cshake256_50, Digest400};
use crate::field::bb_from_i64;
use alloc::{vec, vec::Vec};

const F: u32 = 62;
const ONE: i128 = 1 << F;

fn mul(a: i128, b: i128) -> i128 {
    (a * b + (1 << (F - 1))) >> F
}

fn div(a: i128, b: i128) -> i128 {
    (a << F) / b
}

/// `v / 2^F`, rounded to the nearest integer with ties away from zero.
fn round(v: i128) -> i64 {
    let m = (v.abs() + (1 << (F - 1))) >> F;
    (if v < 0 { -m } else { m }) as i64
}

/// `exp(x)` for `|x| <= 1`.
fn exp_small(x: i128) -> i128 {
    let (mut term, mut acc) = (ONE, ONE);
    for k in 1..=24 {
        term = mul(term, x) / k;
        acc += term;
    }
    acc
}

/// `ln((1 + z) / (1 - z)) = 2 atanh(z)` for `0 <= z <= 1/3`.
fn two_atanh(z: i128) -> i128 {
    let z2 = mul(z, z);
    let (mut pow, mut acc) = (z, z);
    let mut k = 3;
    while pow != 0 {
        pow = mul(pow, z2);
        acc += pow / k;
        k += 2;
    }
    2 * acc
}

/// `ln(1 + y)` for `0 <= y <= 1`.
fn ln_1p(y: i128) -> i128 {
    two_atanh(div(y, 2 * ONE + y))
}

/// `(cos x, sin x)` for `0 <= x <= 1`.
fn cos_sin(x: i128) -> (i128, i128) {
    let (mut c, mut s, mut term) = (ONE, 0, ONE);
    for k in 1..=24i128 {
        term = mul(term, x) / k;
        match k % 4 {
            0 => c += term,
            1 => s += term,
            2 => c -= term,
            _ => s -= term,
        }
    }
    (c, s)
}

fn isqrt(n: u64) -> u64 {
    let mut r = 0u64;
    let mut bit = 1u64 << 31;
    while bit != 0 {
        let t = r | bit;
        if t.checked_mul(t).is_some_and(|sq| sq <= n) {
            r = t;
        }
        bit >>= 1;
    }
    r
}

const SIGNED: usize = 1 << 15;
const ROPE_SEQ: usize = 16;
const ROPE_DH: usize = 256;

/// The tables as BabyBear columns, in the order the lookup arguments read them.
pub struct PublicLuts {
    pub silu_x_bb: Vec<u32>,
    pub silu_y_bb: Vec<u32>,
    pub sig_x_bb: Vec<u32>,
    pub sig_y_bb: Vec<u32>,
    pub sp_x_bb: Vec<u32>,
    pub sp_y_bb: Vec<u32>,
    pub expneg_u_bb: Vec<u32>,
    pub expneg_y_bb: Vec<u32>,
    pub rsqrt_norm_cols: [Vec<u32>; 5],
    pub rope_diag_bb: Vec<u32>,
    pub rope_cross_bb: Vec<u32>,
}

impl Default for PublicLuts {
    fn default() -> Self {
        Self::new()
    }
}

impl PublicLuts {
    pub fn new() -> Self {
        // exp(-n / 256) for n < 2^15.
        let step = exp_small(-ONE / 256);
        let mut e = Vec::with_capacity(SIGNED);
        let mut cur = ONE;
        for _ in 0..SIGNED {
            e.push(cur);
            cur = mul(cur, step);
        }

        let mut silu_x_bb = Vec::with_capacity(SIGNED);
        let mut silu_y_bb = Vec::with_capacity(SIGNED);
        let mut sig_y_bb = Vec::with_capacity(SIGNED);
        let mut sp_y_bb = Vec::with_capacity(SIGNED);
        for i in 0..SIGNED {
            let x_q8 = i as i64 - (SIGNED as i64 / 2);
            let en = e[x_q8.unsigned_abs() as usize];
            let sig = div(if x_q8 >= 0 { ONE } else { en }, ONE + en);
            silu_x_bb.push(bb_from_i64(x_q8));
            silu_y_bb.push(bb_from_i64(round(x_q8 as i128 * sig)));
            sig_y_bb.push(round(1024 * sig) as u32);
            sp_y_bb.push((x_q8.max(0) + round(256 * ln_1p(en))) as u32);
        }

        let mut rsqrt_norm_cols: [Vec<u32>; 5] =
            core::array::from_fn(|_| Vec::with_capacity(1 << 17));
        let mut push = |row: [u32; 5]| {
            for (c, v) in rsqrt_norm_cols.iter_mut().zip(row) {
                c.push(v);
            }
        };
        push([0, 1, 0, 0, 0]);
        let mut rows = 1usize;
        for ex in 0..8u32 {
            let half = if ex == 0 { 0 } else { 1 << (ex - 1) };
            for u in (if ex == 0 { 1 } else { 4096u32 })..(1 << 14) {
                // round(2^18 / sqrt(u)): the largest r with (2r - 1)^2 u <= 2^38.
                let r = isqrt((1u64 << 38) / u as u64).div_ceil(2) as u32;
                push([1 << (2 * ex), 1 << ex, half, u, r.min((1 << 18) - 1)]);
                rows += 1;
            }
        }
        for _ in rows..(1 << 17) {
            push([0, 1, 0, 0, 0]);
        }

        // Rotary frequency of pair p: 10^(-7 p / 32).
        let ln10 = 3 * two_atanh(ONE / 3) + two_atanh(ONE / 9);
        let ratio = exp_small(-(7 * ln10) / 32);
        let mut rope_diag_bb = vec![1024u32; ROPE_DH * ROPE_SEQ];
        let mut rope_cross_bb = vec![0u32; ROPE_DH * ROPE_SEQ];
        let mut freq = ONE;
        for p in 0..32 {
            let (c1, s1) = cos_sin(freq);
            let (mut c, mut s) = (ONE, 0);
            for t in 0..ROPE_SEQ {
                let (cs, sn) = (round(1024 * c), round(1024 * s));
                let at = t * ROPE_DH + p;
                rope_diag_bb[at] = bb_from_i64(cs);
                rope_diag_bb[at + 32] = bb_from_i64(cs);
                rope_cross_bb[at] = bb_from_i64(-sn);
                rope_cross_bb[at + 32] = bb_from_i64(sn);
                (c, s) = (mul(c, c1) - mul(s, s1), mul(s, c1) + mul(c, s1));
            }
            freq = mul(freq, ratio);
        }

        Self {
            sig_x_bb: silu_x_bb.clone(),
            sp_x_bb: silu_x_bb.clone(),
            silu_x_bb,
            silu_y_bb,
            sig_y_bb,
            sp_y_bb,
            expneg_u_bb: (0..SIGNED as u32).collect(),
            expneg_y_bb: e.iter().map(|&v| round(4096 * v) as u32).collect(),
            rsqrt_norm_cols,
            rope_diag_bb,
            rope_cross_bb,
        }
    }

    fn columns(&self) -> impl Iterator<Item = &Vec<u32>> {
        [
            &self.silu_x_bb,
            &self.silu_y_bb,
            &self.sig_x_bb,
            &self.sig_y_bb,
            &self.sp_x_bb,
            &self.sp_y_bb,
            &self.expneg_u_bb,
            &self.expneg_y_bb,
        ]
        .into_iter()
        .chain(self.rsqrt_norm_cols.iter())
        .chain([&self.rope_diag_bb, &self.rope_cross_bb])
    }

    /// Every table, each prefixed by its length.
    pub fn digest(&self) -> Digest400 {
        let mut buf = Vec::new();
        for c in self.columns() {
            buf.extend_from_slice(&(c.len() as u32).to_le_bytes());
            for v in c {
                buf.extend_from_slice(&v.to_le_bytes());
            }
        }
        cshake256_50(b"QW35-24L-PUBLIC-LUTS-V1", &buf)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The integer tables against the prover's `f64` definitions, entry by entry.
    #[test]
    fn tables_equal_the_provers_float_definitions() {
        let l = PublicLuts::new();
        for i in 0..SIGNED {
            let x_q8 = i as i64 - 16_384;
            let xf = x_q8 as f64 / 256.0;
            let xc = xf.clamp(-40.0, 40.0);
            let sig = 1.0 / (1.0 + (-xc).exp());
            assert_eq!(
                l.silu_y_bb[i],
                bb_from_i64((256.0 * (xf * sig)).round() as i64)
            );
            assert_eq!(l.sig_y_bb[i], (1024.0 * sig).round() as u32);
            let sp = if xf > 30.0 {
                x_q8
            } else {
                (256.0 * (1.0 + xc.exp()).ln()).round() as i64
            };
            assert_eq!(l.sp_y_bb[i], sp as u32);
            assert_eq!(
                l.expneg_y_bb[i],
                (4096.0 * (-(i as f64) / 256.0).exp()).round() as u32
            );
        }
        assert!(l.rsqrt_norm_cols.iter().all(|c| c.len() == 1 << 17));
        for (&u, &r) in l.rsqrt_norm_cols[3].iter().zip(&l.rsqrt_norm_cols[4]) {
            let want = if u == 0 {
                0
            } else {
                ((262_144.0 / (u as f64).sqrt()).round() as u32).min(262_143)
            };
            assert_eq!(r, want);
        }
        for t in 0..ROPE_SEQ {
            for p in 0..32 {
                let a = t as f64 / 10_000_000.0_f64.powf((2 * p) as f64 / 64.0);
                let (c, s) = (
                    (1024.0 * a.cos()).round() as i64,
                    (1024.0 * a.sin()).round() as i64,
                );
                assert_eq!(l.rope_diag_bb[t * 256 + p], bb_from_i64(c));
                assert_eq!(l.rope_cross_bb[t * 256 + p + 32], bb_from_i64(s));
                assert_eq!(l.rope_cross_bb[t * 256 + p], bb_from_i64(-s));
            }
        }
    }
}
