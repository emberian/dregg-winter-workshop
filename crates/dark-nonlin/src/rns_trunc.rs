//! Wrap-free probabilistic truncation over the two-plane modulus `M = p61 * m61`
//! (`p61 = 2^61 - 2^54 + 1`, `m61 = 2^61 - 1`, `M ~ 2^121.99`), with masks expanded from pair seeds
//! (`lean/Hfhss/RnsTruncation.lean`).
//!
//! A value `x` with `|x| < 2^vb` is held in both planes (`x mod p61`, `x mod m61`). Each of the three custodian
//! pairs expands, from the seed only that pair holds, a mask `r_ab` uniform on the integer interval
//! `[-2^(s-1), 2^K - 2^(s-1))` and its quotient `q_ab = floor((r_ab + 2^(s-1)) / 2^s)`, so
//! `r_ab = 2^s q_ab + rho_ab` with `rho_ab` uniform on `[-2^(s-1), 2^(s-1))` and `q_ab` uniform on `[0, 2^(K-s))`.
//! Both members of a pair run the same expansion, so they hold the same `r_ab` and `q_ab` with no message.
//!
//! The custodians open `xhat = x + r_01 + r_12 + r_20` in both planes and recover the integer by one CRT step
//! ([`crt_centered`]). With `2^vb + 3 * 2^K <= M / 2` the integer sum lies in `(-M/2, M/2)`, so the centered lift is
//! the integer itself: the opening never wraps ([`RnsTruncParams::validate`], `xhat_wrap_free`). The output is
//!
//! `y = floor((xhat + 2^(s-1)) / 2^s) - q_01 - q_12 - q_20 = floor((x + R + 2^(s-1)) / 2^s)`,  `R = sum rho_ab`,
//!
//! a public integer minus pair-known integers, so every custodian can place its part in either plane. Since
//! `R in [-3 * 2^(s-1), 3 * 2^(s-1))`, `2^s y - x in (-2^(s+1), 2^(s+1))`: the error is below 2 output units
//! (`trunc_error_bound`). The mean error is `-2^-s` output units, not 0: each `rho_ab` has mean `-1/2` and one of them
//! averages the rounding exactly (test `mean_error_is_minus_two_to_the_minus_s`).
//!
//! Privacy: a single custodian misses exactly one pair mask, uniform on an interval of length `2^K`; its view of
//! `xhat` for two inputs `x`, `x'` differs in statistical distance `|x - x'| / 2^K < 2^(vb + 1 - K)`
//! (`opening_stat_dist`). At the deployed `K = 119` and `vb <= 48` that is `<= 2^-70`.
//!
//! This module is the arithmetic: the second plane's field, the CRT, the mask expansion and the output formula. The
//! authenticated three-custodian gate (MACs in both planes, MAC-checked openings) is `Party::trunc_rns` in
//! `crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/rnsgates.rs`.

use crate::field61::{fp61_add, fp61_reduce128, fp61_sub, P61};

/// The second plane's prime `m61 = 2^61 - 1`.
pub const M61: u64 = (1u64 << 61) - 1;

/// The two-plane modulus `M = p61 * m61`.
pub const MODULUS: u128 = (P61 as u128) * (M61 as u128);

/// Deployed mask width `K`: each pair mask is uniform on an interval of `2^K` integers.
pub const MASK_BITS: u32 = 119;

#[inline(always)]
pub fn m61_add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= M61 { s - M61 } else { s }
}

#[inline(always)]
pub fn m61_sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + M61 - b }
}

#[inline(always)]
pub fn m61_neg(a: u64) -> u64 {
    if a == 0 { 0 } else { M61 - a }
}

/// `z mod m61` for any `u128`: two folds of `2^61 = 1`.
#[inline(always)]
pub fn m61_reduce128(z: u128) -> u64 {
    // z < 2^128: lo < 2^61, mid < 2^61, hi < 2^6, so the sum is below 2^63.
    let s = (z as u64 & M61) + ((z >> 61) as u64 & M61) + (z >> 122) as u64;
    let t = (s & M61) + (s >> 61);
    if t >= M61 { t - M61 } else { t }
}

#[inline(always)]
pub fn m61_mul(a: u64, b: u64) -> u64 {
    m61_reduce128((a as u128) * (b as u128))
}

pub fn m61_pow(mut b: u64, mut e: u64) -> u64 {
    let mut acc = 1u64;
    while e > 0 {
        if e & 1 == 1 {
            acc = m61_mul(acc, b);
        }
        b = m61_mul(b, b);
        e >>= 1;
    }
    acc
}

/// `v mod m61` for a signed integer.
#[inline]
pub fn m61_from_i128(v: i128) -> u64 {
    let r = m61_reduce128(v.unsigned_abs());
    if v < 0 { m61_neg(r) } else { r }
}

/// `v mod p61` for a signed integer.
#[inline]
pub fn p61_from_i128(v: i128) -> u64 {
    let r = fp61_reduce128(v.unsigned_abs());
    if v < 0 { fp61_sub(0, r) } else { r }
}

/// The residues of `v` in both planes.
#[inline]
pub fn residues(v: i128) -> (u64, u64) {
    (p61_from_i128(v), m61_from_i128(v))
}

/// `p61^-1 mod m61` (`p61 = 2 - 2^54 mod m61`).
pub fn p61_inv_mod_m61() -> u64 {
    m61_pow(P61 % M61, M61 - 2)
}

/// The integer in `[0, M)` with residues `(a, b)` (Garner): `a + p61 ((b - a) p61^-1 mod m61)`.
#[inline]
pub fn crt(a: u64, b: u64, p_inv: u64) -> u128 {
    debug_assert!(a < P61 && b < M61);
    let t = m61_mul(m61_sub(b, a % M61), p_inv);
    a as u128 + (P61 as u128) * (t as u128)
}

/// The integer in `(-M/2, M/2]` with residues `(a, b)`.
#[inline]
pub fn crt_centered(a: u64, b: u64, p_inv: u64) -> i128 {
    let u = crt(a, b, p_inv);
    if u > MODULUS / 2 { u as i128 - MODULUS as i128 } else { u as i128 }
}

/// Parameters of one truncation: shift `s`, input bound `|x| < 2^vb`, mask width `K`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RnsTruncParams {
    pub shift: u32,
    pub value_bits: u32,
    pub mask_bits: u32,
}

impl RnsTruncParams {
    /// The deployed mask width [`MASK_BITS`] for input bound `vb` and shift `s`.
    pub fn deployed(value_bits: u32, shift: u32) -> Self {
        Self { shift, value_bits, mask_bits: MASK_BITS }
    }

    /// `1 <= s < K`, `s <= vb`, and the wrap-free condition `2^vb + 3 * 2^K <= M / 2` (`xhat_wrap_free`).
    pub fn validate(&self) -> Result<(), String> {
        let (s, vb, k) = (self.shift, self.value_bits, self.mask_bits);
        if s == 0 || s >= k || k > 125 || vb > 120 {
            return Err(format!("rns_trunc: shift {s}, mask bits {k}, value bits {vb} out of range"));
        }
        let top = (1u128 << vb) + 3 * (1u128 << k);
        if top > MODULUS / 2 {
            return Err(format!("rns_trunc: 2^{vb} + 3 * 2^{k} exceeds M / 2; the opening could wrap"));
        }
        Ok(())
    }

    /// `log2` of the per-opening statistical-distance bound `2^(vb + 1 - K)` (`opening_stat_dist`).
    pub fn privacy_log2(&self) -> i32 {
        self.value_bits as i32 + 1 - self.mask_bits as i32
    }
}

/// One pair's mask: `r = 2^s q + rho`, `q in [0, 2^(K - s))`, `rho in [-2^(s-1), 2^(s-1))`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairMask {
    pub r: i128,
    pub q: i128,
}

/// Expand a pair mask from 128 uniform bits: the low `K` bits are uniform on `[0, 2^K)`, so
/// `r = (word mod 2^K) - 2^(s-1)` is exactly uniform on `[-2^(s-1), 2^K - 2^(s-1))`.
#[inline]
pub fn pair_mask(word: u128, p: &RnsTruncParams) -> PairMask {
    let k = p.mask_bits;
    let w = (word & ((1u128 << k) - 1)) as i128;
    let h = 1i128 << (p.shift - 1);
    PairMask { r: w - h, q: w >> p.shift }
}

/// Public part of the output from the opened integer: `floor((xhat + 2^(s-1)) / 2^s)`.
#[inline]
pub fn output_public(xhat: i128, shift: u32) -> i128 {
    (xhat + (1i128 << (shift - 1))) >> shift
}

/// The gate on cleartext integers, exactly as the custodians compute it: the opened value in both planes, its CRT
/// lift, and the output `floor((xhat + 2^(s-1)) / 2^s) - sum q`.
pub fn trunc_reference(x: i128, masks: &[PairMask; 3], p: &RnsTruncParams) -> i128 {
    let pinv = p61_inv_mod_m61();
    let (mut a, mut b) = residues(x);
    for m in masks {
        let (ra, rb) = residues(m.r);
        a = fp61_add(a, ra);
        b = m61_add(b, rb);
    }
    let xhat = crt_centered(a, b, pinv);
    output_public(xhat, p.shift) - masks.iter().map(|m| m.q).sum::<i128>()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn splitmix(s: &mut u64) -> u64 {
        *s = s.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = *s;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn word(s: &mut u64) -> u128 {
        ((splitmix(s) as u128) << 64) | splitmix(s) as u128
    }

    #[test]
    fn m61_reduce_matches_rem() {
        let mut s = 1;
        for _ in 0..10_000 {
            let z = word(&mut s);
            assert_eq!(m61_reduce128(z) as u128, z % M61 as u128);
        }
        for z in [0u128, M61 as u128, M61 as u128 - 1, u128::MAX, (M61 as u128) * (M61 as u128) - 1] {
            assert_eq!(m61_reduce128(z) as u128, z % M61 as u128);
        }
    }

    #[test]
    fn crt_inverts_residues_on_the_whole_centered_range() {
        let pinv = p61_inv_mod_m61();
        assert_eq!(m61_mul(P61 % M61, pinv), 1);
        let half = (MODULUS / 2) as i128;
        let mut s = 7;
        let mut cases = vec![0i128, 1, -1, half, -half + 1, half - 1, P61 as i128, -(M61 as i128)];
        for _ in 0..10_000 {
            cases.push((word(&mut s) % MODULUS) as i128 - half + 1);
        }
        for v in cases {
            let (a, b) = residues(v);
            assert_eq!(crt_centered(a, b, pinv), v, "v = {v}");
        }
    }

    #[test]
    fn deployed_parameters_are_wrap_free_and_reach_two_to_minus_seventy() {
        for vb in [8, 24, 48, 58] {
            let p = RnsTruncParams::deployed(vb, 8.min(vb));
            p.validate().unwrap();
        }
        assert_eq!(RnsTruncParams::deployed(48, 20).privacy_log2(), -70);
        // One more mask bit no longer fits under M / 2.
        assert!(RnsTruncParams { shift: 8, value_bits: 48, mask_bits: 120 }.validate().is_err());
    }

    #[test]
    fn pair_mask_parts_are_in_range() {
        let p = RnsTruncParams::deployed(48, 13);
        let mut s = 3;
        for _ in 0..10_000 {
            let m = pair_mask(word(&mut s), &p);
            let rho = m.r - (m.q << p.shift);
            assert!((-(1i128 << 12)..(1i128 << 12)).contains(&rho));
            assert!((0..(1i128 << (119 - 13))).contains(&m.q));
        }
        // The extremes of the word.
        let lo = pair_mask(0, &p);
        assert_eq!((lo.r, lo.q), (-(1 << 12), 0));
        let hi = pair_mask(u128::MAX, &p);
        assert_eq!(hi.r, (1i128 << 119) - 1 - (1 << 12));
        assert_eq!(hi.q, ((1i128 << 119) - 1) >> 13);
    }

    /// Exact output against the integer formula `floor((x + R + 2^(s-1)) / 2^s)`, including extreme masks and inputs.
    #[test]
    fn output_is_the_rounded_sum_and_within_two_units() {
        let mut s = 11;
        for &(vb, sh) in &[(48u32, 20u32), (58, 54), (24, 1), (40, 8), (58, 1)] {
            let p = RnsTruncParams::deployed(vb, sh);
            let edge = [0u128, u128::MAX];
            let xs = [0i128, 1, -1, (1 << vb) - 1, -(1 << vb) + 1, 1 << (sh - 1), -(1 << (sh - 1))];
            for trial in 0..4000 {
                let x = if trial < xs.len() { xs[trial] } else { (word(&mut s) % (1u128 << (vb + 1))) as i128 - (1i128 << vb) + 1 };
                let mut ms = [pair_mask(word(&mut s), &p), pair_mask(word(&mut s), &p), pair_mask(word(&mut s), &p)];
                if trial % 7 == 0 {
                    for (i, m) in ms.iter_mut().enumerate() {
                        *m = pair_mask(edge[(trial / 7 + i) % 2], &p);
                    }
                }
                let y = trunc_reference(x, &ms, &p);
                let rsum: i128 = ms.iter().map(|m| m.r - (m.q << sh)).sum();
                assert_eq!(y, (x + rsum + (1i128 << (sh - 1))) >> sh);
                let err = (y << sh) - x;
                assert!(err.abs() < (1i128 << (sh + 1)), "x {x} y {y} s {sh}");
            }
        }
    }

    /// A mask width above the wrap-free bound does wrap: at `K = 121` the top masks push `xhat` past `M / 2`, the
    /// centered lift is off by `M`, and the output is wrong by about `M / 2^s`.
    #[test]
    fn oversized_masks_wrap_and_break_the_output() {
        let p = RnsTruncParams { shift: 8, value_bits: 48, mask_bits: 121 };
        assert!(p.validate().is_err());
        let top = pair_mask(u128::MAX, &p);
        let y = trunc_reference((1 << 48) - 1, &[top, top, top], &p);
        let expect = (((1i128 << 48) - 1) + 3 * (top.r - (top.q << 8)) + 128) >> 8;
        assert_ne!(y, expect);
    }

    /// The mean error over all `rho` triples at small `s` is exactly `-2^-s` output units (`rns_round_mean`).
    #[test]
    fn mean_error_is_minus_two_to_the_minus_s() {
        let sh = 3u32;
        let h = 1i128 << (sh - 1);
        for x in -40i128..40 {
            let mut tot = 0i128;
            let mut cnt = 0i128;
            for a in -h..h {
                for b in -h..h {
                    for c in -h..h {
                        tot += (x + a + b + c + h) >> sh;
                        cnt += 1;
                    }
                }
            }
            // E[y] = (x - 1) / 2^s exactly: tot * 2^s = cnt * (x - 1).
            assert_eq!(tot << sh, cnt * (x - 1), "x = {x}");
        }
    }
}
