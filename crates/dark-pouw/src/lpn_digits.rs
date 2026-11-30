// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Wider-than-`int8` public weights through [`crate::lpn_mask`]: balanced base-255 digit planes, stacked as columns of
//! one `int8` weight.
//!
//! `lpn_mask` reconstructs `X W` exactly when `128 max_j ||W[:, j]||_1 < p / 2`, `p = M31`. Per-channel `int8`
//! weights of stock checkpoints pass for `K < 2^16` (`128 * 127 * K < 2^30`; measured on Qwen3.5-0.8B: worst column
//! `2^23.9`, `spikes/quarot_static_int8.py`). 16-bit weights do not: `128 * 2^15 * K` is past `2^30` once a column's
//! `L1` norm is past `2^23`, which is most columns of a stock checkpoint.
//!
//! A weight with `|w| <= 127 (255^D - 1) / 254` (`32512` for `D = 2`) is written `w = sum_d 255^d w_d` with balanced
//! digits `w_d in [-127, 127]`, and the `D` digit matrices are stacked as the columns of one `K x (D N)` `int8`
//! weight `[W_0 | W_1 | ...]`. That stacked weight goes through `lpn_mask` unchanged: one hint `L^T [W_0 | ...]`, one
//! mask and one message per custodian (the upload does not grow with `D`), one settlement whose probes cover every
//! plane, and one correction per custodian. Each plane's columns satisfy the `int8` range check on their own, so
//! `reconstruct` returns every `X W_d` exactly, and [`DigitWeight::combine`] returns `sum_d 255^d X W_d = X W` over
//! the integers (`lpn_digits_output_exact` in `lean/Hfhss/LpnDigits.lean`).
//!
//! CRT over two primes (masking `X mod p_1` and `X mod p_2` separately) would also be exact, but needs one LPN
//! instance and one masked message per prime, doubling the upload and the custodians' mask work. Digit planes need
//! neither, because the weight is public and only the weight is wide.
//!
//! Security model: that of `lpn_mask` (three custodians, the miner plus one custodian learn nothing about `X` under
//! decisional LPN; integrity against the miner alone). The miner learns the digit planes, which are a public function
//! of the public weight.

use crate::bonsai_ternary_pouw::IntWeight;

/// Radix of the digit planes; digits are in `[-127, 127]`, so every plane is an `int8` weight without `-128`.
pub const DIGIT_BASE: i64 = 255;
const DIGIT_MAX: i64 = 127;
/// Most planes a [`DigitWeight`] takes: `|X W| <= 128 K 127 (255^3 - 1) / 254 < 2^63` for `K < 2^24`.
pub const MAX_PLANES: usize = 3;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DigitReject {
    Shape,
    /// The entry at `(k, n)` needs more than the requested number of planes.
    TooWide { k: usize, n: usize, value: i64 },
    /// Zero planes, or more than [`MAX_PLANES`] (past three, `255^D` scales and the combined `i64` output stop being
    /// safe for every `K < 2^24`).
    Planes,
}

/// Largest `|w|` representable with `planes <= MAX_PLANES` balanced base-255 digits: `127 (255^D - 1) / 254`.
pub fn digit_abs_max(planes: usize) -> i64 {
    assert!(planes <= MAX_PLANES);
    (0..planes).fold(0i64, |acc, d| acc + DIGIT_MAX * DIGIT_BASE.pow(d as u32))
}

/// Balanced base-255 digits of `v`, least significant first; `None` if `v` needs more than `planes` digits.
pub fn digits(mut v: i64, planes: usize) -> Option<Vec<i8>> {
    let mut out = Vec::with_capacity(planes);
    for _ in 0..planes {
        let r = v.rem_euclid(DIGIT_BASE);
        let d = if r > DIGIT_MAX { r - DIGIT_BASE } else { r };
        out.push(d as i8);
        v = (v - d) / DIGIT_BASE;
    }
    (v == 0).then_some(out)
}

/// A `K x N` integer weight as `planes` digit planes stacked into one `K x (planes N)` [`IntWeight`]: column
/// `d N + j` of [`Self::stacked`] is digit `d` of column `j`.
pub struct DigitWeight {
    pub k: usize,
    pub n: usize,
    pub planes: usize,
    pub stacked: IntWeight,
    /// `max_{k, n} |W[k, n]|` of the wide weight.
    pub wide_abs_max: i64,
}

impl DigitWeight {
    /// From an input-major `K x N` integer weight (`w[k * N + n]`) with per-column float scales.
    pub fn from_wide(name: &str, k: usize, n: usize, w: &[i32], col_scale: Vec<f32>, planes: usize) -> Result<Self, DigitReject> {
        if planes == 0 || planes > MAX_PLANES {
            return Err(DigitReject::Planes);
        }
        if w.len() != k * n || col_scale.len() != n {
            return Err(DigitReject::Shape);
        }
        let m = planes * n;
        let mut sw = vec![0i8; k * m];
        let mut wide_abs_max = 0i64;
        for kk in 0..k {
            for j in 0..n {
                let v = w[kk * n + j] as i64;
                wide_abs_max = wide_abs_max.max(v.abs());
                let ds = digits(v, planes).ok_or(DigitReject::TooWide { k: kk, n: j, value: v })?;
                for (d, &dv) in ds.iter().enumerate() {
                    sw[kk * m + d * n + j] = dv;
                }
            }
        }
        let mut l1 = vec![0u64; m];
        let mut l2 = vec![0u64; m];
        let mut wmax = 0u32;
        for kk in 0..k {
            for (c, &v) in sw[kk * m..(kk + 1) * m].iter().enumerate() {
                let a = v.unsigned_abs() as u64;
                l1[c] += a;
                l2[c] += a * a;
                wmax = wmax.max(a as u32);
            }
        }
        // The float scale of plane `d`'s column is `255^d` times the wide column's, so the stacked weight's own
        // `col_scale` dequantizes each plane separately; `combine` is the exact path.
        let stacked_scale = (0..planes)
            .flat_map(|d| col_scale.iter().map(move |&s| s * (DIGIT_BASE as f32).powi(d as i32)))
            .collect();
        let stacked = IntWeight {
            name: format!("{name}/digits{planes}"),
            k,
            n: m,
            w: sw,
            col_scale: stacked_scale,
            // `lq` is the ternary group-scale resolution of `from_ternary`; these entries are not ternary codes.
            // Nothing in `lpn_mask` reads it.
            lq: 1,
            col_l2sq_max: l2.into_iter().max().unwrap_or(0),
            wmax,
            col_l1_max: l1.into_iter().max().unwrap_or(0),
            scale_rel_err_rms: 0.0,
        };
        Ok(Self { k, n, planes, stacked, wide_abs_max })
    }

    /// `sum_d 255^d Y[:, d N + j]` for the exact stacked product `Y = X [W_0 | W_1 | ...]` (`T x planes N`, the
    /// output of `lpn_mask::reconstruct`): `X W` (`T x N`). Panics if a value does not fit `i64`, which cannot happen
    /// for `|x| <= 128`, `K < 2^24` and at most [`MAX_PLANES`] planes.
    pub fn combine(&self, y: &[i64]) -> Vec<i64> {
        let (n, m) = (self.n, self.planes * self.n);
        assert_eq!(y.len() % m, 0);
        let t = y.len() / m;
        let mut out = vec![0i64; t * n];
        for r in 0..t {
            for j in 0..n {
                let mut acc: i128 = 0;
                for d in (0..self.planes).rev() {
                    acc = acc * DIGIT_BASE as i128 + y[r * m + d * n + j] as i128;
                }
                out[r * n + j] = i64::try_from(acc).expect("combined output fits i64");
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lpn_mask::{
        miner_product, reconstruct, share_input, LpnCustodian, LpnParams, LpnPublic, LpnReject, LpnSettleKey,
        LpnWeightHint, P31,
    };
    use crate::xof::SeedSource;
    use std::sync::Arc;

    fn lcg(seed: u64) -> impl FnMut() -> u64 {
        let mut s = seed;
        move || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            s >> 17
        }
    }

    /// `K x N` 16-bit-class weights: Gaussian-like bulk at `sigma ~ 4000`, every column holding one `+-32512`
    /// (the two-plane extremes) and one entry `+-(255 k + 128)` that carries into the next digit.
    fn wide_weight(k: usize, n: usize, seed: u64) -> Vec<i32> {
        let mut next = lcg(seed);
        let lim = digit_abs_max(2) as i32;
        let mut w: Vec<i32> = (0..k * n)
            .map(|_| {
                let s: i64 = (0..4).map(|_| (next() % 4001) as i64 - 2000).sum();
                (s * 2) as i32
            })
            .map(|v| v.clamp(-lim, lim))
            .collect();
        for j in 0..n {
            w[(j % k) * n + j] = if j % 2 == 0 { lim } else { -lim };
            w[((j + 1) % k) * n + j] = if j % 2 == 0 { 255 * 3 + 128 } else { -(255 * 7 + 128) };
        }
        w
    }

    fn int8_x(t: usize, k: usize, seed: u64) -> Vec<i8> {
        let mut next = lcg(seed);
        (0..t * k).map(|_| ((next() % 256) as i32 - 128) as i8).collect()
    }

    fn exact(x: &[i8], t: usize, k: usize, n: usize, w: &[i32]) -> Vec<i64> {
        (0..t * n).map(|o| (0..k).map(|c| x[(o / n) * k + c] as i64 * w[c * n + o % n] as i64).sum()).collect()
    }

    /// Every value of the two-plane range decomposes into digits in `[-127, 127]` that recompose to it, and the two
    /// values just outside the range are refused.
    #[test]
    fn two_plane_digits_cover_the_range_exactly() {
        let lim = digit_abs_max(2);
        assert_eq!(lim, 32512);
        for v in -lim..=lim {
            let ds = digits(v, 2).unwrap_or_else(|| panic!("{v} refused"));
            assert!(ds.iter().all(|&d| d != i8::MIN));
            assert_eq!(ds[0] as i64 + DIGIT_BASE * ds[1] as i64, v);
        }
        assert_eq!(digits(lim + 1, 2), None);
        assert_eq!(digits(-lim - 1, 2), None);
    }

    #[test]
    fn from_wide_refuses_an_entry_past_the_plane_count() {
        let (k, n) = (8, 4);
        let mut w = vec![1i32; k * n];
        w[3 * n + 2] = 128;
        assert!(matches!(DigitWeight::from_wide("w", k, n, &w, vec![1.0; n], 1), Err(DigitReject::TooWide { k: 3, n: 2, value: 128 })));
        assert!(DigitWeight::from_wide("w", k, n, &w, vec![1.0; n], 2).is_ok());
        assert!(matches!(DigitWeight::from_wide("w", k, n, &w, vec![1.0; n], MAX_PLANES + 1), Err(DigitReject::Planes)));
    }

    /// The full `lpn_mask` protocol on the stacked two-plane weight returns `X W` exactly for 16-bit-class
    /// weights and `int8` inputs including `-128`. Row 0 of `X` is `127 sign(W[:, 0])`, so `(X W)[0, 0] = 127
    /// ||W[:, 0]||_1` is past `p / 2`: one centered M31 plane cannot hold that product, and its lift is wrong there.
    #[test]
    fn wide_weight_round_trip_exact_through_lpn_mask() {
        let (k, n, t_tok) = (4096, 8, 2);
        let w = wide_weight(k, n, 11);
        let mut x = int8_x(t_tok, k, 3);
        for c in 0..k {
            x[c] = if w[c * n] >= 0 { 127 } else { -127 };
        }
        assert!(x[k..].contains(&i8::MIN));
        let want = exact(&x, t_tok, k, n, &w);
        assert!(2 * want[0].unsigned_abs() >= P31, "the test product must overflow one M31 plane");
        let centered_single: Vec<i64> = want
            .iter()
            .map(|&v| {
                let r = v.rem_euclid(P31 as i64);
                if r > (P31 / 2) as i64 { r - P31 as i64 } else { r }
            })
            .collect();
        assert_ne!(centered_single[0], want[0]);

        let dw = DigitWeight::from_wide("wide", k, n, &w, vec![1.0; n], 2).expect("two planes cover 16-bit-class weights");
        assert_eq!(dw.wide_abs_max, digit_abs_max(2));
        let params = LpnParams { k, n1: 32, t: 24 };
        let pubm = LpnPublic::generate(params, &[9u8; 32]);
        let stacked = Arc::new(dw.stacked.clone());
        let hint = LpnWeightHint::precompute(&pubm, stacked).expect("each digit plane is in the int8 range");
        let seeds = SeedSource::FixedForBenchmark(b"lpn-digits-round-trip");
        let cust: Vec<LpnCustodian> = (0..3).map(|c| LpnCustodian::new(c, &seeds)).collect();
        let si = share_input(&x, &seeds);
        let (msgs, corr): (Vec<_>, Vec<_>) =
            cust.iter().zip(&si.shares).map(|(c, xc)| c.offline(&pubm, &hint, t_tok).unwrap().mask(&si.call, xc)).unzip();
        assert!(msgs.iter().all(|m| m.data.len() == t_tok * k), "one message of T x K per custodian, whatever the plane count");
        let y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t_tok, hint.weight());
        let key = LpnSettleKey::generate(&hint, &seeds);
        let parts: Vec<_> = msgs.iter().map(|m| key.partial(m).unwrap()).collect();
        let s = key.settle([&parts[0], &parts[1], &parts[2]], y, t_tok).expect("honest product settles");
        let shares: Vec<Vec<u32>> = corr.into_iter().map(|c| c.unmask(&s).unwrap()).collect();
        let planes_out = reconstruct([&shares[0], &shares[1], &shares[2]]);
        assert_eq!(dw.combine(&planes_out), want);
    }

    /// A miner that is wrong only in the high plane (one entry `+1`, which is `+255` in the combined output) is
    /// rejected by the same settlement.
    #[test]
    fn wrong_high_plane_entry_is_refused() {
        let (k, n, t_tok) = (128, 24, 2);
        let w = wide_weight(k, n, 5);
        let x = int8_x(t_tok, k, 8);
        let dw = DigitWeight::from_wide("wide", k, n, &w, vec![1.0; n], 2).unwrap();
        let pubm = LpnPublic::generate(LpnParams { k, n1: 32, t: 24 }, &[4u8; 32]);
        let hint = LpnWeightHint::precompute(&pubm, Arc::new(dw.stacked.clone())).unwrap();
        let seeds = SeedSource::FixedForBenchmark(b"lpn-digits-integrity");
        let cust: Vec<LpnCustodian> = (0..3).map(|c| LpnCustodian::new(c, &seeds)).collect();
        let si = share_input(&x, &seeds);
        let msgs: Vec<_> = cust.iter().zip(&si.shares).map(|(c, xc)| c.offline(&pubm, &hint, t_tok).unwrap().mask(&si.call, xc).0).collect();
        let mut y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t_tok, hint.weight());
        let at = 2 * n + n + 3; // row 1, plane 1, column 3
        y[at] = ((y[at] as u64 + 1) % P31) as u32;
        let key = LpnSettleKey::generate(&hint, &seeds);
        let parts: Vec<_> = msgs.iter().map(|m| key.partial(m).unwrap()).collect();
        assert!(matches!(key.settle([&parts[0], &parts[1], &parts[2]], y, t_tok), Err(LpnReject::Probe { row: 1, .. })));
    }
}
