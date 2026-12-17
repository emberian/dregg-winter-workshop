// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Public stock 27B arithmetic audit. See docs/notes/syndropil/scale-absorption.md.
#![allow(dead_code)]
include!("weights.rs");
include!("tiled.rs");
#[path = "first_use.rs"]
mod first_use;
mod kernel;
include!("io.rs");
use bonsai_model::fast_lm_head::quantize_activations_absmax;
use std::collections::BTreeMap;

const P: i128 = (1 << 61) - (1 << 54) + 1;
const B: i32 = 47;
const RADIX: i128 = 1 << 9;

// Exact nonnegative f32 = m * 2^e. Include zero and subnormal input scales.
fn parts(x: f32) -> (i128, i32) {
    assert!(x.is_finite() && x.is_sign_positive());
    let u = x.to_bits();
    let e = (u >> 23) as i32;
    let m = (u & 0x7fffff) | (u32::from(e != 0) << 23);
    (m as i128, e.max(1) - 150)
}
fn coefficient(a: f32) -> i128 {
    let (m, e) = parts(a);
    assert!(m > 0 && (-48..=-32).contains(&e));
    let doubled = m << (e + 48);
    assert_eq!(doubled & 1, 0);
    doubled >> 1
}
// Fixed-width coefficient and shift. At the smallest scale the significand
// is even, so move one bit into the exponent to fit all shifts into four bits.
fn compact(a: f32) -> (i128, i32) {
    let (mut m, mut e) = parts(a);
    if e == -48 {
        assert_eq!(m & 1, 0);
        m >>= 1;
        e += 1;
    }
    assert!(m > 0 && m < 1 << 24 && (0..16).contains(&(e + B)));
    (m, e)
}
// One private selector per column suffices, with no sparse exception list.
fn bucket(c: i128) -> (i128, i32) {
    if c & 255 == 0 {
        (c >> 8, 39)
    } else {
        (c, 47)
    }
}
fn inspect(scales: &[Vec<f32>], index: &str) {
    let mut hist = BTreeMap::new();
    let mut shapes = BTreeMap::new();
    let mut matrices = BTreeMap::new();
    for (s, line) in scales.iter().zip(index.lines()) {
        let k: usize = line.split_whitespace().next().unwrap().parse().unwrap();
        let (count, exps, bmax, amax, rare) =
            shapes
                .entry((k, s.len()))
                .or_insert((0, BTreeMap::new(), 0, 0, 0));
        *count += 1;
        let mut b = 0;
        for &a in s {
            let c = coefficient(a);
            let den = B - c.trailing_zeros() as i32;
            let (m, e) = parts(a);
            let (h, shift) = compact(a);
            let (g, bits) = bucket(c);
            assert_eq!(h << (shift + B), c);
            assert_eq!(g << (B - bits), c);
            assert!(g < (1 << 31));
            assert!(2 * g * (k as i128) * 511 * 127 < P);
            assert_eq!((c as f64) * 2f64.powi(-B), a as f64);
            assert!(m < (1 << 24) && e + B < 16);
            *exps.entry(e).or_insert(0usize) += 1;
            *hist.entry(den).or_insert(0usize) += 1;
            *rare += usize::from(den > 39);
            *amax = c.max(*amax);
            b = b.max(den);
        }
        *bmax = b.max(*bmax);
        *matrices.entry(b).or_insert(0usize) += 1;
    }
    assert_eq!(hist.last_key_value().unwrap().0, &B);
    eprintln!("denominators={hist:?} matrices={matrices:?}");
    for (key, stats) in shapes {
        eprintln!("shape {key:?} {stats:?}");
    }
}

#[derive(Default, Debug)]
struct Audit {
    cols: usize,
    dots: usize,
    max_d: i128,
    max_wide: i128,
    max_hi: i128,
    max_low: i128,
    max_sig: i128,
    max_bucket: i128,
    windows: BTreeMap<(u32, i64), usize>,
    compact_too_large: usize,
    unsafe_wide: usize,
    unsafe_local: usize,
    need_round: usize,
    max_observed_d: i128,
    max_observed_wide: i128,
    observed_wrap: usize,
    observed_round: usize,
}
fn norms(w: &IntWeight) -> Vec<i32> {
    let mut v = vec![0i32; w.n];
    for row in w.w.chunks_exact(w.n) {
        for (y, &x) in v.iter_mut().zip(row) {
            *y = y.wrapping_add(i32::from(x).abs());
        }
    }
    assert_eq!(v.iter().max().copied().unwrap() as u64, w.col_l1_max);
    v
}
fn audit(a: &mut Audit, w: &IntWeight) {
    let cfg = dark_pouw::stream_reinspire::BsgsSubringConfig::everyday80();
    let (bits, limit, _, _) = cfg
        .derive_window(w.col_l2sq_max, cfg.t_slots() * w.n)
        .unwrap();
    assert!(w.col_l1_max * 511 <= limit as u64);
    *a.windows.entry((bits, limit)).or_default() += 1;
    let common = w
        .col_scale
        .iter()
        .map(|&x| coefficient(x).trailing_zeros())
        .min()
        .unwrap();
    for (l, &s) in norms(w).into_iter().zip(&w.col_scale) {
        let c = coefficient(s);
        let d = i128::from(l) * 511;
        let wide = d * c;
        let hi = d * (c / RADIX);
        let lo = d * (c % RADIX);
        assert!(d < 1 << 30);
        let sig = d * compact(s).0;
        a.max_bucket = a.max_bucket.max(d * bucket(c).0);
        a.compact_too_large += usize::from(sig > limit as i128);
        assert!(hi * 2 < P && lo * 2 < P && sig * 2 < P);
        a.cols += 1;
        a.max_d = a.max_d.max(d);
        a.max_wide = a.max_wide.max(wide);
        a.max_hi = a.max_hi.max(hi);
        a.max_low = a.max_low.max(lo);
        a.max_sig = a.max_sig.max(sig);
        a.unsafe_wide += usize::from(wide * 2 >= P);
        a.unsafe_local += usize::from((wide >> common) * 2 >= P);
        a.need_round += usize::from(d > 1 << 29);
    }
}
fn product(w: &IntWeight, x: &[i16]) -> Vec<i32> {
    assert!(x.iter().all(|&z| (-511..=511).contains(&z)));
    let mut v = vec![0i32; w.n];
    // Every partial sum <= 17408 * 511 * 127 < 2^31. Allow SIMD.
    for (row, &z) in w.w.chunks_exact(w.n).zip(x) {
        for (y, &b) in v.iter_mut().zip(row) {
            *y = y.wrapping_add(i32::from(z) * i32::from(b));
        }
    }
    v
}
// Equal to RN64(d*m) - d*m for |d| < 2^30 and 0 <= m < 2^24.
fn correction(z: i128) -> i128 {
    assert!(z.abs() < 1 << 54);
    if z.abs() <= 1 << 53 || z & 1 == 0 {
        0
    } else {
        (z & 2) - 1
    }
}
fn evaluate(stats: &mut Audit, d: i128, s: f32, a: f32) -> f32 {
    let (m, e) = parts(s);
    let (u, f) = compact(a);
    let c = coefficient(a);
    let residual = correction(d * m);
    assert_eq!(
        (d as f64 * s as f64),
        (d * m + residual) as f64 * 2f64.powi(e)
    );
    let hi = d * (c / RADIX);
    let lo = d * (c % RADIX);
    let v = hi * RADIX + lo;
    let y = ((v * m + residual * c) as f64 * 2f64.powi(e - B)) as f32;
    let compact = ((d * u * m + residual * u) as f64 * 2f64.powi(e + f)) as f32;
    let (g, b) = bucket(c);
    let coarse = ((d * g * m + residual * g) as f64 * 2f64.powi(e - b)) as f32;
    let orig = (d as f64 * s as f64 * a as f64) as f32;
    assert_eq!(y.to_bits(), orig.to_bits());
    assert_eq!(compact.to_bits(), orig.to_bits());
    assert_eq!(coarse.to_bits(), orig.to_bits());
    stats.dots += 1;
    stats.max_observed_d = stats.max_observed_d.max(d.abs());
    stats.max_observed_wide = stats.max_observed_wide.max(v.abs());
    stats.observed_wrap += usize::from(v.abs() * 2 >= P);
    stats.observed_round += usize::from(residual != 0);
    y
}
fn main() {
    // Cover both tie directions with both signs, outside the sample trajectory.
    let mut control = Audit::default();
    for d in [600000001, -600000001, 600000003, -600000003] {
        let m = (1 << 24) - 1;
        assert_eq!(correction(d * m), (d * m) as f64 as i128 - d * m);
        evaluate(&mut control, d, m as f32, 1.0 / 8192.0);
    }
    assert_eq!(control.observed_round, 4);
    let args: Vec<_> = std::env::args().collect();
    let idx = std::fs::read_to_string(&args[2]).unwrap();
    let lines: Vec<_> = idx.lines().collect();
    let scales = first_use::replay_scales(&args[3], &idx);
    assert_eq!(lines.len(), 256);
    inspect(&scales, &idx);
    let mut file = File::open(&args[1]).unwrap();
    let mut stats = Audit::default();
    let mut by_shape = BTreeMap::new();
    serve(|i, t, k, n, x| {
        let w = tiled(&mut file, lines[i]);
        assert_eq!((k, n), (w.k, w.n));
        assert_eq!(w.col_scale, scales[i]);
        if t == 0 {
            audit(by_shape.entry((k, n)).or_default(), &w);
        }
        let q = quantize_activations_absmax(x, x.len() / k, k, 10).unwrap();
        let mut out = Vec::with_capacity(n * x.len() / k);
        for (row, &s) in q.data.chunks_exact(k).zip(&q.act_scales) {
            let v = product(&w, row);
            for (&d, &a) in v.iter().zip(&scales[i]) {
                out.push(evaluate(&mut stats, d.into(), s, a));
            }
        }
        if i == 255 {
            eprintln!("through batch {t} {stats:?}");
        }
        out
    });
    for (key, a) in &by_shape {
        eprintln!("{key:?} {a:?}");
    }
    assert_eq!(by_shape.values().map(|s| s.cols).sum::<usize>(), 3_899_392);
    assert_eq!(stats.dots, 9 * 3_899_392);
}
