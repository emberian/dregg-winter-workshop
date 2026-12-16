//! Two hidden score thresholds for the exact 27B head. Compile as phase_map.rs.
//! Read the capture produced by refine_head.rs. No raw scores are exported.
mod band_fold;
use dreggference_node::{
    bonsai_engine::BonsaiGgufModel,
    gguf_import::{quantize_ptq1_columns, ScaleQuantMode},
};
use std::{
    io::{BufReader, Read},
    path::Path,
};
const V: usize = 248320;
const K: usize = 5120;
const BATCH: usize = 72;
const Q: i64 = 1 << 38;
const M: i64 = 511 * 127 * (K as i64) * ((1 << 26) - 1);
const P: i64 = dsig_field::fp::P as i64;
fn read<const N: usize>(r: &mut impl Read) -> [u8; N] {
    let mut x = [0; N];
    r.read_exact(&mut x).unwrap();
    x
}
struct Query {
    id: usize,
    scale: f32,
    sig: i128,
    unit: f64,
    bytes: Vec<u8>,
    logit: Vec<f32>,
}
impl Query {
    fn load(r: &mut impl Read) -> Self {
        let id = u32::from_le_bytes(read(r)) as usize;
        let scale = f32::from_le_bytes(read(r));
        assert!(scale.is_normal() && scale > 0.);
        let exponent = (scale.to_bits() >> 23) as i32 - 127;
        let sig = i128::from((scale.to_bits() & 0x7fffff) | (1 << 23));
        let unit = 2f64.powi(exponent - 23 - 38);
        assert_eq!(sig as f64 * unit * Q as f64, scale as f64);
        let mut bytes = vec![0; 2 * K];
        for i in 0..K {
            let v = i16::from_le_bytes(read(r));
            assert!((-511..=511).contains(&v));
            bytes[i] = (v + 512) as u8;
            bytes[K + i] = ((v + 512) >> 8) as u8;
        }
        let logit: Vec<_> = (0..V).map(|_| f32::from_le_bytes(read(r))).collect();
        assert!(id < V && logit.iter().all(|s| s.is_finite()));
        Self {
            id,
            scale,
            sig,
            unit,
            bytes,
            logit,
        }
    }
    fn score(&self, tick: i64) -> f32 {
        // One integer product before the f64 conversion. Converting tick
        // itself to f64 first can round *twice* for large head coordinates.
        ((self.sig * i128::from(tick)) as f64 * self.unit) as f32
    }
    fn bound(&self, y: f32, strict: bool) -> i64 {
        let (mut l, mut h) = (-M, M + 1);
        while l < h {
            let mid = l + (h - l) / 2;
            let s = self.score(mid);
            if s < y || (strict && s == y) {
                l = mid + 1
            } else {
                h = mid
            }
        }
        l
    }
}
#[target_feature(enable = "avx512vnni,avx512f")]
unsafe fn compute(v: &[i8], queries: &[Query], sum: i32, dst: &mut [i32]) {
    use std::arch::x86_64::*;
    for (batch, outputs) in queries.chunks_exact(8).zip(dst.chunks_exact_mut(8)) {
        let mut lo = [_mm512_setzero_si512(); 8];
        let mut hi = lo;
        for k in (0..K).step_by(64) {
            let w = _mm512_loadu_si512(v.as_ptr().add(k).cast());
            for i in 0..8 {
                let p = batch[i].bytes.as_ptr().add(k);
                lo[i] = _mm512_dpbusd_epi32(lo[i], _mm512_loadu_si512(p.cast()), w);
                hi[i] = _mm512_dpbusd_epi32(hi[i], _mm512_loadu_si512(p.add(K).cast()), w);
            }
        }
        for i in 0..8 {
            outputs[i] =
                _mm512_reduce_add_epi32(lo[i]) + 256 * _mm512_reduce_add_epi32(hi[i]) - 512 * sum;
        }
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    assert!(is_x86_feature_detected!("avx512vnni") && is_x86_feature_detected!("avx512f"));
    let mut f = BufReader::new(std::io::stdin());
    let rows: Vec<_> = (0..BATCH).map(|_| Query::load(&mut f)).collect();
    assert_eq!(f.read(&mut [0])?, 0);
    let model = BonsaiGgufModel::load(Path::new(&std::env::args().nth(1).unwrap()), true)?;
    let head = &model.lm_head;
    assert_eq!((head.n, head.k), (V, K));
    let mut w = quantize_ptq1_columns(&head.raw_blocks, K, V, ScaleQuantMode::ColMaxNorm7)?;
    assert_eq!(w.trits.len(), V * K);
    assert_eq!(w.col_scales.len(), V);
    assert_eq!(w.group_scales.len(), V * (K / 128));
    assert!(w.trits.iter().all(|v| (-1..=1).contains(v)));
    for (block, &s) in w.trits.chunks_exact_mut(128).zip(&w.group_scales) {
        assert!(s <= 127);
        for a in block {
            *a *= s as i8;
        }
    }
    let mut ticks = vec![vec![0i64; V]; BATCH];
    let mut raw = [0i32; BATCH];
    let mut largest_tick = 0;
    for (j, col) in w.trits.chunks_exact(K).enumerate() {
        let sc = w.col_scales[j];
        let s = (sc as f64 * Q as f64) as i64;
        assert!((1..1 << 26).contains(&s) && s as f64 / Q as f64 == sc as f64);
        let sum = col.iter().map(|&v| v as i32).sum();
        // SAFETY: VNNI gated. col.len()=5120, every query contains two
        // complete byte planes. 1023*127*5120 < 2^31.
        unsafe { compute(col, &rows, sum, &mut raw) };
        for (i, q) in rows.iter().enumerate() {
            let v = s * i64::from(raw[i]);
            assert!(v.abs() <= M);
            let old = (raw[i] as f64 * q.scale as f64 * sc as f64) as f32;
            assert_eq!(q.logit[j].to_bits(), old.to_bits());
            assert_eq!(q.score(v).to_bits(), old.to_bits());
            ticks[i][j] = v;
            largest_tick = largest_tick.max(v.abs());
        }
    }
    let mut rng = std::io::BufReader::new(std::fs::File::open("/dev/urandom")?);
    let t = std::time::Instant::now();
    // Charge independent full table images for the base-field repetitions.
    let lanes = if cfg!(base_only) { 4 } else { 1 };
    let folds: Vec<_> = (0..lanes)
        .map(|_| band_fold::Fold::new(&w.trits, &w.col_scales, &mut rng))
        .collect();
    eprintln!("setup_s={:.6}", t.elapsed().as_secs_f64());
    let block = match std::env::args().nth(2).as_deref() {
        None => false,
        Some("--block") => true,
        _ => panic!("usage: band_head <model> [--block]"),
    };
    let mut elapsed = 0.;
    if block {
        for (i, (batch, raw)) in rows
            .chunks_exact(24)
            .zip(ticks.chunks_exact(24))
            .enumerate()
        {
            for (lane, fold) in folds.iter().enumerate() {
                let seconds = fold.trajectory(batch, raw, i == 0 && lane == 0, &mut rng);
                eprintln!("answer={i} lane={lane} seconds={seconds:.6}");
                elapsed += seconds;
            }
        }
    }
    let mut largest_gap = 0;
    let mut width_max = 0;
    let mut over24 = 0;
    let mut changed = 0;
    for (i, (q, raw)) in rows.iter().zip(ticks).enumerate() {
        let c = q.id;
        let t = q.logit[c];
        let lower = q.bound(t, false);
        let upper = q.bound(t, true) - 1;
        assert!(lower <= raw[c] && raw[c] <= upper && q.score(lower) == t && q.score(upper) == t);
        assert!(lower == -M || q.score(lower - 1) < t);
        assert!(upper == M || q.score(upper + 1) > t);
        width_max = width_max.max(upper - lower + 1);
        changed += usize::from((0..V).rev().max_by_key(|&i| raw[i]).unwrap() != c);
        for (j, &v) in raw.iter().enumerate() {
            let gap = if j < c { lower - 1 } else { upper } - v;
            assert!((0..1i64 << 60).contains(&gap));
            let limbs: [i64; 5] = std::array::from_fn(|i| (gap >> (12 * i)) & 4095);
            assert_eq!(gap, limbs.iter().rev().fold(0, |acc, v| 4096 * acc + v));
            over24 += usize::from(gap >= 1 << 24);
            largest_gap = largest_gap.max(gap);
        }
        let t = std::time::Instant::now();
        if !block {
            for fold in &folds {
                fold.check(q, &raw, lower, upper, &mut rng);
            }
            elapsed += t.elapsed().as_secs_f64();
        }
        let alt = (0..V)
            .rev()
            .filter(|&i| i != c)
            .max_by(|&i, &j| q.logit[i].partial_cmp(&q.logit[j]).unwrap())
            .unwrap();
        if i == 0 {
            folds[0].controls(q, &raw, lower, upper, alt, &mut rng);
        }
        let lo = q.bound(q.logit[alt], false);
        let hi = q.bound(q.logit[alt], true) - 1;
        let bad = if c < alt { lo - 1 } else { hi } - raw[c];
        assert!(bad < 0 && P + bad >= 1 << 60);
    }
    // One f32 bin can contain two unequal integer dots. At ascending ID,
    // the smaller raw dot wins this tie.
    eprintln!("band_fold_s={elapsed:.6}");
    let a = 1i64 << 24;
    assert_eq!(a as f32, (a + 1) as f32);
    println!("{{\"draws\":{BATCH},\"checked_logits\":{},\"max_abs_tick\":{largest_tick},\"max_gap\":{largest_gap},\"above_24_bits\":{over24},\"widest_bin\":{width_max},\"raw_argmax_mismatches\":{changed},\"runner_ups_rejected\":{BATCH}}}",BATCH*V);
    Ok(())
}
