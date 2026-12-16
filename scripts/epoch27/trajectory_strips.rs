//! Direct-table check for 24 consecutive exact Bonsai head score rows.
//! Standalone build, capture layout and VNNI reference as in band_head.rs.
//! Only aggregate controls and timings leave the process.
use dreggference_node::{
    bonsai_engine::BonsaiGgufModel,
    gguf_import::{quantize_ptq1_columns, ScaleQuantMode},
};
use dsig_field::Fp;
use std::{
    io::{BufReader, Read},
    path::Path,
    time::Instant,
};
const T: usize = 24;
const V: usize = 248320;
const K: usize = 5120;
const BATCH: usize = 72;
const Q: i64 = 1 << 38;
const M: i64 = 511 * 127 * (K as i64) * ((1 << 26) - 1);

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

fn challenge(rng: &mut impl Read) -> Fp {
    loop {
        let candidate = u64::from_le_bytes(read(rng)) & ((1 << 61) - 1);
        if let Some(v) = Fp::from_canonical(candidate) {
            return v;
        }
    }
}

// A challenge coefficient is shared between output scores and the
// corresponding head column. Splitting it lets us accumulate both halves
// in i64, as V * 127 * 2^31 < 2^56.
fn image<const LANES: usize>(
    cols: &[i8],
    scale: &[i64],
    coins: &[Vec<Fp>; LANES],
    span: std::ops::Range<usize>,
) -> [Vec<Fp>; LANES] {
    let mut sums: [_; LANES] = std::array::from_fn(|_| (vec![0i64; K], vec![0i64; K]));
    for j in span {
        let w = &cols[j * K..(j + 1) * K];
        for (lane, (hi, lo)) in sums.iter_mut().enumerate() {
            let r = (coins[lane][j] * Fp::new(scale[j] as u64)).value();
            let (a, b) = ((r >> 31) as i64, (r & 0x7fffffff) as i64);
            for ((h, l), &x) in hi.iter_mut().zip(lo).zip(w) {
                *h = h.wrapping_add(a * (x as i64));
                *l = l.wrapping_add(b * (x as i64));
            }
        }
    }
    sums.map(|(hi, lo)| {
        hi.into_iter()
            .zip(lo)
            .map(|(a, b)| Fp::from_i64(a) * Fp::new(1 << 31) + Fp::from_i64(b))
            .collect()
    })
}

// Bounds are checked independently even for a supplied score table.
// 256 * M * 2^61 < 2^125. A true score has a unique signed lift.
fn projection(y: &[i64], r: &[Fp]) -> Fp {
    assert_eq!(y.len(), r.len());
    y.chunks(256)
        .zip(r.chunks(256))
        .map(|(xs, rs)| {
            let mut acc = 0i128;
            for (&x, &a) in xs.iter().zip(rs) {
                assert!(x.unsigned_abs() <= M as u64);
                acc += i128::from(x) * i128::from(a.value());
            }
            Fp::from_i128(acc)
        })
        .fold(Fp::ZERO, |a, b| a + b)
}

fn winner(q: &Query, y: &[i64]) -> usize {
    let mut best = 0;
    let mut high = q.score(y[0]);
    for (j, &v) in y.iter().enumerate().skip(1) {
        let score = q.score(v);
        if score > high {
            best = j;
            high = score;
        }
    }
    best
}

fn run<const LANES: usize>(
    strips: usize,
    cols: &[i8],
    scales: &[i64],
    qs: &[Query],
    ys: &[Vec<i64>],
    rng: &mut impl Read,
    index: usize,
) {
    let start = Instant::now();
    let coins: [Vec<_>; LANES] = std::array::from_fn(|_| (0..V).map(|_| challenge(rng)).collect());
    let coin_time = start.elapsed().as_secs_f64();
    assert_eq!((qs.len(), ys.len(), V % strips), (T, T, 0));
    let mut weight_time = 0.;
    let mut table_time = 0.;
    let mut controls = vec![];
    for g in 0..strips {
        let range = g * V / strips..(g + 1) * V / strips;
        let now = Instant::now();
        let images = image(cols, scales, &coins, range.clone());
        weight_time += now.elapsed().as_secs_f64();
        let now = Instant::now();
        for (coeffs, img) in coins.iter().zip(&images) {
            for (q, y) in qs.iter().zip(ys) {
                let rhs = q.bytes[..K].iter().zip(&q.bytes[K..]).zip(img).fold(
                    0i128,
                    |sum, ((&lo, &hi), v)| {
                        let x = i128::from(lo) + 256 * i128::from(hi) - 512;
                        sum + x * i128::from(v.value())
                    },
                );
                let lhs = projection(&y[range.clone()], &coeffs[range.clone()]);
                assert!(lhs == Fp::from_i128(rhs));
                controls.push(lhs);
            }
        }
        table_time += now.elapsed().as_secs_f64();
    }
    let elapsed = start.elapsed().as_secs_f64();

    // Outside timing, alter the actual table by an alternating rank-one
    // error touching every score. Its unweighted time sum vanishes.
    // Check every row in every strip / lane. Also alter one score only.
    let mut changed = 0;
    let mut singleton = 0;
    // Exchange genuine score rows with distinct winners. Check both
    // winners using each destination query's scale, held fixed.
    let other = (1..T).find(|&t| qs[t].id != qs[0].id).unwrap();
    assert!(winner(&qs[0], &ys[other]) == qs[other].id);
    assert!(winner(&qs[other], &ys[0]) == qs[0].id);
    let mut swapped = 0;
    for g in 0..strips {
        let span = g * V / strips..(g + 1) * V / strips;
        for (lane, coefs) in coins.iter().enumerate() {
            for (t, y) in ys.iter().enumerate() {
                let mut alternative = y[span.clone()].to_vec();
                let expected = controls[(g * LANES + lane) * T + t];
                if t == 0 || t == other {
                    let donor = if t == 0 { other } else { 0 };
                    swapped += usize::from(
                        projection(&ys[donor][span.clone()], &coefs[span.clone()]) != expected,
                    );
                }
                if g == 0 && t == 0 {
                    alternative[0] += 1;
                    singleton +=
                        usize::from(projection(&alternative, &coefs[span.clone()]) != expected);
                    alternative[0] -= 1;
                }
                for score in &mut alternative {
                    *score += if t % 2 == 0 { 1 } else { -1 };
                }
                changed += usize::from(projection(&alternative, &coefs[span.clone()]) != expected);
            }
        }
    }
    assert_eq!((changed, singleton), (T * strips * LANES, LANES));
    assert_eq!(swapped, 2 * strips * LANES);
    println!("answer={index} lanes={LANES} strips={strips} seconds={elapsed:.6} coins={coin_time:.6} weights={weight_time:.6} tables={table_time:.6} coherent={changed} singleton={singleton} swap={swapped}");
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

    let scales: Vec<_> = w
        .col_scales
        .iter()
        .map(|&sc| {
            let s = (sc as f64 * Q as f64) as i64;
            assert!((1..1 << 26).contains(&s) && s as f64 / Q as f64 == sc as f64);
            s
        })
        .collect();
    let mut rng = BufReader::new(std::fs::File::open("/dev/urandom")?);
    for (i, rows) in rows.chunks_exact(T).enumerate() {
        let start = Instant::now();
        let mut ticks = vec![vec![0i64; V]; T];
        let mut raw = [0i32; T];
        for (j, col) in w.trits.chunks_exact(K).enumerate() {
            let sum = col.iter().map(|&v| v as i32).sum();
            // SAFETY: VNNI gated, complete byte planes, T divisible by 8.
            unsafe { compute(col, rows, sum, &mut raw) }
            for (out, &v) in ticks.iter_mut().zip(&raw) {
                out[j] = scales[j] * i64::from(v);
            }
        }
        let generation = start.elapsed().as_secs_f64();
        let check = Instant::now();
        for (q, ts) in rows.iter().zip(&ticks) {
            let mut best = 0;
            for (j, &v) in ts.iter().enumerate() {
                assert!(v.unsigned_abs() <= M as u64);
                assert!(q.score(v).to_bits() == q.logit[j].to_bits());
                let old = ((v / scales[j]) as f64 * q.scale as f64 * w.col_scales[j] as f64) as f32;
                assert!(q.logit[j].to_bits() == old.to_bits());
                if old > q.logit[best] {
                    best = j;
                }
            }
            assert!(best == q.id);
        }
        println!(
            "answer={i} generate_s={generation:.6} reference_s={:.6} logits={} winners={T}",
            check.elapsed().as_secs_f64(),
            T * V
        );
        // Run each method at each position twice per answer.
        for order in [
            [0, 1, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
            [0, 2, 1],
            [1, 0, 2],
        ] {
            for method in order {
                match method {
                    0 => run::<1>(1, &w.trits, &scales, rows, &ticks, &mut rng, i),
                    1 => run::<1>(4, &w.trits, &scales, rows, &ticks, &mut rng, i),
                    _ => run::<4>(1, &w.trits, &scales, rows, &ticks, &mut rng, i),
                }
            }
        }
    }
    Ok(())
}
