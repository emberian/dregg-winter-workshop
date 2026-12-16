//! Necessary condition for pruning one vocabulary row at two queries
//! using a common fixed center and the Euclidean residual support bound.
//! Build like phase_map.rs. Run MODEL < capture. No clustering is fitted.
use dreggference_node::{
    bonsai_engine::BonsaiGgufModel,
    gguf_import::{quantize_ptq1_columns, ScaleQuantMode},
};
use std::{
    io::{BufReader, Read},
    path::Path,
};
const K: usize = 5120;
const N: usize = 248320;
const TARGET: usize = 16384;
const CAP: i64 = 511 * 127 * K as i64;
struct Row {
    x: Vec<i16>,
    scale: f32,
    id: usize,
    top: f32,
    norm: i64,
}
fn read<const D: usize>(f: &mut impl Read) -> [u8; D] {
    let mut b = [0; D];
    f.read_exact(&mut b).unwrap();
    b
}
fn dist(a: &Row, b: &Row) -> i64 {
    let norm: i64 =
        a.x.iter()
            .zip(&b.x)
            .map(|(&x, &y)| (x as i64 + y as i64).pow(2))
            .sum();
    a.norm + b.norm - (norm.isqrt() + i64::from(norm.isqrt().pow(2) != norm))
}
impl Row {
    fn cast(&self, s: f32, d: i64) -> f32 {
        (d as f64 * self.scale as f64 * s as f64) as f32
    }
    // If even the rounded-down support is no larger than the winner, it
    // must be strictly below this first excessive integer. Allow all ties.
    fn threshold(&self, s: f32) -> Option<i64> {
        let (mut lo, mut hi) = (-CAP, CAP + 1);
        if self.cast(s, hi) <= self.top {
            return None;
        }
        assert!(self.cast(s, lo) <= self.top);
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if self.cast(s, mid) <= self.top {
                lo = mid
            } else {
                hi = mid
            }
        }
        Some(hi)
    }
}

// VNNI computes exact signed integer inner products via a fixed byte shift.
// 5120 * 255 * 127 fits i32, including partial sums.
#[target_feature(enable = "avx512vnni,avx512f")]
unsafe fn sim(a: &[u8], b: &[i8], bias: i32) -> i32 {
    use std::arch::x86_64::*;
    let mut p = _mm512_setzero_si512();
    for i in (0..K).step_by(64) {
        let l = _mm512_loadu_si512(a.as_ptr().add(i).cast());
        let r = _mm512_loadu_si512(b.as_ptr().add(i).cast());
        p = _mm512_dpbusd_epi32(p, l, r);
    }
    _mm512_reduce_add_epi32(p) - 128 * bias
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    assert!(is_x86_feature_detected!("avx512vnni") && is_x86_feature_detected!("avx512f"));
    let mut f = BufReader::new(std::io::stdin());
    let rows: Vec<_> = (0..72)
        .map(|_| {
            let id = u32::from_le_bytes(read(&mut f)) as usize;
            let scale = f32::from_le_bytes(read(&mut f));
            assert!(scale > 0. && scale.is_finite());
            let x: Vec<_> = (0..K).map(|_| i16::from_le_bytes(read(&mut f))).collect();
            assert!(x.iter().all(|x| (-511..=511).contains(x)));
            let norm = x.iter().map(|&x| (x as i64).pow(2)).sum::<i64>().isqrt();
            let mut top = f32::NEG_INFINITY;
            let mut best = 0;
            for j in 0..N {
                let score = f32::from_le_bytes(read(&mut f));
                assert!(score.is_finite());
                if score > top {
                    top = score;
                    best = j
                }
            }
            assert_eq!(best, id);
            Row {
                x,
                scale,
                id,
                top,
                norm,
            }
        })
        .collect();
    let (i, j) = (0..72)
        .flat_map(|i| (0..i).map(move |j| (i, j)))
        .min_by_key(|&(i, j)| {
            let a = &rows[i];
            let b = &rows[j];
            let d = dist(a, b);
            if d <= 0 {
                return i64::MAX;
            }
            ((a.top as f64 / a.scale as f64 + b.top as f64 / b.scale as f64) * 1e9 / d as f64)
                as i64
        })
        .unwrap();
    let a = &rows[i];
    let b = &rows[j];
    let d = dist(a, b);
    assert!(d > 0);
    eprintln!("pair={i},{j} norm={},{}, d={d}", a.norm, b.norm);
    let model = BonsaiGgufModel::load(Path::new(&std::env::args().nth(1).unwrap()), true)?;
    let head = &model.lm_head;
    assert_eq!((head.n, head.k), (N, K));
    let mut w = quantize_ptq1_columns(&head.raw_blocks, K, N, ScaleQuantMode::ColMaxNorm7)?;
    for (block, &sc) in w.trits.chunks_exact_mut(128).zip(&w.group_scales) {
        assert!(sc <= 127);
        for t in block {
            *t *= sc as i8;
        }
    }
    let mut candidates = Vec::new();
    for (index, col) in w.trits.chunks_exact(K).enumerate() {
        let s = w.col_scales[index];
        assert!(s.is_finite() && s >= 0.);
        let dot = |r: &Row| {
            r.x.iter()
                .zip(col)
                .map(|(&x, &v)| i32::from(x) * i32::from(v))
                .sum::<i32>() as i64
        };
        let da = dot(a);
        let db = dot(b);
        assert!(a.cast(s, da) <= a.top && b.cast(s, db) <= b.top);
        if index == a.id {
            assert_eq!(a.cast(s, da), a.top);
        }
        if index == b.id {
            assert_eq!(b.cast(s, db), b.top);
        }
        if let (Some(u), Some(v)) = (a.threshold(s), b.threshold(s)) {
            let delta = u + v - da - db;
            assert!(delta > 0);
            let n = col.iter().map(|&x| i64::from(x).pow(2)).sum::<i64>();
            if 64 * (delta as i128).pow(2) < 25 * (d as i128).pow(2) * n as i128 {
                candidates.push((index, n, col.iter().map(|&x| x as i32).sum::<i32>()));
            }
        }
    }
    eprintln!("candidates={}", candidates.len());
    let mut ids = Vec::new();
    let mut norms: Vec<i64> = Vec::new();
    let mut shifts = Vec::new();
    let mut bank: Vec<i8> = vec![];
    let mut checks = 0u64;
    for &(index, n, shift) in &candidates {
        let col = &w.trits[index * K..][..K];
        let v = col
            .iter()
            .map(|&x| (x as i16 + 128) as u8)
            .collect::<Vec<_>>();
        let separated = bank.chunks_exact(K).enumerate().all(|(j, other)| {
            // SAFETY: dispatch and both complete 5120-byte slices checked.
            let prod = unsafe { sim(&v, other, shifts[j]) } as i64;
            checks += 1;
            if checks % 10007 == 1 {
                assert_eq!(
                    prod,
                    col.iter()
                        .zip(other)
                        .map(|(&a, &b)| a as i64 * b as i64)
                        .sum::<i64>()
                );
            }
            prod <= 0 || 1024 * (prod as i128).pow(2) < 49 * n as i128 * norms[j] as i128
        });
        if separated {
            ids.push(index);
            norms.push(n);
            shifts.push(shift);
            bank.extend_from_slice(col);
            if ids.len() == TARGET {
                break;
            }
        }
    }
    let count = ids.len();
    assert!(count > 1024);
    println!("{{\"draws\":[{i},{j}],\"winner_ids\":[{},{}],\"norm_floors\":[{},{}],\"joint_denominator\":{d},\"cap_rows\":{},\"packing\":{count},\"comparisons\":{checks},\"fixed_centers\":1024,\"pair_openings_at_least\":{},\"one_draw_at_least\":{},\"last_id\":{}}}",a.id,b.id,a.norm,b.norm,candidates.len(),count-1024,(count-1024).div_ceil(2),ids.last().unwrap());
    Ok(())
}
