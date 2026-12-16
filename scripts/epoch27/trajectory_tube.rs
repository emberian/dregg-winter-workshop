//! Radius of the greedy head decision on the fixed-scale integer input box.
//! Capture layout and VNNI reference follow band_head.rs. No raw data exported.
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

// Scores are binary32. Embed the actual rounded outputs exactly as integers.
// Reject any input for which this embedding is not exact.
const ONE: i128 = 1i128 << 88;
fn exact(x: f32) -> i128 {
    let y = f64::from(x) * (ONE as f64);
    let z = y as i128;
    assert!(z.unsigned_abs() < (1u128 << 124) && z as f64 == y);
    z
}
struct Head<'a> {
    w: &'a [i8],
    scales: Vec<i64>,
    norm: Vec<i64>,
}
impl Head<'_> {
    fn row(&self, i: usize) -> &[i8] {
        &self.w[i * K..(i + 1) * K]
    }
}
struct Case<'a> {
    head: &'a Head<'a>,
    q: &'a Query,
    y: &'a [i64],
    x: Vec<i64>,
    runner: usize,
}
impl Case<'_> {
    fn gap(&self, j: usize) -> i128 {
        exact(self.q.logit[self.q.id]) - exact(self.q.logit[j])
    }
    fn beats(&self, j: usize, w: i64, l: i64, b: i128) -> bool {
        let d = exact(self.q.score(w)) - exact(self.q.score(l));
        d > b * ONE || (d == b * ONE && self.q.id < j)
    }

    // When a challenger is already reachable at the center, a changed
    // switch price can change the menu even if the greedy ID stays put.
    // Use boosts that are multiples of 2^-43 as in decision_menu.py.
    fn menu_change(&self, b: i128) {
        let (c, j) = (self.q.id, self.runner);
        let h = self.head;
        let tick = 1i128 << (88 - 43);
        let threshold = |gap: i128| (gap + i128::from(c < j) + tick - 1).div_euclid(tick) * tick;
        let old = threshold(self.gap(j));
        assert!(old > 0 && old <= b * ONE);
        for k in 0..K {
            for sign in [-1, 1] {
                if (self.x[k] + sign).abs() > 511 {
                    continue;
                }
                let changed = |id: usize| {
                    exact(
                        self.q
                            .score(self.y[id] + sign * i64::from(h.row(id)[k]) * h.scales[id]),
                    )
                };
                let new = threshold(changed(c) - changed(j));
                if new == old || new <= 0 {
                    continue;
                }
                let boost = old.min(new);
                // Scan all output rows, for both the zero and nonzero boost.
                let mut winners = [(i128::MIN, 0usize); 4];
                for id in 0..V {
                    let a = exact(self.q.logit[id]);
                    let d = changed(id);
                    let v = if id == j { boost } else { 0 };
                    for (best, y) in winners.iter_mut().zip([a, d, a + v, d + v]) {
                        if y > best.0 {
                            *best = (y, id);
                        }
                    }
                }
                assert!(winners[0].1 == c);
                if winners[1].1 != c {
                    continue;
                }
                assert!(winners[2].1 != winners[3].1);
                return;
            }
        }
        panic!("no single-coordinate menu witness");
    }

    // Minimum number of coordinates with unit edits required to change
    // the zero-boost decision on a row with failed dense radius one.
    fn sparse(&self) -> (usize, usize) {
        let h = self.head;
        let c = self.q.id;

        let mut lower = K + 1;
        let mut upper = K + 1;
        for j in 0..V {
            // Ties suffice for c<j by monotonicity. Otherwise use a local
            // magnitude bound over all legal unit changes, not the global M.
            let size = self.y[c].abs() + self.y[j].abs() + h.norm[c] + h.norm[j];
            let need = if c < j {
                0
            } else {
                (size + (1 << 23) - 1) / (1 << 23) + 1
            };
            if c == j || self.y[c] - self.y[j] - h.norm[c] - h.norm[j] >= need {
                continue;
            }
            // If the raw center itself misses the sufficient threshold,
            // even a zero raw-gap change could alter a rounding tie.
            if self.y[c] - self.y[j] < need {
                lower = 1;
            }
            let mut terms = vec![];
            for ((&x, &u), &v) in self.x.iter().zip(h.row(c)).zip(h.row(j)) {
                let a = i64::from(u) * h.scales[c];
                let d = i64::from(v) * h.scales[j];
                let sign = (d - a).signum();
                if sign != 0 && (x + sign).abs() <= 511 {
                    terms.push(((d - a).abs(), a * sign, d * sign));
                }
            }
            terms.sort_unstable_by(|a, b| b.0.cmp(&a.0));
            let (mut a, mut d) = (self.y[c], self.y[j]);
            for (k, &(_, u, v)) in terms.iter().enumerate().take(upper) {
                a += u;
                d += v;
                if a - d < need {
                    lower = lower.min(k + 1);
                    if !self.beats(j, a, d, 0) {
                        upper = upper.min(k + 1);
                        break;
                    }
                }
            }
        }
        assert!(upper <= K && lower <= upper);
        (lower, upper)
    }

    // Worst pre-rounding pairwise difference at a corner of the legal box.
    fn corner(&self, j: usize, r: i64) -> (i64, i64) {
        let h = self.head;
        let c = self.q.id;
        let (mut a, mut b) = (0, 0);
        for ((&x, &u), &v) in self.x.iter().zip(h.row(c)).zip(h.row(j)) {
            let dir = (i64::from(v) * h.scales[j] - i64::from(u) * h.scales[c]).signum();
            let z = (x + r * dir).clamp(-511, 511);
            a += z * i64::from(u);
            b += z * i64::from(v);
        }
        (a * h.scales[c], b * h.scales[j])
    }
    // If the exact corner margin exceeds the threshold, every rounded
    // margin is safe. Otherwise a rounded loss at the corner is a witness.
    fn radius(&self, b: i128) -> (i64, i64, bool, usize) {
        let c = self.q.id;
        let h = self.head;
        let denom = self.q.unit.recip() as i128;
        assert!(denom > 0 && denom < i128::MAX && denom as f64 * self.q.unit == 1.);
        assert!(self.q.score(1).is_normal() && self.q.score(M).is_normal());
        // Per-score error <= M / 2^23 ticks, total <= M / 2^22.
        let need =
            i64::try_from(b * denom / self.q.sig).unwrap() + (M + (1 << 22) - 1) / (1 << 22) + 1;
        let mut independent = 1022;
        let mut radius = 1022;
        let mut witness = i64::MAX;
        let mut checked = 0;
        for j in std::iter::once(self.runner).chain((0..V).filter(|&j| j != self.runner && j != c))
        {
            let raw = self.y[c] - self.y[j];
            let denom = h.norm[c] + h.norm[j];
            let cheap = if raw < need {
                -1
            } else {
                (raw - need) / denom.max(1)
            };
            if cheap < 0 && !self.beats(j, self.y[c], self.y[j], b) {
                return (-1, -1, true, checked);
            }
            independent = independent.min(cheap.max(0));
            if cheap >= radius || radius == 0 {
                continue;
            }
            checked += 1;
            let (mut lo, mut hi) = (cheap.max(0), radius + 1);
            let (a, d) = self.corner(j, radius);
            if a - d >= need {
                continue;
            }
            while hi - lo > 1 {
                let mid = (lo + hi) / 2;
                let (a, d) = self.corner(j, mid);
                if a - d >= need {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            let (a, d) = self.corner(j, hi);
            assert!(a - d < need);
            if !self.beats(j, a, d, b) {
                witness = witness.min(hi);
            }
            radius = lo;
        }
        assert!(independent <= radius && radius < witness);
        (independent, radius, radius + 1 == witness, checked)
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

    let dense = std::time::Instant::now();
    let mut norm = vec![];
    let mut scales = vec![];
    let mut ticks = vec![vec![0i64; V]; BATCH];
    let mut raw = [0i32; BATCH];
    for (j, col) in w.trits.chunks_exact(K).enumerate() {
        let sc = w.col_scales[j];
        let s = (sc as f64 * Q as f64) as i64;
        assert!((1..1 << 26).contains(&s) && s as f64 / Q as f64 == sc as f64);
        norm.push(s * col.iter().map(|v| i64::from(v.unsigned_abs())).sum::<i64>());
        scales.push(s);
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
        }
    }

    println!(
        "dense_with_checks_seconds={:.3}",
        dense.elapsed().as_secs_f64()
    );
    let head = Head {
        w: &w.trits,
        scales,
        norm,
    };
    let cases: Vec<_> = rows
        .iter()
        .zip(&ticks)
        .map(|(q, y)| {
            let runner = (0..V)
                .filter(|&j| j != q.id)
                .max_by(|&a, &b| q.logit[a].partial_cmp(&q.logit[b]).unwrap().then(b.cmp(&a)))
                .unwrap();
            let x = (0..K)
                .map(|k| i64::from(q.bytes[k]) + 256 * i64::from(q.bytes[K + k]) - 512)
                .collect();
            let case = Case {
                head: &head,
                q,
                y,
                x,
                runner,
            };
            assert!(case.beats(runner, y[q.id], y[runner], 0));
            case
        })
        .collect();
    let near = cases.iter().min_by_key(|c| c.gap(c.runner)).unwrap();
    println!(
        "draws={BATCH} logits={} smallest_margin={:.10}",
        BATCH * V,
        near.gap(near.runner) as f64 / ONE as f64
    );
    let (a, d) = near.corner(near.runner, 1);
    println!(
        "closest_corner_margin={:.10} changed={}",
        (exact(near.q.score(a)) - exact(near.q.score(d))) as f64 / ONE as f64,
        !near.beats(near.runner, a, d, 0)
    );
    for b in [0, 1, 4, 8] {
        let start = std::time::Instant::now();
        let result: Vec<_> = cases.iter().map(|case| case.radius(b)).collect();
        let mut radii: Vec<_> = result.iter().map(|r| r.1).collect();
        radii.sort();
        println!(
            "b={b} seconds={:.3} unresolved={} pairs={} radii={radii:?}",
            start.elapsed().as_secs_f64(),
            result.iter().filter(|r| !r.2).count(),
            result.iter().map(|r| r.3).sum::<usize>()
        );
        assert!(result.iter().all(|r| r.2));
        let mut sparse = vec![];
        let mut menu = 0;
        for (case, r) in cases.iter().zip(&result) {
            if r.1 < 0 {
                case.menu_change(b);
                menu += 1;
            }
            if b == 0 && r.1 == 0 {
                sparse.push(case.sparse());
            }
        }
        sparse.sort();
        println!("b={b} menu_only_witness={menu} unit_support={sparse:?}");
        for size in [0, 1, 2, 4, 8, 16, 32] {
            let count = result.iter().filter(|r| r.1 >= size).count();
            let simple = result.iter().filter(|r| r.0 >= size).count();
            let windows = result
                .chunks_exact(24)
                .filter(|block| block.iter().all(|r| r.1 >= size))
                .count();
            println!("b={b} radius={size} simple={simple} cert={count} blocks={windows}");
        }
    }
    Ok(())
}
