// Can exact scores at previous hidden vectors screen the whole vocabulary?
// Same capture and node linkage as refine_head.rs. See reuse-head.md.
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
const M: usize = 72;
const P: i64 = 511 * 127 * K as i64;
const C: i64 = 1 << 16;
struct Row {
    winner: usize,
    step: f32,
    x: Vec<i16>,
    logits: Vec<f32>,
}
fn get<const B: usize>(r: &mut impl Read) -> [u8; B] {
    let mut b = [0; B];
    r.read_exact(&mut b).unwrap();
    b
}

#[allow(dead_code)]
mod dense {
    include!("refine_head.rs");
    // Compute all prior scores once, including those omitted in screen-only
    // simulations. This also supplies the independent differential oracle.
    pub fn generate(w: &[i8], sum: &[i32], rows: &[super::Row]) -> Vec<Vec<i32>> {
        use super::{K, N};
        assert!(is_x86_feature_detected!("avx512vnni"));
        assert_eq!(w.len(), N * K);
        let mut scores = Vec::new();
        for batch in rows.chunks_exact(8) {
            let plane = |s| {
                batch
                    .iter()
                    .map(|r| {
                        r.x.iter()
                            .map(|&x| ((x + 512) >> s) as u8)
                            .collect::<Vec<_>>()
                    })
                    .collect::<Vec<_>>()
            };
            let (lo, hi) = (plane(0), plane(8));
            let mut out = vec![0i32; N * 8];
            for (j, y) in out.chunks_exact_mut(8).enumerate() {
                // SAFETY: VNNI enabled, tile sees exactly K bytes in each of
                // eight inputs and one K-byte weight column, output has length 8.
                unsafe {
                    tile::<true>(&w[j * K..(j + 1) * K], &lo, &hi, y);
                }
                for v in y {
                    *v -= 512 * sum[j];
                }
            }
            for i in 0..8 {
                scores.push(out.chunks_exact(8).map(|v| v[i]).collect());
            }
        }
        scores
    }
}
fn dot(a: &[i16], b: &[i16]) -> i64 {
    a.iter()
        .zip(b)
        .map(|(&x, &y)| i64::from(x) * i64::from(y))
        .sum()
}
fn wins(x: f32, i: usize, y: f32, j: usize) -> bool {
    x > y || x == y && i < j
}
fn rescale(v: i64, step: f32, w: f32) -> f32 {
    (v as f64 * f64::from(step) * f64::from(w)) as f32
}
fn threshold(step: f32, w: f32, top: f32, j: usize, winner: usize) -> i64 {
    // First legal integer winning under the actual binary32 tie order. P+1
    // signals an empty interval. A global integer cap is independently valid.
    let better = |v: i64| wins(rescale(v, step, w), j, top, winner);
    let (mut lo, mut hi) = (-P, P + 1);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if better(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}
fn sq(x: i64) -> i128 {
    i128::from(x) * i128::from(x)
}
struct Anchor {
    d: i64,
    r: i64,
    a: i64,
}
impl Anchor {
    fn new(x: &[i16], u: &[i16]) -> Self {
        let d = dot(u, u);
        let r = dot(x, u);
        let a = d * dot(x, x) - r * r;
        assert!(d > 0 && a >= 0);
        Self { d, r, a }
    }
    fn possible(&self, s: i32, w2: i64, t: i64) -> bool {
        if t > P {
            return false;
        }
        let s = i64::from(s);
        let gap = t * self.d - self.r * s;
        gap <= 0 || sq(gap) <= i128::from(self.a) * i128::from(self.d * w2 - s * s)
    }
}
// The float solve suggests coefficients only. Recompute the entire residual
// exactly, so inaccuracy affects cost but can never authorize an incorrect ID.
struct Span {
    terms: Vec<(usize, i64)>,
    residual2: i128,
}
impl Span {
    fn fit(x: &[i16], rows: &[Row], ids: &[usize]) -> Self {
        let n = ids.len();
        let mut l = vec![vec![0.; n]; n];
        let mut a = vec![0.; n];
        for (i, &id) in ids.iter().enumerate() {
            let u = &rows[id].x;
            for j in 0..=i {
                let v =
                    dot(u, &rows[ids[j]].x) as f64 - (0..j).map(|k| l[i][k] * l[j][k]).sum::<f64>();
                l[i][j] = if j == i {
                    assert!(v > 0.);
                    v.sqrt()
                } else {
                    v / l[j][j]
                };
            }
            a[i] = (dot(u, x) as f64 - (0..i).map(|k| l[i][k] * a[k]).sum::<f64>()) / l[i][i];
        }
        for i in (0..n).rev() {
            a[i] = (a[i] - (i + 1..n).map(|k| l[k][i] * a[k]).sum::<f64>()) / l[i][i];
        }
        let terms = ids
            .iter()
            .zip(a)
            .map(|(&id, v)| {
                let q = (v * C as f64).round() as i64;
                assert!(q.abs() <= 4 * C);
                (id, q)
            })
            .collect::<Vec<_>>();
        let residual2 = (0..K)
            .map(|k| {
                sq(C * i64::from(x[k])
                    - terms
                        .iter()
                        .map(|&(id, a)| a * i64::from(rows[id].x[k]))
                        .sum::<i64>())
            })
            .sum::<i128>();
        Self { terms, residual2 }
    }
    fn possible(&self, scores: &[Vec<i32>], w2: &[i64], t: &[i64]) -> Vec<bool> {
        let mut p = vec![0i64; N];
        for &(id, a) in &self.terms {
            for (acc, &v) in p.iter_mut().zip(&scores[id]) {
                *acc += a * i64::from(v);
            }
        }
        (0..N)
            .map(|j| {
                let gap = C * t[j] - p[j];
                t[j] <= P && (gap <= 0 || sq(gap) <= self.residual2 * i128::from(w2[j]))
            })
            .collect()
    }
}
// Sweep normalized query directions from a close greedy decision to its
// predecessor. These are constructed readout probes, not model trajectories.
fn line(
    i: usize,
    rows: &[Row],
    w: &[i8],
    w2: &[i64],
    scales: &[f32],
    scores: &[Vec<i32>],
    sums: &[i32],
) {
    const D: i64 = 524288;
    let (x, u) = (&rows[i], &rows[i - 1]);
    let tail = w2
        .iter()
        .map(|&s| {
            let v = s * K as i64;
            let a = v.isqrt();
            (a + i64::from(a * a < v) + 1) / 2
        })
        .collect::<Vec<i64>>();
    let mut q_old = x.x.clone();
    let mut centers = vec![0i64; N];
    let mut previous = x.winner;
    let mut flips = 0;
    let mut max_work = 0;
    let mut total = 0;
    let mut controls = Vec::new();
    let mut witnesses = Vec::new();
    let mut first = None;
    let mut first_bin = None;
    let mut n_changes = 0;
    let residual = |a: i64, m: i64| (a.signum() * ((a.abs() * 511 + m / 2) / m)) as i16;
    // Sample densely near the endpoint and the crossing predicted from the
    // two endpoint winners. No claims for points between sampled ticks.
    let delta = |r: usize| {
        f64::from(scores[r][x.winner]) * f64::from(scales[x.winner])
            - f64::from(scores[r][u.winner]) * f64::from(scales[u.winner])
    };
    let pivot = (D as f64 * delta(i) / (delta(i) - delta(i - 1))).round() as i64;
    let mut seq = (0..=1024)
        .map(|n| n * 64)
        .chain((9..=64).map(|n| n * (D / 64)))
        .chain((pivot - 512).max(0)..=(pivot + 512).min(D))
        .collect::<Vec<_>>();
    seq.sort_unstable();
    seq.dedup();
    println!(
        r#"{{"base":{i},"to":{},"denominator":{D},"pivot":{pivot},"samples":["#,
        i - 1
    );
    for (row, &n) in seq.iter().enumerate() {
        let mix = |a: i64, b: i64| (D - n) * a + n * b;
        let z =
            x.x.iter()
                .zip(&u.x)
                .map(|(&a, &b)| mix(i64::from(a), i64::from(b)))
                .collect::<Vec<_>>();
        let m = z.iter().map(|v| v.abs()).max().unwrap();
        assert!(m > 0);
        let q = z.iter().map(|&v| residual(v, m)).collect::<Vec<_>>();
        assert_eq!(q.iter().map(|v| v.abs()).max(), Some(511));
        let changed = q.iter().zip(&q_old).filter(|(a, b)| a != b).count();
        let movement = q
            .iter()
            .zip(&q_old)
            .map(|(a, b)| a.abs_diff(*b) as usize)
            .sum::<usize>();
        n_changes += movement;
        if movement != 0 && first_bin.is_none() {
            first_bin = Some(n);
        }
        let t = n as f64 / D as f64;
        let step = ((1. - t).mul_add(x.step as f64, t * u.step as f64)
            * (m as f64 / (511 * D) as f64)) as f32;
        assert!(step.is_finite() && step > 0.);
        let scale = |s, j: usize| rescale(s, step, scales[j]);
        let exact = |j: usize| {
            q.iter()
                .zip(&w[j * K..(j + 1) * K])
                .map(|(&v, &b)| i32::from(v) * i32::from(b))
                .sum::<i32>() as i64
        };
        let mut center_best = f32::NEG_INFINITY;
        let mut guess = 0;
        for j in 0..N {
            let score = 511 * mix(i64::from(scores[i][j]), i64::from(scores[i - 1][j]));
            centers[j] = score.div_euclid(m);
            let estimate = scale(centers[j], j);
            if estimate > center_best {
                center_best = estimate;
                guess = j;
            }
        }
        let lower = scale(exact(guess), guess);
        let mut best = lower;
        let mut winner = guess;
        let mut needed = 1;
        let mut overlap = 1;
        // Count upper bounds versus exact guessed score. Every candidate dot
        // is opened, even when another refined dot has raised the best score.
        let guess_lower = scale(centers[guess] - tail[guess], guess);
        let exact_endpoint = n == 0 || n == D;
        for j in 0..N {
            if j == guess {
                continue;
            }
            let ub = scale(centers[j] + tail[j], j);
            overlap += usize::from(wins(ub, j, guess_lower, guess));
            if wins(ub, j, lower, guess) {
                needed += 1;
                let val = scale(exact(j), j);
                assert!(val <= ub);
                if wins(val, j, best, winner) {
                    best = val;
                    winner = j;
                }
            }
        }
        if exact_endpoint {
            let endpoint = if n == 0 { i } else { i - 1 };
            assert_eq!(q, rows[endpoint].x);
            assert_eq!(step.to_bits(), rows[endpoint].step.to_bits());
            assert_eq!(winner, rows[endpoint].winner);
        }
        // Independent direct integer readout on a subgrid and every detected
        // decision change. Check both interval endpoints for all columns.
        if n % (D / 64) == 0 || previous != winner {
            controls.push(Row {
                winner,
                step,
                x: q.clone(),
                logits: vec![best],
            });
            witnesses.push((n, m));
        }
        if previous != winner {
            flips += 1;
            if first.is_none() {
                first = Some(n);
            }
        }
        let gap = scale(exact(x.winner), x.winner)
            - scale(
                exact(if i == 19 { 46368 } else { 8160 }),
                if i == 19 { 46368 } else { 8160 },
            );
        let endpoint_gap = scale(exact(x.winner), x.winner) - scale(exact(u.winner), u.winner);
        max_work = max_work.max(needed);
        total += needed;
        println!(
            "[{n},{changed},{movement},{winner},{guess},{needed},{overlap},{gap},{endpoint_gap}]{}",
            if row + 1 < seq.len() { "," } else { "" }
        );
        previous = winner;
        q_old = q;
    }
    let verified = controls.len();
    let pad = controls.len().next_multiple_of(8);
    controls.resize_with(pad, || Row {
        winner: 0,
        step: 1.,
        x: vec![0; K],
        logits: vec![],
    });
    let oracle = dense::generate(w, sums, &controls);
    for ((r, v), (n, m)) in controls.iter().zip(&oracle).zip(witnesses) {
        let mut best_dense = f32::NEG_INFINITY;
        let mut id = 0;
        for j in 0..N {
            let center = (511
                * ((D - n) * i64::from(scores[i][j]) + n * i64::from(scores[i - 1][j])))
            .div_euclid(m);
            assert!((i64::from(v[j]) - center).abs() <= tail[j]);
            let y = rescale(i64::from(v[j]), r.step, scales[j]);
            if y > best_dense {
                best_dense = y;
                id = j;
            }
        }
        assert_eq!(
            (best_dense.to_bits(), id),
            (r.logits[0].to_bits(), r.winner)
        );
    }
    println!(
        r#"],"first_changed_coordinate_n":{},"first_changed_decision_n":{},"decision_changes":{flips},"sum_observed_unit_changes":{n_changes},"worst_dots":{max_work},"total_dots":{total},"dense_controls":{verified}}}"#,
        first_bin.unwrap(),
        first.unwrap()
    );
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut f = BufReader::new(std::io::stdin());
    let rows = (0..M)
        .map(|_| Row {
            winner: u32::from_le_bytes(get(&mut f)) as usize,
            step: f32::from_le_bytes(get(&mut f)),
            x: (0..K).map(|_| i16::from_le_bytes(get(&mut f))).collect(),
            logits: (0..N).map(|_| f32::from_le_bytes(get(&mut f))).collect(),
        })
        .collect::<Vec<_>>();
    assert_eq!(f.read(&mut [0])?, 0);
    for row in &rows {
        assert!(
            row.step.is_finite()
                && row.step > 0.
                && row.winner < N
                && row.x.iter().all(|x| (-511..=511).contains(x))
        );
    }
    let model = BonsaiGgufModel::load(Path::new(&std::env::args().nth(1).unwrap()), true)?;
    let head = &model.lm_head;
    assert_eq!((head.k, head.n), (K, N));
    let mut w = quantize_ptq1_columns(&head.raw_blocks, K, N, ScaleQuantMode::ColMaxNorm7)?;
    for (chunk, &s) in w.trits.chunks_mut(128).zip(&w.group_scales) {
        assert!(s <= 127);
        for v in chunk {
            *v *= s as i8;
        }
    }
    let weights = &w.trits;
    let scales = &w.col_scales;
    assert!(scales.iter().all(|s| s.is_finite() && *s >= 0.));
    let sums = weights
        .chunks_exact(K)
        .map(|v| v.iter().map(|&x| i32::from(x)).sum::<i32>())
        .collect::<Vec<_>>();
    let w2 = weights
        .chunks_exact(K)
        .map(|v| v.iter().map(|&x| i64::from(x).pow(2)).sum::<i64>())
        .collect::<Vec<_>>();
    let scores = dense::generate(weights, &sums, &rows);
    assert_eq!(scores.len(), M);
    let cos = |i: usize, j: usize| {
        let (x, u) = (&rows[i].x, &rows[j].x);
        dot(x, u) as f64 / ((dot(x, x) as f64 * dot(u, u) as f64).sqrt())
    };
    println!(
        r#"{{"population": [72,248320,5120], "scope": "72 sequential positions in three consecutive 24-draw prompts. Each count includes the claimed winner. Exact integer products reproduced all logits. No timing or trust claims. See reuse-head.md.","#
    );
    println!(
        r#""counts": ["norm_only","previous_in_prompt","nearest_all_prior","all_prior_span","every_eighth_span","last_eighth_anchor","all_prior_intersect"], "rows": ["#
    );
    let mut total = [0usize; 7];
    for (i, q) in rows.iter().enumerate() {
        let x2 = dot(&q.x, &q.x);
        assert!(x2 > 0);
        let c = q.winner;
        let top = q.logits[c];
        let norm = (x2 as f64).sqrt();
        let near = (0..i).max_by(|&a, &b| cos(i, a).total_cmp(&cos(i, b)));
        let anchors = (0..i)
            .map(|d| Anchor::new(&q.x, &rows[d].x))
            .collect::<Vec<_>>();
        let span = Span::fit(&q.x, &rows, &(0..i).collect::<Vec<_>>());
        let fixed = Span::fit(&q.x, &rows, &(0..i).step_by(8).collect::<Vec<_>>());
        let threshold_for = |j: usize| threshold(q.step, scales[j], top, j, c);
        let t = (0..N).map(threshold_for).collect::<Vec<_>>();
        let many = span.possible(&scores, &w2, &t);
        let few = fixed.possible(&scores, &w2, &t);
        let mut count = [1usize; 7];
        let mut runner = if c == 0 { 1 } else { 0 };
        for j in 0..N {
            let exact = i64::from(scores[i][j]);
            let y = rescale(exact, q.step, scales[j]);
            assert_eq!(y.to_bits(), q.logits[j].to_bits());
            assert!(y.is_finite() && exact.abs() <= P && exact < t[j]);
            if j == c {
                continue;
            }
            if wins(y, j, q.logits[runner], runner) {
                runner = j;
            }
            let pass = |a: usize, cut: i64| anchors[a].possible(scores[a][j], w2[j], cut);
            let norm_only =
                t[j] <= P && (t[j] <= 0 || sq(t[j]) <= i128::from(x2) * i128::from(w2[j]));
            let prev = i % 24 == 0 || pass(i - 1, t[j]);
            let nearest = near.is_none_or(|a| pass(a, t[j]));
            let latest = i % 8 == 0 || pass(i - i % 8, t[j]);
            let intersect = norm_only && (0..i).all(|a| pass(a, t[j]));
            for (v, b) in count.iter_mut().zip([
                norm_only,
                prev,
                nearest,
                many[j],
                i % 8 == 0 || few[j],
                latest,
                intersect,
            ]) {
                *v += usize::from(b);
            }
        }
        // A false claim must never let the true maximum escape refinement.
        let cut = threshold(q.step, scales[c], q.logits[runner], c, runner);
        assert!(i64::from(scores[i][c]) >= cut);
        assert!((0..i).all(|a| anchors[a].possible(scores[a][c], w2[c], cut)));
        for fit in [&span, &fixed] {
            let p = fit
                .terms
                .iter()
                .map(|&(a, r)| r * i64::from(scores[a][c]))
                .sum::<i64>();
            assert!(C * cut <= p || sq(C * cut - p) <= fit.residual2 * i128::from(w2[c]));
        }
        let residual = (span.residual2 as f64).sqrt() / C as f64 / norm;
        for j in 0..7 {
            total[j] += count[j];
        }
        println!(
            r#"{{"index":{i},"prior_cosine":{},"best_cosine":{},"relative_span_residual":{residual:.8},"exact_rows":{count:?}}}{}"#,
            if i % 24 == 0 {
                "null".to_string()
            } else {
                format!("{:.8}", cos(i, i - 1))
            },
            near.map_or("null".to_string(), |j| format!("{:.8}", cos(i, j))),
            if i + 1 < M { "," } else { "" }
        );
    }
    println!(r#"],"totals":{total:?},"#);
    println!(
        r#""line_columns":["n","changed_coordinates","l1_steps","winner","center_guess","exact_dots","upper_above_guess_lower","original_minus_vulkan_rival","base_minus_previous_winner"],"lines":["#
    );
    for i in [19, 25] {
        if i != 19 {
            println!(",");
        }
        line(i, &rows, weights, &w2, scales, &scores, &sums);
    }
    println!("]}}");
    Ok(())
}
