//! Signed integer readout section through a real 27B activation.
//! Run with PINNED_GGUF < capture from refine_head.rs. See head-phase.md.
//! The model's activation scale is fixed by an unchanged saturated coordinate.
//! The grid is a counterfactual diagnostic. Its points need not be reachable.
use dreggference_node::{
    bonsai_engine::BonsaiGgufModel,
    gguf_import::{quantize_ptq1_columns, ScaleQuantMode},
};
use std::{
    collections::BTreeMap,
    io::{BufReader, Read},
    path::Path,
};
const N: usize = 248320;
const K: usize = 5120;
const AX: i32 = 128;
const CORNERS: [(i32, i32); 4] = [(-AX, -AX), (-AX, AX), (AX, -AX), (AX, AX)];
struct Input {
    id: usize,
    scale: f32,
    x: Vec<i32>,
    y: Vec<f32>,
}
fn read<const M: usize>(r: &mut impl Read) -> [u8; M] {
    let mut a = [0; M];
    r.read_exact(&mut a).unwrap();
    a
}
fn input(r: &mut impl Read) -> Input {
    let id = u32::from_le_bytes(read(r)) as usize;
    let scale = f32::from_le_bytes(read(r));
    let x = (0..K)
        .map(|_| i16::from_le_bytes(read(r)) as i32)
        .collect::<Vec<_>>();
    let y = (0..N)
        .map(|_| f32::from_le_bytes(read(r)))
        .collect::<Vec<_>>();
    assert!(
        scale > 0.
            && scale.is_finite()
            && x.iter().all(|v| v.abs() <= 511)
            && y.iter().all(|v| v.is_finite())
    );
    assert!(x.iter().any(|v| v.abs() == 511));
    assert!(y.iter().enumerate().all(|(j, &v)| !better(v, j, y[id], id)));
    Input { id, scale, x, y }
}
fn better(a: f32, i: usize, b: f32, j: usize) -> bool {
    a > b || a == b && i < j
}
fn cast(v: i32, p: f32, s: f32) -> f32 {
    let r = (v as f64 * p as f64 * s as f64) as f32;
    assert!(r.is_finite());
    r
}
fn high(x: i32) -> i32 {
    x.div_euclid(4) * 4
}
#[derive(Clone, Copy, Debug)]
struct Baseline {
    id: usize,
    scale: f32,
    a: i32,
    h: i32,
    neg: i32,
    pos: i32,
}
fn base(q: &Input, w: &[i8], scales: &[f32], id: usize) -> Baseline {
    let (mut a, mut h, mut neg, mut pos) = (0, 0, 0, 0);
    for (&x, &z) in q.x.iter().zip(&w[id * K..(id + 1) * K]) {
        let z = z as i32;
        a += x * z;
        h += high(x) * z;
        neg += 3 * z.min(0);
        pos += 3 * z.max(0);
    }
    assert_eq!(cast(a, q.scale, scales[id]).to_bits(), q.y[id].to_bits());
    Baseline {
        id,
        scale: scales[id],
        a,
        h,
        neg,
        pos,
    }
}
#[derive(Clone, Copy)]
struct Plane {
    id: usize,
    scale: f32,
    step: f32,
    a: i32,
    h: i32,
    neg: i32,
    pos: i32,
    xw: i32,
    yw: i32,
    cycle: [[i32; 4]; 2],
}
#[derive(Clone, Copy, Debug)]
struct Score {
    id: usize,
    a: f32,
    h: f32,
    lo: f32,
    hi: f32,
}
type Axes = [Vec<[i32; 4]>; 2];
impl Baseline {
    fn plane(self, q: &Input, w: &[i8], axes: &Axes) -> Plane {
        let mut cycle = [[0; 4]; 2];
        for (k, &z) in w[K * self.id..][..K].iter().enumerate() {
            for r in 0..4 {
                cycle[k % 2][r] += z as i32 * axes[k % 2][k / 2][r];
            }
        }
        let xw = cycle[0][0];
        let yw = cycle[1][0];
        cycle[0][0] = 0;
        cycle[1][0] = 0;
        Plane {
            id: self.id,
            scale: q.scale,
            step: self.scale,
            a: self.a,
            h: self.h,
            neg: self.neg,
            pos: self.pos,
            xw,
            yw,
            cycle,
        }
    }
}
impl Plane {
    fn at(&self, x: i32, y: i32) -> Score {
        let a = self.a + x * self.xw + y * self.yw;
        let h = self.h
            + high(x) * self.xw
            + high(y) * self.yw
            + self.cycle[0][x.rem_euclid(4) as usize]
            + self.cycle[1][y.rem_euclid(4) as usize];
        assert!(h + self.neg <= a && a <= h + self.pos);
        let f = |v| cast(v, self.scale, self.step);
        Score {
            id: self.id,
            a: f(a),
            h: f(h),
            lo: f(h + self.neg),
            hi: f(h + self.pos),
        }
    }
}
type Cell = [usize; 5];
fn evaluate(s: &[Score]) -> Cell {
    fn arg(s: &[Score], f: impl Fn(&Score) -> f32) -> &Score {
        s.iter()
            .reduce(|a, b| if better(f(a), a.id, f(b), b.id) { a } else { b })
            .unwrap()
    }
    let a = arg(s, |v| v.a);
    let h = arg(s, |v| v.h);
    let lo = arg(s, |v| v.lo);
    let mut count = 0;
    let mut sealed = Some(0);
    let mut revealed = 1;
    let mut tied = 0;
    for v in s {
        assert!(v.lo <= v.a && v.a <= v.hi && v.lo <= v.h && v.h <= v.hi);
        if !better(lo.lo, lo.id, v.hi, v.id) {
            count += 1;
        }
        if v.id == a.id {
            continue;
        }
        if better(v.hi, v.id, a.a, a.id) {
            revealed += 1;
        }
        if better(v.hi, v.id, a.lo, a.id) {
            sealed = sealed.map(|n| n + 1);
        }
        if better(v.a, v.id, a.lo, a.id) {
            sealed = None;
        }
        tied += usize::from(v.a == a.a);
    }
    let needed = sealed.unwrap_or(usize::MAX).min(revealed);
    assert!(needed <= count && (needed == 0) == (count == 1));
    [a.id, h.id, count, needed, usize::from(tied > 0)]
}
// The one advice bit chooses whether the checker should open the claimant.
// All opponents are selected from bounds alone. Exact exposed scores must
// come from a trusted computation. The provider never picks a subset.
fn verify_claim(scores: &[Score], claim: &Score, open: bool) -> Option<usize> {
    let t = if open { claim.a } else { claim.lo };
    let mut used = usize::from(open);
    for v in scores {
        if v.id != claim.id && better(v.hi, v.id, t, claim.id) {
            used += 1;
            if better(v.a, v.id, t, claim.id) {
                return None;
            }
        }
    }
    Some(used)
}
fn check(s: &[Score], expected: usize) {
    let winner = s.iter().find(|v| v.id == expected).unwrap();
    let second = s
        .iter()
        .filter(|v| v.id != expected)
        .reduce(|a, b| if better(a.a, a.id, b.a, b.id) { a } else { b })
        .unwrap();
    let mut best = usize::MAX;
    for b in [false, true] {
        best = best.min(verify_claim(s, winner, b).unwrap_or(usize::MAX));
        assert_eq!(verify_claim(s, second, b), None);
    }
    assert_eq!(best, evaluate(s)[3]);
}
fn fixtures(rows: &[Input], w: &[i8], scales: &[f32]) {
    let mut histogram = BTreeMap::new();
    let mut optimized = 0;
    let mut naive = 0;
    let mut counts = vec![];
    for q in rows {
        let scores = (0..N)
            .map(|id| {
                let b = base(q, w, scales, id);
                let f = |v| cast(v, q.scale, scales[id]);
                Score {
                    id,
                    a: f(b.a),
                    h: f(b.h),
                    lo: f(b.h + b.neg),
                    hi: f(b.h + b.pos),
                }
            })
            .collect::<Vec<_>>();
        let c = evaluate(&scores);
        assert_eq!(q.id, c[0]);
        check(&scores, q.id);
        *histogram.entry(c[3]).or_insert(0usize) += 1;
        optimized += c[3];
        naive += if c[2] == 1 { 0 } else { c[2] };
        counts.push(c[3]);
    }
    assert_eq!(naive, 42);
    println!("advised={optimized} baseline={naive} histogram={histogram:?} openings={counts:?}");
}
fn draw(idx: usize, q: &Input, w: &[i8], scales: &[f32]) {
    let mut top: Vec<_> = (0..N).collect();
    top.sort_by(|&a, &b| q.y[b].total_cmp(&q.y[a]).then(a.cmp(&b)));
    let (i, j) = (top[1], top[2]);
    let axes: Axes = std::array::from_fn(|part| {
        (0..K / 2)
            .map(|s| {
                let k = s * 2 + part;
                let x = q.x[k];
                let strength = |id: usize| scales[id] * w[K * id + k] as f32;
                let delta = strength(top[part + 1]) - strength(top[0]);
                let d = if x.abs() > 511 - AX || delta == 0. {
                    0
                } else if delta > 0. {
                    1
                } else {
                    -1
                };
                [
                    d,
                    high(x + d) - high(x),
                    high(x + 2 * d) - high(x),
                    high(x + 3 * d) - high(x),
                ]
            })
            .collect()
    });
    let cols: Vec<_> = (0..N)
        .map(|id| base(q, w, scales, id).plane(q, w, &axes))
        .collect();
    let mut floor = (f32::NEG_INFINITY, N);
    let mut maximum = Vec::with_capacity(N);
    for p in &cols {
        let mut low = p.h;
        let mut high = p.h;
        for (t, d) in [p.xw, p.yw].into_iter().enumerate() {
            let mut mi = i32::MAX;
            let mut ma = i32::MIN;
            for r in 0..4 {
                let lower = -AX * d + p.cycle[t][r];
                let upper = (if r == 0 { AX } else { AX - 4 }) * d + p.cycle[t][r];
                mi = mi.min(lower).min(upper);
                ma = ma.max(lower).max(upper);
            }
            low += mi;
            high += ma;
        }
        let m = cast(low + p.neg, p.scale, p.step);
        if better(m, p.id, floor.0, floor.1) {
            floor = (m, p.id);
        }
        maximum.push(cast(high + p.pos, p.scale, p.step));
    }
    let keep = cols
        .iter()
        .copied()
        .filter(|p| !better(floor.0, floor.1, maximum[p.id], p.id))
        .collect::<Vec<_>>();
    eprintln!(
        "row={idx} contrasts={i},{j} kept={} floor={:?}",
        keep.len(),
        floor
    );
    let full = |x, y| evaluate(&cols.iter().map(|p| p.at(x, y)).collect::<Vec<_>>());
    let mut s = Vec::with_capacity(keep.len());
    let mut fast = |x, y| {
        s.clear();
        s.extend(keep.iter().map(|p| p.at(x, y)));
        evaluate(&s)
    };
    let origin = full(0, 0);
    assert_eq!(origin[0], q.id);
    for (x, y) in CORNERS
        .into_iter()
        .chain([(3, 5), (0, 0), (-5, 4), (-4, 3), (1, 3), (100, -2)])
    {
        let cell = fast(x, y);
        assert_eq!(cell, full(x, y));
        let changed =
            q.x.iter()
                .enumerate()
                .map(|(k, &v)| v + axes[k % 2][k / 2][0] * [x, y][k % 2])
                .collect::<Vec<_>>();
        assert!(changed.iter().all(|v| v.abs() <= 511) && changed.iter().any(|v| v.abs() == 511));
        let direct = keep
            .iter()
            .map(|p| {
                let mut a = 0;
                let mut h = 0;
                for (&v, &t) in changed.iter().zip(&w[p.id * K..][..K]) {
                    a += v * t as i32;
                    h += high(v) * t as i32;
                }
                let fast = p.at(x, y);
                assert_eq!(fast.a.to_bits(), cast(a, q.scale, p.step).to_bits());
                assert_eq!(fast.h.to_bits(), cast(h, q.scale, p.step).to_bits());
                fast
            })
            .collect::<Vec<_>>();
        if keep.len() > 1 {
            check(&direct, cell[0]);
        }
    }
    let mut winners = BTreeMap::new();
    let mut counts = BTreeMap::new();
    let mut needed = BTreeMap::new();
    let mut edges = [0usize; 5];
    let mut wrong = 0usize;
    let mut ties = 0;
    let mut prev = vec![None; (AX * 2 + 1) as usize];
    let mut rows = vec![];
    for y in -AX..=AX {
        let mut runs: Vec<[usize; 6]> = vec![];
        let mut left = None;
        for x in -AX..=AX {
            let v = fast(x, y);
            let k = (x + AX) as usize;
            for old in [left, prev[k]].into_iter().flatten() {
                let old: Cell = old;
                let flip = v[0] != old[0];
                let jump = v[2] != old[2];
                edges[0] += usize::from(flip);
                edges[1] += usize::from(jump);
                edges[2] += usize::from(jump && !flip);
                edges[3] += usize::from(flip && !jump);
                edges[4] += usize::from(v[3] != old[3]);
            }
            left = Some(v);
            prev[k] = Some(v);
            *winners.entry(v[0]).or_insert(0usize) += 1;
            *counts.entry(v[2]).or_insert(0usize) += 1;
            *needed.entry(v[3]).or_insert(0usize) += 1;
            wrong += usize::from(v[0] != v[1]);
            ties += v[4];
            if let Some(last) = runs.last_mut() {
                if last[1..] == v {
                    last[0] += 1;
                    continue;
                }
            }
            runs.push([1, v[0], v[1], v[2], v[3], v[4]]);
        }
        rows.push(runs);
    }
    let histogram =
        |m: BTreeMap<usize, usize>| m.into_iter().map(|(k, v)| [k, v]).collect::<Vec<_>>();
    eprintln!("winners={winners:?} counts={counts:?} needed={needed:?} wrong={wrong} ties={ties} edges={edges:?}");
    println!(
        "{{\"row\":{idx},\"coordinates\":[{i},{j}],\"origin\":[{},{}],\"origin_cell\":{origin:?},",
        0, 0
    );
    println!(
        "\"x_min\":-128,\"x_max\":128,\"y_min\":-128,\"y_max\":128,\"screen_survivors\":{},",
        keep.len()
    );
    println!(
        "\"winner_histogram\":{:?},\"survivor_histogram\":{:?},\"min_exact_histogram\":{:?},",
        histogram(winners),
        histogram(counts),
        histogram(needed)
    );
    println!("\"coarse_wrong\":{wrong},\"tie_cells\":{ties},\"edge_counts\":{edges:?},");
    println!("\"runs\":[");
    for (k, runs) in rows.iter().enumerate() {
        println!("{}{runs:?}", if k == 0 { "" } else { "," });
    }
    println!("]}}");
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().collect();
    let mut f = BufReader::new(std::io::stdin());
    let rows: Vec<_> = (0..72).map(|_| input(&mut f)).collect();
    assert_eq!(f.read(&mut [0])?, 0);
    let model = BonsaiGgufModel::load(Path::new(&args[1]), true)?;
    let head = &model.lm_head;
    assert_eq!((head.k, head.n), (K, N));
    let mut w = quantize_ptq1_columns(&head.raw_blocks, K, N, ScaleQuantMode::ColMaxNorm7)?;
    for (v, &t) in w.trits.chunks_mut(128).zip(&w.group_scales) {
        assert!(t <= 127);
        for a in v {
            *a *= t as i8;
        }
    }
    assert!(w.col_scales.iter().all(|&v| v >= 0. && v.is_finite()));
    if args.get(2).is_some_and(|v| v == "fixtures") {
        fixtures(&rows, &w.trits, &w.col_scales);
        return Ok(());
    }
    let idx: usize = args.get(2).map_or(Ok(25), |s| s.parse())?;
    draw(idx, &rows[idx], &w.trits, &w.col_scales);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn least_openings_in_independent_interval_model() {
        let mut triples = vec![];
        for l in -1..=1 {
            for a in l..=1 {
                for h in a..=1 {
                    triples.push((l, a, h));
                }
            }
        }
        let mut cases = 0;
        for x in &triples {
            for y in &triples {
                for z in &triples {
                    let scores = std::array::from_fn::<_, 3, _>(|id| {
                        let &(l, a, h) = [x, y, z][id];
                        Score {
                            id,
                            lo: l as f32,
                            a: a as f32,
                            h: a as f32,
                            hi: h as f32,
                        }
                    });
                    let v = evaluate(&scores);
                    check(&scores, v[0]);
                    let w = &scores[v[0]];
                    let best = (0u32..8)
                        .filter(|mask| {
                            let fixed = |i: usize| mask & (1 << i) != 0;
                            let lower = if fixed(w.id) { w.a } else { w.lo };
                            scores.iter().all(|s| {
                                s.id == w.id
                                    || !better(
                                        if fixed(s.id) { s.a } else { s.hi },
                                        s.id,
                                        lower,
                                        w.id,
                                    )
                            })
                        })
                        .map(|m| m.count_ones() as usize)
                        .min()
                        .unwrap();
                    assert_eq!(v[3], best);
                    cases += 1;
                }
            }
        }
        assert_eq!(cases, 1000);
    }
}
