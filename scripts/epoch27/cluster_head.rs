// Static geometric screening of the full portable 27B readout. See cluster-head.md.
// Same node rlib and private inputs as refine_head.rs. Export local Gumbel
// diagnostics only when asked. No query or answer participates in clustering.
use dreggference_node::{
    bonsai_engine::BonsaiGgufModel,
    gguf_import::{quantize_ptq1_columns, ScaleQuantMode},
};
use std::{
    fs::File,
    io::{BufReader, BufWriter, Read, Write},
    path::Path,
    time::Instant,
};
const N: usize = 248320;
const K: usize = 5120;
const G: usize = 1024;
const F: usize = 32;
const Q: i64 = 1i64 << 38;
const L: i64 = 1i64 << 18;
fn read<const B: usize>(f: &mut impl Read) -> [u8; B] {
    let mut a = [0; B];
    f.read_exact(&mut a).unwrap();
    a
}
fn root(x: i128) -> i64 {
    let r = x.isqrt();
    i64::try_from(r + i128::from(r * r < x)).unwrap()
}
fn norm(x: &[i16]) -> i64 {
    root(x.iter().map(|&a| i128::from(a).pow(2)).sum())
}
fn dot(a: &[i16], b: &[i16]) -> i64 {
    assert_eq!(a.len(), b.len());
    a.iter()
        .zip(b)
        .map(|(&x, &y)| i64::from(x) * i64::from(y))
        .sum()
}
fn scale(raw: i64, step: f32, s: f32) -> f32 {
    (raw as f64 * f64::from(step) * f64::from(s)) as f32
}
fn upper(y: i64, step: f32) -> f32 {
    // If binary64 rounded the scaled integer down, move upward one ULP.
    let v = y as f64;
    let u = if (v as i64) < y { v.next_up() } else { v };
    (u / (Q as f64) * f64::from(step)) as f32
}
fn wins(a: f32, i: usize, b: f32, j: usize) -> bool {
    a > b || (a == b && i < j)
}
struct Group {
    ids: Vec<usize>,
    center: Vec<i16>,
    last: i64,
}
fn partition(w: &[i8], scales: &[f32]) -> Vec<Vec<usize>> {
    // A signed sketch folds each 32-coordinate stripe into one feature vector.
    let mut seed = 72194u64;
    let signs = (0..K)
        .map(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            if seed & 1 == 0 {
                1i32
            } else {
                -1
            }
        })
        .collect::<Vec<_>>();
    let features = w
        .chunks_exact(K)
        .zip(scales)
        .map(|(v, &scale)| {
            let mut h = [0i32; F];
            for (r, s) in v.chunks_exact(F).zip(signs.chunks_exact(F)) {
                for i in 0..F {
                    h[i] += i32::from(r[i]) * s[i];
                }
            }
            h.map(|x| f64::from(x) * f64::from(scale))
        })
        .collect::<Vec<_>>();
    let mut splits = vec![(0..N).collect::<Vec<_>>()];
    let mut score = vec![0.; N];
    while splits.len() < G {
        let mut next = vec![];
        for mut a in splits {
            let mid = a.len() / 2;
            let mut mu = [0.; F];
            let mut m2 = [0.; F];
            for &j in &a {
                for k in 0..F {
                    let v = features[j][k];
                    mu[k] += v;
                    m2[k] += v * v;
                }
            }
            let energy = |k: usize| m2[k] - mu[k] * mu[k] / a.len() as f64;
            let axis = (0..F)
                .max_by(|&k, &l| energy(k).total_cmp(&energy(l)))
                .unwrap();
            let mut dir = [0.; F];
            dir[axis] = 1.;
            // Equal-sized median splits, with two mean-difference updates.
            for pass in 0..3 {
                for &j in &a {
                    score[j] = (0..F).map(|k| dir[k] * features[j][k]).sum::<f64>();
                }
                a.select_nth_unstable_by(mid, |&j, &k| {
                    score[j].total_cmp(&score[k]).then(j.cmp(&k))
                });
                if pass < 2 {
                    dir = [0.; F];
                    for &j in &a[..mid] {
                        for k in 0..F {
                            dir[k] += features[j][k];
                        }
                    }
                    for k in 0..F {
                        dir[k] = (mu[k] - dir[k]) / (a.len() - mid) as f64 - dir[k] / mid as f64;
                    }
                }
            }
            let right = a.split_off(mid);
            next.push(a);
            next.push(right);
        }
        splits = next;
    }
    splits
}
fn index(w: &[i8], scales: &[i64], splits: Vec<Vec<usize>>) -> (Vec<Group>, Vec<i64>) {
    let mut r = vec![-1; N];
    let mut groups = Vec::new();
    for mut ids in splits {
        let mut center = vec![0i64; K];
        for &j in &ids {
            for (v, &z) in center.iter_mut().zip(&w[j * K..(j + 1) * K]) {
                *v += scales[j] * i64::from(z);
            }
        }
        let den = ids.len() as i64 * L;
        let center = center
            .into_iter()
            .map(|v| i16::try_from((v + den / 2).div_euclid(den)).unwrap())
            .collect::<Vec<_>>();
        for &j in &ids {
            let mut total = 0i128;
            for (&a, &z) in center.iter().zip(&w[j * K..(j + 1) * K]) {
                let diff = i64::from(z) * scales[j] - i64::from(a) * L;
                total += i128::from(diff).pow(2);
            }
            assert_eq!(r[j], -1);
            r[j] = root(total);
        }
        ids.sort_unstable_by_key(|&j| (r[j], j));
        let last = r[*ids.last().unwrap()];
        groups.push(Group { ids, center, last });
    }
    assert_eq!(groups.len(), G);
    assert!(r.iter().all(|v| *v >= 0));
    (groups, r)
}

// Starting from a verified high-plane product, pay for a 128-weight block
// only if Cauchy still cannot eliminate this challenger. The sorted arm
// models a static per-token order by descending block energy.
fn prefix_cost(
    z: &[i16],
    v: &[i8],
    base: i64,
    step: f32,
    s: f32,
    j: usize,
    top: f32,
    c: usize,
    target: f32,
) -> [usize; 2] {
    let energy = v
        .chunks_exact(128)
        .map(|block| block.iter().map(|&x| i64::from(x).pow(2)).sum::<i64>())
        .collect::<Vec<_>>();
    let mut order = (0..K / 128).collect::<Vec<_>>();
    [false, true].map(|sorted| {
        if sorted {
            order.sort_by_key(|&i| -energy[i]);
        }
        let mut remaining: i64 = energy.iter().sum();
        let mut zn = z.iter().map(|&x| i64::from(x).pow(2)).sum::<i64>();
        let mut known = base;
        for (n, &k) in order.iter().enumerate() {
            let b = scale((known + (remaining * zn).isqrt()).div_euclid(2), step, s);
            assert!(target <= b);
            if !wins(b, j, top, c) {
                return n;
            }
            for i in k * 128..(k + 1) * 128 {
                known += i64::from(v[i]) * i64::from(z[i]);
                zn -= i64::from(z[i]).pow(2);
            }
            remaining -= energy[k];
        }
        assert_eq!(known % 2, 0);
        assert_eq!(scale(known / 2, step, s).to_bits(), target.to_bits());
        K / 128
    })
}
const LABELS: [&str; 14] = [
    "cluster_max_rows",
    "sorted_rows",
    "coarse_8bit_rows",
    "coarse_and_sorted",
    "coarse_centered_cauchy",
    "coarse_centered_zero_center",
    "coarse_and_centered_cauchy",
    "surviving_clusters",
    "sorted_prefix_probes",
    "oracle_max_rows",
    "coarse_and_zero_center",
    "challenger_full_blocks",
    "challenger_prefix_blocks",
    "challenger_energy_sorted_blocks",
];
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().collect();
    let model = BonsaiGgufModel::load(Path::new(&args[1]), true)?;
    let t = Instant::now();
    let head = &model.lm_head;
    assert_eq!((head.k, head.n), (K, N));
    let mut w = quantize_ptq1_columns(&head.raw_blocks, K, N, ScaleQuantMode::ColMaxNorm7)?;
    for (block, &s) in w.trits.chunks_mut(128).zip(&w.group_scales) {
        assert!(s <= 127);
        for z in block {
            *z *= s as i8;
        }
    }
    let scales = &w.col_scales;
    let s = scales
        .iter()
        .map(|&x| {
            let v = f64::from(x) * Q as f64;
            assert!(v.fract() == 0. && (1.0..(1 << 26) as f64).contains(&v));
            v as i64
        })
        .collect::<Vec<_>>();
    let w = &w.trits;
    let mut pos = vec![];
    let mut sum = vec![];
    let mut wn = vec![];
    for v in w.chunks_exact(K) {
        pos.push(v.iter().map(|&z| i64::from(z.max(0))).sum::<i64>());
        sum.push(v.iter().map(|&z| i64::from(z)).sum::<i64>());
        wn.push(root(v.iter().map(|&z| i128::from(z).pow(2)).sum()));
    }
    eprintln!("weight metadata {:?}", t.elapsed());
    let grouping = args.get(3).map_or("sketch", |s| s.as_str());
    let splits = match grouping {
        "sketch" | "--export" => partition(w, scales),
        "scale" | "id" => {
            let mut order = (0..N).collect::<Vec<_>>();
            if grouping == "scale" {
                order.sort_by_key(|&j| s[j]);
            }
            (0..G)
                .map(|g| order[g * N / G..(g + 1) * N / G].to_vec())
                .collect()
        }
        _ => panic!("expected sketch, id, scale or --export"),
    };
    eprintln!("cluster assignment {:?}", t.elapsed());
    let mut ids = vec![0u16; N];
    for (g, members) in splits.iter().enumerate() {
        for &j in members {
            ids[j] = g as u16;
        }
    }
    let export = args.get(3).is_some_and(|a| a == "--export");
    if export {
        let mut out = BufWriter::new(File::create("ids.u16")?);
        for &v in &ids {
            out.write_all(&v.to_le_bytes())?;
        }
        out.flush()?;
    }
    let (groups, r) = index(w, &s, splits);
    eprintln!("full index {:?}", t.elapsed());
    let mut bounds = if export {
        Some(BufWriter::new(File::create("bounds.f32")?))
    } else {
        None
    };
    let mut f = BufReader::new(std::io::stdin());
    let mut coarse = BufReader::new(File::open(&args[2])?);
    let mut totals = [0usize; LABELS.len()];
    println!(r#"{{"grouping":"{grouping}","columns":{LABELS:?},"rows":["#);
    for q in 0..72 {
        let c = u32::from_le_bytes(read(&mut f)) as usize;
        let step = f32::from_le_bytes(read(&mut f));
        let x = (0..K)
            .map(|_| i16::from_le_bytes(read(&mut f)))
            .collect::<Vec<_>>();
        let y = (0..N)
            .map(|_| f32::from_le_bytes(read(&mut f)))
            .collect::<Vec<_>>();
        let p = (0..N)
            .map(|_| i64::from(i32::from_le_bytes(read(&mut coarse))))
            .collect::<Vec<_>>();
        assert!(
            c < N && step.is_finite() && step > 0. && x.iter().all(|v| (-511..=511).contains(v))
        );
        let z = x
            .iter()
            .map(|v| 2 * v.rem_euclid(4) - 3)
            .collect::<Vec<_>>();
        let xn = norm(&x);
        let zn = norm(&z);
        let top = y[c];
        let runner = (0..N)
            .filter(|&j| j != c)
            .max_by(|&a, &b| y[a].total_cmp(&y[b]).then(b.cmp(&a)))
            .unwrap();
        let exact_c = w[c * K..(c + 1) * K]
            .iter()
            .zip(&x)
            .map(|(&a, &b)| i64::from(a) * i64::from(b))
            .sum::<i64>();
        assert_eq!(scale(exact_c, step, scales[c]).to_bits(), top.to_bits());
        let mut counts = [0usize; LABELS.len()];
        for g in &groups {
            let a = dot(&g.center, &x) * L;
            let b = dot(&g.center, &z) * L;
            let bound = upper(a + xn * g.last, step);
            if let Some(f) = bounds.as_mut() {
                f.write_all(&bound.to_le_bytes())?;
            }
            // Equal-score ties retained here, because the sorted prefix
            // depends on radius, while the exact tie order depends on ID.
            let split = g.ids.partition_point(|&j| {
                counts[8] += 1;
                upper(a + xn * r[j], step) < top
            });
            counts[0] += usize::from(bound >= top) * g.ids.len();
            counts[7] += usize::from(bound >= top);
            let mut oracle = false;
            for (k, &j) in g.ids.iter().enumerate() {
                let ub = upper(a + xn * r[j], step);
                assert_eq!(k >= split, ub >= top);
                let coarse = scale(4 * p[j] + 3 * pos[j], step, scales[j]);
                let residual = 8 * p[j] + 3 * sum[j];
                let corr = (residual * s[j] + b + zn * r[j]).div_euclid(2 * s[j]);
                let plain = (residual + zn * wn[j]).div_euclid(2);
                let refined = scale(corr, step, scales[j]);
                let zero = scale(plain, step, scales[j]);
                assert!(y[j].is_finite() && !wins(y[j], j, top, c));
                assert!(
                    y[j] <= ub && ub <= bound && y[j] <= coarse && y[j] <= refined && y[j] <= zero
                );
                let retain = |u: f32| j == c || wins(u, j, top, c);
                if j == c {
                    // A claimed runner-up must not suppress the true winner.
                    let false_top = y[runner];
                    assert!(wins(y[c], c, false_top, runner));
                    assert!(wins(
                        ub.min(coarse).min(refined).min(zero),
                        c,
                        false_top,
                        runner
                    ));
                }
                counts[10] += usize::from(retain(coarse.min(zero)));
                if j != c && retain(coarse) {
                    let costs = prefix_cost(
                        &z,
                        &w[j * K..(j + 1) * K],
                        residual,
                        step,
                        scales[j],
                        j,
                        top,
                        c,
                        y[j],
                    );
                    counts[11] += K / 128;
                    counts[12] += costs[0];
                    counts[13] += costs[1];
                }
                oracle |= retain(y[j]);
                let flags = [
                    retain(ub),
                    retain(coarse),
                    retain(coarse.min(ub)),
                    retain(refined),
                    retain(zero),
                    retain(coarse.min(refined)),
                ];
                for (dst, v) in counts[1..7].iter_mut().zip(flags) {
                    *dst += usize::from(v);
                }
            }
            counts[9] += usize::from(oracle) * g.ids.len();
        }
        for (a, b) in totals.iter_mut().zip(counts) {
            *a += b;
        }
        println!("{counts:?}{}", if q == 71 { "" } else { "," });
    }
    assert_eq!(f.read(&mut [0])?, 0);
    assert_eq!(coarse.read(&mut [0])?, 0);
    if let Some(f) = bounds.as_mut() {
        f.flush()?;
    }
    println!(r#"],"totals":{totals:?}}}"#);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn ideal_orthogonal_and_tie_controls() {
        // A cluster consisting of identical vectors has zero radius. A
        // symmetric pair on an axis orthogonal to x has equal exact scores
        // but arbitrarily poor Cauchy selectivity as its length increases.
        let x = [1i16, 0];
        let step = 1.;
        let center = [2i16, 0];
        let top = upper(dot(&x, &center) * L, step);
        let other = [1i16, 0];
        let base = dot(&x, &other) * L;
        let bounds = [0, 0, L, 2 * L].map(|r| upper(base + norm(&x) * r, step));
        assert_eq!(bounds.partition_point(|&v| v < top), 2);
        assert!(wins(bounds[2], 0, top, 1));
        assert!(!wins(bounds[2], 2, top, 1));
        for vector in [[1, 2], [1, -2]] {
            assert!(upper(dot(&x, &vector) * L, step) < top);
            assert!(bounds[3] > top);
        }
    }
    #[test]
    fn outward_conversion_preserves_ties_and_dominates_portable_rounding() {
        for p in [0, 1, 127, 131071, 123456789, 511 * 127 * K as i64] {
            for signed in [-p, p] {
                for scale_bits in [1i64 << 23, 23456789, (1 << 26) - 1] {
                    let s = (scale_bits as f64 / Q as f64) as f32;
                    let exact = (f64::from(s) * Q as f64) as i64;
                    for step in [0.001f32, 1., 2.007] {
                        assert!(upper(signed * exact, step) >= scale(signed, step, s));
                    }
                }
            }
        }
    }
}
