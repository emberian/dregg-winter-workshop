//! Exact token from authenticated group norms. See docs/notes/head-certificate.md.
//! Reads the same private local capture as refine_head.rs. Diagnostic only.
//! The benchmark materializes the private Gram on the span of 72 real
//! augmented readout inputs. Generic 5121-dimensional preprocessing is priced only.
mod energy_sumcheck;
use dreggference_node::{
    bonsai_engine::BonsaiGgufModel,
    gguf_import::{quantize_ptq1_columns, ScaleQuantMode},
};
use std::{
    io::{BufReader, Read},
    path::Path,
    time::Instant,
};
const N: usize = 248320;
const K: usize = 5120;
const Q: i128 = (1i128 << 61) - 1;
const LANES: usize = 3;
type Check = [i128; LANES];
const ABS: i64 = 128 * 127 * K as i64;

#[allow(dead_code)]
mod base {
    include!("refine_head.rs");
    pub fn generate(weights: &[i8], x: &[Vec<u8>], sum: &[i32]) -> Vec<i32> {
        const N: usize = 248320;
        const K: usize = 5120;
        assert!(std::is_x86_feature_detected!("avx512vnni"));
        assert_eq!(weights.len(), N * K);
        assert_eq!(x.len(), 8);
        assert!(x.iter().all(|v| v.len() == K));
        let mut out = vec![0i32; 8 * N];
        std::thread::scope(|s| {
            for (block, chunk) in out.chunks_exact_mut(8 * N / 4).enumerate() {
                s.spawn(move || {
                    for (j, y) in chunk.chunks_exact_mut(8).enumerate() {
                        let i = block * (N / 4) + j;
                        // SAFETY: checked VNNI, eight complete columns,
                        // and K divisible by the 64-byte vector width.
                        unsafe {
                            tile::<false>(&weights[i * K..][..K], x, &[], y);
                        }
                        for v in y {
                            *v -= 128 * sum[i];
                        }
                    }
                });
            }
        });
        out
    }
}

struct Row {
    c: usize,
    scale: f32,
    x: Vec<i16>,
    y: Vec<f32>,
}
fn read<const M: usize>(r: &mut impl Read) -> [u8; M] {
    let mut b = [0; M];
    r.read_exact(&mut b).unwrap();
    b
}
fn challenge(rng: &mut impl Read) -> Check {
    std::array::from_fn(|_| loop {
        let x = i128::from(u64::from_le_bytes(read(rng))) & Q;
        if x != Q {
            break x;
        }
    })
}
fn add(dst: &mut Check, r: Check, v: i128) {
    for (a, b) in dst.iter_mut().zip(r) {
        *a = (*a + b * v).rem_euclid(Q);
    }
}
fn fold(e: &[u64], rs: &[Check], b: usize) -> Check {
    assert_eq!(e.len(), rs.len());
    let mut tag = [0; LANES];
    let max = (2 * ABS).pow(2) * b as i64;
    assert!(i128::from(max) < Q);
    for (&v, &r) in e.iter().zip(rs) {
        assert!(v <= max as u64);
        add(&mut tag, r, i128::from(v));
    }
    tag
}
fn score(row: &Row, scales: &[f32], j: usize, v: i64) -> f32 {
    (v as f64 * f64::from(row.scale) * f64::from(scales[j])) as f32
}
fn exact(row: &Row, scales: &[f32], w: &[i8], j: usize) -> f32 {
    let v: i32 = w[j * K..][..K]
        .iter()
        .zip(&row.x)
        .map(|(&a, &x)| i32::from(a) * i32::from(x))
        .sum();
    score(row, scales, j, i64::from(v))
}
fn dominates(v: f32, j: usize, t: f32, c: usize) -> bool {
    v > t || (v == t && j < c)
}

// Independent setup. Pull back the form to the ordered difference
// vectors between consecutive augmented readout inputs. At test i
// coefficients 0..=i are 1, the rest 0. No candidate score is used here.
fn center(row: &Row, sum: &[i32]) -> i64 {
    sum.iter()
        .zip(&row.x)
        .map(|(&s, &x)| i64::from(s) * i64::from(x.div_euclid(4)))
        .sum::<i64>()
        .div_euclid(N as i64)
}

fn project_basis(rows: &[Row], sum: &[i32], w: &[i8], order: &[usize]) -> Vec<Vec<i32>> {
    let mut prior = vec![0i16; K];
    let mut m = 0;
    let mut proj = vec![vec![0i32; N]; rows.len()];
    let mut inputs = Vec::new();
    for row in rows {
        let h: Vec<_> = row.x.iter().map(|x| x.div_euclid(4)).collect();
        let delta: Vec<_> = h.iter().zip(prior).map(|(&a, b)| a - b).collect();
        let next = center(row, sum);
        inputs.push((delta, (next - m) as i32));
        m = next;
        prior = h;
    }
    std::thread::scope(|scope| {
        for (block, p) in proj.chunks_mut(18).enumerate() {
            let basis = &inputs[18 * block..];
            scope.spawn(move || {
                for (out, (delta, dm)) in p.iter_mut().zip(basis) {
                    for (&j, v) in order.iter().zip(out.iter_mut()) {
                        let col = &w[j * K..][..K];
                        *v = col
                            .iter()
                            .zip(delta)
                            .map(|(&a, &x)| i32::from(a) * i32::from(x))
                            .sum::<i32>()
                            - *dm;
                        assert!(i64::from(*v).abs() <= 4 * ABS);
                    }
                }
            });
        }
    });
    proj
}
fn gram(proj: &[Vec<i32>], b: usize, rs: &[Check]) -> Vec<Vec<Check>> {
    let mut g: Vec<_> = (0..proj.len()).map(|i| vec![[0; LANES]; i + 1]).collect();
    assert!(i128::from(4 * ABS).pow(2) * b as i128 <= i128::from(i64::MAX));
    std::thread::scope(|s| {
        for (block, part) in g.chunks_mut(18).enumerate() {
            s.spawn(move || {
                for (i, v) in part.iter_mut().enumerate() {
                    let xi = &proj[18 * block + i];
                    for (j, y) in v.iter_mut().enumerate() {
                        for ((a, d), &r) in xi.chunks_exact(b).zip(proj[j].chunks_exact(b)).zip(rs)
                        {
                            let p = a
                                .iter()
                                .zip(d)
                                .map(|(&v, &u)| i64::from(v) * i64::from(u))
                                .sum::<i64>();
                            add(y, r, i128::from(p));
                        }
                    }
                }
            });
        }
    });
    g
}
fn evaluate(g: &[Vec<Check>], idx: usize) -> Check {
    let mut t = [0; LANES];
    for (i, row) in g[..=idx].iter().enumerate() {
        for (j, &v) in row.iter().enumerate() {
            add(&mut t, v, if i == j { 1 } else { 2 });
        }
    }
    t
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    if std::env::args().nth(1).as_deref() == Some("--prove-energy") {
        return energy_sumcheck::prove();
    }
    let mut f = BufReader::new(std::io::stdin());
    let mut rng = BufReader::new(std::fs::File::open("/dev/urandom")?);
    let rows: Vec<_> = (0..72)
        .map(|_| Row {
            c: u32::from_le_bytes(read(&mut f)) as usize,
            scale: f32::from_le_bytes(read(&mut f)),
            x: (0..K).map(|_| i16::from_le_bytes(read(&mut f))).collect(),
            y: (0..N).map(|_| f32::from_le_bytes(read(&mut f))).collect(),
        })
        .collect();
    let model = BonsaiGgufModel::load(Path::new(&std::env::args().nth(1).unwrap()), true)?;
    let head = &model.lm_head;
    assert_eq!((head.k, head.n), (K, N));
    let mut w = quantize_ptq1_columns(&head.raw_blocks, K, N, ScaleQuantMode::ColMaxNorm7)?;
    for (v, &t) in w.trits.chunks_mut(128).zip(&w.group_scales) {
        assert!(t <= 127);
        for a in v {
            *a *= t as i8;
        }
    }
    let scales = &w.col_scales;
    assert!(scales.iter().all(|v| v.is_finite() && *v >= 0.0));
    let mut sum = Vec::new();
    let mut correction = Vec::new();
    let mut row_sum = vec![0i32; K];
    for col in w.trits.chunks_exact(K) {
        sum.push(col.iter().map(|&v| i32::from(v)).sum::<i32>());
        correction.push(3 * col.iter().map(|&v| i64::from(v).max(0)).sum::<i64>());
        for (t, &v) in row_sum.iter_mut().zip(col) {
            *t += i32::from(v);
        }
    }
    let mut order: Vec<_> = (0..N).collect();
    order.sort_by(|&i, &j| scales[i].total_cmp(&scales[j]));
    if let Some(arg @ ("fold" | "tamper")) = std::env::args().nth(2).as_deref() {
        return energy_sumcheck::run(
            &rows,
            &w.trits,
            &order,
            &row_sum,
            scales,
            &correction,
            &mut rng,
            arg == "tamper",
        );
    }
    let t = Instant::now();
    let mut p = Vec::new();
    for block in rows.chunks_exact(8) {
        let x: Vec<Vec<u8>> = block
            .iter()
            .map(|r| {
                r.x.iter()
                    .map(|&a| {
                        assert!((-511..=511).contains(&a));
                        ((a + 512) >> 2) as u8
                    })
                    .collect()
            })
            .collect();
        let batch = base::generate(&w.trits, &x, &sum);
        for r in 0..8 {
            p.push(batch.chunks_exact(8).map(|v| v[r]).collect::<Vec<_>>());
        }
    }
    eprintln!("coarse_s={:.6}", t.elapsed().as_secs_f64());
    if std::env::args().nth(2).as_deref() == Some("export") {
        return energy_sumcheck::export(&rows, &p, &order, &row_sum);
    }
    let start = Instant::now();
    let proj = project_basis(&rows, &row_sum, &w.trits, &order);
    eprintln!("project_basis_s={:.6}", start.elapsed().as_secs_f64());
    for b in [8usize, 16, 32, 64] {
        let ng = N / b;
        let mut group = vec![0; N];
        for (i, &j) in order.iter().enumerate() {
            group[j] = i / b;
        }
        let rs: Vec<_> = (0..ng).map(|_| challenge(&mut rng)).collect();
        let start = Instant::now();
        let gmat = gram(&proj, b, &rs);
        eprintln!("group={b} gram_s={:.6}", start.elapsed().as_secs_f64());
        let mut fake = 0;
        for (i, row) in rows.iter().enumerate() {
            assert!(row.scale.is_finite() && row.scale >= 0.);
            let m = center(row, &row_sum);
            assert!(m.abs() <= ABS);
            let c = row.c;
            let top = exact(row, scales, &w.trits, c);
            assert_eq!(top.to_bits(), row.y[c].to_bits());
            let mut e = vec![0u64; ng];
            for (j, &v) in p[i].iter().enumerate() {
                assert!(i64::from(v).abs() <= ABS);
                e[group[j]] += (i64::from(v) - m).pow(2) as u64;
            }
            let expected = evaluate(&gmat, i);
            assert_eq!(fold(&e, &rs, b), expected);
            let mut opened = 1;
            let mut groups = 0;
            for (g, ids) in order.chunks_exact(b).enumerate() {
                let limit = m + (e[g].isqrt() as i64);
                let before = opened;
                for &j in ids {
                    let upper = score(row, scales, j, 4 * limit + correction[j]);
                    assert!(upper >= row.y[j]);
                    if j != c && dominates(upper, j, top, c) {
                        let v = exact(row, scales, &w.trits, j);
                        assert_eq!(v.to_bits(), row.y[j].to_bits());
                        assert!(!dominates(v, j, top, c));
                        opened += 1;
                    }
                }
                groups += usize::from(opened > before);
            }
            // Wrong challenger, same total squared norm. Relocate the
            // winner group's energy to a different group, hiding its lead.
            let d = (0..N)
                .filter(|&j| j != c)
                .max_by(|&j, &k| row.y[j].total_cmp(&row.y[k]).then(k.cmp(&j)))
                .unwrap();
            let g = group[c];
            let j = (g + 1) % ng;
            let mut false_e = e.clone();
            false_e[j] += false_e[g];
            false_e[g] = 0;
            assert_eq!(e.iter().sum::<u64>(), false_e.iter().sum::<u64>());
            assert_ne!(fold(&false_e, &rs, b), expected);
            let wrong = exact(row, scales, &w.trits, d);
            let mut accepted = true;
            for j in 0..N {
                let upper = score(
                    row,
                    scales,
                    j,
                    4 * (m + false_e[group[j]].isqrt() as i64) + correction[j],
                );
                if j != d
                    && dominates(upper, j, wrong, d)
                    && dominates(exact(row, scales, &w.trits, j), j, wrong, d)
                {
                    accepted = false;
                    break;
                }
            }
            fake += usize::from(accepted);
            println!("{b},{i},{opened},{groups},{accepted}");
        }
        eprintln!("group={b} false_accepts_with_total_only={fake}");
    }
    Ok(())
}
