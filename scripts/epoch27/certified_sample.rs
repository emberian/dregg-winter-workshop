//! Exact DRGVTOK2 sampling on authenticated intervals. Local experiment.
//! Usage, assumptions and the separate top-k extension in certified-sample.md.
use dreggference_node::{
    bonsai_engine::{topk_f32, BonsaiGgufModel},
    gguf_import::{quantize_ptq1_columns, ScaleQuantMode},
    verifiable_math::{gumbel_from_u64, sample_verifiable_token, VERIFIABLE_GUMBEL_DOMAIN},
};
use std::{
    cmp::Ordering,
    collections::BinaryHeap,
    fs::File,
    io::{BufReader, Read},
    path::Path,
};
const N: usize = 248320;
const K: usize = 5120;
const SEED: [u8; 32] = [7; 32];
const TEMPS: [u32; 6] = [0, 16384, 45875, 65536, 131072, 262144];
const KS: [usize; 3] = [5, 40, 100];
type Band = (f32, f32);

#[derive(Copy, Clone, Debug, PartialEq)]
struct Key(f64, usize);
impl Eq for Key {}
impl Ord for Key {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0
            .partial_cmp(&other.0)
            .expect("finite scores")
            .then(other.1.cmp(&self.1))
    }
}
impl PartialOrd for Key {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

// Greatest upper endpoint is the only row examined. If it loses after
// opening, its exact key remains in the heap until it wins or is skipped.
// lower=upper for an opened row, so the same ID is never opened twice.
fn rank(
    ids: impl Iterator<Item = usize>,
    k: usize,
    bounds: &[Band],
    noises: &[f64],
    q: u32,
    known: &mut [f32],
    exact: &impl Fn(usize) -> f32,
) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
    let temp = f64::from(q) / 65536.0;
    let key = |v: f32, j: usize| Key(f64::from(v) + temp * noises[j], j);
    let mut heap = BinaryHeap::from(
        ids.map(|j| {
            key(
                if known[j].is_nan() {
                    bounds[j].1
                } else {
                    known[j]
                },
                j,
            )
        })
        .collect::<Vec<_>>(),
    );
    let mut opened = Vec::new();
    let mut winners = Vec::new();
    let mut counts = Vec::new();
    while winners.len() < k {
        let Key(_, j) = heap.pop().unwrap();
        let low = if known[j].is_nan() {
            bounds[j].0
        } else {
            known[j]
        };
        if heap.peek().is_none_or(|&x| key(low, j) > x) {
            winners.push(j);
            counts.push(opened.len());
        } else {
            assert!(known[j].is_nan());
            let y = exact(j);
            assert!(y.is_finite() && bounds[j].0 <= y && y <= bounds[j].1);
            known[j] = y;
            opened.push(j);
            heap.push(key(y, j));
        }
    }
    (winners, counts, opened)
}

fn noise(step: u64, seed: &[u8; 32]) -> Vec<f64> {
    let mut h = blake3::Hasher::new();
    h.update(VERIFIABLE_GUMBEL_DOMAIN);
    h.update(seed);
    h.update(&step.to_le_bytes());
    let mut bytes = vec![0; 8 * N];
    h.finalize_xof().fill(&mut bytes);
    bytes
        .chunks_exact(8)
        .map(|x| gumbel_from_u64(u64::from_le_bytes(x.try_into().unwrap())))
        .collect()
}
fn read<const M: usize>(r: &mut impl Read) -> [u8; M] {
    let mut b = [0; M];
    r.read_exact(&mut b).unwrap();
    b
}

fn controls() {
    for q in TEMPS {
        let values = [-0., 0., 1., 1., -1., 1.];
        let ties = [0.5; 6];
        let bands = [(-1., 2.), (0., 0.), (1., 1.), (1., 1.), (-1., 1.), (0., 1.)];
        let mut known = [f32::NAN; 6];
        let (w, _, _) = rank((0..6).rev(), 6, &bands, &ties, q, &mut known, &|i| {
            values[i]
        });
        assert_eq!(w, [2, 3, 5, 0, 1, 4]);
    }
    // Lower-ID challenger exactly ties a high-ID provisional winner.
    let mut known = [f32::NAN; 2];
    let (w, _, _) = rank(
        0..2,
        1,
        &[(0., 1.), (1., 2.)],
        &[0.; 2],
        0,
        &mut known,
        &|_| 1.,
    );
    assert_eq!(w, [0]);
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    controls();
    let mut f = BufReader::new(File::open("capture")?);
    let mut coarse = BufReader::new(File::open("p.i32")?);
    let mut energies = BufReader::new(File::open("E32.u64")?);
    let mut centers = BufReader::new(File::open("m.i64")?);
    let model = BonsaiGgufModel::load(Path::new(&std::env::args().nth(1).unwrap()), true)?;
    let head = &model.lm_head;
    assert_eq!((head.k, head.n), (K, N));
    let mut w = quantize_ptq1_columns(&head.raw_blocks, K, N, ScaleQuantMode::ColMaxNorm7)?;
    assert!(w.col_scales.iter().all(|z| z.is_finite() && *z >= 0.0));
    for (v, &s) in w.trits.chunks_mut(128).zip(&w.group_scales) {
        assert!(s <= 127);
        for v in v {
            *v *= s as i8;
        }
    }
    let mut offset = Vec::new();
    for col in w.trits.chunks_exact(K) {
        let lo = col.iter().map(|&a| i64::from(a).min(0)).sum::<i64>() * 3;
        let hi = col.iter().map(|&a| i64::from(a).max(0)).sum::<i64>() * 3;
        offset.push((lo, hi));
    }
    let mut order: Vec<_> = (0..N).collect();
    order.sort_by(|&i, &j| w.col_scales[i].total_cmp(&w.col_scales[j]));
    let mut group = vec![0; N];
    for (i, &j) in order.iter().enumerate() {
        group[j] = i / 32;
    }
    let noise_table: Vec<_> = (0..24).map(|s| noise(s, &SEED)).collect();
    for row in 0..72 {
        let greedy = u32::from_le_bytes(read(&mut f));
        let scale = f32::from_le_bytes(read(&mut f));
        assert!(scale.is_finite() && scale >= 0.);
        let x: Vec<_> = (0..K).map(|_| i16::from_le_bytes(read(&mut f))).collect();
        assert!(x.iter().all(|v| (-511..=511).contains(v)));
        let logits: Vec<_> = (0..N).map(|_| f32::from_le_bytes(read(&mut f))).collect();
        let p: Vec<_> = (0..N)
            .map(|_| i64::from(i32::from_le_bytes(read(&mut coarse))))
            .collect();
        let e: Vec<_> = (0..N / 32)
            .map(|_| u64::from_le_bytes(read(&mut energies)))
            .collect();
        let m = i64::from_le_bytes(read(&mut centers));
        assert_eq!(p.iter().sum::<i64>().div_euclid(N as i64), m);
        for (g, ids) in order.chunks_exact(32).enumerate() {
            assert_eq!(
                ids.iter().map(|&j| (p[j] - m).pow(2) as u64).sum::<u64>(),
                e[g]
            );
        }
        let cast =
            |j: usize, v: i64| (v as f64 * f64::from(scale) * f64::from(w.col_scales[j])) as f32;
        let exact = |j: usize| {
            let result = w.trits[j * K..][..K]
                .iter()
                .zip(&x)
                .map(|(&a, &b)| i32::from(a) * i32::from(b))
                .sum::<i32>();
            cast(j, i64::from(result))
        };
        let step = row % 24;
        let gumbels = &noise_table[step];
        let reference: Vec<usize> = TEMPS
            .iter()
            .map(|&q| sample_verifiable_token(&logits, &SEED, step as u64, q) as usize)
            .collect();
        assert_eq!(reference[0], greedy as usize);
        let top: Vec<usize> = topk_f32(&logits, 100)
            .iter()
            .map(|&(j, _)| j as usize)
            .collect();
        let mut masked = vec![f32::NEG_INFINITY; N];
        let mut trunc = [[0usize; 6]; 3];
        for (i, &k) in KS.iter().enumerate() {
            for &j in &top[..k] {
                masked[j] = logits[j];
            }
            for (t, &q) in TEMPS.iter().enumerate() {
                trunc[i][t] = sample_verifiable_token(&masked, &SEED, step as u64, q) as usize;
            }
        }
        for use_energy in [false, true] {
            let bounds: Vec<_> = (0..N)
                .map(|j| {
                    let (l, u) = if use_energy {
                        let r = e[group[j]].isqrt() as i64;
                        (m - r, m + r)
                    } else {
                        (p[j], p[j])
                    };
                    (cast(j, 4 * l + offset[j].0), cast(j, 4 * u + offset[j].1))
                })
                .collect();
            assert!(bounds
                .iter()
                .zip(&logits)
                .all(|(&(a, b), &y)| a.is_finite() && b.is_finite() && a <= y && y <= b));
            for (t, &q) in TEMPS.iter().enumerate() {
                let mut known = vec![f32::NAN; N];
                let (win, _, opened) = rank(0..N, 1, &bounds, gumbels, q, &mut known, &exact);
                assert_eq!(win[0], reference[t]);
                // A global sampled winner that is provably a member of
                // the clean top-k also wins the truncated competition.
                let w = win[0];
                let low = Key(
                    if known[w].is_nan() {
                        bounds[w].0
                    } else {
                        known[w]
                    } as f64,
                    w,
                );
                let max_rank = 1
                    + (0..N)
                        .filter(|&j| {
                            j != w
                                && Key(
                                    if known[j].is_nan() {
                                        bounds[j].1
                                    } else {
                                        known[j]
                                    } as f64,
                                    j,
                                ) > low
                        })
                        .count();
                for (i, &k) in KS.iter().enumerate() {
                    if max_rank <= k {
                        assert_eq!(w, trunc[i][t]);
                    }
                }
                println!(
                    "full,{use_energy},{row},0,{q},{},{max_rank},{}",
                    win[0],
                    opened.len()
                );
            }
            let mut known = vec![f32::NAN; N];
            let (ids, counts, opened) = rank(0..N, 100, &bounds, gumbels, 0, &mut known, &exact);
            assert_eq!(ids, top);
            for (i, &k) in KS.iter().enumerate() {
                let mut prefix = vec![f32::NAN; N];
                for &j in &opened[..counts[k - 1]] {
                    prefix[j] = known[j];
                }
                for (t, &q) in TEMPS.iter().enumerate() {
                    let (win, _, extra) = rank(
                        ids[..k].iter().copied(),
                        1,
                        &bounds,
                        gumbels,
                        q,
                        &mut prefix,
                        &exact,
                    );
                    assert_eq!(win[0], trunc[i][t]);
                    println!(
                        "cut,{use_energy},{row},{k},{q},{},{},{}",
                        win[0],
                        counts[k - 1],
                        extra.len()
                    );
                    for j in extra {
                        prefix[j] = f32::NAN;
                    }
                }
            }
        }
        if matches!(row, 19 | 25) {
            for seed in 0..16u8 {
                let id = sample_verifiable_token(&logits, &[seed; 32], step as u64, 65536);
                println!("seed,none,{row},0,65536,{id},{seed},0");
            }
        }
    }
    Ok(())
}
