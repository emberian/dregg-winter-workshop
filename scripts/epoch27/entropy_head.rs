//! Cluster envelopes vs exact seeded Gumbel selection. See entropy-head.md.
//! Readout-only diagnostics on 72 fixed 27B prefixes. Actual logits are
//! used as a test oracle, never proposed as a free preprocessing step.
use dreggference_node::verifiable_math::{
    gumbel_from_u64, sample_verifiable_token, VERIFIABLE_GUMBEL_DOMAIN,
};
use std::{
    fs::File,
    io::{BufReader, Read},
};
const N: usize = 248320;
const K: usize = 5120;
const G: usize = 1024;
const TEMP: [u32; 5] = [0, 32768, 65536, 131072, 262144];

fn read<const M: usize>(f: &mut impl Read) -> [u8; M] {
    let mut b = [0; M];
    f.read_exact(&mut b).unwrap();
    b
}
fn noise(seed: u8, step: usize) -> Vec<f64> {
    let mut h = blake3::Hasher::new();
    h.update(VERIFIABLE_GUMBEL_DOMAIN);
    h.update(&[seed; 32]);
    h.update(&(step as u64).to_le_bytes());
    let mut bytes = vec![0; N * 8];
    h.finalize_xof().fill(&mut bytes);
    bytes
        .chunks_exact(8)
        .map(|b| gumbel_from_u64(u64::from_le_bytes(b.try_into().unwrap())))
        .collect()
}

#[derive(Clone, Copy)]
struct Top {
    best: f64,
    second: f64,
    id: usize,
}
fn top(z: &[f32], g: &[f64], t: f64) -> Top {
    let mut r = Top {
        best: f64::NEG_INFINITY,
        second: f64::NEG_INFINITY,
        id: N,
    };
    // Original ascending order, so exact ties go to the smaller ID.
    for (i, (&v, &s)) in z.iter().zip(g).enumerate() {
        let a = f64::from(v) + t * s;
        if a > r.best {
            r.second = r.best;
            r.best = a;
            r.id = i;
        } else if a > r.second {
            r.second = a;
        }
    }
    r
}

struct Env<'a> {
    name: &'a str,
    ids: &'a [usize],
    u: &'a [f32],
}
impl Env<'_> {
    fn report(&self, row: usize, z: &[f32], g: &[Vec<f64>], reference: &[Vec<Top>]) {
        let mut sizes = vec![0usize; G];
        let mut largest = 0f64;
        for (j, &i) in self.ids.iter().enumerate() {
            sizes[i] += 1;
            let slack = f64::from(self.u[i]) - f64::from(z[j]);
            assert!(
                slack.is_finite() && slack >= 0.0,
                "unsafe envelope at {row} token {j}"
            );
            largest = largest.max(slack);
        }
        let clean = reference[0][0];
        for (a, q) in TEMP.into_iter().enumerate() {
            let t = f64::from(q) / 65536.;
            // Entropy evaluated at T=1 as a feature on greedy rows.
            let tt = if q == 0 { 1. } else { t };
            let mut w = Vec::with_capacity(N);
            let mut sum = 0.;
            let mut h = 0.;
            let mut w_slack = 0.;
            let mut block = vec![0.; G];
            for (&v, &i) in z.iter().zip(self.ids) {
                let d = (f64::from(v) - clean.best) / tt;
                let p = d.exp();
                w.push(p);
                sum += p;
                h -= p * d;
                block[i] += p;
                w_slack += p * (f64::from(self.u[i]) - f64::from(v));
            }
            h = h / sum + sum.ln();
            let mut expected = 0.;
            let mut expected_group = 0.;
            if q > 0 {
                let inv: Vec<f64> = self
                    .u
                    .iter()
                    .map(|&v| ((clean.best - f64::from(v)) / tt).exp())
                    .collect();
                for (&i, &v) in self.ids.iter().zip(&w) {
                    expected += 1. / (1. + (sum - v) * inv[i]);
                }
                for i in 0..G {
                    let n = sizes[i] as f64;
                    if n > 0. {
                        expected_group += n / (1. + (sum - block[i]).max(0.) * inv[i] / n);
                    }
                }
            }
            for (si, seed) in [7, 0].into_iter().enumerate() {
                if q == 0 && si > 0 {
                    continue;
                }
                let winner = reference[si][a];
                let mut opened = 0;
                let mut capped = vec![false; G];
                let mut selected = (f64::NEG_INFINITY, N);
                // Exact stopping condition for descending upper-key order.
                // Counting from the reference winner avoids sorting 248K keys.
                for (j, &i) in self.ids.iter().enumerate() {
                    let upper = f64::from(self.u[i]) + t * g[si][j];
                    if upper > winner.best || (upper == winner.best && j <= winner.id) {
                        opened += 1;
                        capped[i] = true;
                        let exact = f64::from(z[j]) + t * g[si][j];
                        if exact > selected.0 {
                            selected = (exact, j);
                        }
                    }
                }
                assert_eq!(selected, (winner.best, winner.id));
                let whole: usize = capped
                    .iter()
                    .zip(&sizes)
                    .filter(|&(yes, _)| *yes)
                    .map(|(_, v)| *v)
                    .sum();
                assert!(whole >= opened);
                println!("{},{row},{seed},{q},{},{},{h:.10},{:.10},{:.10},{:.10},{:.10},{largest:.10},{opened},{whole},{expected:.6},{expected_group:.6}",self.name,clean.id,winner.id,1./sum,clean.best-clean.second,winner.best-winner.second,w_slack/sum);
            }
        }
    }
}

// A coordinator who can shrink just one cluster cap can hide the true
// winner, even when every subsequently opened score is exact.
fn omission(ids: &[usize], caps: &[f32], z: &[f32], g: &[f64], winner: usize) -> bool {
    let target = ids[winner];
    let mut outside = (f64::NEG_INFINITY, N);
    let mut max_noise = f64::NEG_INFINITY;
    for (j, &group) in ids.iter().enumerate() {
        if group == target {
            max_noise = max_noise.max(g[j]);
        } else {
            let v = f64::from(z[j]) + g[j];
            if v > outside.0 {
                outside = (v, j);
            }
        }
    }
    let fake = (outside.0 - max_noise - 1.) as f32;
    let mut chosen = (f64::NEG_INFINITY, N);
    for (j, &group) in ids.iter().enumerate() {
        let upper = f64::from(if group == target { fake } else { caps[group] }) + g[j];
        if upper >= outside.0 {
            let v = f64::from(z[j]) + g[j];
            if v > chosen.0 {
                chosen = (v, j);
            }
        }
    }
    chosen == outside && chosen.1 != winner
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().collect();
    assert!(
        args.len() == 1 || args.len() == 3,
        "entropy_head [ids.u16 bounds.f32]"
    );
    let mut capture = BufReader::new(File::open("capture")?);
    let (ids, mut bounds) = if args.len() == 3 {
        let mut f = BufReader::new(File::open(&args[1])?);
        let groups: Vec<_> = (0..N)
            .map(|_| u16::from_le_bytes(read(&mut f)) as usize)
            .collect();
        assert_eq!(f.read(&mut [0])?, 0);
        assert!(groups.iter().all(|&i| i < G));
        (groups, Some(BufReader::new(File::open(&args[2])?)))
    } else {
        ((0..N).map(|i| i * G / N).collect(), None)
    };
    let noise_table: Vec<Vec<_>> = (0..24)
        .map(|s| [7, 0].into_iter().map(|b| noise(b, s)).collect())
        .collect();
    println!("arm,row,seed,q16,clean,winner,entropy,pmax,clean_gap,shifted_gap,mean_slack,max_slack,opened,whole,expected,expected_whole");
    for row in 0..72 {
        let original = u32::from_le_bytes(read(&mut capture));
        capture.read_exact(&mut [0; 4 + 2 * K])?;
        let z: Vec<_> = (0..N)
            .map(|_| f32::from_le_bytes(read(&mut capture)))
            .collect();
        assert!(z.iter().all(|v| v.is_finite()));
        let step = row % 24;
        let g = &noise_table[step];
        let reference: Vec<Vec<_>> = [7, 0]
            .into_iter()
            .enumerate()
            .map(|(i, seed)| {
                TEMP.into_iter()
                    .map(|q| {
                        let r = top(&z, &g[i], f64::from(q) / 65536.);
                        if q == 0 {
                            assert_eq!(r.id as u32, original);
                        }
                        assert_eq!(
                            r.id as u32,
                            sample_verifiable_token(&z, &[seed; 32], step as u64, q)
                        );
                        r
                    })
                    .collect()
            })
            .collect();
        let mut tight = vec![f32::NEG_INFINITY; G];
        for (&v, &i) in z.iter().zip(&ids) {
            tight[i] = tight[i].max(v);
        }
        if let Some(f) = &mut bounds {
            let actual: Vec<_> = (0..G).map(|_| f32::from_le_bytes(read(f))).collect();
            for i in 0..2 {
                assert!(omission(&ids, &actual, &z, &g[i], reference[i][2].id));
            }
            Env {
                name: "static",
                ids: &ids,
                u: &actual,
            }
            .report(row, &z, g, &reference);
            Env {
                name: "static_oracle",
                ids: &ids,
                u: &tight,
            }
            .report(row, &z, g, &reference);
        } else {
            Env {
                name: "contiguous_oracle",
                ids: &ids,
                u: &tight,
            }
            .report(row, &z, g, &reference);
            let mut order: Vec<_> = (0..N).collect();
            order.sort_unstable_by(|&i, &j| z[j].partial_cmp(&z[i]).unwrap().then(i.cmp(&j)));
            let mut sorted = vec![0; N];
            let mut limit = vec![f32::NEG_INFINITY; G];
            for (rank, &j) in order.iter().enumerate() {
                let i = rank * G / N;
                sorted[j] = i;
                limit[i] = limit[i].max(z[j]);
            }
            Env {
                name: "sorted_oracle",
                ids: &sorted,
                u: &limit,
            }
            .report(row, &z, g, &reference);
            Env {
                name: "global_oracle",
                ids: &vec![0; N],
                u: &[z[order[0]]],
            }
            .report(row, &z, g, &reference);
        }
    }
    if let Some(mut f) = bounds {
        assert_eq!(f.read(&mut [0])?, 0);
    }
    Ok(())
}
