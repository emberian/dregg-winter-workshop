//! Candidate-only exact readout on trusted prefix operands. The reference
//! logits and winner IDs are used only for testing and assembling fixtures.
//! Timings exclude authentication, setup and dense coarse passes unless noted.
use dreggference_node::{
    bonsai_engine::BonsaiGgufModel,
    gguf_import::{quantize_ptq1_columns, ScaleQuantMode},
};
use std::{
    fs::File,
    io::{BufReader, Read},
    path::Path,
    time::Instant,
};
const N: usize = 248320;
const K: usize = 5120;
const EOS: usize = 248046;
#[allow(dead_code)]
mod kernel {
    include!("refine_head.rs");
    pub fn dense(w: &[i8], lo: &[Vec<u8>], bias: &[i32]) -> Vec<i32> {
        let mut z = vec![0; super::N * 8];
        assert!(is_x86_feature_detected!("avx512vnni") && is_x86_feature_detected!("avx512bw"));
        assert!(lo.len() == 8 && lo.iter().all(|x| x.len() == super::K));
        assert_eq!(w.len(), super::K * super::N);
        std::thread::scope(|s| {
            for (block, t) in z.chunks_mut(8 * super::N.div_ceil(3)).enumerate() {
                s.spawn(move || {
                    for (j, row) in t.chunks_exact_mut(8).enumerate() {
                        let c = block * super::N.div_ceil(3) + j;
                        // SAFETY: VNNI is available, all eight operands have 5,120 bytes.
                        unsafe {
                            tile::<false>(&w[c * super::K..][..super::K], lo, &[], row);
                        }
                        for v in row {
                            *v -= 128 * bias[c];
                        }
                    }
                });
            }
        });
        z
    }
}

#[derive(Default, Debug, PartialEq, Eq, Clone)]
struct Cost {
    rows: usize,
    tested: usize,
    dots: usize,
    accepted: usize,
    rejected: usize,
    certified_no_dot: usize,
    rejected_no_dot: usize,
}
struct Row {
    winner: usize,
    x: Vec<i16>,
    scale: f32,
    p: Vec<i32>,
}
struct Head {
    w: Vec<i8>,
    scales: Vec<f32>,
    upper: Vec<i32>,
    lower: Vec<i32>,
}
#[derive(Clone, Copy, Debug)]
enum Policy {
    Generate,
    Fixed,
    Lazy,
}
fn beats(a: f32, i: usize, b: f32, j: usize) -> bool {
    a > b || (a == b && i < j)
}
impl Head {
    fn decide(
        &self,
        r: &Row,
        claim: usize,
        order: &[usize],
        mode: Policy,
        cost: &mut Cost,
    ) -> bool {
        cost.rows += 1;
        let cast = |j: usize, a: i32| (a as f64 * r.scale as f64 * self.scales[j] as f64) as f32;
        let exact = |j: usize| {
            cast(
                j,
                self.w[j * K..][..K]
                    .iter()
                    .zip(&r.x)
                    .map(|(&w, &x)| i32::from(w) * i32::from(x))
                    .sum(),
            )
        };
        let mut winner = claim;
        let mut anchored = !matches!(mode, Policy::Lazy);
        let generation = matches!(mode, Policy::Generate);
        if generation {
            winner = 0;
            let mut best = f32::NEG_INFINITY;
            for (i, &p) in r.p.iter().enumerate() {
                let y = cast(i, 4 * p);
                if y > best {
                    best = y;
                    winner = i;
                }
            }
        }
        let mut low = if anchored {
            cost.dots += 1;
            exact(winner)
        } else {
            cast(claim, r.p[claim] * 4 + self.lower[claim])
        };
        let high = if anchored {
            low
        } else {
            cast(claim, r.p[claim] * 4 + self.upper[claim])
        };
        for &j in order {
            if j == winner {
                continue;
            }
            cost.tested += 1;
            let u = cast(j, 4 * r.p[j] + self.upper[j]);
            if !beats(u, j, low, winner) {
                continue;
            }
            if !generation {
                let l = cast(j, 4 * r.p[j] + self.lower[j]);
                if beats(l, j, if anchored { low } else { high }, winner) {
                    return false;
                }
                if !anchored {
                    low = exact(winner);
                    cost.dots += 1;
                    anchored = true;
                }
                if !beats(u, j, low, winner) {
                    continue;
                }
                if beats(l, j, low, winner) {
                    return false;
                }
            }
            let v = exact(j);
            cost.dots += 1;
            if beats(v, j, low, winner) {
                if !generation {
                    return false;
                }
                winner = j;
                low = v;
            }
        }
        winner == claim
    }
}

// Before a dense pass, one challenger can already establish a veto.
// Later projected rows are unavailable in this archive beyond the first
// true mismatch. If that mismatch escapes, charge the full proposed width.
fn veto(head: &Head, rows: &[Row], rounds: &[(usize, Vec<usize>)], foils: &[usize]) {
    let mut rejected = 0;
    let mut skipped = 0;
    let mut vetoed = 0;
    let mut calls = 0;
    let mut exact = 0;
    let mut lengths = vec![];
    let mut visited = 0;
    let t = Instant::now();
    for (base, claims) in rounds {
        let mut length = claims.len() + 1;
        for (i, &c) in claims.iter().enumerate() {
            visited += 1;
            let r = &rows[base + i];
            let score = |k: usize| {
                let a: i32 = head.w[k * K..][..K]
                    .iter()
                    .zip(&r.x)
                    .map(|(&w, &x)| i32::from(w) * i32::from(x))
                    .sum();
                (a as f64 * r.scale as f64 * head.scales[k] as f64) as f32
            };
            let chosen = score(c);
            exact += 1;
            // An empty fixed set selects the dynamic controls. Only input
            // tokens and the prior generated prefix may enter that panel.
            let mut context = vec![EOS, 248068, 13, 198, 271];
            let panel = if foils.is_empty() {
                let prompts: [&[usize]; 3] = [
                    &[72240, 279, 21388, 314, 7478, 10482, 13],
                    &[826, 2943, 2433, 1669, 303, 264, 13159, 13],
                    &[3710, 8311, 948, 9561, 94708, 30],
                ];
                let group = base / 24;
                context.extend_from_slice(prompts[group]);
                context.extend(rows[group * 24..*base].iter().map(|r| r.winner));
                context.extend_from_slice(&claims[..i]);
                context.sort_unstable();
                context.dedup();
                &context[..]
            } else {
                foils
            };
            let worse = panel.iter().any(|&j| {
                if j == c {
                    return false;
                }
                exact += 1;
                beats(score(j), j, chosen, c)
            });
            if worse {
                assert_ne!(c, r.winner);
                length = i + 1;
                vetoed += 1;
                skipped += claims.len() - i;
                if i == 0 {
                    calls += 1;
                }
            }
            // Oracle only limits the *measurement* to available prefix rows.
            // It never reduces the charged width or authorizes acceptance.
            if c != r.winner {
                rejected += 1;
                break;
            }
        }
        lengths.push(length);
    }
    let ms = t.elapsed().as_secs_f64() * 1e3;
    println!("veto foils={} visited={visited} mismatches={rejected} caught={vetoed} avoided_suffix_rows={skipped} initial_vetoes={calls} exact_dots={exact} elapsed_ms={ms:.4} charged={lengths:?}",foils.len());
}

// If only the private capture is available, regenerate the three compact
// operands used in the archived experiment. Do not overwrite existing files.
fn provision(head: &Head, bias: &[i32]) -> std::io::Result<()> {
    use std::io::{BufWriter, Write};
    if Path::new("p.i32").exists() {
        return Ok(());
    }
    let mut f = file("capture");
    let mut p = BufWriter::new(File::create_new("p.i32")?);
    let mut q = BufWriter::new(File::create_new("h.i8")?);
    let mut o = BufWriter::new(File::create_new("order.u32")?);
    let mut order = (0..N).collect::<Vec<_>>();
    order.sort_by(|&a, &b| head.scales[a].total_cmp(&head.scales[b]));
    for j in order {
        o.write_all(&(j as u32).to_le_bytes())?;
    }
    let mut buffer = vec![0; N * 4];
    for _ in 0..9 {
        let mut lo = vec![];
        for _ in 0..8 {
            let _ = read::<8>(&mut f);
            let mut x = Vec::with_capacity(K);
            for _ in 0..K {
                let a = i16::from_le_bytes(read(&mut f)).div_euclid(4);
                q.write_all(&(a as i8).to_le_bytes())?;
                x.push((a + 128) as u8);
            }
            lo.push(x);
            f.read_exact(&mut buffer)?;
        }
        let scores = kernel::dense(&head.w, &lo, bias);
        for i in 0..8 {
            for a in scores.chunks_exact(8) {
                p.write_all(&a[i].to_le_bytes())?;
            }
        }
    }
    p.flush()?;
    q.flush()?;
    o.flush()
}

fn read<const M: usize>(f: &mut impl Read) -> [u8; M] {
    let mut b = [0; M];
    f.read_exact(&mut b).unwrap();
    b
}
fn file(name: &str) -> BufReader<File> {
    BufReader::new(File::open(name).unwrap())
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Stop {
    Mismatch(usize), // one conflicting challenger is sufficient
    Eos(usize),      // EOS counts as accepted only after checking the row
    Complete(usize),
}
fn batch(claims: &[usize], eos: usize, mut check: impl FnMut(usize, usize) -> bool) -> Stop {
    for (j, &id) in claims.iter().enumerate() {
        if !check(j, id) {
            return Stop::Mismatch(j);
        }
        if id == eos {
            return Stop::Eos(j);
        }
    }
    Stop::Complete(claims.len())
}
fn self_test() {
    assert_eq!(
        batch(&[EOS, 1], EOS, |j, _| {
            assert_eq!(j, 0);
            true
        }),
        Stop::Eos(0)
    );
    assert_eq!(
        batch(&[EOS, 1], EOS, |j, _| {
            assert_eq!(j, 0);
            false
        }),
        Stop::Mismatch(0)
    );
    for t in 0..8 {
        let mut claim = vec![1; 8];
        claim[t] = EOS;
        assert_eq!(
            batch(&claim, EOS, |j, _| {
                assert!(j <= t);
                true
            }),
            Stop::Eos(t)
        );
        assert_eq!(
            batch(&claim, EOS, |j, id| {
                assert!(j <= t);
                id != EOS
            }),
            Stop::Mismatch(t)
        );
    }
    // Exhaustive signed pair of one-coordinate columns. Both interval
    // endpoints tie in many cases, and either traversal order must work.
    let mut ties = 0;
    for a in -2i8..=2 {
        for b in -2i8..=2 {
            let mut h = Head {
                w: vec![0; 2 * K],
                scales: vec![1., 1.],
                lower: vec![],
                upper: vec![],
            };
            for (i, u) in [a, b].into_iter().enumerate() {
                h.w[i * K] = u;
                h.upper.push(3 * (u as i32).max(0));
                h.lower.push(3 * (u as i32).min(0));
            }
            for z in -8i16..=8 {
                let mut x = vec![0; K];
                x[0] = z;
                let pair = [a, b].map(|w| w as i32 * z as i32);
                if pair[0] == pair[1] {
                    ties += 1;
                }
                let r = Row {
                    winner: usize::from(pair[1] > pair[0]),
                    x,
                    scale: 1.,
                    p: [a, b].map(|w| w as i32 * z.div_euclid(4) as i32).to_vec(),
                };
                for mode in [Policy::Lazy, Policy::Fixed, Policy::Generate] {
                    for order in [[0, 1], [1, 0]] {
                        for candidate in 0..2 {
                            assert_eq!(
                                h.decide(&r, candidate, &order, mode, &mut Cost::default()),
                                r.winner == candidate
                            );
                        }
                    }
                }
            }
        }
    }
    println!("tie_rows={ties} exhaustive=425 EOS=pass");
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    self_test();
    let model = BonsaiGgufModel::load(Path::new(&std::env::args().nth(1).unwrap()), true)?;
    let head = &model.lm_head;
    assert_eq!((head.k, head.n), (K, N));
    let mut w = quantize_ptq1_columns(&head.raw_blocks, K, N, ScaleQuantMode::ColMaxNorm7)?;
    for (block, &s) in w.trits.chunks_mut(128).zip(&w.group_scales) {
        assert!(s <= 127);
        for v in block {
            *v *= s as i8;
        }
    }
    let mut hi = vec![];
    let mut low = vec![];
    let mut bias = vec![];
    for col in w.trits.chunks_exact(K) {
        let (s, r) = col.iter().fold((0, 0), |(s, r), &a| {
            (s + i32::from(a), r + i32::from(a).max(0))
        });
        bias.push(s);
        hi.push(r * 3);
        low.push((s - r) * 3);
    }
    let h = Head {
        w: w.trits,
        scales: w.col_scales,
        upper: hi,
        lower: low,
    };
    assert!(h.scales.iter().all(|v| v.is_finite() && *v >= 0.));
    provision(&h, &bias)?;
    let (mut f, mut p, mut q, mut o) = (
        file("capture"),
        file("p.i32"),
        file("h.i8"),
        file("order.u32"),
    );
    let natural = (0..N).collect::<Vec<_>>();
    let scale = (0..N)
        .map(|_| u32::from_le_bytes(read(&mut o)) as usize)
        .collect::<Vec<_>>();
    let mut check = scale.clone();
    check.sort_unstable();
    assert_eq!(check, natural);
    assert!(scale.windows(2).all(|v| h.scales[v[0]] <= h.scales[v[1]]));
    let priority = (0..2048)
        .chain(248000..N)
        .chain(2048..248000)
        .collect::<Vec<_>>();
    let mut rows = vec![];
    for _ in 0..72 {
        let winner = u32::from_le_bytes(read(&mut f)) as usize;
        let s = f32::from_le_bytes(read(&mut f));
        assert!(s.is_finite() && s > 0.);
        let x = (0..K)
            .map(|_| i16::from_le_bytes(read(&mut f)))
            .collect::<Vec<_>>();
        for &a in &x {
            assert!((-511..=511).contains(&a));
            assert_eq!(a.div_euclid(4), read::<1>(&mut q)[0] as i8 as i16);
        }
        let mut best = f32::NEG_INFINITY;
        let mut id = 0;
        let z = (0..N)
            .map(|j| {
                let v = i32::from_le_bytes(read(&mut p));
                let y = f32::from_le_bytes(read(&mut f));
                assert!(v.abs() <= 128 * 127 * K as i32);
                let cast = |a: i32| (a as f64 * s as f64 * h.scales[j] as f64) as f32;
                assert!(cast(4 * v + h.lower[j]) <= y && cast(4 * v + h.upper[j]) >= y);
                if y > best {
                    best = y;
                    id = j;
                }
                v
            })
            .collect();
        assert_eq!(winner, id);
        rows.push(Row {
            winner,
            x,
            scale: s,
            p: z,
        });
    }
    let mut dense = 0.;
    for block in rows.chunks_exact(8) {
        let lo = block
            .iter()
            .map(|r| {
                r.x.iter()
                    .map(|&x| ((x + 512) >> 2) as u8)
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let start = Instant::now();
        let q = kernel::dense(&h.w, &lo, &bias);
        dense += start.elapsed().as_secs_f64();
        for (j, z) in q.chunks_exact(8).enumerate() {
            for i in 0..8 {
                assert_eq!(z[i], block[i].p[j]);
            }
        }
    }
    println!("all 72 verified dense_s={dense:.6}");
    let honest = (0..72)
        .step_by(8)
        .map(|i| {
            (
                i,
                rows[i..i + 8].iter().map(|r| r.winner).collect::<Vec<_>>(),
            )
        })
        .collect::<Vec<_>>();
    let altered = |eos: bool| {
        (0..8)
            .flat_map(|j| {
                honest.iter().map(move |(start, list)| {
                    let mut v = list.clone();
                    v[j] = if eos { EOS } else { v[j] ^ 1 };
                    (*start, v)
                })
            })
            .collect::<Vec<_>>()
    };
    let mut cases = vec![
        ("honest", honest.clone()),
        ("edit", altered(false)),
        ("eos", altered(true)),
    ];
    if let Some(path) = std::env::args().nth(2) {
        let mut rounds = vec![];
        let mut group = 0;
        let mut accepted_total = 0;
        let mut proposed_total = 0;
        let mut round_count = 0;
        let mut i = 1;
        for line in std::fs::read_to_string(path)?.lines() {
            let (prefix, arr) = line.split_once('[').unwrap();
            let ids = arr
                .trim_end_matches(']')
                .split(", ")
                .filter(|s| !s.is_empty())
                .map(|s| s.parse::<usize>().unwrap())
                .collect::<Vec<_>>();
            let mut fields = prefix.split_whitespace();
            let base = group * 24;
            if fields.next().unwrap() == "draft" {
                assert_eq!(
                    fields.next().unwrap().parse::<usize>().unwrap(),
                    rows[base + i - 1].winner
                );
                let accepted = ids
                    .iter()
                    .enumerate()
                    .take_while(|&(j, t)| rows[base + i + j].winner == *t)
                    .count();
                accepted_total += accepted;
                proposed_total += ids.len();
                round_count += 1;
                rounds.push((base + i, ids));
                i += accepted + 1;
            } else {
                assert_eq!(i, 24);
                for value in [round_count, accepted_total, proposed_total] {
                    assert_eq!(value, fields.next().unwrap().parse::<usize>().unwrap());
                }
                round_count = 0;
                accepted_total = 0;
                proposed_total = 0;
                assert_eq!(
                    ids,
                    rows[base..base + 24]
                        .iter()
                        .map(|r| r.winner)
                        .collect::<Vec<_>>()
                );
                group += 1;
                i = 1;
            }
        }
        assert!(group > 0 && group <= 3 && i == 1 && round_count == 0);
        println!(
            "mtp_rounds={} mtp_proposals={}",
            rounds.len(),
            rounds.iter().map(|e| e.1.len()).sum::<usize>()
        );
        for n in [0, 16, 128, 256, 512, 2048] {
            veto(&h, &rows, &rounds, &natural[..n]);
        }
        veto(&h, &rows, &rounds, &priority[..2368]);
        cases.push(("mtp", rounds));
    }
    for (name, batches) in cases {
        let edited = matches!(name, "edit" | "eos");
        assert!(batches.iter().all(|(base, choices)| {
            let conflicts = choices
                .iter()
                .enumerate()
                .filter(|&(j, &t)| t != rows[base + j].winner)
                .count();
            !edited || conflicts == 1
        }));
        for (label, order, mode) in [
            ("generate", &natural, Policy::Generate),
            ("fixed", &natural, Policy::Fixed),
            ("lazy", &natural, Policy::Lazy),
            ("priority", &priority, Policy::Lazy),
            ("scale", &scale, Policy::Lazy),
            ("produce", &natural, Policy::Generate),
            ("lazy_produce", &natural, Policy::Lazy),
        ] {
            let produce = matches!(label, "produce" | "lazy_produce");
            if produce && name != "mtp" {
                continue;
            }
            let mut times = vec![];
            let mut report = None;
            for _ in 0..6 {
                let mut cost = Cost::default();
                let start = Instant::now();
                for (base, claims) in &batches {
                    let stop = batch(claims, EOS, |j, id| {
                        let r = &rows[base + j];
                        let before = cost.dots;
                        let ok = h.decide(r, id, order, mode, &mut cost);
                        assert_eq!(ok, r.winner == id);
                        if ok {
                            cost.accepted += 1;
                            cost.certified_no_dot += usize::from(cost.dots == before);
                        } else {
                            cost.rejected += 1;
                            cost.rejected_no_dot += usize::from(cost.dots == before);
                        }
                        ok
                    });
                    // A real decoder also needs the bonus (or the token at the
                    // first mismatch). The baseline already generated the latter.
                    let extra = match stop {
                        Stop::Complete(i) => Some(i),
                        Stop::Mismatch(i) if matches!(mode, Policy::Lazy) => Some(i),
                        _ => None,
                    };
                    if let (true, Some(j)) = (produce, extra) {
                        let r = &rows[base + j];
                        assert!(h.decide(r, r.winner, order, Policy::Generate, &mut cost));
                    }
                }
                times.push(start.elapsed().as_secs_f64() * 1e3);
                if let Some(ref expected) = report {
                    assert_eq!(expected, &cost);
                }
                report = Some(cost);
            }
            times.remove(0);
            times.sort_by(f64::total_cmp);
            let s = report.unwrap();
            if edited {
                assert_eq!((s.rejected, s.rows, s.accepted), (72, 324, 252));
            }
            println!(
                "{name} {label} rows={} accepted={} rejected={} tested={} dots={} nodot_ok={} nodot_bad={} median_ms={:.4}",
                s.rows, s.accepted, s.rejected, s.tested, s.dots, s.certified_no_dot,s.rejected_no_dot, times[2]
            );
        }
    }
    Ok(())
}
