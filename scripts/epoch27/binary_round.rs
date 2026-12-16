//! Deterministic coset rounding experiment. Build as for walsh_quality.rs.
//! ./binary_round MODEL.gguf > rows.jsonl (public fixed payload).
//! ./binary_round MODEL.gguf --edge > edge.jsonl for longer close decisions.
#[allow(dead_code)]
#[path = "walsh_quality.rs"]
mod harness;
use bonsai_model::fast_lm_head::quantize_activations_absmax as quant;
use dreggference_node::bonsai_engine::{argmax_f32, BonsaiGgufModel};
use harness::{logz, teacher_with_down};
use std::path::Path;

const N: usize = 127;
const S: usize = 1 << 14;
const TILES: usize = 136;
const VOC: usize = 248320;
const EPS: [f64; 6] = [0., 1. / 1024., 1. / 32., 1. / 8., 1. / 4., 0.5];
fn mul(mut x: usize, mut y: usize) -> usize {
    // GF(128) reduced by X^7+X+1.
    let mut z = 0;
    while y > 0 {
        if y & 1 != 0 {
            z ^= x;
        }
        x <<= 1;
        if x >= 128 {
            x ^= 131;
        }
        y >>= 1;
    }
    z
}
type Triple = [u8; 3]; // 127 is padding, never modified or checked.
struct Code {
    h: [usize; 128],
    table: Vec<Vec<Triple>>,
}
impl Code {
    fn new() -> Self {
        let mut h = [0; 128];
        let mut x = 1;
        for i in 0..N {
            assert_eq!(h[x - 1], 0);
            h[x - 1] = x | (mul(mul(x, x), x) << 7);
            x = mul(x, 2);
            assert!(i == N - 1 || x != 1);
        }
        assert_eq!(x, 1);
        let mut table = vec![vec![]; S];
        table[0].push([127; 3]);
        for i in 0..N {
            table[h[i]].push([i as u8, 127, 127]);
        }
        for i in 0..N {
            for j in i + 1..N {
                table[h[i] ^ h[j]].push([i as u8, j as u8, 127]);
            }
        }
        assert!(table.iter().all(|bucket| bucket.len() <= 1));
        let mut weight_five = false;
        for i in 0..N {
            for j in i + 1..N {
                for k in j + 1..N {
                    let bucket = &mut table[h[i] ^ h[j] ^ h[k]];
                    weight_five |= bucket.first().is_some_and(|v| v[1] != 127 && v[2] == 127);
                    bucket.push([i as u8, j as u8, k as u8]);
                }
            }
        }
        assert!(weight_five);
        let mut shortest = [0; 4];
        let mut sizes = [0; 128];
        for (syndrome, bucket) in table.iter().enumerate() {
            assert!(!bucket.is_empty());
            shortest[bucket[0].iter().filter(|&&i| i != 127).count()] += 1;
            sizes[bucket.len()] += 1;
            let mut used = 0u128;
            for &[a, b, c] in bucket {
                assert_eq!(h[a as usize] ^ h[b as usize] ^ h[c as usize], syndrome);
                for x in [a, b, c] {
                    if x != 127 {
                        assert_eq!(used & (1u128 << x), 0);
                        used |= 1u128 << x;
                    }
                }
            }
        }
        assert_eq!(shortest, [1, 127, 8001, 8255]);
        assert_eq!((sizes[1], sizes[21]), (128, 16256));
        eprintln!(
            "radius histogram {shortest:?}, counts {:?}",
            sizes
                .iter()
                .enumerate()
                .filter(|(_, n)| **n > 0)
                .collect::<Vec<_>>()
        );
        Self { h, table }
    }
    fn syndrome(&self, q: &[i16]) -> usize {
        assert_eq!(q.len(), 128);
        q.iter()
            .zip(self.h)
            .filter_map(|(x, h)| (x & 1 != 0).then_some(h))
            .fold(0, |s, x| s ^ x)
    }
}
fn target(case: usize, row: usize, layer: usize, tile: usize) -> usize {
    assert!(case < 65536 && row < 65536 && layer < 64 && tile < TILES);
    let mut x =
        (((case as u64) << 32) | ((row as u64) << 16) | ((layer as u64) << 8) | tile as u64)
            .wrapping_add(0x9e3779b97f4a7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    (x ^ (x >> 31)) as usize % S
}
#[derive(Default)]
struct Stats {
    tiles: usize,
    anchors: usize,
    integer: usize,
    erased_tiles: usize,
    uncovered: usize,
    weight: [usize; 4],
    attainable: [usize; 6],
    picked: [usize; 6],
    orig_sse: f64,
    extra: f64,
    first: f64,
    ties: usize,
    max_dist: f64,
    unmodified_ties: usize,
}
fn repair(code: &Code, want: usize, x: &[f32], inv: f32, q: &mut [i16], stats: &mut Stats) -> bool {
    stats.tiles += 1;
    let gap = code.syndrome(q) ^ want;
    let mut cost = [0.; 128];
    let mut step = [0i16; 128];
    let mut dist = [0.; 128];
    let mut has_erasures = false;
    for i in 0..N {
        let t = (x[i] * inv) as f64;
        let error = t - q[i] as f64;
        stats.orig_sse += error * error;
        if q[i].abs() == 511 || error == 0. {
            if q[i].abs() == 511 {
                stats.anchors += 1;
            } else {
                stats.integer += 1;
            }
            cost[i] = f64::INFINITY;
            dist[i] = f64::INFINITY;
            has_erasures = true;
        } else {
            assert!(error.abs() <= 0.5);
            step[i] = if error > 0. { 1 } else { -1 };
            cost[i] = 1. - 2. * error.abs();
            dist[i] = 1. - error.abs();
            stats.unmodified_ties += usize::from(error.abs() == 0.5);
        }
    }
    stats.erased_tiles += usize::from(has_erasures);
    let mut opt = f64::INFINITY;
    let mut minmax = f64::INFINITY;
    let mut choice = [127; 3];
    for &p in &code.table[gap] {
        let [i, j, k] = p.map(usize::from);
        let c = cost[i] + cost[j] + cost[k];
        minmax = minmax.min(dist[i].max(dist[j]).max(dist[k]));
        if c < opt {
            if opt.is_infinite() {
                stats.first += c;
            }
            choice = p;
            opt = c;
        }
    }
    if opt.is_infinite() {
        stats.uncovered += 1;
        return false;
    }
    stats.extra += opt;
    let mut count = 0;
    let mut picked = 0f64;
    for i in choice.map(usize::from) {
        if i != N {
            q[i] += step[i];
            count += 1;
            assert!(step[i] != 0 && q[i].abs() <= 511);
            picked = picked.max(dist[i]);
            stats.ties += usize::from(cost[i] == 0.);
        }
    }
    for (i, limit) in EPS.into_iter().enumerate() {
        stats.attainable[i] += usize::from(minmax <= 0.5 + limit);
        stats.picked[i] += usize::from(picked <= 0.5 + limit);
    }
    stats.max_dist = stats.max_dist.max(picked);
    stats.weight[count] += 1;
    assert_eq!(code.syndrome(q), want);
    true
}

fn trial(
    model: &BonsaiGgufModel,
    code: &Code,
    case: usize,
    tokens: &[u32],
) -> Result<(), Box<dyn std::error::Error>> {
    let base = teacher_with_down(model, tokens, |_, x, _, _| x.to_vec())?;
    let mut s = Stats::default();
    let changed = teacher_with_down(model, tokens, |w, x, rows, layer| {
        assert_eq!(w.k, 128 * TILES);
        assert!(w.name.ends_with("ffn_down.weight"));
        let mut output = x.to_vec();
        let mut u = quant(x, rows, w.k, 10).unwrap();
        for row in 0..rows {
            let start = row * w.k;
            let m = x[start..start + w.k]
                .iter()
                .fold(0f32, |m, v| m.max(v.abs()));
            let inv = if m == 0. { 0. } else { 511. / m };
            for tile in 0..TILES {
                let off = start + tile * 128;
                let q = &mut u.data[off..off + 128];
                let before: [i16; 128] = q.try_into().unwrap();
                let ok = repair(
                    code,
                    target(case, row, layer, tile),
                    &x[off..off + 128],
                    inv,
                    q,
                    &mut s,
                );
                if !ok {
                    assert_eq!(q, before);
                    continue;
                }
                for i in 0..N {
                    if q[i] != before[i] {
                        assert_eq!(q[i].abs_diff(before[i]), 1);
                        output[off + i] = if q[i].abs() == 511 {
                            m.copysign(q[i] as f32)
                        } else {
                            q[i] as f32 * u.act_scales[row]
                        };
                    }
                }
            }
        }
        let actual = quant(&output, rows, w.k, 10).unwrap();
        assert_eq!(actual.data, u.data);
        assert_eq!(actual.act_scales, u.act_scales);
        output
    })?;
    assert_eq!(s.tiles, (tokens.len() - 1) * TILES * 64);
    let mut scores = vec![];
    for ((x, y), &want) in base
        .chunks_exact(VOC)
        .zip(changed.chunks_exact(VOC))
        .zip(&tokens[1..])
    {
        let a = logz(x);
        let b = logz(y);
        let kl = x
            .iter()
            .zip(y)
            .map(|(&v, &w)| {
                let lp = v as f64 - a;
                lp.exp() * (lp - w as f64 + b)
            })
            .sum::<f64>();
        let p = argmax_f32(x) as usize;
        let q = argmax_f32(y) as usize;
        let gap = |v: &[f32], i: usize| {
            v[i] as f64
                - v.iter()
                    .enumerate()
                    .filter(|&(j, _)| i != j)
                    .map(|(_, v)| *v)
                    .fold(f32::NEG_INFINITY, f32::max) as f64
        };
        let u = a - x[want as usize] as f64;
        let v = b - y[want as usize] as f64;
        scores.push(format!(
            "[{want},{p},{q},{u},{v},{kl},{},{}]",
            gap(x, p),
            gap(y, q)
        ));
    }
    let Stats {
        tiles,
        anchors,
        integer,
        erased_tiles,
        uncovered,
        weight,
        attainable,
        picked,
        orig_sse,
        extra,
        first,
        ties,
        max_dist,
        unmodified_ties,
    } = s;
    println!(
        r#"{{"case":{case},"tokens":{tokens:?},"tiles":{tiles},"anchors":{anchors},"integer":{integer},"erased_tiles":{erased_tiles},"uncovered":{uncovered},"weight":{weight:?},"attainable":{attainable:?},"picked":{picked:?},"orig_sse":{orig_sse},"extra":{extra},"first":{first},"ties":{ties},"max_dist":{max_dist},"unmodified_ties":{unmodified_ties},"scores":[{}]}}"#,
        scores.join(",")
    );
    eprintln!("case={case} uncovered={uncovered} weight={weight:?} extra={extra}");
    Ok(())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let code = Code::new();
    let path = std::env::args().nth(1).unwrap();
    let model = BonsaiGgufModel::load(Path::new(&path), true)?;
    assert_eq!(
        (
            model.config.num_layers,
            model.config.hidden_size,
            model.lm_head.n
        ),
        (64, 5120, VOC)
    );
    let data: [&[u32]; 8] = [
        &[72240, 279, 21388, 314, 7478, 10482, 13],
        &[826, 2943, 2433, 1669, 303, 264, 13159, 13],
        &[3710, 8311, 948, 9561, 94708, 30],
        &[814, 20139, 3069, 279, 12515, 369, 6105, 13],
        &[623, 264, 11012, 2956, 11, 279, 8598],
        &[32, 1623, 15417, 264, 2236, 321, 15175],
        &[826, 2943, 2433, 1669, 303, 264, 13159, 13, 271, 248068],
        &[
            72240, 279, 21388, 314, 7478, 10482, 13, 271, 248068, 198, 760, 1156, 369, 9859, 728,
            310, 7276, 279, 21388, 314, 7478, 10482, 13, 1061, 369, 264, 11190,
        ],
    ];
    let edge = std::env::args().nth(2).as_deref() == Some("--edge");
    for (case, tokens) in data.into_iter().enumerate() {
        if (case >= 6) == edge {
            trial(&model, &code, case, tokens)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod controls {
    use super::*;
    #[test]
    fn bch_singleton_frozen_and_four_edit_escape() {
        let code = Code::new();
        // A frozen singleton has no compatible <=3-edit solution. One extra
        // change at j shifts the problem to a pair syndrome with 20 disjoint
        // triples available besides {i,j}. Only the <=3 version ran on GGUF.
        for i in 0..N {
            let j = (i + 1) % N;
            let mut x = [0.125; 128];
            x[i] = 0.;
            let mut q = [0; 128];
            assert!(!repair(
                &code,
                code.h[i],
                &x,
                1.,
                &mut q,
                &mut Stats::default()
            ));
            let alternatives = &code.table[code.h[i] ^ code.h[j]];
            assert_eq!(alternatives.len(), 21);
            for triple in &alternatives[1..] {
                q = [0; 128];
                q[j] = 1;
                for k in triple.map(usize::from) {
                    assert!(k < N && k != i && k != j);
                    q[k] = 1;
                }
                assert_eq!(code.syndrome(&q), code.h[i]);
            }
        }
    }
    #[test]
    fn exact_ties_can_carry_a_message_when_present() {
        let code = Code::new();
        let mut q = [1; 128];
        let mut stats = Stats::default();
        let want = code.syndrome(&q) ^ code.h[0] ^ code.h[1];
        assert!(repair(&code, want, &[0.5; 128], 1., &mut q, &mut stats));
        assert_eq!(stats.extra, 0.);
        assert_eq!(stats.ties, 2);
        assert_eq!(stats.attainable[0], 1);
    }
    #[test]
    fn edits_and_payload_do_not_authenticate() {
        let code = Code::new();
        let mut q = [0; 128];
        let x = [0.49; 128];
        let want = 0x273a;
        assert!(repair(&code, want, &x, 1., &mut q, &mut Stats::default()));
        assert_eq!(code.syndrome(&q), want);
        let first = q;
        q[91] += 1;
        assert_ne!(code.syndrome(&q), want);
        q[91] += 1;
        assert_eq!(code.syndrome(&q), want);
        q[127] += 1;
        assert_eq!(code.syndrome(&q), want);
        let mut other = [0; 128];
        for k in code.table[want].last().unwrap().map(usize::from) {
            if k != 127 {
                other[k] = 1;
            }
        }
        assert!(first.iter().zip(&other).filter(|(a, b)| a != b).count() >= 5);
        assert_eq!(code.syndrome(&other), want);
    }
}
