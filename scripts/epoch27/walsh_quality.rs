//! Counterfactual for a 14-check Walsh restriction on the *rotated* FFN down input.
//! Build with the same --extern arguments as slack.rs. See walsh-quality.md.
//! The checkpoint is unchanged. The intervention changes the function, not its verifier.
use bonsai_model::fast_lm_head::quantize_activations_absmax as quant;
use dreggference_node::{bonsai_engine::*, gguf_import::ScaleQuantMode, inference::InferenceError};
use std::path::Path;
const QUANT: (ScaleQuantMode, u8) = (ScaleQuantMode::ColMaxNorm7, 10);
const TILES: usize = 136;
const VOC: usize = 248320;
const BAD: [usize; 14] = [
    62, 63, 94, 95, 110, 111, 118, 119, 122, 123, 124, 125, 126, 127,
];

fn had(x: &mut [f64; 128]) {
    let mut n = 1;
    while n < 128 {
        for block in x.chunks_mut(2 * n) {
            for j in 0..n {
                let (a, b) = (block[j], block[n + j]);
                block[j] = a + b;
                block[n + j] = a - b;
            }
        }
        n *= 2;
    }
}
fn energy(x: &[f64; 128], mask: usize) -> f64 {
    BAD.iter().map(|j| x[*j ^ mask].powi(2)).sum()
}
fn best(cost: &[f64; 64]) -> usize {
    2 * (0..64)
        .min_by(|&i, &j| cost[i].total_cmp(&cost[j]))
        .unwrap()
}
fn sign(i: usize, mask: usize) -> f64 {
    if (i & (126 ^ mask)).count_ones() % 2 == 0 {
        1.
    } else {
        -1.
    }
}
// Exactly round a signed vector on the 6-cube to zero total and six zero
// upper-half sums. Each bit correction changes only that marginal.
fn round_tile(x: &[f64], mask: usize, scale: f64) -> [i16; 128] {
    let mut out = [0i16; 128];
    let mut residual = [0.; 64];
    let signum = |i| sign(i, mask);
    for lane in 0..2 {
        let target: [f64; 64] =
            std::array::from_fn(|i| x[2 * i + lane] * scale * signum(2 * i + lane));
        let mut q = target.map(|v| v.round() as i32);
        for i in 0..64 {
            residual[i] = q[i] as f64 - target[i];
        }
        // Keep saturated coordinates fixed, in particular an absmax anchor.
        let mut sum: i32 = q.iter().sum();
        while sum != 0 {
            let step = -sum.signum();
            let i = (0..64)
                .filter(|&i| q[i].abs() < 511)
                .min_by(|&i, &j| {
                    (residual[i] * step as f64).total_cmp(&(residual[j] * step as f64))
                })
                .expect("no unsaturated coordinate");
            q[i] += step;
            residual[i] += step as f64;
            sum += step;
        }
        for shift in 0..6 {
            let bit = 1 << shift;
            let mut sum: i32 = (0..64).filter(|i| i & bit != 0).map(|i| q[i]).sum();
            while sum != 0 {
                let step = -sum.signum();
                let cost = |i: usize| (residual[i] - residual[i ^ bit]) * step as f64;
                let i = (0..64)
                    .filter(|&i| i & bit != 0 && q[i].abs() < 511 && q[i ^ bit].abs() < 511)
                    .min_by(|&i, &j| cost(i).total_cmp(&cost(j)))
                    .expect("no unsaturated edge");
                q[i] += step;
                q[i ^ bit] -= step;
                residual[i] += step as f64;
                residual[i ^ bit] -= step as f64;
                sum += step;
            }
        }
        for i in 0..64 {
            out[2 * i + lane] = (q[i] as f64 * signum(2 * i + lane)) as i16;
        }
    }
    out
}

#[derive(Default)]
struct Stats {
    tiles: usize,
    original_invalid: usize,
    after_invalid: usize,
    changed: usize,
    energy: f64,
    lost: f64,
    error: f64,
    correction: usize,
    // At the fixed quantized vector, which code subspace intersections are
    // already ruled out by a Euclidean lower bound within each half-tile?
    fixed_empty: usize,
    all_empty: usize,
    all_nonmembers: usize,
}

fn disjoint(hq: &[f64; 128], mask: usize) -> bool {
    // Each of the 7 adjacent Walsh pairs splits into independent 64-lane
    // projections on even and odd coordinates. The two numerators are twice
    // the corresponding unnormalized 64-way Walsh moments. A representative
    // in this quantization cell moves each coordinate by at most 0.5001
    // (in quantizer units, allowing ample f32 slack). By Parseval the squared
    // moment sum in each half is then bounded by (64 * 0.5001)^2.
    let mut even = 0.;
    let mut odd = 0.;
    for pair in BAD.chunks_exact(2) {
        let a = hq[pair[0] ^ mask];
        let b = hq[pair[1] ^ mask];
        even += (a + b).powi(2);
        odd += (a - b).powi(2);
    }
    f64::max(even, odd) > (128. * 0.5001f64).powi(2)
}

// Over F3 the same 14 Walsh syndromes split into seven marginal sums per
// lane. The center and its six neighbors give an invertible pivot set.
fn repair_mod3(q: &mut [i16]) {
    let balanced = |v: i32| (v + 1).rem_euclid(3) - 1;
    let polarity = |i: usize| sign(2 * i, 0) as i32;
    for lane in 0..2 {
        let v: [i32; 64] = std::array::from_fn(|i| polarity(i) * q[2 * i + lane] as i32);
        let center = (0..64)
            .find(|&i| v[i].abs() < 510 && (0..6).all(|k| v[i ^ (1 << k)].abs() < 510))
            .expect("no free basis");
        let mut total = v.iter().sum::<i32>();
        for k in 0..6 {
            let bit = 1 << k;
            let d = balanced(
                -(0..64)
                    .filter(|i| (i ^ center) & bit != 0)
                    .map(|i| v[i])
                    .sum::<i32>(),
            );
            let j = center ^ bit;
            q[2 * j + lane] += (d * polarity(j)) as i16;
            total += d;
        }
        q[2 * center + lane] += (balanced(-total) * polarity(center)) as i16;
    }
}
#[derive(Debug, PartialEq, Eq, Copy, Clone)]
enum Mode {
    Fit,
    Base,
    Fixed,
    Calibrated,
    Adaptive,
    Mod3,
}
struct Backend<'a> {
    mode: Mode,
    costs: &'a mut [[f64; 64]],
    stats: &'a mut Stats,
}
impl Backend<'_> {
    fn project(&mut self, w: &BonsaiPtq1Weight, x: &[f32], rows: usize, layer: usize) -> Vec<f32> {
        assert_eq!(w.k, TILES * 128);
        assert!(w.name.ends_with("ffn_down.weight"));
        let original = quant(x, rows, w.k, 10).unwrap();
        let mut result = x.to_vec();
        let mut expected = original.data.clone();
        let stats = &mut self.stats;
        for row in 0..rows {
            let begin = row * w.k;
            let mut chosen = [0usize; TILES];
            let mut projected = vec![0.; w.k];
            let mut max = 0f64;
            for (j, mask) in chosen.iter_mut().enumerate() {
                let off = begin + j * 128;
                let mut f: [f64; 128] = std::array::from_fn(|i| x[off + i] as f64);
                had(&mut f);
                let costs = &mut self.costs[layer * TILES + j];
                if self.mode == Mode::Fit {
                    for (i, c) in costs.iter_mut().enumerate() {
                        *c += energy(&f, 2 * i);
                    }
                    continue;
                }
                *mask = match self.mode {
                    Mode::Base | Mode::Fixed | Mode::Mod3 => 0,
                    Mode::Calibrated => best(costs),
                    Mode::Adaptive => best(&std::array::from_fn(|i| energy(&f, 2 * i))),
                    _ => unreachable!(),
                };
                stats.tiles += 1;
                stats.energy += f.iter().map(|v| v * v).sum::<f64>() / 128.;
                let mut old = std::array::from_fn(|i| original.data[off + i] as f64);
                had(&mut old);
                if self.mode == Mode::Mod3 {
                    stats.original_invalid +=
                        usize::from(BAD.iter().any(|&j| old[j] as i32 % 3 != 0));
                    repair_mod3(&mut expected[off..off + 128]);
                    for i in off..off + 128 {
                        if expected[i] != original.data[i] {
                            stats.changed += 1;
                            stats.correction += 1;
                            result[i] = expected[i] as f32 * original.act_scales[row];
                        }
                        stats.error += ((expected[i] - original.data[i]) as f64
                            * original.act_scales[row] as f64)
                            .powi(2);
                    }
                    continue;
                }
                stats.original_invalid += usize::from(energy(&old, *mask) != 0.);
                if self.mode == Mode::Base {
                    stats.fixed_empty += usize::from(disjoint(&old, 0));
                    stats.all_empty += usize::from((0..64).all(|m| disjoint(&old, m * 2)));
                    stats.all_nonmembers += usize::from((0..64).all(|m| energy(&old, m * 2) > 0.));
                    continue;
                }
                stats.lost += energy(&f, *mask) / 128.;
                for i in BAD {
                    f[i ^ *mask] = 0.;
                }
                had(&mut f);
                for (i, v) in f.into_iter().enumerate() {
                    projected[j * 128 + i] = v / 128.;
                    max = max.max((v / 128.).abs());
                }
            }
            if matches!(self.mode, Mode::Fit | Mode::Base) {
                continue;
            }
            if self.mode == Mode::Mod3 {
                let actual = quant(&result[begin..begin + w.k], 1, w.k, 10).unwrap();
                assert_eq!(actual.data, expected[begin..begin + w.k]);
                assert_eq!(
                    actual.act_scales[0].to_bits(),
                    original.act_scales[row].to_bits()
                );
                for part in actual.data.chunks_exact(128) {
                    let mut y = std::array::from_fn(|i| part[i] as f64);
                    had(&mut y);
                    stats.after_invalid += usize::from(BAD.iter().any(|&j| y[j] as i32 % 3 != 0));
                }
                continue;
            }
            if max == 0. {
                expected[begin..begin + w.k].fill(0);
                result[begin..begin + w.k].fill(0.);
                continue;
            }
            let scale = 511. / max;
            for (j, mask) in chosen.iter().enumerate() {
                let start = j * 128;
                let y = round_tile(&projected[start..start + 128], *mask, scale);
                for (i, v) in y.into_iter().enumerate() {
                    let idx = begin + start + i;
                    let z = (v as f64 / scale) as f32;
                    stats.error += (z as f64 - x[idx] as f64).powi(2);
                    stats.changed += usize::from(v != original.data[idx]);
                    stats.correction +=
                        usize::from(v != (projected[start + i] * scale).round() as i16);
                    result[idx] = z;
                    expected[idx] = v;
                }
            }
            let actual = quant(&result[begin..begin + w.k], 1, w.k, 10).unwrap();
            assert_eq!(actual.data, expected[begin..begin + w.k]);
            for (j, mask) in chosen.iter().enumerate() {
                let mut y = std::array::from_fn(|i| actual.data[j * 128 + i] as f64);
                had(&mut y);
                stats.after_invalid += usize::from(energy(&y, *mask) != 0.);
            }
        }
        assert_eq!(stats.after_invalid, 0);
        result
    }
}

struct DownProbe<F> {
    transform: F,
    calls: usize,
    hidden: Vec<f32>,
}
impl<F: FnMut(&BonsaiPtq1Weight, &[f32], usize, usize) -> Vec<f32>> BonsaiProjectionBackend
    for DownProbe<F>
{
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let idx = self.calls;
        self.calls += 1;
        let modified;
        let input = if idx % 4 == 3 {
            modified = (self.transform)(w, x, rows, idx / 4);
            &modified[..]
        } else {
            x
        };
        let y = w.apply_col_quant_rows(input, rows, QUANT.0, QUANT.1)?;
        if idx % 2 == 1 {
            assert_eq!(self.hidden.len(), y.len());
            for (dst, v) in self.hidden.iter_mut().zip(&y) {
                *dst += *v;
            }
        }
        Ok(y)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}

fn run(
    model: &BonsaiGgufModel,
    mode: Mode,
    costs: &mut [[f64; 64]],
    stats: &mut Stats,
    tokens: &[u32],
) -> Result<Vec<f32>, Box<dyn std::error::Error>> {
    let mut probe = Backend { mode, costs, stats };
    teacher_with_down(model, tokens, |w, x, rows, layer| {
        probe.project(w, x, rows, layer)
    })
}

/// Teacher-force every supplied next ID and expose all 64 rotated FFN down inputs.
pub(crate) fn teacher_with_down(
    model: &BonsaiGgufModel,
    tokens: &[u32],
    transform: impl FnMut(&BonsaiPtq1Weight, &[f32], usize, usize) -> Vec<f32>,
) -> Result<Vec<f32>, Box<dyn std::error::Error>> {
    assert!(tokens.len() >= 2);
    let ids = &tokens[..tokens.len() - 1];
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    };
    let mut state = BonsaiModelState::new_for_model(model, cfg.try_chunk_buf_config()?);
    let mut b = DownProbe {
        transform,
        calls: 0,
        hidden: model.embed(ids)?,
    };
    let (last, tail, ..) = forward_tokens_verifiable(
        model,
        &mut b,
        &mut state,
        ids,
        VerifiableTokenMode::ChunkBuf,
        false,
        Some(QUANT),
    )?;
    assert_eq!((b.calls, state.total_gdn_wraps()), (256, 0));
    let hidden = std::mem::take(&mut b.hidden);
    let end = (ids.len() - 1) * 5120;
    assert!(hidden[end..]
        .iter()
        .zip(&last)
        .all(|(x, y)| x.to_bits() == y.to_bits()));
    let mut logits = model.lm_head_rows(
        &mut b,
        &hidden[..end],
        ids.len() - 1,
        &model.output_norm,
        false,
        Some(QUANT),
    )?;
    logits.extend(tail);
    assert_eq!(logits.len(), ids.len() * VOC);
    assert!(logits.iter().all(|v| v.is_finite()));
    Ok(logits)
}

pub(crate) fn logz(x: &[f32]) -> f64 {
    let m = x[argmax_f32(x) as usize] as f64;
    m + x.iter().map(|&v| (v as f64 - m).exp()).sum::<f64>().ln()
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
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
    let mut costs = vec![[0.; 64]; 64 * TILES];
    let prompts: [&[u32]; 8] = [
        &[7734, 264, 11316, 883, 264, 2526, 14882, 13],
        &[760, 2250, 7736, 353, 1000, 4992, 513],
        &[72240, 279, 21388, 314, 7478, 10482, 13],
        &[826, 2943, 2433, 1669, 303, 264, 13159, 13],
        &[3710, 8311, 948, 9561, 94708, 30],
        &[814, 20139, 3069, 279, 12515, 369, 6105, 13],
        &[623, 264, 11012, 2956, 11, 279, 8598],
        &[32, 1623, 15417, 264, 2236, 321, 15175],
    ];
    let only_base = std::env::args().nth(2).as_deref() == Some("--cells");
    let only_mod3 = std::env::args().nth(2).as_deref() == Some("--mod3");
    for p in &prompts[..if only_base || only_mod3 { 0 } else { 2 }] {
        run(&model, Mode::Fit, &mut costs, &mut Stats::default(), p)?;
        eprintln!("fit {p:?}");
    }
    for (index, p) in prompts[2..].iter().enumerate() {
        let mut base = Vec::new();
        for mode in [
            Mode::Base,
            Mode::Fixed,
            Mode::Calibrated,
            Mode::Adaptive,
            Mode::Mod3,
        ] {
            if only_mod3 && !matches!(mode, Mode::Base | Mode::Mod3) {
                continue;
            }
            if only_base && mode != Mode::Base {
                continue;
            }
            let mut stats = Stats::default();
            let z = run(&model, mode, &mut costs, &mut stats, p)?;
            if mode == Mode::Base {
                base = z.clone();
            }
            let mut stats_by_token = vec![];
            for ((x, y), &target) in base.chunks_exact(VOC).zip(z.chunks_exact(VOC)).zip(&p[1..]) {
                let a = logz(x);
                let b = logz(y);
                let kl = x
                    .iter()
                    .zip(y)
                    .map(|(&u, &v)| {
                        let logp = u as f64 - a;
                        logp.exp() * (logp - v as f64 + b)
                    })
                    .sum::<f64>();
                let nll = b - y[target as usize] as f64;
                let top = argmax_f32(y);
                stats_by_token.push(format!("[{target},{top},{nll},{kl}]"));
            }
            assert_eq!(stats.tiles, (p.len() - 1) * 64 * TILES);
            let Stats {
                tiles,
                original_invalid,
                after_invalid,
                changed,
                energy,
                lost,
                error,
                correction,
                fixed_empty,
                all_empty,
                all_nonmembers,
            } = stats;
            println!(
                r#"{{"case":{index},"tokens":{p:?},"mode":"{mode:?}","tiles":{tiles},"original_invalid":{original_invalid},"after_invalid":{after_invalid},"changed":{changed},"energy":{energy},"lost":{lost},"error":{error},"correction":{correction},"fixed_empty":{fixed_empty},"all_empty":{all_empty},"all_nonmembers":{all_nonmembers},"positions":[{}]}}"#,
                stats_by_token.join(",")
            );
            eprintln!("{index} {mode:?} lost_fraction={}", lost / energy);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn every_basis_rounds_and_cell_bound_accepts_true_member() {
        for j in 0..64 {
            let mask = 2 * j;
            let mut x = std::array::from_fn(|i| (((i * 177 + 233 * j) % 503) as f64 - 251.) / 3.);
            had(&mut x);
            for i in BAD {
                x[i ^ mask] = 0.;
            }
            had(&mut x);
            let mut v = x.map(|v| v / 128.);
            let y = round_tile(&v, mask, 1.);
            let mut f = y.map(f64::from);
            had(&mut f);
            assert_eq!(energy(&f, mask), 0.);
            assert!(!disjoint(&f, mask));
            v = v.map(f64::round);
            had(&mut v);
            assert!(!disjoint(&v, mask));
        }
    }
    #[test]
    fn mod_three_repair_and_one_coordinate_alias() {
        let mut q: [i16; 128] = std::array::from_fn(|i| (i * 17 % 79) as i16 - 38);
        let old = q;
        repair_mod3(&mut q);
        assert!(q.iter().zip(&old).filter(|(a, b)| a != b).count() <= 14);
        assert!(q.iter().zip(&old).all(|(a, b)| (a - b).abs() <= 1));
        for (edit, expected) in [(0, true), (1, false), (2, false), (3, true)] {
            let mut f = q.map(f64::from);
            f[11] += edit as f64;
            had(&mut f);
            assert_eq!(BAD.iter().all(|&j| f[j] as i32 % 3 == 0), expected);
        }
    }
}
