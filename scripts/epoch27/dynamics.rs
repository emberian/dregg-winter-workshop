//! Single exact half-tie counterfactual on the public 27B garden trajectory.
//! Same GGUF and compile flags as slack.rs. See docs/notes/epoch27-dynamics.md.
//! The released deterministic quantizer has ONE legal answer. This probe
//! measures a hypothetical nearest-integer relation allowing either tie.
//! Keep the reference input IDs for both branches, including after EOS.
use bonsai_model::fast_lm_head::quantize_activations_absmax as quant;
use dreggference_node::{bonsai_engine::*, gguf_import::ScaleQuantMode, inference::InferenceError};
use std::{path::Path, time::Instant};
const MODE: ScaleQuantMode = ScaleQuantMode::ColMaxNorm7;
const PROMPT: [u32; 8] = [826, 2943, 2433, 1669, 303, 264, 13159, 13];
const CLAIM: [u32; 24] = [
    271, 248068, 198, 760, 1156, 369, 9859, 728, 310, 1103, 2943, 2433, 1669, 303, 264, 13159, 13,
    1061, 369, 264, 29350, 3296, 13, 6558,
];
const D: usize = 5120;
const N: usize = 248320;
const R: usize = 31;
#[derive(Clone, Copy, Debug)]
struct Tie {
    call: usize,
    row: usize,
    coord: usize,
    scaled: f32,
}
struct Run {
    calls: usize,
    names: Vec<String>,
    change: Option<Tie>,
    ties: Vec<Tie>,
    changed: usize,
    hidden: Vec<f32>,
    layers: Vec<Vec<f32>>,
}
impl BonsaiProjectionBackend for Run {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let i = self.calls;
        assert_eq!(w.name, self.names[i]);
        assert_eq!(rows, R);
        self.calls += 1;
        let mut modified;
        let mut input = x;
        if self.change.is_none() || self.change.unwrap().call == i {
            let before = quant(x, rows, w.k, 10).unwrap();
            let mut pick = None;
            for (r, row) in x.chunks_exact(w.k).enumerate() {
                let m = row.iter().map(|v| v.abs()).fold(0f32, f32::max);
                if m == 0.0 {
                    continue;
                }
                let inv = 511.0 / m;
                assert!(inv.is_finite());
                for (j, &v) in row.iter().enumerate() {
                    let s = v * inv;
                    if s.fract().abs() != 0.5 {
                        continue;
                    }
                    let t = Tie {
                        call: i,
                        row: r,
                        coord: j,
                        scaled: s,
                    };
                    self.ties.push(t);
                    if let Some(target) = self.change {
                        if (target.row, target.coord) == (r, j) {
                            assert_eq!(s.to_bits(), target.scaled.to_bits());
                            assert!(pick.is_none() && v.abs() < m);
                            let idx = r * w.k + j;
                            let q = before.data[idx];
                            assert_eq!(q as f32, s.round());
                            let alt = q - q.signum();
                            assert_eq!((alt as f32 - s).abs(), 0.5);
                            pick = Some((idx, alt, alt as f32 / inv));
                        }
                    }
                }
            }
            if let Some((idx, alt, value)) = pick {
                modified = x.to_vec();
                modified[idx] = value;
                let after = quant(&modified, rows, w.k, 10).unwrap();
                assert_eq!(after.data[idx], alt);
                assert_eq!(
                    before
                        .data
                        .iter()
                        .zip(&after.data)
                        .map(|(a, b)| a.abs_diff(*b) as u64)
                        .sum::<u64>(),
                    1
                );
                assert!(before
                    .act_scales
                    .iter()
                    .zip(&after.act_scales)
                    .all(|(a, b)| a.to_bits() == b.to_bits()));
                self.changed += 1;
                input = &modified;
            }
        }
        let y = w.apply_col_quant_rows(input, rows, MODE, 10)?;
        if i % 4 == 1 || i % 4 == 3 {
            assert_eq!(y.len(), R * D);
            for (a, b) in self.hidden.iter_mut().zip(&y) {
                *a += *b;
            }
            if i % 4 == 3 {
                self.layers.push(self.hidden.clone());
            }
        }
        if i % 64 == 63 {
            eprintln!(
                "layer={} elapsed_calls={} ties={}",
                i / 4,
                self.calls,
                self.ties.len()
            );
        }
        Ok(y)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}

fn pass(
    model: &BonsaiGgufModel,
    change: Option<Tie>,
) -> Result<(Run, Vec<f32>, BonsaiModelState), Box<dyn std::error::Error>> {
    let t = Instant::now();
    let ids: Vec<_> = PROMPT.iter().chain(&CLAIM[..23]).copied().collect();
    assert_eq!(ids.len(), R);
    let mut run = Run {
        calls: 0,
        names: model
            .worker_weights(false, false)
            .iter()
            .map(|w| w.name.clone())
            .collect(),
        change,
        ties: vec![],
        changed: 0,
        hidden: model.embed(&ids)?,
        layers: vec![],
    };
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    };
    let mut state = BonsaiModelState::new_for_model(model, cfg.try_chunk_buf_config()?);
    let (last, final_logits, ..) = forward_tokens_verifiable(
        model,
        &mut run,
        &mut state,
        &ids,
        VerifiableTokenMode::ChunkBuf,
        false,
        Some((MODE, 10)),
    )?;
    assert_eq!(
        (run.changed, state.total_gdn_wraps(), run.calls, state.pos),
        (usize::from(change.is_some()), 0, 256, R)
    );
    assert!(run.hidden[(R - 1) * D..]
        .iter()
        .map(|v| v.to_bits())
        .eq(last.iter().map(|v| v.to_bits())));
    let h = run.hidden[(PROMPT.len() - 1) * D..(R - 1) * D].to_vec();
    let mut scores = model.lm_head_rows(
        &mut run,
        &h,
        23,
        &model.output_norm,
        false,
        Some((MODE, 10)),
    )?;
    scores.extend(final_logits);
    assert!(scores.len() == 24 * N && scores.iter().all(|v| v.is_finite()));
    let out: Vec<_> = scores.chunks_exact(N).map(argmax_f32).collect();
    if change.is_none() {
        assert_eq!(&out, &CLAIM);
    }
    eprintln!(
        "pass {change:?} time {:.2} tokens={out:?}",
        t.elapsed().as_secs_f64()
    );
    Ok((run, scores, state))
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let s = std::env::args().nth(1).ok_or("dynamics MODEL.gguf")?;
    let model = BonsaiGgufModel::load(Path::new(&s), true)?;
    assert_eq!(
        (
            model.config.num_layers,
            model.config.hidden_size,
            model.lm_head.n
        ),
        (64, D, N)
    );
    let (base, logits, state) = pass(&model, None)?;
    let first = base.ties.iter().find(|t| t.row < PROMPT.len()).unwrap();
    let late = base
        .ties
        .iter()
        .rev()
        .find(|t| t.row >= PROMPT.len() - 1 && t.row < R - 1)
        .unwrap();
    eprintln!("first={first:?} late={late:?}");
    println!(
        r#"{{"prompt":{PROMPT:?},"reference":{CLAIM:?},"half_ties":{},"runs":["#,
        base.ties.len()
    );
    for (n, tie) in [first, late].into_iter().enumerate() {
        let (alt, s, new) = pass(&model, Some(*tie))?;
        if n > 0 {
            println!(",");
        }
        report(
            &base,
            &alt,
            &logits,
            &s,
            *tie,
            state.state_bit_eq(&new, false),
        );
    }
    println!("]}}");
    Ok(())
}
fn diff(a: &[f32], b: &[f32]) -> (usize, f64, f64) {
    assert_eq!(a.len(), b.len());
    let mut ct = 0;
    let mut max = 0f64;
    let mut ss = 0.;
    for (&x, &y) in a.iter().zip(b) {
        let d = x as f64 - y as f64;
        assert!(d.is_finite());
        ct += usize::from(x.to_bits() != y.to_bits());
        max = max.max(d.abs());
        ss += d * d;
    }
    (ct, max, (ss / a.len() as f64).sqrt())
}
fn report(b: &Run, a: &Run, l: &[f32], s: &[f32], t: Tie, e: bool) {
    println!(
        r#"{{"projection":{},"name":"{}","input_position":{},"coordinate":{},"scaled":{},"before":{},"after":{},"same_final_state":{},"layers":["#,
        t.call,
        b.names[t.call],
        t.row,
        t.coord,
        t.scaled,
        t.scaled.round(),
        t.scaled.trunc(),
        e
    );
    for (i, (u, v)) in b.layers.iter().zip(&a.layers).enumerate() {
        let (n, max, rms) = diff(u, v);
        let rows: Vec<_> = u
            .chunks_exact(D)
            .zip(v.chunks_exact(D))
            .map(|(x, y)| diff(x, y).0)
            .collect();
        assert!(rows[..t.row].iter().all(|x| *x == 0));
        if i < t.call / 4 {
            assert_eq!(n, 0);
        }
        if i > 0 {
            println!(",");
        }
        print!(r#"[{i},{n},{max},{rms},{rows:?}]"#);
    }
    println!(r#"],"draws":["#);
    for (i, (old, new)) in l.chunks_exact(N).zip(s.chunks_exact(N)).enumerate() {
        if i > 0 {
            println!(",");
        }
        let (n, max, rms) = diff(old, new);
        let c = CLAIM[i] as usize;
        let d = (0..N)
            .filter(|&j| j != c)
            .max_by(|&a, &b| old[a].total_cmp(&old[b]).then(b.cmp(&a)))
            .unwrap();
        let base_gap = old[c] as f64 - old[d] as f64;
        let newgap = new[c] as f64 - new[d] as f64;
        let best = argmax_f32(new);
        if PROMPT.len() + i - 1 < t.row {
            assert_eq!(n, 0);
        }
        print!(r#"[{i},{n},{max},{rms},{c},{d},{best},{base_gap},{newgap}]"#);
    }
    println!("]}}");
}
