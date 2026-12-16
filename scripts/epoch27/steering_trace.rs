//! Private whole-model intervention experiment. Writes binary32 residual rows
//! in the working directory. Publish only steering_trace.py's summaries.
use dreggference_node::{bonsai_engine::*, gguf_import::ScaleQuantMode, inference::InferenceError};
use std::{io::Write, path::Path, time::Instant};
const Q: (ScaleQuantMode, u8) = (ScaleQuantMode::ColMaxNorm7, 10);
const D: usize = 5120;
const N: usize = 248320;
const T: usize = 12;
const SITE: usize = 55;
const LAST: usize = SITE * 4 + 3;
type ErrBox = Box<dyn std::error::Error>;
type Cache = Vec<(Vec<f32>, Vec<f32>)>;

fn equal(x: &[f32], y: &[f32]) -> bool {
    x.iter()
        .map(|v| v.to_bits())
        .eq(y.iter().map(|v| v.to_bits()))
}

#[derive(Clone, Copy, PartialEq)]
enum Pattern {
    All,
    Pulse,
    Balanced,
}
impl Pattern {
    fn multiplier(self, t: usize) -> f32 {
        match (self, t) {
            (Self::All, _) | (_, 1) => 1.,
            (Self::Balanced, t) if t > 1 => -1. / (T - 2) as f32,
            _ => 0.,
        }
    }
}

struct Run<'a> {
    names: Vec<String>,
    i: usize,
    cache: &'a mut Cache,
    reuse: bool,
    delta: &'a [f32],
    pattern: Pattern,
    h: Vec<f32>,
    samples: Vec<f32>,
    down: Vec<f32>,
}
impl BonsaiProjectionBackend for Run<'_> {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        r: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let i = self.i;
        self.i += 1;
        assert_eq!(w.name, self.names[i]);
        assert_eq!(r * D, self.h.len());
        let mut y = if i <= LAST && self.reuse {
            let (old, out) = &self.cache[i];
            assert!(equal(old, x));
            out.clone()
        } else {
            let z = w.apply_col_quant_rows(x, r, Q.0, Q.1)?;
            if i <= LAST {
                self.cache.push((x.to_vec(), z.clone()));
            }
            z
        };
        let offset = (r - T) * D;
        if i == LAST && !self.delta.is_empty() {
            for (t, row) in y[offset..].chunks_exact_mut(D).enumerate() {
                let factor = self.pattern.multiplier(t);
                if factor != 0. {
                    for (a, b) in row.iter_mut().zip(self.delta) {
                        *a += factor * *b;
                    }
                }
            }
        }
        if i == LAST {
            self.down.extend_from_slice(&y[offset..]);
        }
        if matches!(i % 4, 1 | 3) {
            assert_eq!(y.len(), self.h.len());
            for (a, b) in self.h.iter_mut().zip(&y) {
                *a += *b;
            }
            if i % 4 == 3 && matches!(i / 4, SITE | 59 | 63) {
                self.samples.extend_from_slice(&self.h[offset..]);
            }
        }
        Ok(y)
    }
}
struct Trace {
    down: Vec<f32>,
    h: Vec<f32>,
    logits: Vec<f32>,
    state: BonsaiModelState,
    digest: [u8; 32],
}
fn run(
    m: &BonsaiGgufModel,
    ids: &[u32],
    cache: &mut Cache,
    delta: &[f32],
    pattern: Pattern,
) -> Result<Trace, ErrBox> {
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    };
    let mut s = BonsaiModelState::new_for_model(m, cfg.try_chunk_buf_config()?);
    let mut b = Run {
        names: m
            .worker_weights(false, false)
            .iter()
            .map(|w| w.name.clone())
            .collect(),
        i: 0,
        reuse: !cache.is_empty(),
        cache,
        delta,
        pattern,
        h: m.embed(ids)?,
        samples: vec![],
        down: vec![],
    };
    let (last, l, digest, ..) = forward_tokens_verifiable(
        m,
        &mut b,
        &mut s,
        ids,
        VerifiableTokenMode::ChunkBuf,
        false,
        Some(Q),
    )?;
    let end = (ids.len() - 1) * D;
    assert_eq!(
        (s.pos, s.total_gdn_wraps(), b.i, b.samples.len()),
        (ids.len(), 0, 256, 3 * T * D)
    );
    assert!(equal(&last, &b.h[end..]));
    let head = b.h[end - (T - 1) * D..end].to_vec();
    let mut logits = m.lm_head_rows(&mut b, &head, T - 1, &m.output_norm, false, Some(Q))?;
    logits.extend(l);
    assert_eq!(logits.len(), T * N);
    assert!(logits.iter().chain(&b.samples).all(|v| v.is_finite()));
    Ok(Trace {
        h: b.samples,
        down: b.down,
        logits,
        state: s,
        digest,
    })
}
fn save(name: &str, x: &[f32]) -> Result<(), ErrBox> {
    let mut f = std::fs::File::create_new(format!("{name}.f32"))?;
    f.write_all(&x.iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>())?;
    Ok(())
}
fn norm(x: &[f32]) -> f64 {
    x.iter().map(|&v| (v as f64).powi(2)).sum::<f64>().sqrt()
}
fn main() -> Result<(), ErrBox> {
    let file = std::env::args().nth(1).ok_or("expected GGUF")?;
    let m = BonsaiGgufModel::load(Path::new(&file), true)?;
    assert_eq!(
        (m.layers.len(), m.config.hidden_size, m.lm_head.n),
        (64, D, N)
    );
    use Pattern::*;
    let mut dir = vec![0f32; D];
    let mut seed = 20261216u64;
    let random: Vec<f32> = (0..D)
        .map(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            if seed >> 63 == 1 {
                1.
            } else {
                -1.
            }
        })
        .collect();
    // Public serial prefixes in epoch27-teacher-exact.json, presented in fit/test order.
    for (name, prompt, claim) in [
        (
            "coffee",
            &[72240, 279, 21388, 314, 7478, 10482, 13][..],
            [
                271, 248068, 198, 760, 1156, 369, 9859, 728, 310, 7276, 279, 21388,
            ],
        ),
        (
            "garden",
            &[826, 2943, 2433, 1669, 303, 264, 13159, 13][..],
            [
                271, 248068, 198, 760, 1156, 369, 9859, 728, 310, 1103, 2943, 2433,
            ],
        ),
        (
            "ice",
            &[3710, 8311, 948, 9561, 94708, 30][..],
            [
                271, 4350, 9561, 94708, 11, 424, 35456, 287, 264, 9956, 2222, 494,
            ],
        ),
    ] {
        let ids: Vec<_> = prompt.iter().chain(&claim[..T - 1]).copied().collect();
        let mut cache = vec![];
        let now = Instant::now();
        let base = run(&m, &ids, &mut cache, &[], All)?;
        assert!(base.logits.chunks_exact(N).map(argmax_f32).eq(claim));
        eprintln!("{name} base {:?}", now.elapsed());
        save(name, &base.h)?;
        if name == "coffee" {
            for (j, d) in dir.iter_mut().enumerate() {
                *d = base.h[D + j]
                    - (0..T)
                        .filter(|&i| i != 1)
                        .map(|i| base.h[i * D + j])
                        .sum::<f32>()
                        / ((T - 1) as f32);
            }
            save("contrast", &dir)?;
            continue;
        }
        save(&format!("{name}_down"), &base.down)?;
        let rms = norm(&base.h[..T * D]) / (T as f64).sqrt();
        for (arm, mag, pattern, vector) in [
            ("zero", 0., All, &dir),
            ("sustained", -0.01, All, &dir),
            ("pulse", -0.01, Pulse, &dir),
            ("balanced", -0.01, Balanced, &dir),
            ("single", -0.01 / (T as f64).sqrt(), Pulse, &dir),
            ("random", 0.01, All, &random),
            ("strong", -0.2, All, &dir),
            ("reverse", 0.01, All, &dir),
        ] {
            let now = Instant::now();
            let k = mag * rms / norm(vector)
                * if pattern != All {
                    (T as f64).sqrt()
                } else {
                    1.
                };
            let delta: Vec<_> = vector.iter().map(|x| (*x as f64 * k) as f32).collect();
            let alt = run(
                &m,
                &ids,
                &mut cache,
                if mag == 0. { &[] } else { &delta },
                pattern,
            )?;
            let state_eq = base.state.state_bit_eq(&alt.state, false);
            if mag == 0. {
                assert!(
                    equal(&base.h, &alt.h)
                        && equal(&base.logits, &alt.logits)
                        && state_eq
                        && base.digest == alt.digest
                );
            }
            save(&format!("{name}_{arm}"), &alt.h)?;
            save(&format!("{name}_{arm}_down"), &alt.down)?;
            save(&format!("{name}_{arm}_delta"), &delta)?;
            eprintln!("{name} {arm} {:?} state_eq={state_eq}", now.elapsed());
            for (t, (a, b)) in base
                .logits
                .chunks_exact(N)
                .zip(alt.logits.chunks_exact(N))
                .enumerate()
            {
                if pattern != All && t == 0 {
                    assert!(equal(a, b));
                }
                let c = claim[t] as usize;
                let d = (0..N)
                    .filter(|&i| i != c)
                    .max_by(|&i, &j| a[i].total_cmp(&a[j]).then(j.cmp(&i)))
                    .unwrap();
                let changed = a
                    .iter()
                    .zip(b)
                    .filter(|(x, y)| x.to_bits() != y.to_bits())
                    .count();
                let max = a
                    .iter()
                    .zip(b)
                    .map(|(&x, &y)| (x as f64 - y as f64).abs())
                    .fold(0f64, f64::max);
                println!(
                    "{name} {arm} {state_eq} {t} {c} {d} {} {changed} {max} {} {}",
                    argmax_f32(b),
                    a[c] as f64 - a[d] as f64,
                    b[c] as f64 - b[d] as f64
                );
            }
        }
    }
    Ok(())
}
