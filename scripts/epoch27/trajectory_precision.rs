//! Integer errors from discarding one scale bit on the original 27B path.
//! Input is the 256-byte public answer in trajectory-replay.json.
#[allow(dead_code)]
#[path = "trajectory_replay.rs"]
mod replay;
use bonsai_model::fast_lm_head::quantize_activations_absmax;
use dreggference_node::{bonsai_engine::*, inference::InferenceError};
use replay::{Packed, PROMPT, Q};
use std::{io::Read, path::Path, time::Instant};

const P: u64 = (1 << 31) - 1;
const T: usize = 64;
const WINDOWS: [usize; 4] = [1, 4, 16, 64];

// Eliminate columns (short vectors in F_p^T), stopping only at full rank.
// Pivot row indices < d count the rank of the first d rows for every d.
fn ranks(errors: &[f32], n: usize, cols: usize) -> [usize; 4] {
    assert_eq!(errors.len(), T * n);
    assert!(cols <= n);
    let mut basis = [[0u64; T]; T];
    let mut rank = 0;
    for j in 0..cols {
        let mut v: [u64; T] =
            std::array::from_fn(|r| (errors[r * n + j] as i64).rem_euclid(P as i64) as u64);
        for i in 0..T {
            let x = v[i];
            if x == 0 {
                continue;
            }
            if basis[i][i] == 0 {
                // Normalize a single new pivot by Fermat inversion.
                let mut a = x;
                let mut inverse = 1u64;
                let mut e = P - 2;
                while e > 0 {
                    if e & 1 != 0 {
                        inverse = (inverse * a) % P;
                    }
                    a = a * a % P;
                    e >>= 1;
                }
                for k in i..T {
                    basis[i][k] = v[k] * inverse % P;
                }
                assert_eq!(basis[i][i], 1);
                rank += 1;
                break;
            }
            for k in i + 1..T {
                v[k] = (v[k] + (P - x) * basis[i][k]) % P;
            }
        }
        if rank == T {
            break;
        }
    }
    WINDOWS.map(|d| (0..d).filter(|&i| basis[i][i] == 1).count())
}

type Observe<'a> = &'a mut dyn FnMut(usize, &BonsaiPtq1Weight, &[i16], &[f32], &[usize]);

struct Probe<'a> {
    observe: Observe<'a>,
    hidden: Vec<f32>,
    calls: usize,
    ids: Vec<u32>,
}
impl BonsaiProjectionBackend for Probe<'_> {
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
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let i = self.calls;
        self.calls += 1;
        assert_eq!(rows, T + PROMPT.len() - 1);
        let mut p = Packed::new(w);
        let clean = p.project(w, x, rows);
        let (k, n) = (w.k, w.n);
        // A nominal group q becomes q & !1. Its integer error is q & 1
        // times the very same trits. Mutate a disposable packed copy only.
        let mut changed = 0usize;
        for b in &mut p.blocks {
            for q in &mut b.scales {
                *q &= 1;
                changed += *q as usize;
            }
        }
        p.scales.fill([1.; 16]);
        let qa = quantize_activations_absmax(&x[(rows - T) * k..], T, k, Q.1).unwrap();
        // Force scale 1 or the all-zero case. Every integer error fits
        // inside [-17408*511,17408*511], hence converts to f32 exactly.
        for row in qa.data.chunks_exact(k) {
            assert!(matches!(row.iter().map(|a| a.abs()).max(), Some(0 | 511)));
        }
        let a: Vec<_> = qa.data.iter().map(|&v| v as f32).collect();
        let e = p.project(w, &a, T);
        // Independent scalar control. Decode the two outside columns
        // from raw GGUF and explicitly subtract two signed integer dots.
        for j in [0, n - 1] {
            let bytes = k / 128 * 28;
            let (tr, sc) = bonsai_model::algebraic::decode_ptq1_0_matrix(
                &w.raw_blocks[j * bytes..(j + 1) * bytes],
                k,
                1,
            )
            .unwrap();
            let top = sc.iter().copied().fold(0f32, f32::max);
            for (r, row) in qa.data.chunks_exact(k).enumerate() {
                let mut nominal = 0i64;
                let mut reduced = 0i64;
                for ((a, b), &s) in row.chunks_exact(128).zip(tr.chunks_exact(128)).zip(&sc) {
                    let z: i64 = a.iter().zip(b).map(|(&x, &y)| x as i64 * y as i64).sum();
                    let q = if top == 0. {
                        0
                    } else {
                        (s as f64 * 127. / top as f64).round() as i64
                    };
                    nominal += z * q;
                    reduced += z * (q / 2 * 2);
                }
                assert_eq!(e[r * n + j], (nominal - reduced) as f32);
            }
        }
        if i == 0 {
            for t in 0..T {
                if let Some(r) = self.ids[..t].iter().position(|id| *id == self.ids[t]) {
                    assert_eq!(e[t * n..(t + 1) * n], e[r * n..(r + 1) * n]);
                }
            }
        }
        let mut nonzero = 0;
        let mut l1 = 0i64;
        let mut max = 0i32;
        for &v in &e {
            let err = (v as i32).abs();
            assert_eq!(v.abs(), err as f32);
            assert!(err <= k as i32 * 511);
            nonzero += (err != 0) as usize;
            l1 += err as i64;
            max = max.max(err);
        }
        let mut metrics = vec![i, k, n, changed, nonzero, max as usize, l1 as usize];
        for cols in [1, 4, 16, n] {
            let r = ranks(&e, n, cols);
            for (d, rank) in WINDOWS.into_iter().zip(r) {
                assert!(rank <= d.min(cols));
            }
            metrics.extend(r);
        }
        (self.observe)(i, w, &qa.data, &e, &metrics);
        if i % 2 == 1 {
            assert_eq!(self.hidden.len(), clean.len());
            for (dst, v) in self.hidden.iter_mut().zip(&clean) {
                *dst += v;
            }
        }
        Ok(clean)
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    trace(&mut |_, _, _, _, metrics| {
        println!(
            "{}",
            metrics
                .iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(",")
        );
    })?;
    Ok(())
}

// Observers receive the quantized trusted inputs and the integer defects,
// and cannot alter either the inputs or the forward trajectory.
pub(crate) fn trace(
    observe: Observe<'_>,
) -> Result<(BonsaiGgufModel, Vec<u32>), Box<dyn std::error::Error>> {
    replay::pin_threads();
    let mut bytes = vec![];
    std::io::stdin().take(257).read_to_end(&mut bytes)?;
    assert_eq!(bytes.len(), 4 * T);
    let claim: Vec<_> = bytes
        .chunks_exact(4)
        .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
        .collect();
    let start = Instant::now();
    let m = BonsaiGgufModel::load(Path::new(&std::env::args().nth(1).unwrap()), true)?;
    let mut ids = PROMPT.to_vec();
    ids.extend_from_slice(&claim[..T - 1]);
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    }
    .try_chunk_buf_config()?;
    let mut state = BonsaiModelState::new_for_model(&m, cfg);
    let mut b = Probe {
        observe,
        hidden: m.embed(&ids)?,
        calls: 0,
        ids: ids[ids.len() - T..].to_vec(),
    };
    let (last, tail, ..) = forward_tokens_verifiable(
        &m,
        &mut b,
        &mut state,
        &ids,
        VerifiableTokenMode::ChunkBuf,
        false,
        Some(Q),
    )?;
    assert_eq!(
        (state.pos, state.total_gdn_wraps(), b.calls),
        (ids.len(), 0, 256)
    );
    let h = std::mem::take(&mut b.hidden);
    let d = m.config.hidden_size;
    let end = h.len() - d;
    assert!(last
        .iter()
        .map(|v| v.to_bits())
        .eq(h[end..].iter().map(|v| v.to_bits())));
    let earlier = m.lm_head_rows(
        &mut b,
        &h[end - (T - 1) * d..end],
        T - 1,
        &m.output_norm,
        false,
        Some(Q),
    )?;
    let draws: Vec<_> = earlier
        .chunks_exact(m.lm_head.n)
        .chain(std::iter::once(tail.as_slice()))
        .map(argmax_f32)
        .collect();
    assert_eq!(draws, claim);
    eprintln!(
        "accepted={} seconds={:.6}",
        draws.len(),
        start.elapsed().as_secs_f64()
    );
    Ok((m, claim))
}
