// Local full-model audit. Usage: teacher PINNED_GGUF [draws=5] [comma-separated claim].
// The prompt, greedy sampling policy and required draw count are buyer inputs.
// Omit the claim for a differential benchmark against sequential generation.
use dreggference_node::{
    bonsai_engine::*, gguf_import::ScaleQuantMode, inference::InferenceError,
    verifiable_math::sample_verifiable_token,
};
use std::{path::Path, time::Instant};

const QUANT: (ScaleQuantMode, u8) = (ScaleQuantMode::ColMaxNorm7, 10);
const PROMPT: [u32; 5] = [760, 6511, 314, 9338, 369];

// The portable forward API returns only the last row. Mirror its two ordered
// residual adds per layer, collecting the other final hidden rows locally.
// Using forward_tokens_speculative here would switch to platform arithmetic.
struct Backend {
    names: Vec<String>,
    calls: usize,
    hidden: Option<Vec<f32>>,
}
impl Backend {
    fn new(model: &BonsaiGgufModel, hidden: Option<Vec<f32>>) -> Self {
        let names: Vec<_> = model
            .worker_weights(false, false)
            .iter()
            .map(|w| w.name.clone())
            .collect();
        assert_eq!(
            (
                model.config.num_layers,
                model.config.hidden_size,
                names.len()
            ),
            (64, 5120, 256)
        );
        Self {
            names,
            calls: 0,
            hidden,
        }
    }
}
impl BonsaiProjectionBackend for Backend {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let i = self.calls % 256;
        assert_eq!(w.name, self.names[i]);
        self.calls += 1;
        let y = w.apply_col_quant_rows(x, rows, QUANT.0, QUANT.1)?;
        if let Some(h) = &mut self.hidden {
            if matches!(i % 4, 1 | 3) {
                assert_eq!(h.len(), y.len());
                for (a, b) in h.iter_mut().zip(&y) {
                    *a += *b;
                }
            }
        }
        Ok(y)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}

fn audit(
    model: &BonsaiGgufModel,
    cfg: &BonsaiRunConfig,
    draws: usize,
    claim: &[u32],
) -> Result<Vec<f32>, Box<dyn std::error::Error>> {
    if claim.len() != draws || draws == 0 || claim.iter().any(|&t| t as usize >= model.lm_head.n) {
        return Err("invalid claim size or token".into());
    }
    let ids: Vec<_> = PROMPT.iter().chain(&claim[..draws - 1]).copied().collect();
    let mut state = BonsaiModelState::new_for_model(model, cfg.try_chunk_buf_config()?);
    let mut b = Backend::new(model, Some(model.embed(&ids)?));
    let (last, last_logits, ..) = forward_tokens_verifiable(
        model,
        &mut b,
        &mut state,
        &ids,
        VerifiableTokenMode::ChunkBuf,
        false,
        Some(QUANT),
    )?;
    assert_eq!((b.calls, state.total_gdn_wraps()), (256, 0));
    let hidden = b.hidden.take().unwrap();
    let d = model.config.hidden_size;
    let end = (ids.len() - 1) * d;
    assert!(hidden[end..]
        .iter()
        .map(|v| v.to_bits())
        .eq(last.iter().map(|v| v.to_bits())));
    let mut logits = if draws > 1 {
        model.lm_head_rows(
            &mut b,
            &hidden[(PROMPT.len() - 1) * d..end],
            draws - 1,
            &model.output_norm,
            false,
            Some(QUANT),
        )?
    } else {
        Vec::new()
    };
    logits.extend(last_logits);
    assert_eq!(logits.len(), draws * model.lm_head.n);
    for (i, row) in logits.chunks_exact(model.lm_head.n).enumerate() {
        if sample_verifiable_token(row, &[0; 32], i as u64, 0) != claim[i] {
            return Err(format!("rejected draw {i}").into());
        }
    }
    Ok(logits)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().collect();
    let draws = args.get(2).map_or(Ok(5), |s| s.parse::<usize>())?;
    assert!((1..=64).contains(&draws) && args.len() <= 4);
    let start = Instant::now();
    let model = BonsaiGgufModel::load(Path::new(&args[1]), true)?;
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    };
    eprintln!("load_s={:.4}", start.elapsed().as_secs_f64());
    let (claim, reference) = if let Some(ids) = args.get(3) {
        (
            ids.split(',')
                .map(str::parse)
                .collect::<Result<Vec<u32>, _>>()?,
            None,
        )
    } else {
        let mut b = Backend::new(&model, None);
        let now = Instant::now();
        let r = generate_sampled_verifiable(
            &model,
            &mut b,
            &PROMPT,
            draws,
            &cfg,
            Some(QUANT),
            VerifiableTokenMode::ChunkBuf,
            [0; 32],
            0,
        )?;
        assert_eq!(b.calls, 256 * draws);
        eprintln!(
            "sequential_s={:.4} calls={} tokens={:?}",
            now.elapsed().as_secs_f64(),
            b.calls,
            r.generation.generated_tokens
        );
        (r.generation.generated_tokens, Some(r.transcript))
    };
    let now = Instant::now();
    let logits = audit(&model, &cfg, draws, &claim)?;
    println!(
        "audit_s={:.4} calls=256 rows={} checked={} response_u32_bytes={}",
        now.elapsed().as_secs_f64(),
        PROMPT.len() + draws - 1,
        draws,
        draws * 4
    );
    if let Some(t) = reference {
        t.verify_sampling(
            None,
            0,
            &logits.chunks_exact(model.lm_head.n).collect::<Vec<_>>(),
        )?;
        println!(
            "matched_logit_digests={draws} checked_logits={}",
            logits.len()
        );
    }
    Ok(())
}
