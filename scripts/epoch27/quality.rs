//! Local comparison on matched token prefixes. No worker, encryption or payment.
//! quality MODEL.gguf [STEPS [COMMA_SEPARATED_PROMPT_IDS]]
//! The default fixture must reproduce the encrypted 27B transcript.
use dreggference_node::{bonsai_engine::*, gguf_import::ScaleQuantMode, inference::InferenceError};
use std::path::Path;

const MODE: ScaleQuantMode = ScaleQuantMode::ColMaxNorm7;
const CONFIG: (ScaleQuantMode, u8) = (MODE, 10);
const FRANCE: &[u32] = &[760, 6511, 314, 9338, 369];
const TIP: &str = "71374c34827f83545ac25958675ceb014546d1aef12a867845a893c756992691";
#[derive(Default)]
struct Quant(BonsaiProjStats);
impl BonsaiProjectionBackend for Quant {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        self.0.projections += 1;
        w.apply_col_quant_rows(x, rows, CONFIG.0, CONFIG.1)
    }
    fn stats(&self) -> BonsaiProjStats {
        self.0
    }
}
fn log_z(v: &[f32]) -> f64 {
    let max = v.iter().copied().fold(f32::NEG_INFINITY, f32::max) as f64;
    max + v.iter().map(|&a| (a as f64 - max).exp()).sum::<f64>().ln()
}
fn metrics(reference: &[f32], candidate: &[f32]) -> (usize, f64, f64, f64, f64) {
    assert_eq!(reference.len(), candidate.len());
    let top = topk_f32(reference, 10);
    let overlap = topk_f32(candidate, 10)
        .iter()
        .filter(|(j, _)| top.iter().any(|(i, _)| i == j))
        .count();
    let (a, b) = (log_z(reference), log_z(candidate));
    let (mut square, mut kl, mut tv) = (0., 0., 0.);
    for (&x, &y) in reference.iter().zip(candidate) {
        let (x, y) = (x as f64, y as f64);
        square += (x - y).powi(2);
        let (l, r) = (x - a, y - b);
        kl += l.exp() * (l - r);
        tv += (l.exp() - r.exp()).abs();
    }
    (
        overlap,
        cosine_f32(reference, candidate),
        (square / reference.len() as f64).sqrt(),
        kl.max(0.),
        tv * 0.5,
    )
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().collect();
    if !(2..=4).contains(&args.len()) {
        return Err("quality MODEL.gguf [STEPS [COMMA_SEPARATED_PROMPT_IDS]]".into());
    }
    let steps = args.get(2).map_or(Ok(5), |s| s.parse::<usize>())?;
    let prompt: Vec<u32> = match args.get(3) {
        Some(s) => s.split(',').map(str::parse).collect::<Result<_, _>>()?,
        None => FRANCE.to_vec(),
    };
    assert!(!prompt.is_empty() && (1..=64).contains(&steps));
    let model = BonsaiGgufModel::load(Path::new(&args[1]), true)?;
    assert_eq!(
        (
            model.config.num_layers,
            model.config.hidden_size,
            model.config.vocab_size,
            model.worker_weights(false, false).len()
        ),
        (64, 5120, 248320, 256)
    );
    assert!(!model.uses_power_retention());
    assert!(prompt
        .iter()
        .all(|&id| (id as usize) < model.config.vocab_size));
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    };
    let chunk = cfg.try_chunk_buf_config()?;
    let mode = VerifiableTokenMode::ChunkBuf;
    let mut transcript = VerifiablePassTranscript::new(
        model.verifiable_model_plan_digest(mode, chunk, 10, CONFIG),
        None,
        0,
    );
    let mut fp_state = BonsaiModelState::new_exact_fp32(&model.config);
    let mut q_state = BonsaiModelState::new_for_model(&model, chunk);
    let mut fp = ClearFp32Backend::default();
    let mut q = Quant::default();
    let mut input = prompt.clone();
    let mut matches = 0;
    let mut top_hits = 0;
    let mut first_difference = None;
    let mut min_cos: f64 = 1.;
    let mut tv_sum = 0.;
    let mut max_kl: f64 = 0.;
    eprintln!("64 layers, 248320 logits, prompt={prompt:?}, teacher=quantized greedy; KL and TV at temperature 1");
    println!("step,prefix_length,fp32_greedy,quant_greedy,fp32_gap,quant_gap,top10_common,logit_cosine,rmse,kl_fp32_to_quant_nats,tv,hidden_cosine,quant_hidden_fp32_head_greedy,head_only_tv");
    for step in 0..steps {
        assert_eq!(q_state.pos, fp_state.pos);
        let pos = q_state.pos as u64;
        let (h0, l0) = forward_tokens(&model, &mut fp, &mut fp_state, &input, false, None)?;
        let (h1, l1, a, l) = forward_tokens_verifiable(
            &model,
            &mut q,
            &mut q_state,
            &input,
            mode,
            false,
            Some(CONFIG),
        )?;
        // Cross the identical candidate hidden row with the original FP32 readout.
        let swapped = model.lm_head_rows(&mut fp, &h1, 1, &model.output_norm, false, None)?;
        for row in [&l0, &l1, &swapped] {
            assert_eq!(row.len(), model.config.vocab_size);
            assert!(row.iter().all(|v| v.is_finite()));
        }
        assert_eq!(q_state.pos, fp_state.pos);
        assert_eq!(q_state.pos, prompt.len() + step);
        assert_eq!(q_state.total_gdn_wraps(), 0);
        assert_eq!(
            (fp.stats().projections, q.stats().projections),
            ((step + 1) * 256, (step + 1) * 256)
        );
        let f = topk_f32(&l0, 2);
        let g = topk_f32(&l1, 2);
        let (common, cos, rmse, kl, tv) = metrics(&l0, &l1);
        let head_tv = metrics(&swapped, &l1).4;
        println!("{step},{},{},{},{:.7},{:.7},{common},{cos:.10},{rmse:.8},{kl:.10},{tv:.10},{:.10},{},{head_tv:.10}",
            q_state.pos,f[0].0,g[0].0,f[0].1-f[1].1,g[0].1-g[1].1,cosine_f32(&h0,&h1),argmax_f32(&swapped));
        if f[0].0 == g[0].0 {
            matches += 1;
        } else {
            first_difference.get_or_insert(step);
        }
        min_cos = min_cos.min(cos);
        max_kl = max_kl.max(kl);
        tv_sum += tv;
        top_hits += common;
        transcript.push_pass(pos, *input.last().unwrap(), a, l, g[0].0);
        input = vec![g[0].0];
    }
    let digest = transcript
        .verify()?
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>();
    if prompt == FRANCE && steps == 5 {
        assert_eq!(digest, TIP);
    }
    eprintln!("matched={matches}/{steps} first_difference={first_difference:?} top10_hits={top_hits}/{} minimum_logit_cosine={min_cos:.10} mean_tv={:.10} max_kl_nats={max_kl:.10} projections_per_arm={} transcript={digest}",10*steps,tv_sum/steps as f64,q.stats().projections);
    Ok(())
}
