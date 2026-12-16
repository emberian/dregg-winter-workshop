// Local 27B decoding experiment. Arguments: GGUF [steps=5] [T=4] [comma-separated prompt IDs].
// Both paths use platform arithmetic, 10-bit ColMaxNorm7 and a local vocabulary head.
// Count projection requests for CLI R=8 and one limb. Actual extra limbs, transport,
// receipts and payments are outside this experiment. The model must be pinned separately.
use dreggference_node::{
    bonsai_engine::*,
    gguf_import::ScaleQuantMode,
    inference::InferenceError,
    mtp_conveyor::{generate_speculative_blk64, MtpConveyorConfig, VerifyMode},
    row_bucket::{pad_speculative_rows_to_bucket, RowBucket},
};
use std::path::Path;

const R: usize = 8;
const MODE: ScaleQuantMode = ScaleQuantMode::ColMaxNorm7;

struct PathCounts {
    names: Vec<String>,
    calls: usize,
    one_limb_queries: usize,
    rows: Vec<usize>,
    padded_rows: usize,
}

impl PathCounts {
    fn new(weights: Vec<&BonsaiPtq1Weight>, quant: BonsaiWeightQuant, count: usize) -> Self {
        assert_eq!(weights.len(), count);
        assert!(weights.iter().all(|w| w.quant == quant));
        Self {
            names: weights.iter().map(|w| w.name.clone()).collect(),
            calls: 0,
            one_limb_queries: 0,
            rows: vec![],
            padded_rows: 0,
        }
    }
    fn project(&mut self, w: &BonsaiPtq1Weight, rows: usize, bucket: RowBucket) {
        let index = self.calls % self.names.len();
        assert_eq!(w.name, self.names[index]);
        let padded = pad_speculative_rows_to_bucket(rows, bucket, usize::MAX);
        if index == 0 {
            self.rows.push(rows);
            self.padded_rows += padded;
        } else {
            assert_eq!(self.rows.last(), Some(&rows));
        }
        self.calls += 1;
        self.one_limb_queries += padded.div_ceil(R);
    }
    fn report(&self, name: &str) {
        assert_eq!(self.rows.len() * self.names.len(), self.calls);
        println!(
            "{name} calls={} rows={:?} padded_rows={} one_limb_queries={}",
            self.calls, self.rows, self.padded_rows, self.one_limb_queries
        );
    }
}

struct Meter {
    trunk: PathCounts,
    draft: PathCounts,
    bucket: RowBucket,
}
impl Meter {
    fn new(model: &BonsaiGgufModel, bucket: RowBucket) -> Self {
        Self {
            trunk: PathCounts::new(
                model.worker_weights(false, false),
                BonsaiWeightQuant::Ptq1_0,
                256,
            ),
            draft: PathCounts::new(model.mtp_weights(), BonsaiWeightQuant::Q4_0, 5),
            bucket,
        }
    }
}
impl BonsaiProjectionBackend for Meter {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let path = if w.quant == BonsaiWeightQuant::Q4_0 {
            &mut self.draft
        } else {
            &mut self.trunk
        };
        path.project(w, rows, self.bucket);
        w.apply_col_quant_rows(x, rows, MODE, 10)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats {
            projections: self.trunk.calls + self.draft.calls,
            packed_queries: self.trunk.one_limb_queries + self.draft.one_limb_queries,
            ..Default::default()
        }
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().collect();
    let path = args
        .get(1)
        .ok_or("supply GGUF [steps] [width] [token IDs]")?;
    let steps = args.get(2).map_or("5", String::as_str).parse::<usize>()?;
    let t = args.get(3).map_or("4", String::as_str).parse::<usize>()?;
    let prompt = args
        .get(4)
        .map_or("760,6511,314,9338,369", String::as_str)
        .split(',')
        .map(str::parse::<u32>)
        .collect::<Result<Vec<_>, _>>()?;
    assert!(steps >= 2 && (2..=R).contains(&t));
    let m = BonsaiGgufModel::load(Path::new(path), true)?;
    assert_eq!((m.config.num_layers, m.config.hidden_size), (64, 5120));
    let head = m.mtp.as_ref().ok_or("model did not load blk.64 MTP")?;
    assert_eq!(head.layer_index, 64);
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        packed_batch_rows: R,
        stream_lm_head: false,
        act_bits: 10,
        ..Default::default()
    };
    let local = Some((MODE, 10));
    let mut base = Meter::new(&m, RowBucket::PowerOfTwo);
    let mut spec = Meter::new(&m, RowBucket::Fixed(t));
    let plain = generate_greedy(&m, &mut base, &prompt, steps, &cfg, false, local)?;
    base.trunk.report("greedy.trunk");
    assert_eq!((base.trunk.calls, base.draft.calls), (steps * 256, 0));
    println!(
        "greedy tokens={:?} steps_ms={:?}",
        plain.generated_tokens,
        plain.steps.iter().map(|s| s.wall_ms).collect::<Vec<_>>()
    );
    let out = generate_speculative_blk64(
        &m,
        &mut spec,
        &prompt,
        steps,
        MtpConveyorConfig {
            spec_tokens: t,
            verify_mode: VerifyMode::Greedy,
            run_cfg: cfg,
            use_exact_fp32_gdn: false,
            local_lm_quant: local,
        },
    )?;
    let stats = out.conveyor_stats;
    spec.trunk.report("spec.trunk");
    spec.draft.report("spec.blk64");
    let logit_mismatches = plain
        .final_logits
        .iter()
        .zip(&out.final_logits)
        .filter(|(a, b)| a.to_bits() != b.to_bits())
        .count();
    println!("spec T={t} R={R} tokens={:?} rounds={} accepted_drafts={}/{} rollbacks={} steps_rows_emitted_ms={:?} final_logit_bit_mismatches={logit_mismatches}",out.generated_tokens,stats.rounds,stats.total_accepted_drafts,stats.total_proposed_drafts,stats.rollbacks,out.steps.iter().map(|s|(s.rows,s.emitted,s.wall_ms)).collect::<Vec<_>>());
    println!("one_limb_queries_if_remote greedy={} spec_with_remote_draft={} spec_with_local_draft={} actual_paid=0",
        base.trunk.one_limb_queries, spec.trunk.one_limb_queries+spec.draft.one_limb_queries,spec.trunk.one_limb_queries);
    assert_eq!(out.total_gdn_wraps, 0);
    assert_eq!(spec.trunk.calls, 256 * (1 + stats.rounds));
    assert_eq!(stats.total_accepted_tokens + 1, steps);
    assert_eq!(stats.trunk_packed_queries, spec.trunk.one_limb_queries);
    assert_eq!(stats.mtp_packed_queries, spec.draft.one_limb_queries);
    assert_eq!(out.generated_tokens, plain.generated_tokens);
    assert_eq!(out.final_logits.len(), plain.final_logits.len());
    assert_eq!(logit_mismatches, 0);
    println!("PASS whole-model platform greedy and MTP agree");
    Ok(())
}
