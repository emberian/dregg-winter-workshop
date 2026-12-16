//! Capture proposals from the real Q4_0 block 64. The node's conveyor
//! uses platform math; the separate decision experiment uses portable
//! head rows and checks token alignment before comparing schedules.
use dreggference_node::{
    bonsai_engine::*, gguf_import::ScaleQuantMode, inference::InferenceError, mtp_conveyor::*,
};
use std::path::Path;
const MODE: ScaleQuantMode = ScaleQuantMode::ColMaxNorm7;
type Err = Box<dyn std::error::Error>;
struct Local;
impl BonsaiProjectionBackend for Local {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        w.apply_col_quant_rows(x, rows, MODE, 10)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}
struct Capture(Blk64MtpDrafter);
impl SpeculativeDrafter<Local> for Capture {
    fn on_prefill(
        &mut self,
        m: &BonsaiGgufModel,
        b: &mut Local,
        s: &mut BonsaiModelState,
        p: &[u32],
        h: &[f32],
        t: u32,
    ) -> Result<(), InferenceError> {
        self.0.on_prefill(m, b, s, p, h, t)
    }
    fn draft(
        &mut self,
        m: &BonsaiGgufModel,
        b: &mut Local,
        s: &mut BonsaiModelState,
        t: u32,
        h: &[f32],
        n: usize,
        need: bool,
    ) -> Result<Vec<DraftProposal>, InferenceError> {
        let v = self.0.draft(m, b, s, t, h, n, need)?;
        println!(
            "draft {t} {:?}",
            v.iter().map(|a| a.token_id).collect::<Vec<_>>()
        );
        Ok(v)
    }
    fn on_commit(
        &mut self,
        m: &BonsaiGgufModel,
        b: &mut Local,
        s: &mut BonsaiModelState,
        p: &[u32],
        h: &[f32],
        t: u32,
    ) -> Result<(), InferenceError> {
        self.0.on_commit(m, b, s, p, h, t)
    }
}
fn main() -> Result<(), Err> {
    let m = BonsaiGgufModel::load(Path::new(&std::env::args().nth(1).unwrap()), true)?;
    assert_eq!(m.mtp.as_ref().unwrap().layer_index, 64);
    for p in [
        &[72240, 279, 21388, 314, 7478, 10482, 13][..],
        &[826, 2943, 2433, 1669, 303, 264, 13159, 13],
        &[3710, 8311, 948, 9561, 94708, 30],
    ] {
        let cfg = MtpConveyorConfig {
            spec_tokens: 8,
            verify_mode: VerifyMode::Greedy,
            run_cfg: BonsaiRunConfig {
                chunk_w: 8,
                packed_batch_rows: 8,
                stream_lm_head: false,
                act_bits: 10,
                ..Default::default()
            },
            use_exact_fp32_gdn: false,
            local_lm_quant: Some((MODE, 10)),
        };
        let mut d = Capture(Blk64MtpDrafter::from_config(&cfg));
        let out = generate_speculative(&m, &mut Local, &mut d, p, 24, cfg)?;
        let s = out.conveyor_stats;
        println!(
            "result {} {} {} {:?}",
            s.rounds, s.total_accepted_drafts, s.total_proposed_drafts, out.generated_tokens
        );
    }
    Ok(())
}
