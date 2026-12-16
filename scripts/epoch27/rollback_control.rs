//! Aligned MTP decision controls on the real 27B trunk. Feed known greedy
//! drafts to force a complete commit, then compare all state to eager execution.
//! Exercise recovery from failed trunk, vocabulary and verifier stages first.
use dreggference_node::{
    bonsai_engine::*,
    gguf_import::ScaleQuantMode,
    inference::InferenceError,
    mtp_conveyor::{
        ClosureDrafter, DraftProposal, MtpConveyorConfig, MtpSpeculativeConveyor, VerifyMode,
    },
};
use std::path::Path;

#[derive(Default)]
struct Backend {
    pass: usize,
    index: usize,
    vocab_name: String,
}
impl BonsaiProjectionBackend for Backend {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn begin_step(&mut self, _: usize) -> Result<(), InferenceError> {
        self.pass += 1;
        self.index = 0;
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        self.index += 1;
        if self.pass == 2 && self.index == 12 {
            return Err(InferenceError::Gguf("control: trunk failure".into()));
        }
        if w.name == self.vocab_name {
            if self.pass == 3 {
                return Err(InferenceError::Gguf("control: vocabulary failure".into()));
            }
            if self.pass == 4 {
                // Invalid logits must cause a verifier error and resolve the pending chunk.
                return Ok(vec![]);
            }
        }
        w.apply_col_quant_rows(x, rows, ScaleQuantMode::ColMaxNorm7, 10)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::args().nth(1).ok_or("supply pinned GGUF")?;
    let model = BonsaiGgufModel::load(Path::new(&path), true)?;
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        packed_batch_rows: 8,
        stream_lm_head: true,
        act_bits: 10,
        ..Default::default()
    };
    let mut backend = Backend {
        vocab_name: model.lm_head.name.clone(),
        ..Default::default()
    };
    let mut eager = Backend {
        pass: 10,
        ..Default::default()
    };
    let mut reference = BonsaiModelState::new_chunkbuf(&model.config, cfg.chunk_buf_config());
    let mut oracle = ClosureDrafter::new(|_, n| {
        assert_eq!(n, 3);
        [11751, 13, 248046]
            .into_iter()
            .map(|token_id| DraftProposal {
                token_id,
                logits: None,
            })
            .collect()
    });
    let mut conveyor = MtpSpeculativeConveyor::new(
        &model,
        &mut backend,
        &mut oracle,
        MtpConveyorConfig {
            spec_tokens: 4,
            verify_mode: VerifyMode::Greedy,
            run_cfg: cfg,
            use_exact_fp32_gdn: false,
            local_lm_quant: None,
        },
    )?;
    let prompt = [760, 6511, 314, 9338];
    assert_eq!(conveyor.prefill(&prompt, true)?.0, Some(369));
    forward_tokens(&model, &mut eager, &mut reference, &prompt, true, None)?;
    assert!(conveyor.state().state_bit_eq(&reference, true));
    for expected in ["trunk failure", "vocabulary failure", "target_logits len"] {
        let err = conveyor.step_round(4).unwrap_err().to_string();
        assert!(err.contains(expected), "{err}");
        assert!(conveyor.state().state_bit_eq(&reference, true));
        println!("PASS aligned failure restored state: {err}");
    }
    let got = conveyor.step_round(4)?;
    assert_eq!(got.accepted_tokens, 4);
    assert!(got.bonus_accepted);
    assert_eq!(got.emitted_tokens, [11751, 13, 248046, 198]);
    // The public eager API supports dropping a checkpoint without explicit rollback.
    let _ = forward_tokens_speculative(
        &model,
        &mut eager,
        &mut reference,
        &[369, 11751, 13, 248046],
        true,
        None,
    )?;
    assert!(conveyor.state().state_bit_eq(&reference, true));
    println!("PASS aligned 4/4 accepted equals public eager state");
    Ok(())
}
