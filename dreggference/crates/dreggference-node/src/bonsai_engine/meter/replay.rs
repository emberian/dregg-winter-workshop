//! Reconstruct the forward state from a previously authenticated token
//! prefix. This is local computation only. It neither samples nor pays.

use super::super::{
    engine_err, forward_tokens_verifiable, pack_stapled_weight, precommit_stapled_model_weights,
    require_stapled_ptq1, stapled_projection, stapled_prompt_digest_for_tokens, BonsaiGgufModel,
    BonsaiMixerWeights, BonsaiModelState, BonsaiProjStats, BonsaiProjectionBackend,
    BonsaiPtq1Weight, BonsaiRunConfig, InferenceError, ScaleQuantMode, SharedStapledWeightCache,
    StapledReplayModel, StapledStepChain, VerifiableTokenMode,
};
use bonsai_model::four_russians_sumcheck::{fp_from_i128, fp_to_centered_i64};
use dreggference_wire::pool5_payword::POOL5_PAYWORD_DEFAULT_MAX_STEPS;

fn fingerprint(
    model: &BonsaiGgufModel,
    config: &BonsaiRunConfig,
    commitment: &[u8; 32],
) -> [u8; 32] {
    let plan = model.verifiable_model_plan_digest(
        VerifiableTokenMode::ChunkBuf,
        config.chunk_buf_config(),
        config.act_bits,
        (ScaleQuantMode::ColMaxNorm7, config.act_bits),
    );
    // The portable plan covers tensor bytes and execution regimes. A fused
    // matrix also needs the precise split into separately consumed outputs.
    let mut h = blake3::Hasher::new_derive_key("dreggference/inference/model-plan/v1");
    h.update(commitment).update(&plan);
    for layer in &model.layers {
        let mixer = match &layer.mixer {
            BonsaiMixerWeights::Gdn(g) => &g.in_proj,
            BonsaiMixerWeights::FullAttn(a) => &a.in_proj,
        };
        for fused in [mixer, &layer.ffn_gate_up] {
            h.update(&(fused.widths.len() as u64).to_le_bytes());
            for width in &fused.widths {
                h.update(&(*width as u64).to_le_bytes());
            }
        }
    }
    h.finalize().into()
}

pub(super) fn model_plan(model: &StapledReplayModel<'_>, config: &BonsaiRunConfig) -> [u8; 32] {
    fingerprint(model.model, config, &model.model_commitment())
}

/// Pack the trunk and LM head once for both restoration and future proofs.
pub(super) fn prepare_worker(
    model: &BonsaiGgufModel,
    config: &BonsaiRunConfig,
) -> Result<([u8; 32], SharedStapledWeightCache, [u8; 32]), InferenceError> {
    config.validate()?;
    let (cache, commitment, count) =
        precommit_stapled_model_weights(&model.worker_weights(false, true))?;
    if cache.len() != count {
        return Err(engine_err("ambiguous projection name in worker model"));
    }
    Ok((fingerprint(model, config, &commitment), cache, commitment))
}

struct LocalProjections<'a> {
    act_bits: u8,
    cache: Option<&'a SharedStapledWeightCache>,
}

impl BonsaiProjectionBackend for LocalProjections<'_> {
    fn prepare_weight(&mut self, weight: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        require_stapled_ptq1(weight)
    }

    fn project_rotated(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        require_stapled_ptq1(weight)?;
        // Keep only one packed matrix live on clients without a prover cache.
        let local;
        let packed = if let Some(cache) = self.cache {
            cache
                .get(&weight.name)
                .ok_or_else(|| engine_err("missing precommitted worker weight"))?
                .0
                .as_ref()
        } else {
            local = pack_stapled_weight(weight)?;
            &local
        };
        let projection = stapled_projection(packed, weight, x_rot, rows, self.act_bits)?;
        // Prover forwards i128. Replay reads centered Fp61. Refuse to
        // reconstruct if either side would see a different integer.
        if projection
            .y_i128
            .iter()
            .any(|&v| i128::from(fp_to_centered_i64(fp_from_i128(v))) != v)
        {
            return Err(engine_err("projection exceeds centered field range"));
        }
        Ok(projection.proved_out)
    }

    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}

type Restored = (BonsaiModelState, Vec<u32>, StapledStepChain);

pub(super) fn rebuild(
    model: &BonsaiGgufModel,
    config: &BonsaiRunConfig,
    prompt: &[u32],
    accepted: &[u32],
) -> Result<Restored, InferenceError> {
    restore(model, config, prompt, accepted, None)
}

pub(super) fn rebuild_cached(
    model: &BonsaiGgufModel,
    config: &BonsaiRunConfig,
    prompt: &[u32],
    accepted: &[u32],
    cache: &SharedStapledWeightCache,
) -> Result<Restored, InferenceError> {
    restore(model, config, prompt, accepted, Some(cache))
}

fn restore(
    model: &BonsaiGgufModel,
    config: &BonsaiRunConfig,
    prompt: &[u32],
    accepted: &[u32],
    cache: Option<&SharedStapledWeightCache>,
) -> Result<Restored, InferenceError> {
    if prompt.is_empty()
        || accepted.len() > POOL5_PAYWORD_DEFAULT_MAX_STEPS
        || prompt
            .iter()
            .chain(accepted)
            .any(|&t| t as usize >= model.config.vocab_size)
    {
        return Err(engine_err("invalid prompt or accepted token history"));
    }
    let mut state = BonsaiModelState::new_for_model(model, config.try_chunk_buf_config()?);
    let mut chain = StapledStepChain::new(stapled_prompt_digest_for_tokens(prompt));
    let mut backend = LocalProjections {
        act_bits: config.act_bits,
        cache,
    };
    // Step zero consumes the whole prompt. Each following pass consumes
    // only the previous draw. Keep the newest draw pending for the next pass.
    let mut pending = prompt;
    for (step, token) in accepted.iter().enumerate() {
        forward_tokens_verifiable(
            model,
            &mut backend,
            &mut state,
            pending,
            VerifiableTokenMode::ChunkBuf,
            true,
            None,
        )?;
        chain.advance(step as u64, *token);
        pending = std::slice::from_ref(token);
    }
    Ok((state, pending.to_vec(), chain))
}
