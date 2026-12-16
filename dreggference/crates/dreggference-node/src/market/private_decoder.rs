//! Greedy private decoder shared by the native service and the local node.
//! Clone only model state and transcript. Never duplicate session masks,
//! transport state, credentials or payment authority.
use super::MODE;
use dreggference_node::{
    bonsai_engine::{
        forward_tokens_verifiable, BonsaiGgufModel, BonsaiModelState, BonsaiProjectionBackend,
        VerifiablePassTranscript, VerifiableTokenMode,
    },
    inference::InferenceError,
    paid_service::config,
    verifiable_math::sample_verifiable_token,
};
// State spans all leases. A fresh paid transport never resets the attention
// caches, recurrent state, position or chain of selected tokens.
#[derive(Clone)]
pub(super) struct Decoder {
    state: BonsaiModelState,
    pub(super) transcript: VerifiablePassTranscript,
}

impl Decoder {
    pub(super) fn prefill(
        model: &BonsaiGgufModel,
        backend: &mut impl BonsaiProjectionBackend,
        prompt: &[u32],
    ) -> Result<Self, InferenceError> {
        let cfg = config();
        cfg.validate()?;
        let chunks = cfg.try_chunk_buf_config()?;
        let plan = model.verifiable_model_plan_digest(
            VerifiableTokenMode::ChunkBuf,
            chunks,
            10,
            (MODE, 10),
        );
        let mut decoder = Self {
            state: BonsaiModelState::new_for_model(model, chunks),
            transcript: VerifiablePassTranscript::new(plan, None, 0),
        };
        decoder.step(model, backend, prompt)?;
        Ok(decoder)
    }

    pub(super) fn step(
        &mut self,
        model: &BonsaiGgufModel,
        backend: &mut impl BonsaiProjectionBackend,
        input: &[u32],
    ) -> Result<Vec<f32>, InferenceError> {
        let pos = self.state.pos as u64;
        let (_, logits, activation, logit) = forward_tokens_verifiable(
            model,
            backend,
            &mut self.state,
            input,
            VerifiableTokenMode::ChunkBuf,
            false,
            Some((MODE, 10)),
        )?;
        if self.state.total_gdn_wraps() != 0 {
            return Err(InferenceError::Gguf("recurrent state wrapped".into()));
        }
        let next =
            sample_verifiable_token(&logits, &[0; 32], self.transcript.passes.len() as u64, 0);
        self.transcript.push_pass(
            pos,
            *input
                .last()
                .ok_or_else(|| InferenceError::Gguf("missing input".into()))?,
            activation,
            logit,
            next,
        );
        Ok(logits)
    }
}
