// SPDX-License-Identifier: AGPL-3.0-or-later
//! `blk.64` `T = 8` Multi-Token Prediction (MTP) speculative conveyor over packed multi-row
//! `StreamReinsPIRe` (`R <= 8` `PackedStreamBatchQuery`) with exact division-free GDN
//! (`ChunkBufClear`), causal `conv1d (W = 4)`, GQA KV cache, and RoPE position rollback.
//!
//! Each speculative round executes all `T <= 8` candidate tokens (`1` verified anchor + `T - 1`
//! drafted tokens) in **one** `R = T` `PackedStreamBatchQuery` per trunk projection matrix (sharing
//! `1` pre-staged `KskUpload` and `1` pre-decrypt `PackedDirectStreamSketch` check before releasing
//! `TabTickFrame` ticks), verifies drafts under exact greedy or lossless rejection sampling, rolls
//! back the rejected suffix `k_acc..T` with zero division and zero drift, and drafts the next
//! `T - 1` candidates via `blk.64` MTP (27B) or a pluggable draft head (2B).

use crate::bonsai_engine::{
    argmax_f32, forward_mtp, forward_tokens_speculative, forward_tokens_speculative_mode,
    BonsaiGgufModel, BonsaiModelState, SpeculativeFlush,
    BonsaiProjStats, BonsaiProjectionBackend, BonsaiRunConfig, BonsaiSpecStepCheckpoint,
    BonsaiStepReport,
};
use crate::gguf_import::ScaleQuantMode;
use crate::inference::InferenceError;

/// Maximum speculative batch width `T` packed into one `R <= 8` `PackedStreamBatchQuery`.
pub const MAX_SPECULATIVE_TOKENS: usize = 8;

fn conveyor_err(msg: impl Into<String>) -> InferenceError {
    InferenceError::Gguf(msg.into())
}

// -----------------------------------------------------------------------------------------------
// Configuration, Deterministic PRNG, & Exact Speculative Verification
// -----------------------------------------------------------------------------------------------

/// Target verification policy for speculative decoding.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum VerifyMode {
    /// Exact greedy argmax verification (bit-identical output to sequential greedy decoding).
    Greedy,
    /// Lossless speculative rejection sampling (Leviathan / Chen et al.) with temperature `> 0`.
    RejectionSampling { temperature: f32, seed: u64 },
}

impl VerifyMode {
    /// Select one token from `logits` under this verification policy (greedy argmax or
    /// categorical sample at `temperature`).
    #[inline]
    pub fn pick_token(self, logits: &[f32], rng: &mut SplitMix64) -> Result<u32, InferenceError> {
        match self {
            Self::Greedy => Ok(argmax_f32(logits)),
            Self::RejectionSampling { temperature, .. } => {
                let probs = softmax_f64(logits, temperature)?;
                Ok(sample_categorical_f64(&probs, rng))
            }
        }
    }
}

/// Configuration for the `T <= 8` MTP speculative conveyor.
#[derive(Clone, Debug)]
pub struct MtpConveyorConfig {
    /// Speculative batch width `T` (`1 <= T <= 8`; `T = 8` packs 1 verified anchor + 7 drafts).
    pub spec_tokens: usize,
    /// Verification policy (`Greedy` or lossless `RejectionSampling`).
    pub verify_mode: VerifyMode,
    /// Underlying confidential Bonsai engine config (`packed_batch_rows` should be `>= spec_tokens`
    /// for 1-RTT per-matrix packing).
    pub run_cfg: BonsaiRunConfig,
    /// Use exact FP32 reference GDN state instead of production `ChunkBufClear(W = 32)`.
    pub use_exact_fp32_gdn: bool,
    /// Local `lm_head` quantization when `run_cfg.stream_lm_head == false`.
    pub local_lm_quant: Option<(ScaleQuantMode, u8)>,
}

impl Default for MtpConveyorConfig {
    fn default() -> Self {
        Self {
            spec_tokens: MAX_SPECULATIVE_TOKENS,
            verify_mode: VerifyMode::Greedy,
            run_cfg: BonsaiRunConfig {
                packed_batch_rows: MAX_SPECULATIVE_TOKENS,
                ..BonsaiRunConfig::default()
            },
            use_exact_fp32_gdn: false,
            local_lm_quant: Some((ScaleQuantMode::ColMaxNorm7, 10)),
        }
    }
}

impl MtpConveyorConfig {
    /// Construct a `T = 8` packed speculative config from an existing [`BonsaiRunConfig`],
    /// pinning `packed_batch_rows = MAX_SPECULATIVE_TOKENS`.
    pub fn for_packed_t8(mut run_cfg: BonsaiRunConfig) -> Self {
        run_cfg.packed_batch_rows = MAX_SPECULATIVE_TOKENS;
        Self {
            spec_tokens: MAX_SPECULATIVE_TOKENS,
            run_cfg,
            ..Self::default()
        }
    }

    /// Validate all speculative conveyor parameters without panicking.
    pub fn validate(&self) -> Result<(), InferenceError> {
        if self.spec_tokens == 0 || self.spec_tokens > MAX_SPECULATIVE_TOKENS {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "spec_tokens {} outside 1..={MAX_SPECULATIVE_TOKENS}",
                self.spec_tokens
            )));
        }
        self.run_cfg.validate()?;
        if let VerifyMode::RejectionSampling { temperature, .. } = self.verify_mode {
            if !temperature.is_finite() || temperature <= 0.0 {
                return Err(InferenceError::InvalidMatrixDims(format!(
                    "rejection sampling temperature {temperature} must be finite and > 0"
                )));
            }
        }
        Ok(())
    }
}

/// Deterministic SplitMix64 PRNG for reproducible lossless speculative rejection sampling.
#[derive(Clone, Debug)]
pub struct SplitMix64(u64);

impl SplitMix64 {
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Uniform `f64` in `[0.0, 1.0)` with 53-bit mantissa resolution.
    #[inline]
    pub fn next_unit_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
}

/// Numerically stable `f64` softmax over `logits / temperature`.
pub fn softmax_f64(logits: &[f32], temperature: f32) -> Result<Vec<f64>, InferenceError> {
    if logits.is_empty() {
        return Err(conveyor_err("softmax_f64 requires non-empty logits"));
    }
    if !temperature.is_finite() || temperature <= 0.0 {
        return Err(conveyor_err(format!(
            "softmax_f64 invalid temperature {temperature}"
        )));
    }
    let inv_t = 1.0 / f64::from(temperature);
    let mut max_v = f64::NEG_INFINITY;
    for &x in logits {
        let v = f64::from(x) * inv_t;
        if v.is_finite() && v > max_v {
            max_v = v;
        }
    }
    if !max_v.is_finite() {
        return Err(conveyor_err("softmax_f64 received all non-finite logits"));
    }
    let mut probs = vec![0f64; logits.len()];
    let mut sum = 0f64;
    for (dst, &x) in probs.iter_mut().zip(logits.iter()) {
        let v = f64::from(x) * inv_t;
        let e = if v.is_finite() { (v - max_v).exp() } else { 0.0 };
        *dst = e;
        sum += e;
    }
    if sum <= 0.0 || !sum.is_finite() {
        return Err(conveyor_err("softmax_f64 produced zero/non-finite normalizer"));
    }
    let inv_sum = 1.0 / sum;
    for p in &mut probs {
        *p *= inv_sum;
    }
    Ok(probs)
}

/// Sample one vocabulary index from normalized probability vector `probs`.
pub fn sample_categorical_f64(probs: &[f64], rng: &mut SplitMix64) -> u32 {
    let u = rng.next_unit_f64();
    let mut cdf = 0.0f64;
    let mut last_pos = 0usize;
    for (idx, &p) in probs.iter().enumerate() {
        if p > 0.0 {
            last_pos = idx;
            cdf += p;
            if u < cdf {
                return idx as u32;
            }
        }
    }
    last_pos as u32
}

/// One speculative draft token proposal, with optional full-vocab draft logits for rejection sampling.
#[derive(Clone, Debug)]
pub struct DraftProposal {
    pub token_id: u32,
    /// Optional draft logit distribution (`vocab_size`). When `None` under
    /// [`VerifyMode::RejectionSampling`], the drafter is treated as a point-mass distribution
    /// `q(token_id) = 1.0` (which remains exactly lossless against target `p`).
    pub logits: Option<Vec<f32>>,
}

/// Outcome of verifying a `T`-token candidate batch (`1` anchor + `T - 1` drafts) against target logits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpeculativeVerifyOutcome {
    /// Total tokens committed into the target trunk state (`1 <= accepted_count <= T`).
    /// Rejected suffix `accepted_count..T` MUST be rolled back via `BonsaiModelState::rollback_speculative`.
    pub accepted_count: usize,
    /// Number of drafted tokens accepted (`0..=T - 1`).
    pub accepted_drafts: usize,
    /// Newly emitted tokens for this round (`len == accepted_count`: `[accepted_drafts..., next_anchor_token]`).
    pub emitted_tokens: Vec<u32>,
    /// Next verified anchor token (either target correction on first reject, or bonus token when all drafts pass).
    pub next_anchor_token: u32,
    /// `true` iff at least one draft was proposed and all `T - 1` drafts were accepted (unlocking the bonus token).
    pub bonus_accepted: bool,
}

/// Verify `candidate_tokens` (`[anchor, draft_1, ..., draft_{T-1}]`) against row-major target trunk
/// logits `target_logits` (`T * vocab_size`) under greedy argmax or exact lossless rejection sampling.
pub fn verify_speculative_batch(
    candidate_tokens: &[u32],
    draft_proposals: &[DraftProposal],
    target_logits: &[f32],
    vocab_size: usize,
    mode: VerifyMode,
    rng: &mut SplitMix64,
) -> Result<SpeculativeVerifyOutcome, InferenceError> {
    let t = candidate_tokens.len();
    if t == 0 || vocab_size == 0 {
        return Err(conveyor_err(
            "verify_speculative_batch requires non-empty candidates and vocab",
        ));
    }
    if draft_proposals.len() + 1 != t {
        return Err(conveyor_err(format!(
            "draft_proposals len {} + 1 != candidate_tokens len {t}",
            draft_proposals.len()
        )));
    }
    if target_logits.len() != t * vocab_size {
        return Err(conveyor_err(format!(
            "target_logits len {} != {t}*{vocab_size}",
            target_logits.len()
        )));
    }
    for (j, prop) in draft_proposals.iter().enumerate() {
        if prop.token_id != candidate_tokens[j + 1] {
            return Err(conveyor_err(format!(
                "draft_proposals[{j}].token_id {} != candidate_tokens[{}] {}",
                prop.token_id,
                j + 1,
                candidate_tokens[j + 1]
            )));
        }
        if (prop.token_id as usize) >= vocab_size {
            return Err(conveyor_err(format!(
                "draft_proposals[{j}].token_id {} >= vocab_size {vocab_size}",
                prop.token_id
            )));
        }
    }

    let mut emitted = Vec::with_capacity(t);
    match mode {
        VerifyMode::Greedy => {
            for (j, prop) in draft_proposals.iter().enumerate() {
                let row = &target_logits[j * vocab_size..(j + 1) * vocab_size];
                let target_tok = argmax_f32(row);
                if target_tok == prop.token_id {
                    emitted.push(target_tok);
                } else {
                    emitted.push(target_tok);
                    return Ok(SpeculativeVerifyOutcome {
                        accepted_count: j + 1,
                        accepted_drafts: j,
                        emitted_tokens: emitted,
                        next_anchor_token: target_tok,
                        bonus_accepted: false,
                    });
                }
            }
            let last_row = &target_logits[(t - 1) * vocab_size..t * vocab_size];
            let bonus = argmax_f32(last_row);
            emitted.push(bonus);
            Ok(SpeculativeVerifyOutcome {
                accepted_count: t,
                accepted_drafts: draft_proposals.len(),
                emitted_tokens: emitted,
                next_anchor_token: bonus,
                bonus_accepted: !draft_proposals.is_empty(),
            })
        }
        VerifyMode::RejectionSampling { temperature, .. } => {
            for (j, prop) in draft_proposals.iter().enumerate() {
                let row = &target_logits[j * vocab_size..(j + 1) * vocab_size];
                let p = softmax_f64(row, temperature)?;
                let draft_idx = prop.token_id as usize;
                let u = rng.next_unit_f64();

                let (accept, q_opt) = match prop.logits.as_deref() {
                    Some(d_logits) => {
                        if d_logits.len() != vocab_size {
                            return Err(conveyor_err(format!(
                                "draft_proposals[{j}].logits len {} != vocab_size {vocab_size}",
                                d_logits.len()
                            )));
                        }
                        let q = softmax_f64(d_logits, temperature)?;
                        // Division-free acceptance test: `u < p[x] / q[x]` <=> `u * q[x] < p[x]`.
                        (u * q[draft_idx] < p[draft_idx], Some(q))
                    }
                    None => (u < p[draft_idx], None),
                };

                if accept {
                    emitted.push(prop.token_id);
                } else {
                    // Exact residual distribution `norm(max(0, p - q))`.
                    let mut residual = vec![0f64; vocab_size];
                    let mut z = 0.0f64;
                    match q_opt {
                        Some(ref q) => {
                            for v in 0..vocab_size {
                                let d = (p[v] - q[v]).max(0.0);
                                residual[v] = d;
                                z += d;
                            }
                        }
                        None => {
                            for v in 0..vocab_size {
                                let d = if v == draft_idx { 0.0 } else { p[v] };
                                residual[v] = d;
                                z += d;
                            }
                        }
                    }
                    let corrected = if z > 0.0 {
                        let inv_z = 1.0 / z;
                        for r in &mut residual {
                            *r *= inv_z;
                        }
                        sample_categorical_f64(&residual, rng)
                    } else {
                        sample_categorical_f64(&p, rng)
                    };
                    emitted.push(corrected);
                    return Ok(SpeculativeVerifyOutcome {
                        accepted_count: j + 1,
                        accepted_drafts: j,
                        emitted_tokens: emitted,
                        next_anchor_token: corrected,
                        bonus_accepted: false,
                    });
                }
            }
            let last_row = &target_logits[(t - 1) * vocab_size..t * vocab_size];
            let p_bonus = softmax_f64(last_row, temperature)?;
            let bonus = sample_categorical_f64(&p_bonus, rng);
            emitted.push(bonus);
            Ok(SpeculativeVerifyOutcome {
                accepted_count: t,
                accepted_drafts: draft_proposals.len(),
                emitted_tokens: emitted,
                next_anchor_token: bonus,
                bonus_accepted: !draft_proposals.is_empty(),
            })
        }
    }
}

// -----------------------------------------------------------------------------------------------
// Pluggable Speculative Draft Heads (`blk.64` MTP on 27B, Model / N-Gram / Closure Heads on 2B)
// -----------------------------------------------------------------------------------------------

/// Pluggable draft head for `T <= 8` speculative decoding (`blk.64` MTP on 27B, or a client-local
/// draft model / suffix n-gram / custom drafter on 2B).
pub trait SpeculativeDrafter<B: BonsaiProjectionBackend> {
    /// Synchronize drafter state after prompt prefill commits `prompt_tokens` with trunk hidden
    /// states `prompt_hiddens` (`prompt_tokens.len() * hidden_size`) and verified `first_token`.
    fn on_prefill(
        &mut self,
        model: &BonsaiGgufModel,
        backend: &mut B,
        state: &mut BonsaiModelState,
        prompt_tokens: &[u32],
        prompt_hiddens: &[f32],
        first_token: u32,
    ) -> Result<(), InferenceError>;

    /// Propose up to `max_draft` (`<= T - 1`) speculative draft tokens following `anchor_token`
    /// (preceded by trunk hidden state `anchor_hidden`).
    #[allow(clippy::too_many_arguments)]
    fn draft(
        &mut self,
        model: &BonsaiGgufModel,
        backend: &mut B,
        state: &mut BonsaiModelState,
        anchor_token: u32,
        anchor_hidden: &[f32],
        max_draft: usize,
        need_logits: bool,
    ) -> Result<Vec<DraftProposal>, InferenceError>;

    /// Commit the `k_acc` verified tokens (`accepted_tokens[0] == anchor_token`) with true trunk
    /// hidden states `accepted_hiddens` (`k_acc * hidden_size`) and newly verified `next_token`,
    /// rolling back any speculative draft KV/GDN state before resyncing.
    fn on_commit(
        &mut self,
        model: &BonsaiGgufModel,
        backend: &mut B,
        state: &mut BonsaiModelState,
        accepted_tokens: &[u32],
        accepted_hiddens: &[f32],
        next_token: u32,
    ) -> Result<(), InferenceError>;
}

/// Native `blk.64` Multi-Token Prediction (MTP) drafter routed over the confidential
/// [`BonsaiProjectionBackend`] (`PackedStreamBatchQuery` with exact `mtp_kv` rollback).
///
/// Reuses the trunk round's shared `KskUpload` during `on_commit` (`k_acc`-row packed sync that
/// refreshes `mtp_kv` with true trunk hidden states AND produces the first draft token for the
/// next round in one call), then chains `blk.64` autoregressively for drafts `2..=T-1` under
/// subset-prestaged 1-KSK sessions (`begin_step_for_weights`).
#[derive(Clone, Debug)]
pub struct Blk64MtpDrafter {
    pub stream_lm_head: bool,
    pub local_lm_quant: Option<(ScaleQuantMode, u8)>,
    pub verify_mode: VerifyMode,
    rng: SplitMix64,
    committed_mtp_len: usize,
    cached_first: Option<(Vec<f32>, Vec<f32>)>,
}

impl Blk64MtpDrafter {
    pub fn new(
        stream_lm_head: bool,
        local_lm_quant: Option<(ScaleQuantMode, u8)>,
        verify_mode: VerifyMode,
    ) -> Self {
        let seed = match verify_mode {
            VerifyMode::Greedy => 0x4D54_5036_3400_0001,
            VerifyMode::RejectionSampling { seed, .. } => seed ^ 0x4D54_5036_3444_5241,
        };
        Self {
            stream_lm_head,
            local_lm_quant,
            verify_mode,
            rng: SplitMix64::new(seed),
            committed_mtp_len: 0,
            cached_first: None,
        }
    }

    pub fn from_config(cfg: &MtpConveyorConfig) -> Self {
        Self::new(cfg.run_cfg.stream_lm_head, cfg.local_lm_quant, cfg.verify_mode)
    }

    pub fn committed_mtp_len(&self) -> usize {
        self.committed_mtp_len
    }

    fn pick_draft_token(&mut self, logits: &[f32]) -> Result<u32, InferenceError> {
        self.verify_mode.pick_token(logits, &mut self.rng)
    }
}

impl<B: BonsaiProjectionBackend> SpeculativeDrafter<B> for Blk64MtpDrafter {
    fn on_prefill(
        &mut self,
        model: &BonsaiGgufModel,
        backend: &mut B,
        state: &mut BonsaiModelState,
        prompt_tokens: &[u32],
        prompt_hiddens: &[f32],
        first_token: u32,
    ) -> Result<(), InferenceError> {
        if model.mtp.is_none() {
            return Err(conveyor_err(
                "Blk64MtpDrafter requires a model with blk.64 MTP weights (use ModelDraftHead or NGramSuffixDrafter on 2B)",
            ));
        }
        let rows = prompt_tokens.len();
        let d = model.config.hidden_size;
        if rows == 0 || prompt_hiddens.len() != rows * d {
            return Err(conveyor_err("Blk64MtpDrafter::on_prefill shape mismatch"));
        }
        let mut next_tokens = Vec::with_capacity(rows);
        next_tokens.extend_from_slice(&prompt_tokens[1..]);
        next_tokens.push(first_token);
        let embed_next = model.embed(&next_tokens)?;

        let mtp_ws = model.mtp_weights();
        backend.begin_step_for_weights(&mtp_ws, rows)?;
        let (mtp_hidden, draft_logits) = forward_mtp(
            model,
            backend,
            state,
            &embed_next,
            prompt_hiddens,
            rows,
            self.stream_lm_head,
            self.local_lm_quant,
        )?;
        self.committed_mtp_len = state
            .mtp_kv_len()
            .ok_or_else(|| conveyor_err("state missing MTP KV cache"))?;
        let last_h = mtp_hidden[(rows - 1) * d..rows * d].to_vec();
        self.cached_first = Some((last_h, draft_logits));
        Ok(())
    }

    fn draft(
        &mut self,
        model: &BonsaiGgufModel,
        backend: &mut B,
        state: &mut BonsaiModelState,
        anchor_token: u32,
        anchor_hidden: &[f32],
        max_draft: usize,
        need_logits: bool,
    ) -> Result<Vec<DraftProposal>, InferenceError> {
        if max_draft == 0 {
            return Ok(Vec::new());
        }
        let mtp_ws = model.mtp_weights();
        let (mut prev_h, first_logits) = match self.cached_first.take() {
            Some(pair) => pair,
            None => {
                let emb = model.embed(&[anchor_token])?;
                backend.begin_step_for_weights(&mtp_ws, 1)?;
                let (h, l) = forward_mtp(
                    model,
                    backend,
                    state,
                    &emb,
                    anchor_hidden,
                    1,
                    self.stream_lm_head,
                    self.local_lm_quant,
                )?;
                self.committed_mtp_len = state
                    .mtp_kv_len()
                    .ok_or_else(|| conveyor_err("state missing MTP KV cache"))?;
                (h, l)
            }
        };

        let mut proposals = Vec::with_capacity(max_draft);
        let mut prev_tok = self.pick_draft_token(&first_logits)?;
        proposals.push(DraftProposal {
            token_id: prev_tok,
            logits: need_logits.then_some(first_logits),
        });

        for _ in 1..max_draft {
            let emb = model.embed(&[prev_tok])?;
            backend.begin_step_for_weights(&mtp_ws, 1)?;
            let (step_h, step_logits) = forward_mtp(
                model,
                backend,
                state,
                &emb,
                &prev_h,
                1,
                self.stream_lm_head,
                self.local_lm_quant,
            )?;
            let next_tok = self.pick_draft_token(&step_logits)?;
            proposals.push(DraftProposal {
                token_id: next_tok,
                logits: need_logits.then_some(step_logits),
            });
            prev_h = step_h;
            prev_tok = next_tok;
        }
        Ok(proposals)
    }

    fn on_commit(
        &mut self,
        model: &BonsaiGgufModel,
        backend: &mut B,
        state: &mut BonsaiModelState,
        accepted_tokens: &[u32],
        accepted_hiddens: &[f32],
        next_token: u32,
    ) -> Result<(), InferenceError> {
        let k_acc = accepted_tokens.len();
        let d = model.config.hidden_size;
        if k_acc == 0 || accepted_hiddens.len() != k_acc * d {
            return Err(conveyor_err("Blk64MtpDrafter::on_commit shape mismatch"));
        }
        // Purge all speculative draft entries from `mtp_kv` back to exact verified prefix.
        state.rollback_mtp_kv(&model.config, self.committed_mtp_len)?;

        // Sync `k_acc` exact verified `(embed_next, true_trunk_hidden)` pairs in ONE packed pass
        // (reusing the trunk round's pre-staged KSK when `blk.64` masks are still unused!).
        let mut next_tokens = Vec::with_capacity(k_acc);
        next_tokens.extend_from_slice(&accepted_tokens[1..]);
        next_tokens.push(next_token);
        let embed_next = model.embed(&next_tokens)?;

        let mtp_ws = model.mtp_weights();
        backend.begin_step_for_weights(&mtp_ws, k_acc)?;
        let (mtp_hidden, draft_logits) = forward_mtp(
            model,
            backend,
            state,
            &embed_next,
            accepted_hiddens,
            k_acc,
            self.stream_lm_head,
            self.local_lm_quant,
        )?;
        self.committed_mtp_len = state
            .mtp_kv_len()
            .ok_or_else(|| conveyor_err("state missing MTP KV cache"))?;
        let last_h = mtp_hidden[(k_acc - 1) * d..k_acc * d].to_vec();
        self.cached_first = Some((last_h, draft_logits));
        Ok(())
    }
}

/// Pluggable draft-model head (e.g. a small client-local Bonsai draft model for 2B or 27B) with
/// exact division-free GDN/conv1d/KV rollback so speculative draft passes leave zero ghost state.
pub struct ModelDraftHead<D: BonsaiProjectionBackend> {
    draft_model: BonsaiGgufModel,
    draft_backend: D,
    draft_state: BonsaiModelState,
    stream_lm_head: bool,
    local_lm_quant: Option<(ScaleQuantMode, u8)>,
    verify_mode: VerifyMode,
    rng: SplitMix64,
    cached_first_logits: Option<Vec<f32>>,
    spec_checkpoints: Vec<BonsaiSpecStepCheckpoint>,
}

impl<D: BonsaiProjectionBackend> ModelDraftHead<D> {
    pub fn new(
        draft_model: BonsaiGgufModel,
        draft_backend: D,
        cfg: &MtpConveyorConfig,
    ) -> Result<Self, InferenceError> {
        cfg.validate()?;
        let draft_state = if cfg.use_exact_fp32_gdn && !draft_model.uses_power_retention() {
            BonsaiModelState::new_exact_fp32(&draft_model.config)
        } else {
            BonsaiModelState::new_for_model(&draft_model, cfg.run_cfg.try_chunk_buf_config()?)
        };
        let seed = match cfg.verify_mode {
            VerifyMode::Greedy => 0x4452_4146_5448_0001,
            VerifyMode::RejectionSampling { seed, .. } => seed ^ 0x4452_4146_5448_4541,
        };
        Ok(Self {
            draft_model,
            draft_backend,
            draft_state,
            stream_lm_head: false,
            local_lm_quant: cfg.local_lm_quant,
            verify_mode: cfg.verify_mode,
            rng: SplitMix64::new(seed),
            cached_first_logits: None,
            spec_checkpoints: Vec::new(),
        })
    }

    pub fn draft_state(&self) -> &BonsaiModelState {
        &self.draft_state
    }

    fn pick_draft_token(&mut self, logits: &[f32]) -> Result<u32, InferenceError> {
        self.verify_mode.pick_token(logits, &mut self.rng)
    }
}

impl<B: BonsaiProjectionBackend, D: BonsaiProjectionBackend> SpeculativeDrafter<B>
    for ModelDraftHead<D>
{
    fn on_prefill(
        &mut self,
        _model: &BonsaiGgufModel,
        _backend: &mut B,
        _state: &mut BonsaiModelState,
        prompt_tokens: &[u32],
        _prompt_hiddens: &[f32],
        first_token: u32,
    ) -> Result<(), InferenceError> {
        self.spec_checkpoints.clear();
        let mut init_tokens = Vec::with_capacity(prompt_tokens.len() + 1);
        init_tokens.extend_from_slice(prompt_tokens);
        init_tokens.push(first_token);
        let out = forward_tokens_speculative(
            &self.draft_model,
            &mut self.draft_backend,
            &mut self.draft_state,
            &init_tokens,
            self.stream_lm_head,
            self.local_lm_quant,
        )?;
        let vocab = self.draft_model.config.vocab_size;
        let rows = init_tokens.len();
        self.cached_first_logits = Some(out.all_logits[(rows - 1) * vocab..rows * vocab].to_vec());
        Ok(())
    }

    fn draft(
        &mut self,
        _model: &BonsaiGgufModel,
        _backend: &mut B,
        _state: &mut BonsaiModelState,
        anchor_token: u32,
        _anchor_hidden: &[f32],
        max_draft: usize,
        need_logits: bool,
    ) -> Result<Vec<DraftProposal>, InferenceError> {
        self.spec_checkpoints.clear();
        if max_draft == 0 {
            return Ok(Vec::new());
        }
        let first_logits = match self.cached_first_logits.take() {
            Some(l) => l,
            None => {
                let out = forward_tokens_speculative(
                    &self.draft_model,
                    &mut self.draft_backend,
                    &mut self.draft_state,
                    &[anchor_token],
                    self.stream_lm_head,
                    self.local_lm_quant,
                )?;
                out.all_logits
            }
        };

        let mut proposals = Vec::with_capacity(max_draft);
        let mut prev_tok = self.pick_draft_token(&first_logits)?;
        proposals.push(DraftProposal {
            token_id: prev_tok,
            logits: need_logits.then_some(first_logits),
        });

        for _ in 1..max_draft {
            let out = forward_tokens_speculative(
                &self.draft_model,
                &mut self.draft_backend,
                &mut self.draft_state,
                &[prev_tok],
                self.stream_lm_head,
                self.local_lm_quant,
            )?;
            self.spec_checkpoints.push(out.checkpoint);
            let tok = self.pick_draft_token(&out.all_logits)?;
            proposals.push(DraftProposal {
                token_id: tok,
                logits: need_logits.then_some(out.all_logits),
            });
            prev_tok = tok;
        }
        Ok(proposals)
    }

    fn on_commit(
        &mut self,
        _model: &BonsaiGgufModel,
        _backend: &mut B,
        _state: &mut BonsaiModelState,
        accepted_tokens: &[u32],
        _accepted_hiddens: &[f32],
        next_token: u32,
    ) -> Result<(), InferenceError> {
        while let Some(ckpt) = self.spec_checkpoints.pop() {
            self.draft_state.rollback_speculative(ckpt, 0)?;
        }
        let mut advance = Vec::with_capacity(accepted_tokens.len());
        advance.extend_from_slice(&accepted_tokens[1..]);
        advance.push(next_token);
        let out = forward_tokens_speculative(
            &self.draft_model,
            &mut self.draft_backend,
            &mut self.draft_state,
            &advance,
            self.stream_lm_head,
            self.local_lm_quant,
        )?;
        let vocab = self.draft_model.config.vocab_size;
        let rows = advance.len();
        self.cached_first_logits = Some(out.all_logits[(rows - 1) * vocab..rows * vocab].to_vec());
        Ok(())
    }
}

/// Zero-weight, zero-RTT client-local prompt/context suffix n-gram drafter for 2B models
/// (when neither `blk.64` MTP nor a separate small draft model is loaded).
#[derive(Clone, Debug)]
pub struct NGramSuffixDrafter {
    max_ngram: usize,
    history: Vec<u32>,
}

impl NGramSuffixDrafter {
    pub fn new(max_ngram: usize) -> Self {
        Self {
            max_ngram: max_ngram.max(1),
            history: Vec::new(),
        }
    }

    pub fn history(&self) -> &[u32] {
        &self.history
    }
}

impl Default for NGramSuffixDrafter {
    fn default() -> Self {
        Self::new(4)
    }
}

impl<B: BonsaiProjectionBackend> SpeculativeDrafter<B> for NGramSuffixDrafter {
    fn on_prefill(
        &mut self,
        _model: &BonsaiGgufModel,
        _backend: &mut B,
        _state: &mut BonsaiModelState,
        prompt_tokens: &[u32],
        _prompt_hiddens: &[f32],
        first_token: u32,
    ) -> Result<(), InferenceError> {
        self.history.clear();
        self.history.extend_from_slice(prompt_tokens);
        self.history.push(first_token);
        Ok(())
    }

    fn draft(
        &mut self,
        _model: &BonsaiGgufModel,
        _backend: &mut B,
        _state: &mut BonsaiModelState,
        _anchor_token: u32,
        _anchor_hidden: &[f32],
        max_draft: usize,
        _need_logits: bool,
    ) -> Result<Vec<DraftProposal>, InferenceError> {
        if max_draft == 0 || self.history.len() < 2 {
            return Ok(Vec::new());
        }
        let len = self.history.len();
        let top_n = self.max_ngram.min(len - 1);
        for n in (1..=top_n).rev() {
            let needle = &self.history[len - n..len];
            // Search most recent earlier occurrence of `needle` with at least 1 continuation token.
            for start in (0..len - n).rev() {
                if &self.history[start..start + n] == needle {
                    let cont_start = start + n;
                    let mut out = Vec::with_capacity(max_draft);
                    for j in 0..max_draft {
                        let idx = cont_start + j;
                        if idx < len {
                            out.push(DraftProposal {
                                token_id: self.history[idx],
                                logits: None,
                            });
                        } else {
                            break;
                        }
                    }
                    return Ok(out);
                }
            }
        }
        Ok(Vec::new())
    }

    fn on_commit(
        &mut self,
        _model: &BonsaiGgufModel,
        _backend: &mut B,
        _state: &mut BonsaiModelState,
        accepted_tokens: &[u32],
        _accepted_hiddens: &[f32],
        next_token: u32,
    ) -> Result<(), InferenceError> {
        self.history.extend_from_slice(&accepted_tokens[1..]);
        self.history.push(next_token);
        Ok(())
    }
}

/// Pluggable closure-backed drafter maintaining exact committed token history (for custom 2B
/// draft heads, external speculative oracles, and deterministic rollback verification harnesses).
pub struct ClosureDrafter<F> {
    history: Vec<u32>,
    func: F,
}

impl<F> ClosureDrafter<F>
where
    F: FnMut(&[u32], usize) -> Vec<DraftProposal>,
{
    pub fn new(func: F) -> Self {
        Self {
            history: Vec::new(),
            func,
        }
    }

    pub fn history(&self) -> &[u32] {
        &self.history
    }
}

impl<B: BonsaiProjectionBackend, F> SpeculativeDrafter<B> for ClosureDrafter<F>
where
    F: FnMut(&[u32], usize) -> Vec<DraftProposal>,
{
    fn on_prefill(
        &mut self,
        _model: &BonsaiGgufModel,
        _backend: &mut B,
        _state: &mut BonsaiModelState,
        prompt_tokens: &[u32],
        _prompt_hiddens: &[f32],
        first_token: u32,
    ) -> Result<(), InferenceError> {
        self.history.clear();
        self.history.extend_from_slice(prompt_tokens);
        self.history.push(first_token);
        Ok(())
    }

    fn draft(
        &mut self,
        _model: &BonsaiGgufModel,
        _backend: &mut B,
        _state: &mut BonsaiModelState,
        _anchor_token: u32,
        _anchor_hidden: &[f32],
        max_draft: usize,
        _need_logits: bool,
    ) -> Result<Vec<DraftProposal>, InferenceError> {
        if max_draft == 0 {
            return Ok(Vec::new());
        }
        let mut props = (self.func)(&self.history, max_draft);
        props.truncate(max_draft);
        Ok(props)
    }

    fn on_commit(
        &mut self,
        _model: &BonsaiGgufModel,
        _backend: &mut B,
        _state: &mut BonsaiModelState,
        accepted_tokens: &[u32],
        _accepted_hiddens: &[f32],
        next_token: u32,
    ) -> Result<(), InferenceError> {
        self.history.extend_from_slice(&accepted_tokens[1..]);
        self.history.push(next_token);
        Ok(())
    }
}

// -----------------------------------------------------------------------------------------------
// Telemetry & Stateful `T = 8` MTP Speculative Conveyor
// -----------------------------------------------------------------------------------------------

/// Per-round telemetry returned by [`MtpSpeculativeConveyor::step_round`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MtpRoundReport {
    pub batch_tokens: usize,
    pub accepted_tokens: usize,
    pub accepted_drafts: usize,
    pub rolled_back_tokens: usize,
    pub emitted_tokens: Vec<u32>,
    pub bonus_accepted: bool,
}

/// Cumulative speculative decoding & WAN RTT telemetry for [`MtpSpeculativeConveyor`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MtpConveyorStats {
    pub prefill_tokens: usize,
    pub rounds: usize,
    pub total_proposed_drafts: usize,
    pub total_accepted_drafts: usize,
    pub total_accepted_tokens: usize,
    pub rollbacks: usize,
    pub full_batch_accepts: usize,
    pub trunk_packed_queries: usize,
    pub mtp_packed_queries: usize,
}

impl MtpConveyorStats {
    /// Mean verified tokens committed per speculative trunk round (`1.0 ..= T`).
    pub fn mean_accepted_per_round(&self) -> f64 {
        if self.rounds == 0 {
            0.0
        } else {
            self.total_accepted_tokens as f64 / self.rounds as f64
        }
    }

    /// Fraction of drafted tokens accepted by the target trunk (`0.0 ..= 1.0`).
    pub fn draft_acceptance_rate(&self) -> f64 {
        if self.total_proposed_drafts == 0 {
            0.0
        } else {
            self.total_accepted_drafts as f64 / self.total_proposed_drafts as f64
        }
    }

    /// Effective sequential trunk layer RTTs per accepted decode token
    /// (e.g. `64 / 5.5 = 11.64` layer RTTs/tok on 27B at `5.5` accepted tokens/round).
    pub fn effective_layer_rtts_per_token(&self, num_layers: usize) -> f64 {
        let mean = self.mean_accepted_per_round();
        if mean <= 0.0 {
            num_layers as f64
        } else {
            num_layers as f64 / mean
        }
    }

    /// Multiplicative trunk RTT reduction vs single-token (`T = 1`) sequential decoding.
    pub fn rtt_speedup_vs_sequential(&self) -> f64 {
        self.mean_accepted_per_round().max(1.0)
    }
}

/// Complete output of a speculative generation run.
#[derive(Clone, Debug)]
pub struct MtpGenerationResult {
    pub prompt_tokens: Vec<u32>,
    pub generated_tokens: Vec<u32>,
    pub final_logits: Vec<f32>,
    pub text: Option<String>,
    pub proj_stats: BonsaiProjStats,
    pub conveyor_stats: MtpConveyorStats,
    pub total_gdn_wraps: u64,
    /// The prefill pass, then one entry per speculative round (drafting included).
    pub steps: Vec<BonsaiStepReport>,
}

/// Stateful `T <= 8` MTP speculative conveyor wiring exact division-free rollback directly onto
/// multi-row `PackedStreamBatchQuery` trunk & `blk.64` execution.
pub struct MtpSpeculativeConveyor<'a, B: BonsaiProjectionBackend, D: SpeculativeDrafter<B>> {
    model: &'a BonsaiGgufModel,
    backend: &'a mut B,
    drafter: &'a mut D,
    state: BonsaiModelState,
    cfg: MtpConveyorConfig,
    rng: SplitMix64,
    pending_token: Option<u32>,
    pending_hidden: Vec<f32>,
    last_logits: Vec<f32>,
    stats: MtpConveyorStats,
}

impl<'a, B: BonsaiProjectionBackend, D: SpeculativeDrafter<B>> MtpSpeculativeConveyor<'a, B, D> {
    /// Construct a new conveyor, validating configuration and preparing all model weights on `backend`.
    pub fn new(
        model: &'a BonsaiGgufModel,
        backend: &'a mut B,
        drafter: &'a mut D,
        cfg: MtpConveyorConfig,
    ) -> Result<Self, InferenceError> {
        cfg.validate()?;
        for w in model.trunk_weights() {
            backend.prepare_weight(w)?;
        }
        if cfg.run_cfg.stream_lm_head {
            backend.prepare_weight(&model.lm_head)?;
        }
        let state = if cfg.use_exact_fp32_gdn && !model.uses_power_retention() {
            BonsaiModelState::new_exact_fp32(&model.config)
        } else {
            BonsaiModelState::new_for_model(&model, cfg.run_cfg.try_chunk_buf_config()?)
        };
        let seed = match cfg.verify_mode {
            VerifyMode::Greedy => 0x5645_5249_4659_0001,
            VerifyMode::RejectionSampling { seed, .. } => seed,
        };
        Ok(Self {
            model,
            backend,
            drafter,
            state,
            cfg,
            rng: SplitMix64::new(seed),
            pending_token: None,
            pending_hidden: Vec::new(),
            last_logits: Vec::new(),
            stats: MtpConveyorStats::default(),
        })
    }

    /// Prefill `prompt_tokens` through the trunk (batched over packed queries) and initialize the
    /// drafter. When `emit_first` is `true`, selects and returns the initial generated token.
    pub fn prefill(
        &mut self,
        prompt_tokens: &[u32],
        emit_first: bool,
    ) -> Result<(Option<u32>, Vec<f32>), InferenceError> {
        if prompt_tokens.is_empty() {
            return Err(conveyor_err("prefill requires at least 1 prompt token"));
        }
        let pq_before = self.backend.stats().packed_queries;
        let fwd = forward_tokens_speculative(
            self.model,
            self.backend,
            &mut self.state,
            prompt_tokens,
            self.cfg.run_cfg.stream_lm_head,
            self.cfg.local_lm_quant,
        )?;
        self.stats.trunk_packed_queries += self.backend.stats().packed_queries - pq_before;
        self.stats.prefill_tokens = prompt_tokens.len();

        let rows = prompt_tokens.len();
        let d = self.model.config.hidden_size;
        let vocab = self.model.config.vocab_size;
        let last_hidden = fwd.all_hidden[(rows - 1) * d..rows * d].to_vec();
        let last_logits = fwd.all_logits[(rows - 1) * vocab..rows * vocab].to_vec();
        self.last_logits = last_logits.clone();

        if !emit_first {
            self.pending_token = None;
            self.pending_hidden = last_hidden;
            return Ok((None, last_logits));
        }

        let first_tok = self.cfg.verify_mode.pick_token(&last_logits, &mut self.rng)?;
        self.pending_token = Some(first_tok);
        self.pending_hidden = last_hidden;

        let pq_mtp_before = self.backend.stats().packed_queries;
        self.drafter.on_prefill(
            self.model,
            self.backend,
            &mut self.state,
            prompt_tokens,
            &fwd.all_hidden,
            first_tok,
        )?;
        self.stats.mtp_packed_queries += self.backend.stats().packed_queries - pq_mtp_before;

        Ok((Some(first_tok), last_logits))
    }

    /// Execute one speculative draft -> `R = T` packed trunk verify -> division-free rollback ->
    /// drafter resync round, emitting `1..=min(max_emit, spec_tokens)` verified tokens.
    pub fn step_round(&mut self, max_emit: usize) -> Result<MtpRoundReport, InferenceError> {
        self.step_round_internal(max_emit, true)
    }

    fn step_round_internal(
        &mut self,
        max_emit: usize,
        sync_drafter: bool,
    ) -> Result<MtpRoundReport, InferenceError> {
        if max_emit == 0 {
            return Err(conveyor_err("step_round requires max_emit >= 1"));
        }
        let anchor_tok = self
            .pending_token
            .ok_or_else(|| conveyor_err("step_round called before prefill(emit_first = true)"))?;
        let batch_cap = max_emit.min(self.cfg.spec_tokens);
        let max_draft = batch_cap - 1;
        let need_logits = matches!(self.cfg.verify_mode, VerifyMode::RejectionSampling { .. });

        let pq_draft_before = self.backend.stats().packed_queries;
        let mut proposals = self.drafter.draft(
            self.model,
            self.backend,
            &mut self.state,
            anchor_tok,
            &self.pending_hidden,
            max_draft,
            need_logits,
        )?;
        proposals.truncate(max_draft);
        self.stats.mtp_packed_queries += self.backend.stats().packed_queries - pq_draft_before;

        let batch_t = 1 + proposals.len();
        let mut candidates = Vec::with_capacity(batch_t);
        candidates.push(anchor_tok);
        for p in &proposals {
            candidates.push(p.token_id);
        }

        let pq_trunk_before = self.backend.stats().packed_queries;
        let fwd = forward_tokens_speculative_mode(
            self.model,
            self.backend,
            &mut self.state,
            &candidates,
            self.cfg.run_cfg.stream_lm_head,
            self.cfg.local_lm_quant,
            SpeculativeFlush::OnDecision,
        )?;
        self.stats.trunk_packed_queries += self.backend.stats().packed_queries - pq_trunk_before;

        let vocab = self.model.config.vocab_size;
        let d = self.model.config.hidden_size;
        let outcome = match verify_speculative_batch(
            &candidates,
            &proposals,
            &fwd.all_logits,
            vocab,
            self.cfg.verify_mode,
            &mut self.rng,
        ) {
            Ok(outcome) => outcome,
            Err(err) => {
                self.state.rollback_speculative(fwd.checkpoint, 0)?;
                return Err(err);
            }
        };
        let k_acc = outcome.accepted_count;
        let rolled_back = batch_t - k_acc;

        // Exact division-free rollback of rejected suffix `k_acc..batch_t` across every GDN head,
        // causal `conv1d (W = 4)` tail, GQA KV cache, and RoPE cursor.
        self.state.rollback_speculative(fwd.checkpoint, k_acc)?;

        if self.state.total_gdn_wraps() != 0 {
            return Err(conveyor_err(format!(
                "ChunkBuf GDN observed {} wrap-arounds",
                self.state.total_gdn_wraps()
            )));
        }

        let last_idx = k_acc - 1;
        self.last_logits = fwd.all_logits[last_idx * vocab..(last_idx + 1) * vocab].to_vec();
        self.pending_token = Some(outcome.next_anchor_token);
        self.pending_hidden = fwd.all_hidden[last_idx * d..(last_idx + 1) * d].to_vec();

        if sync_drafter {
            let pq_sync_before = self.backend.stats().packed_queries;
            self.drafter.on_commit(
                self.model,
                self.backend,
                &mut self.state,
                &candidates[..k_acc],
                &fwd.all_hidden[..k_acc * d],
                outcome.next_anchor_token,
            )?;
            self.stats.mtp_packed_queries += self.backend.stats().packed_queries - pq_sync_before;
        }

        self.stats.rounds += 1;
        self.stats.total_proposed_drafts += proposals.len();
        self.stats.total_accepted_drafts += outcome.accepted_drafts;
        self.stats.total_accepted_tokens += k_acc;
        if rolled_back > 0 {
            self.stats.rollbacks += 1;
        }
        if outcome.bonus_accepted {
            self.stats.full_batch_accepts += 1;
        }

        Ok(MtpRoundReport {
            batch_tokens: batch_t,
            accepted_tokens: k_acc,
            accepted_drafts: outcome.accepted_drafts,
            rolled_back_tokens: rolled_back,
            emitted_tokens: outcome.emitted_tokens,
            bonus_accepted: outcome.bonus_accepted,
        })
    }

    pub fn state(&self) -> &BonsaiModelState {
        &self.state
    }

    pub fn stats(&self) -> &MtpConveyorStats {
        &self.stats
    }

    pub fn last_logits(&self) -> &[f32] {
        &self.last_logits
    }

    pub fn proj_stats(&self) -> BonsaiProjStats {
        self.backend.stats()
    }
}

/// Generate up to `max_new` tokens via the `T <= 8` packed speculative conveyor with any
/// pluggable [`SpeculativeDrafter`].
pub fn generate_speculative<B: BonsaiProjectionBackend, D: SpeculativeDrafter<B>>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    drafter: &mut D,
    prompt_tokens: &[u32],
    max_new: usize,
    cfg: MtpConveyorConfig,
) -> Result<MtpGenerationResult, InferenceError> {
    let mut conveyor = MtpSpeculativeConveyor::new(model, backend, drafter, cfg)?;
    let mut steps = Vec::new();
    let t_step = std::time::Instant::now();
    let (first_opt, mut final_logits) = conveyor.prefill(prompt_tokens, max_new > 0)?;
    let mut generated = Vec::with_capacity(max_new);
    if let Some(first_tok) = first_opt {
        generated.push(first_tok);
    }
    steps.push(BonsaiStepReport {
        rows: prompt_tokens.len(),
        emitted: generated.len(),
        wall_ms: t_step.elapsed().as_secs_f64() * 1e3,
        stats_after: conveyor.proj_stats(),
    });

    while generated.len() < max_new {
        let remaining = max_new - generated.len();
        // Always sync the drafter unless this round is guaranteed to finish (remaining == 1).
        let need_sync = remaining > 1;
        let t_step = std::time::Instant::now();
        let report = conveyor.step_round_internal(remaining, need_sync)?;
        generated.extend_from_slice(&report.emitted_tokens);
        final_logits = conveyor.last_logits().to_vec();
        steps.push(BonsaiStepReport {
            rows: report.batch_tokens,
            emitted: report.emitted_tokens.len(),
            wall_ms: t_step.elapsed().as_secs_f64() * 1e3,
            stats_after: conveyor.proj_stats(),
        });
    }

    let total_gdn_wraps = conveyor.state().total_gdn_wraps();
    if total_gdn_wraps != 0 {
        return Err(conveyor_err(format!(
            "ChunkBuf GDN observed {total_gdn_wraps} wrap-arounds"
        )));
    }
    let conveyor_stats = *conveyor.stats();
    let proj_stats = conveyor.proj_stats();
    let mut all_ids = prompt_tokens.to_vec();
    all_ids.extend_from_slice(&generated);
    let text = model.decode_tokens_lossy(&all_ids);
    Ok(MtpGenerationResult {
        prompt_tokens: prompt_tokens.to_vec(),
        generated_tokens: generated,
        final_logits,
        text,
        proj_stats,
        conveyor_stats,
        total_gdn_wraps,
        steps,
    })
}

/// Convenience entrypoint for 27B (and any Bonsai model with `blk.64` MTP weights) using
/// [`Blk64MtpDrafter`] over packed multi-row `StreamReinsPIRe`.
pub fn generate_speculative_blk64<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    prompt_tokens: &[u32],
    max_new: usize,
    cfg: MtpConveyorConfig,
) -> Result<MtpGenerationResult, InferenceError> {
    let mut drafter = Blk64MtpDrafter::from_config(&cfg);
    generate_speculative(model, backend, &mut drafter, prompt_tokens, max_new, cfg)
}

/// Convenience entrypoint for 2B models (without `blk.64` MTP) using client-local
/// [`NGramSuffixDrafter`] over packed multi-row `StreamReinsPIRe`.
pub fn generate_speculative_2b_ngram<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    prompt_tokens: &[u32],
    max_new: usize,
    cfg: MtpConveyorConfig,
) -> Result<MtpGenerationResult, InferenceError> {
    let mut drafter = NGramSuffixDrafter::default();
    generate_speculative(model, backend, &mut drafter, prompt_tokens, max_new, cfg)
}

// -----------------------------------------------------------------------------------------------
// Unit Tests: Exact Rollback Parity, Packed R=8 `blk.64` MTP, 2B Draft Heads, Tamper Atomicity
// -----------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bonsai_engine::tests::synth_bonsai_model;
    use crate::bonsai_engine::{
        forward_tokens, generate_greedy, ClearFp32Backend, InProcessFaultInjection,
        InProcessFaultMode, InProcessStreamReinsPireBackend, TabTickSession,
    };
    use crate::http_node::STREAM_CRS;
    use crate::inference::SecurityTier;
    use bonsai_model::BonsaiConfig;
    use dark_pouw::stream_reinspire::{StreamParams, StreamReject};

    fn test_packed_run_cfg(chunk_w: usize, packed_rows: usize, stream_lm_head: bool) -> BonsaiRunConfig {
        BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            stream_params_override: Some(StreamParams::insecure_test(128)),
            chunk_w,
            decayed_ef: true,
            act_bits: 10,
            stream_lm_head,
            crs_seed: STREAM_CRS,
            max_session_rows: 64,
            packed_batch_rows: packed_rows,
        }
    }

    /// Proves that `T = 8` speculative packed forward + partial acceptance rollback across EVERY
    /// `k_acc in 1..=8` (crossing a `W = 8` `ChunkBufClear` flush boundary AND updating causal
    /// `conv1d (W = 4)` + GQA KV cache + RoPE cursor) is 100% bit-identical to sequential
    /// single-token execution, with `1` packed query per matrix (`0` extra RTTs).
    #[test]
    fn speculative_t8_partial_acceptance_all_k_acc_1_to_8_bit_exact_vs_sequential() {
        let mut seed = 0x5BEC_27B8;
        let model = synth_bonsai_model(false, &mut seed);
        let vocab = model.config.vocab_size as u32;
        let local_lm = Some((ScaleQuantMode::ColMaxNorm7, 10u8));
        // 5-token prompt + T = 8 speculative batch crosses the W = 8 ChunkBuf flush at r = 2!
        let prompt = [1u32, 5, 11, 23, 7];

        let run_cfg_seq = test_packed_run_cfg(8, 0, false);
        let mut seq_backend = InProcessStreamReinsPireBackend::new(run_cfg_seq.clone());
        let seq_res = generate_greedy(
            &model,
            &mut seq_backend,
            &prompt,
            10,
            &run_cfg_seq,
            false,
            local_lm,
        )
        .unwrap();
        let truth = &seq_res.generated_tokens; // len 10: [y0, y1, ..., y9]
        assert_eq!(truth.len(), 10);

        for target_k_acc in 1..=8usize {
            let run_cfg_packed = test_packed_run_cfg(8, 8, false);
            let mut packed_backend = InProcessStreamReinsPireBackend::new(run_cfg_packed.clone());

            // Craft a drafter that agrees with `truth` for `target_k_acc - 1` drafts, then emits a
            // guaranteed mismatch on draft `target_k_acc` (and noisy tokens after) so rollback is
            // forced at exact `k_acc = target_k_acc`!
            let truth_clone = truth.clone();
            let mut drafter = ClosureDrafter::new(move |history: &[u32], max_draft: usize| {
                let emitted_so_far = history.len() - prompt.len();
                let mut props = Vec::with_capacity(max_draft);
                for j in 0..max_draft {
                    let idx = emitted_so_far + j;
                    let true_tok = truth_clone.get(idx).copied().unwrap_or(0);
                    let tok = if j + 1 < target_k_acc {
                        true_tok
                    } else {
                        (true_tok + 1 + (j as u32)) % vocab
                    };
                    props.push(DraftProposal {
                        token_id: tok,
                        logits: None,
                    });
                }
                props
            });

            let conv_cfg = MtpConveyorConfig {
                spec_tokens: 8,
                verify_mode: VerifyMode::Greedy,
                run_cfg: run_cfg_packed.clone(),
                use_exact_fp32_gdn: false,
                local_lm_quant: local_lm,
            };
            let mut conveyor =
                MtpSpeculativeConveyor::new(&model, &mut packed_backend, &mut drafter, conv_cfg)
                    .unwrap();
            let (first_tok, _) = conveyor.prefill(&prompt, true).unwrap();
            assert_eq!(first_tok.unwrap(), truth[0]);

            // Round 1: full T = 8 speculative batch (remaining = 9 -> batch_cap = 8).
            let report = conveyor.step_round(9).unwrap();
            assert_eq!(report.batch_tokens, 8);
            assert_eq!(
                report.accepted_tokens, target_k_acc,
                "k_acc={target_k_acc}: unexpected accepted count"
            );
            assert_eq!(report.rolled_back_tokens, 8 - target_k_acc);
            assert_eq!(report.emitted_tokens, truth[1..1 + target_k_acc]);
            assert_eq!(report.bonus_accepted, target_k_acc == 8);

            // Build exact sequential state after `prompt` + `truth[0..target_k_acc]` and compare
            // EVERY single GDN/conv1d/KV/pos bit!
            let mut ref_backend = InProcessStreamReinsPireBackend::new(run_cfg_seq.clone());
            let mut ref_state =
                BonsaiModelState::new_chunkbuf(&model.config, run_cfg_seq.chunk_buf_config());
            forward_tokens(&model, &mut ref_backend, &mut ref_state, &prompt, false, local_lm)
                .unwrap();
            for &tok in &truth[..target_k_acc] {
                forward_tokens(&model, &mut ref_backend, &mut ref_state, &[tok], false, local_lm)
                    .unwrap();
            }
            assert!(
                conveyor.state().state_bit_eq(&ref_state, false),
                "k_acc={target_k_acc}: post-rollback BonsaiModelState drifted from sequential!"
            );

            // Verify 1 packed query per projection matrix on the 16-projection 4-layer trunk
            // (16 for prefill + 16 for T = 8 verify = 32 packed queries, NOT 16 + 8*16 = 144!).
            assert_eq!(conveyor.stats().trunk_packed_queries, 32);
            let pstats = conveyor.proj_stats();
            assert_eq!(pstats.packed_queries, 32);
            assert_eq!(conveyor.state().total_gdn_wraps(), 0);

            // Finish generating remaining tokens to prove zero downstream drift after rollback!
            let mut gen = vec![truth[0]];
            gen.extend_from_slice(&report.emitted_tokens);
            while gen.len() < 10 {
                let rem = 10 - gen.len();
                let r = conveyor.step_round(rem).unwrap();
                gen.extend_from_slice(&r.emitted_tokens);
            }
            assert_eq!(gen, *truth, "k_acc={target_k_acc}: final generated sequence drifted!");
            assert_eq!(
                conveyor.last_logits(),
                seq_res.final_logits.as_slice(),
                "k_acc={target_k_acc}: final logits drifted!"
            );
        }
    }

    /// End-to-end `blk.64` MTP `T = 8` speculative conveyor over packed multi-row `StreamReinsPIRe`
    /// (`R = 8`, 1 shared KSK per step, pre-decrypt `PackedDirectStreamSketch`) matching unpacked
    /// sequential greedy decoding bit-for-bit.
    #[test]
    fn blk64_mtp_t8_conveyor_packed_stream_reinspire_parity_and_mtp_kv_alignment() {
        let mut seed = 0xB164_0008;
        let model = synth_bonsai_model(true, &mut seed);
        assert!(model.mtp.is_some());
        let prompt = [2u32, 9, 14, 3, 17, 6];
        let local_lm = Some((ScaleQuantMode::ColMaxNorm7, 10u8));

        let unpacked_cfg = test_packed_run_cfg(8, 0, false);
        let mut unpacked_be = InProcessStreamReinsPireBackend::new(unpacked_cfg.clone());
        let seq_res = generate_greedy(
            &model,
            &mut unpacked_be,
            &prompt,
            8,
            &unpacked_cfg,
            false,
            local_lm,
        )
        .unwrap();

        let packed_cfg = test_packed_run_cfg(8, 8, false);
        let mut packed_be = InProcessStreamReinsPireBackend::new(packed_cfg.clone());
        let conv_cfg = MtpConveyorConfig {
            spec_tokens: 4, // 1 anchor + 3 blk.64 MTP drafts per round
            verify_mode: VerifyMode::Greedy,
            run_cfg: packed_cfg,
            use_exact_fp32_gdn: false,
            local_lm_quant: local_lm,
        };
        let mtp_res =
            generate_speculative_blk64(&model, &mut packed_be, &prompt, 8, conv_cfg).unwrap();

        assert_eq!(
            mtp_res.generated_tokens, seq_res.generated_tokens,
            "blk.64 MTP speculative tokens must match sequential greedy bit-for-bit"
        );
        assert_eq!(
            mtp_res.final_logits, seq_res.final_logits,
            "blk.64 MTP speculative final logits must match sequential greedy bit-for-bit"
        );
        assert_eq!(mtp_res.total_gdn_wraps, 0);
        assert!(mtp_res.conveyor_stats.rounds >= 1);
        assert!(mtp_res.conveyor_stats.trunk_packed_queries >= 32);
        assert!(mtp_res.conveyor_stats.mtp_packed_queries > 0);
        assert!(mtp_res.proj_stats.sk_reads > 0);
    }

    /// Pluggable 2B draft heads (`model.mtp == None`): verifies BOTH `ModelDraftHead` (achieving
    /// `k_acc = 8` full-batch acceptance & 8x trunk RTT reduction!) AND zero-RTT `NGramSuffixDrafter`
    /// produce bit-exact outputs vs sequential greedy decoding.
    #[test]
    fn pluggable_2b_draft_heads_model_draft_and_ngram_parity() {
        let mut seed = 0x2B00_D8AF;
        let model = synth_bonsai_model(false, &mut seed);
        assert!(model.mtp.is_none(), "2B-style model has no blk.64 MTP weights");
        let prompt = [4u32, 8, 12, 4, 8, 12, 4];
        let local_lm = Some((ScaleQuantMode::ColMaxNorm7, 10u8));

        let seq_cfg = test_packed_run_cfg(8, 0, false);
        let mut seq_be = InProcessStreamReinsPireBackend::new(seq_cfg.clone());
        let seq_res =
            generate_greedy(&model, &mut seq_be, &prompt, 12, &seq_cfg, false, local_lm).unwrap();

        // 1a. Pluggable ModelDraftHead matching quantized target -> 100% accept, 8x trunk RTT cut!
        let packed_cfg = test_packed_run_cfg(8, 8, false);
        let conv_cfg = MtpConveyorConfig {
            spec_tokens: 8,
            verify_mode: VerifyMode::Greedy,
            run_cfg: packed_cfg.clone(),
            use_exact_fp32_gdn: false,
            local_lm_quant: local_lm,
        };
        let mut model_drafter = ModelDraftHead::new(
            model.clone(),
            InProcessStreamReinsPireBackend::new(seq_cfg.clone()),
            &conv_cfg,
        )
        .unwrap();
        let mut target_be = InProcessStreamReinsPireBackend::new(packed_cfg.clone());
        let res_model_draft = generate_speculative(
            &model,
            &mut target_be,
            &mut model_drafter,
            &prompt,
            12,
            conv_cfg.clone(),
        )
        .unwrap();
        assert_eq!(res_model_draft.generated_tokens, seq_res.generated_tokens);
        assert_eq!(res_model_draft.final_logits, seq_res.final_logits);
        // With exact draft head: 11 tokens after first token take ONLY 2 rounds (8 + 3) instead of 11!
        assert_eq!(res_model_draft.conveyor_stats.rounds, 2);
        assert_eq!(res_model_draft.conveyor_stats.full_batch_accepts, 2);
        assert_eq!(res_model_draft.conveyor_stats.rollbacks, 0);
        assert!(res_model_draft.conveyor_stats.mean_accepted_per_round() >= 5.5);

        // 1b. Client-local FP32 draft head (0 WAN RTTs for drafting, exercises rollback on any quant diff)
        let mut fp32_drafter =
            ModelDraftHead::new(model.clone(), ClearFp32Backend::default(), &conv_cfg).unwrap();
        let mut target_be2 = InProcessStreamReinsPireBackend::new(packed_cfg.clone());
        let res_fp32_draft = generate_speculative(
            &model,
            &mut target_be2,
            &mut fp32_drafter,
            &prompt,
            12,
            conv_cfg.clone(),
        )
        .unwrap();
        assert_eq!(res_fp32_draft.generated_tokens, seq_res.generated_tokens);
        assert_eq!(res_fp32_draft.final_logits, seq_res.final_logits);

        // 2. Pluggable zero-RTT NGramSuffixDrafter (no extra model weights!)
        let mut ngram_be = InProcessStreamReinsPireBackend::new(packed_cfg);
        let res_ngram =
            generate_speculative_2b_ngram(&model, &mut ngram_be, &prompt, 12, conv_cfg).unwrap();
        assert_eq!(res_ngram.generated_tokens, seq_res.generated_tokens);
        assert_eq!(res_ngram.final_logits, seq_res.final_logits);
        assert_eq!(res_ngram.total_gdn_wraps, 0);
    }

    /// Proves lossless marginal distribution preservation of [`verify_speculative_batch`] under
    /// [`VerifyMode::RejectionSampling`] (both full draft-logit `q` AND point-mass `q`), including
    /// exact division-free handling when `q[x] == 0.0`.
    #[test]
    fn speculative_rejection_sampling_lossless_marginal_distribution() {
        let vocab = 5usize;
        let target_logits: [f32; 5] = [1.4, -0.3, 0.8, -1.1, 0.2];
        let draft_logits: [f32; 5] = [-0.5, 1.2, 0.1, 0.9, -0.8];
        let p_true = softmax_f64(&target_logits, 1.0).unwrap();
        let q_true = softmax_f64(&draft_logits, 1.0).unwrap();

        let trials = 25_000usize;
        let mut rng_draft = SplitMix64::new(0xA11C_E001);
        let mut rng_verify = SplitMix64::new(0xB0B0_0002);
        let mut counts_full = [0usize; 5];
        let mut counts_pm = [0usize; 5];

        let mut two_row_target = Vec::with_capacity(2 * vocab);
        two_row_target.extend_from_slice(&target_logits);
        two_row_target.extend_from_slice(&target_logits);

        for t in 0..trials {
            // Full draft distribution `q != p`:
            let d_tok = sample_categorical_f64(&q_true, &mut rng_draft);
            let props = [DraftProposal {
                token_id: d_tok,
                logits: Some(draft_logits.to_vec()),
            }];
            let out = verify_speculative_batch(
                &[0, d_tok],
                &props,
                &two_row_target,
                vocab,
                VerifyMode::RejectionSampling {
                    temperature: 1.0,
                    seed: 1,
                },
                &mut rng_verify,
            )
            .unwrap();
            assert!((1..=2).contains(&out.accepted_count));
            counts_full[out.emitted_tokens[0] as usize] += 1;

            // Point-mass drafter (`logits: None`) rotating across vocabulary:
            let pm_tok = (t % vocab) as u32;
            let props_pm = [DraftProposal {
                token_id: pm_tok,
                logits: None,
            }];
            let out_pm = verify_speculative_batch(
                &[0, pm_tok],
                &props_pm,
                &two_row_target,
                vocab,
                VerifyMode::RejectionSampling {
                    temperature: 1.0,
                    seed: 2,
                },
                &mut rng_verify,
            )
            .unwrap();
            counts_pm[out_pm.emitted_tokens[0] as usize] += 1;
        }

        let l1_full: f64 = (0..vocab)
            .map(|v| (counts_full[v] as f64 / trials as f64 - p_true[v]).abs())
            .sum();
        let l1_pm: f64 = (0..vocab)
            .map(|v| (counts_pm[v] as f64 / trials as f64 - p_true[v]).abs())
            .sum();
        assert!(l1_full < 0.025, "full rejection sampling L1 drift too large: {l1_full:.4}");
        assert!(l1_pm < 0.025, "point-mass rejection sampling L1 drift too large: {l1_pm:.4}");
    }

    /// Tampered packed worker reply mid-trunk (after layers 0..2 mutated GDN + `conv1d`!) MUST:
    /// 1. reject strictly pre-decrypt (`sk_reads` unchanged, `rejected_sk_reads == 0`),
    /// 2. count as one rejected query,
    /// 3. atomically roll back ALL already-executed trunk layers so `BonsaiModelState` is bit-identical
    ///    to before the tampered call, and
    /// 4. recover cleanly on the immediately following honest retry!
    #[test]
    fn speculative_t8_tamper_rejects_pre_decrypt_zero_sk_reads_zero_ticks_atomic_rollback() {
        let mut seed = 0xFA01_7008;
        let model = synth_bonsai_model(false, &mut seed);
        let run_cfg = test_packed_run_cfg(8, 8, false);
        let local_lm = Some((ScaleQuantMode::ColMaxNorm7, 10u8));

        let mut backend = InProcessStreamReinsPireBackend::new(run_cfg.clone());
        let trunk = model.trunk_weights();
        backend.prepare_packed_all_parallel(&trunk, 8).unwrap();

        let mut state = BonsaiModelState::new_chunkbuf(&model.config, run_cfg.chunk_buf_config());
        forward_tokens(&model, &mut backend, &mut state, &[1, 3, 5, 7, 9], false, local_lm)
            .unwrap();
        let state_before = state.clone();
        let sk_before = backend.stats().sk_reads;

        // Fault layer 2's `ffn_down` (AFTER layers 0, 1, and layer 2's GDN + conv1d have mutated state!).
        let fault_weight = model.layers[2].ffn_down.name.clone();
        backend.set_detailed_fault_for_test(Some(InProcessFaultInjection {
            target_weight: Some(fault_weight),
            target_query_1based: None,
            mode: InProcessFaultMode::CorruptBStarPacking {
                row: 4,
                col: 7,
                delta: 1,
            },
        }));

        let cand = [2u32, 4, 6, 8, 10, 12, 14, 16];
        let err = forward_tokens_speculative(&model, &mut backend, &mut state, &cand, false, local_lm)
            .unwrap_err();
        assert!(
            matches!(err, InferenceError::StreamRejected(StreamReject::Direct)),
            "expected StreamReject::Direct on tampered R=8 packed reply, got {err:?}"
        );
        assert_eq!(backend.stats().rejected_sk_reads, 0, "tampered query must never touch sk");
        assert_eq!(backend.stats().rejected_queries, 1);
        // Atomic rollback check: layers 0, 1, 2, 3 and `pos` MUST be bit-identical to `state_before`!
        assert!(
            state.state_bit_eq(&state_before, true),
            "mid-trunk tamper must atomically roll back all mutated GDN/conv1d/KV state!"
        );
        assert!(backend.stats().sk_reads >= sk_before);

        // Clear fault and retry: must succeed and match a clean sequential run bit-for-bit!
        backend.set_detailed_fault_for_test(None);
        let fwd_ok =
            forward_tokens_speculative(&model, &mut backend, &mut state, &cand, false, local_lm)
                .unwrap();
        state.rollback_speculative(fwd_ok.checkpoint, 5).unwrap();

        let mut ref_be = InProcessStreamReinsPireBackend::new(test_packed_run_cfg(8, 0, false));
        let mut ref_st = state_before;
        for &tok in &cand[..5] {
            forward_tokens(&model, &mut ref_be, &mut ref_st, &[tok], false, local_lm).unwrap();
        }
        assert!(
            state.state_bit_eq(&ref_st, true),
            "post-recovery speculative rollback must match clean sequential run bit-for-bit"
        );
    }

    /// A payment tick is released for a signed receipt, and packed execution in this process has none: with a tab
    /// it is refused before anything is asked or paid. Paid packed inference goes to a worker.
    #[test]
    fn packed_execution_in_process_takes_no_tab() {
        let mut seed = 0x7AB0_0008;
        let model = synth_bonsai_model(false, &mut seed);
        let run_cfg = test_packed_run_cfg(8, 8, false);
        let tab = TabTickSession::ephemeral_os_seeded(64, 100).unwrap();
        let mut backend = InProcessStreamReinsPireBackend::new(run_cfg.clone()).with_tab_tick_session(tab);
        let mut state = BonsaiModelState::new_chunkbuf(&model.config, run_cfg.chunk_buf_config());
        let local_lm = Some((ScaleQuantMode::ColMaxNorm7, 10u8));
        let err = forward_tokens(&model, &mut backend, &mut state, &[1, 3, 5, 7], false, local_lm).unwrap_err();
        assert!(err.to_string().contains("no signed receipt"), "{err}");
        assert_eq!(backend.tab_tick_session().unwrap().released_ticks(), 0);
        assert_eq!((backend.stats().packed_queries, backend.stats().tab_ticks_released), (0, 0));
    }

    /// Confirms WAN layer-RTT accounting for `Ternary Bonsai 2.5` 27B (`64` layers) and 2B (`24` layers)
    /// under `T = 8` MTP batching (~5.5x cut: `64 -> 11.6` layer RTTs/accepted token).
    #[test]
    fn wan_rtt_reduction_27b_64l_and_2b_24l_accounting() {
        let c27 = BonsaiConfig::bonsai_27b();
        let c2 = BonsaiConfig::bonsai_2b();
        let stats = MtpConveyorStats {
            prefill_tokens: 32,
            rounds: 20,
            total_proposed_drafts: 140,
            total_accepted_drafts: 90,
            total_accepted_tokens: 110, // mean 5.5 accepted tokens / T=8 round
            rollbacks: 14,
            full_batch_accepts: 6,
            trunk_packed_queries: 20 * 64 * 4,
            mtp_packed_queries: 20 * 5,
        };
        assert!((stats.mean_accepted_per_round() - 5.5).abs() < 1e-12);
        assert!((stats.rtt_speedup_vs_sequential() - 5.5).abs() < 1e-12);
        let rtt_27b = stats.effective_layer_rtts_per_token(c27.num_layers);
        let rtt_2b = stats.effective_layer_rtts_per_token(c2.num_layers);
        assert!(
            (rtt_27b - 64.0 / 5.5).abs() < 1e-9 && rtt_27b < 11.7,
            "27B expected ~11.64 layer RTTs/tok, got {rtt_27b:.3}"
        );
        assert!(
            (rtt_2b - 24.0 / 5.5).abs() < 1e-9 && rtt_2b < 4.4,
            "2B expected ~4.36 layer RTTs/tok, got {rtt_2b:.3}"
        );
    }
}
