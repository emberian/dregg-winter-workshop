// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end confidential Ternary Bonsai 2.5 (`2B` & `27B` + `blk.64` MTP) engine for
//! `dreggference-node`.
//!
//! Wires `dreggference-node` directly onto `bonsai-model` (`BonsaiConfig`, `ChunkBufClear`
//! reciprocal-free `W = 32` GDN, `signed_fwht_f32`, `StreamReinsPIReBackend`) and
//! `dark-pouw::stream_reinspire`:
//!
//! - **In-process confidential `StreamReinsPIRe`** ([`InProcessStreamReinsPireBackend`]): runs real
//!   `StreamServerLayer` (with wavefront `prestage_mask` + `apply_prestaged_scan`), `StreamSession`,
//!   and pre-decrypt `DirectStreamSketch` verification (`sk_reads == 0` on tamper) over per-column
//!   max-normalized `ColMaxNorm7` `IntWeight`s and exact per-token symmetric `absmax` activations
//!   (`B_act = 10` or `8`, zero sigma-clamping) with exact balanced-radix limb splitting.
//! - **TCP `llama-dark-pouw-worker` execution** ([`TcpDarkPouwWorkerBackend`]): speaks the exact
//!   `DPW1` binary TCP protocol (`MSG_HELLO`, `MSG_REGISTER`, `MSG_SESSION`,
//!   `MSG_STREAM_QUERY_AUTH`, `MSG_STREAM_QUERY`, `MSG_OPEN_Y_COL`, `MSG_RECEIPT_INFO`) with
//!   strict Ed448 `WorkerReceipt` (`315 B`) + `WorkerQueryAuth` (`291 B`) / `WorkerStreamReceipt`
//!   (`371 B`) verification AND pre-decrypt `DirectStreamSketch` verification.
//! - **Sovereign client nonlinearities (`DPW_NONLIN = 0`)**: client executes RMSNorm (with
//!   `eps_scaled = HD * eps` in `ssm_norm` after unit-norm `ChunkBuf` GDN), causal depthwise
//!   `conv1d + SiLU`, `ChunkBuf(W = 32)` GDN recurrence with Decayed Error Feedback, partial NeoX
//!   RoPE + GQA KV cache, SwiGLU MLP activations, and `blk.64` MTP fusion/drafting.
//! - **3PC `bonsai-model` `ProjectionBackend` bridge** ([`Node3pcStreamReinsPireExecutor`]):
//!   implements `bonsai_model::StreamReinsPIReExecutor` so 3-custodian `ZmExt2` sessions can
//!   outsource linear projections over `StreamReinsPIRe` with checked `ZmExt2 <-> mod q` MAC2.

pub mod compact_epoch;
pub mod meter;
pub mod probe;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::File;
use std::io::{BufReader, Read, Write};
use std::net::{Shutdown, TcpStream};
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use bonsai_model::algebraic::{spow2_f64, PowerRetentionChunkState};
use bonsai_model::hadamard::{signed_fwht_f32, GROUP};
use bonsai_model::{
    AlgebraicProfile, BonsaiConfig, ChunkBufClear, ChunkBufConfig, ChunkBufSpecTrace, FfnMode,
    MixerMode, NormMode, ProjDescriptor, ProjR, StreamReinsPIReExecutor, M31,
};
use dark_3pc_core::mpc::ring::linear::Codes;
use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{
    default_packed_block_cols, ksk_upload_dispute58_root, pack_bits, packed_h_matrix_roots_ntt,
    reject_subring_secret, unpack_bits, BsgsPrestagedMasks, BsgsPublicMask, BsgsSubringBatchQuery,
    BsgsSubringConfig, BsgsSubringKskUpload, BsgsSubringLayerParams, BsgsSubringResponse,
    BsgsSubringServerLayer, BsgsSubringSession, BsgsSubringSketch, DirectStreamSketch, KskUpload,
    PackedDirectStreamSketch, PackedPrestagedMask, PackedStreamLayerParams,
    PackedStreamServerLayer, PrestagedMask, StreamLayerParams, StreamMaskPublic, StreamParams,
    StreamQuery, StreamReject, StreamResponse, StreamServerLayer, StreamSession, WorkerReceipt,
    BSGS_SKETCH_TAU, WORKER_MANIFEST_DOMAIN, WORKER_RECEIPT_WIRE_BYTES, Q_STREAM,
};
#[cfg(test)]
use dark_pouw::stream_reinspire::PackedStreamResponse;
use dark_pouw::xof::{ds, Digest, SeedSource, Ts};
use dregg_id::ed448::{
    Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, PUBLIC_KEY_LEN as ED448_PUBLIC_KEY_LEN,
};
use dreggference_wire::col_dispute::dispute58::host::build_w_mat_tree_from_ptq1_tiles;
use dreggference_wire::col_dispute::dispute58::{
    encode_packed_m_rows, CaseASubringShift, CaseKind, ScaleMode,
};
use dreggference_wire::pool5_payword::{
    Pool5PayWordChannelTerms, ShieldedPayWordPayer, ShieldedPayWordVerifier,
};
use dreggference_wire::tab_voucher::{
    CheckpointedTabPayer, Digest32 as TabDigest32, TabTickFrame, TabTickVerifier, TabTickVoucher,
    DEFAULT_MAX_STEP_TICKS,
};
use ed25519_dalek::{
    Signature as Ed25519Signature, Signer as _, SigningKey,
    VerifyingKey as Ed25519VerifyingKey,
};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest as Sha2Digest, Sha256};
use solana_address::Address;

use bonsai_model::fast_lm_head::{
    apply_gguf_col_quant_argmax_fast, apply_gguf_col_quant_rows_fast,
    apply_gguf_col_quant_topk_fast, apply_gguf_fp32_argmax_fast, apply_gguf_fp32_rows_fast,
    apply_gguf_fp32_topk_fast, argmax_f32_fast, f16_to_f32_fast, topk_f32_fast, GgufWeightQuant,
    GgufWeightView,
};
use crate::binwire::{PayTabTickBinResp, QueryPackedCompactBinReq, SessionBind};
use crate::channel::hex_decode_fixed;
use crate::gguf_import::{
    quantize_activations_absmax, quantize_ptq1_columns, quantize_q4_0_columns,
    recombine_balanced_radix_i128, split_balanced_radix_i8, transcode_tensor, GgufHeader,
    PrismHadamardMeta, QuantizedActivations, ScaleQuantMode, GGML_TYPE_PTQ1_0, GGML_TYPE_Q4_0,
};
#[cfg(test)]
use crate::gguf_import::{Q4_0_BLOCK_BYTES, Q4_0_BLOCK_ELEMS};
use crate::http_node::{qauth_key_bind_message, HttpWorkerClient, STREAM_CRS};
use crate::inference::{InferenceError, Ptq1MatrixWorker, SecurityTier};
use crate::stream_dispute::{
    packed_row_open_statement, produce_signed_stream_receipt, Dispute58CourtOutcome,
    Ed448StreamReceiptExpectation, PackedModelCommitments, PendingDispute58Evidence,
    PendingPackedDispute58Evidence, SignedStreamQueryAuth, SignedStreamReceipt,
    StreamDisputeChallenger, StreamModelCommitments, StreamReceiptExpectation, StreamWorkerDefense,
    WorkerCourtStrategy,
};
use crate::row_bucket::{pad_rows_repeat_last, pad_speculative_rows_to_bucket, RowBucket};
use crate::slot_clock::SlotClock;
use crate::verified_receipt::{
    ReceiptExpectation as VerifiedReceiptExpectation, SketchVerifiedOutput, VerifiedReceipt,
};
use crate::stream_failover::{
    AttemptOutcome, ClientSigningKey, FailoverConfig, FailoverStats, GrieflessStreamWorkerPool,
    JudgementRecord, L1Ed25519Auth, PendingSlashOutbox, QuarantineReason, SketchSupply,
    StreamAuthScheme, StreamWorker, WorkerEd448Auth, WorkerReply, WorkerStatus,
};
use crate::worker_ed448::{
    WorkerQueryAuth, WorkerStreamReceipt, WORKER_QAUTH_WIRE_BYTES, WORKER_STREAM_RECEIPT_WIRE_BYTES,
};
pub use crate::verifiable_math::{
    absorb_stapled_bundle_header, absorb_stapled_layer_link, compute_stapled_model_commitment,
    audit_stapled_bundle_with_weights, derive_logits_from_final_projection,
    quantize_logits_to_vrf_probs, sample_verifiable_token, stapled_prompt_digest_for_tokens,
    stapled_vrf_binding_digest, verify_stapled_spot_check, Bf16, ProveMode, StapledBundleError,
    StapledExpectations, StapledInferenceBundle, StapledLayerLink, StapledProjectionRecord,
    StapledStepChain, StapledVerdict, TransitionRegime, ZivAccumMode,
    ZivBf16MatmulOutput, ZivBf16RowOpening, ZivFreivaldsRoundingCert, STAPLED_BUNDLE_DOMAIN,
    STAPLED_BUNDLE_MAGIC, STAPLED_BUNDLE_VERSION,
};

/// Dynamic bit-width of `Q_STREAM` (`54` or `58` depending on active modulus).
#[inline]
pub fn stream_q_bits() -> u32 {
    64 - Q_STREAM.leading_zeros()
}

/// Fast canonical residue `v mod Q_STREAM` in `[0, Q_STREAM)` for centered `i64` wire coordinates
/// (avoids software 128-bit division on the hot `[-Q_STREAM, Q_STREAM)` path).
#[inline]
fn res_q_stream_i64(v: i64) -> u64 {
    let q = Q_STREAM as i64;
    if v >= 0 && v < q {
        v as u64
    } else if v >= -q && v < 0 {
        (v + q) as u64
    } else {
        v.rem_euclid(q) as u64
    }
}

/// Static `+1` sign vector for zero-allocation inverse/unsigned FWHT rotations up to width 16384.
static ONES_SIGN_BUF: [i8; 16384] = [1i8; 16384];

/// Center residue `v in [0, Q_STREAM)` into `[-Q_STREAM/2, Q_STREAM/2]`.
#[cfg(test)]
#[inline]
fn center_q_stream(v: u64) -> i64 {
    if v > Q_STREAM / 2 {
        v as i64 - Q_STREAM as i64
    } else {
        v as i64
    }
}

fn engine_err(msg: impl Into<String>) -> InferenceError {
    InferenceError::Gguf(msg.into())
}

// -----------------------------------------------------------------------------------------------
// Configuration & Telemetry
// -----------------------------------------------------------------------------------------------

/// Whole-token reproduction mode. The integer `ChunkBuf` recurrence, the portable transcendental
/// definitions of [`crate::verifiable_math`], the canonical argmax of [`argmax_f32`] (NaNs never
/// win; among IEEE-equal logits the lowest token index wins), and a streamed or
/// integer-quantized LM head are one versioned computation. `f32` SIMD/FMA LM heads and
/// `ExactFp32` GDN state are refused, and so is any RoPE angle outside
/// [`crate::verifiable_math::sin_cos`]'s exact reduction domain.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum VerifiableTokenMode {
    /// Deterministic whole-token execution with the `ChunkBufClear` integer GDN state.
    #[default]
    ChunkBuf,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum TokenMathMode {
    #[default]
    Platform,
    Portable,
    /// A candidate reference computation ([`probe`]): platform arithmetic with its tensors and
    /// nonlinearities moved to the candidate's formats.
    Probe(probe::Policy),
}

impl TokenMathMode {
    /// Move a projection input to the candidate's format; nothing outside a probe.
    fn act(self, xs: &mut [f32]) {
        if let Self::Probe(p) = self {
            p.act(xs);
        }
    }

    /// Move the residual stream to the candidate's format; nothing outside a probe.
    fn resid(self, xs: &mut [f32]) {
        if let Self::Probe(p) = self {
            p.resid(xs);
        }
    }
}

impl VerifiableTokenMode {
    fn validate_lm_head(
        self,
        stream_lm_head: bool,
        local_lm_quant: Option<(ScaleQuantMode, u8)>,
        use_exact_fp32_gdn: bool,
    ) -> Result<(), InferenceError> {
        match self {
            Self::ChunkBuf => {
                if use_exact_fp32_gdn {
                    return Err(engine_err("VerifiableTokenMode::ChunkBuf forbids ExactFp32 GDN state"));
                }
                if !stream_lm_head && local_lm_quant.is_none() {
                    return Err(engine_err(
                        "VerifiableTokenMode::ChunkBuf requires a streamed or integer-quantized LM head; the parallel f32 FMA LM head is not reproducible",
                    ));
                }
                Ok(())
            }
        }
    }
}

/// Domain separator for chained whole-token verifiable pass transcripts (`DRGVTOK2`).
pub const VERIFIABLE_TOKEN_DOMAIN_V2: &[u8; 8] = b"DRGVTOK2";

/// Compute the chained `DRGVTOK2` pass digest over the exact fixed-width preimage:
/// `BLAKE3("DRGVTOK2" || prev_pass_digest || model_plan_digest || pos_le64 || input_token_le32
///         || activation_digest || logit_digest || selected_token_le32)`.
pub fn compute_verifiable_pass_digest(
    prev_pass_digest: &[u8; 32],
    model_plan_digest: &[u8; 32],
    pos: u64,
    input_token: u32,
    activation_digest: &[u8; 32],
    logit_digest: &[u8; 32],
    selected_token: u32,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(VERIFIABLE_TOKEN_DOMAIN_V2);
    h.update(prev_pass_digest);
    h.update(model_plan_digest);
    h.update(&pos.to_le_bytes());
    h.update(&input_token.to_le_bytes());
    h.update(activation_digest);
    h.update(logit_digest);
    h.update(&selected_token.to_le_bytes());
    h.finalize().into()
}

/// Chained `DRGVTOK2` commitment linking one forward pass's model plan, position, input token,
/// activation surface, logit surface, and deterministically selected output token to the prior pass.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiableTokenProof {
    pub prev_pass_digest: [u8; 32],
    pub model_plan_digest: [u8; 32],
    pub pos: u64,
    pub input_token: u32,
    pub token_id: u32,
    pub activation_digest: [u8; 32],
    pub logit_digest: [u8; 32],
    pub pass_digest: [u8; 32],
}

impl VerifiableTokenProof {
    /// Construct a chained `DRGVTOK2` proof record and compute its canonical [`Self::pass_digest`].
    pub fn new(
        prev_pass_digest: [u8; 32],
        model_plan_digest: [u8; 32],
        pos: u64,
        input_token: u32,
        activation_digest: [u8; 32],
        logit_digest: [u8; 32],
        selected_token: u32,
    ) -> Self {
        let pass_digest = compute_verifiable_pass_digest(
            &prev_pass_digest,
            &model_plan_digest,
            pos,
            input_token,
            &activation_digest,
            &logit_digest,
            selected_token,
        );
        Self {
            prev_pass_digest,
            model_plan_digest,
            pos,
            input_token,
            token_id: selected_token,
            activation_digest,
            logit_digest,
            pass_digest,
        }
    }

    /// Recompute the expected `DRGVTOK2` pass digest from this record's committed fields.
    pub fn recompute_pass_digest(&self) -> [u8; 32] {
        compute_verifiable_pass_digest(
            &self.prev_pass_digest,
            &self.model_plan_digest,
            self.pos,
            self.input_token,
            &self.activation_digest,
            &self.logit_digest,
            self.token_id,
        )
    }

    /// Check that [`Self::pass_digest`] matches [`Self::recompute_pass_digest`].
    pub fn verify_digest(&self) -> bool {
        self.pass_digest == self.recompute_pass_digest()
    }
}

/// Complete hash-chained `DRGVTOK2` transcript across a verifiable generation session.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiablePassTranscript {
    pub model_plan_digest: [u8; 32],
    /// Optional 32-byte VRF / deterministic sampling seed (`None` when `temperature_q16 == 0`).
    pub sampling_seed: Option<[u8; 32]>,
    /// Fixed-point Q16.16 sampling temperature (`0` = deterministic greedy argmax).
    pub temperature_q16: u32,
    /// Ordered per-pass proofs chained via `prev_pass_digest -> pass_digest`.
    pub passes: Vec<VerifiableTokenProof>,
    /// Final tip digest of the chain (`[0u8; 32]` when `passes` is empty).
    pub final_pass_digest: [u8; 32],
}

impl VerifiablePassTranscript {
    /// Start a fresh genesis `DRGVTOK2` transcript bound to `model_plan_digest`.
    pub fn new(
        model_plan_digest: [u8; 32],
        sampling_seed: Option<[u8; 32]>,
        temperature_q16: u32,
    ) -> Self {
        Self {
            model_plan_digest,
            sampling_seed,
            temperature_q16,
            passes: Vec::new(),
            final_pass_digest: [0u8; 32],
        }
    }

    /// Current head digest of the chain (`[0u8; 32]` before the first pass).
    #[inline]
    pub fn head_digest(&self) -> [u8; 32] {
        self.final_pass_digest
    }

    /// Append one verifiable pass onto the `DRGVTOK2` chain and advance [`Self::final_pass_digest`].
    pub fn push_pass(
        &mut self,
        pos: u64,
        input_token: u32,
        activation_digest: [u8; 32],
        logit_digest: [u8; 32],
        selected_token: u32,
    ) -> &VerifiableTokenProof {
        let proof = VerifiableTokenProof::new(
            self.final_pass_digest,
            self.model_plan_digest,
            pos,
            input_token,
            activation_digest,
            logit_digest,
            selected_token,
        );
        self.final_pass_digest = proof.pass_digest;
        self.passes.push(proof);
        self.passes.last().expect("just pushed pass")
    }

    /// Check every seeded draw against independently reproduced logit rows.
    /// The DRGVTOK2 chain binds the selected tokens. The returned commitment
    /// additionally binds the sampling policy even when different seeds pick
    /// the same tokens. This does not establish model execution on its own.
    pub fn verify_sampling(
        &self,
        seed: Option<[u8; 32]>,
        temperature_q16: u32,
        logits: &[&[f32]],
    ) -> Result<[u8; 32], InferenceError> {
        if seed.is_some() != (temperature_q16 != 0)
            || self.sampling_seed != seed
            || self.temperature_q16 != temperature_q16
            || self.passes.len() != logits.len()
        {
            return Err(engine_err("sampling policy or row count mismatch"));
        }
        let tip = self.verify()?;
        let seed = seed.unwrap_or_default();
        for (index, (pass, row)) in self.passes.iter().zip(logits).enumerate() {
            if row.is_empty()
                || verifiable_logit_digest(row) != pass.logit_digest
                || sample_verifiable_token(row, &seed, index as u64, temperature_q16) != pass.token_id
            {
                return Err(engine_err(format!("sampling mismatch at draw {index}")));
            }
        }
        let mut h = blake3::Hasher::new_derive_key("dreggference/verifiable-token/sampling/v1");
        h.update(&self.model_plan_digest);
        h.update(&temperature_q16.to_le_bytes());
        h.update(&seed);
        h.update(&(logits.len() as u64).to_le_bytes());
        h.update(&tip);
        Ok(h.finalize().into())
    }

    /// Verify every hash link, model-plan binding, monotonic position progression, autoregressive
    /// token linkage (`passes[i].input_token == passes[i - 1].token_id`), and tip digest.
    pub fn verify(&self) -> Result<[u8; 32], InferenceError> {
        let mut expected_prev = [0u8; 32];
        let mut prev_pos: Option<u64> = None;
        let mut prev_selected: Option<u32> = None;
        for (idx, pass) in self.passes.iter().enumerate() {
            if pass.prev_pass_digest != expected_prev {
                return Err(engine_err(format!(
                    "DRGVTOK2 transcript pass {idx}: prev_pass_digest chain break"
                )));
            }
            if pass.model_plan_digest != self.model_plan_digest {
                return Err(engine_err(format!(
                    "DRGVTOK2 transcript pass {idx}: model_plan_digest mismatch"
                )));
            }
            if let Some(pp) = prev_pos {
                if pass.pos <= pp {
                    return Err(engine_err(format!(
                        "DRGVTOK2 transcript pass {idx}: non-monotonic pos {} <= {pp}",
                        pass.pos
                    )));
                }
            }
            if let Some(ps) = prev_selected {
                if pass.input_token != ps {
                    return Err(engine_err(format!(
                        "DRGVTOK2 transcript pass {idx}: input_token {} != prev selected token {ps}",
                        pass.input_token
                    )));
                }
            }
            let recomputed = pass.recompute_pass_digest();
            if pass.pass_digest != recomputed {
                return Err(engine_err(format!(
                    "DRGVTOK2 transcript pass {idx}: pass_digest mismatch"
                )));
            }
            expected_prev = pass.pass_digest;
            prev_pos = Some(pass.pos);
            prev_selected = Some(pass.token_id);
        }
        if self.final_pass_digest != expected_prev {
            return Err(engine_err(
                "DRGVTOK2 transcript final_pass_digest does not match last pass",
            ));
        }
        Ok(self.final_pass_digest)
    }
}

/// Verifiable generation plus its chained `DRGVTOK2` pass transcript and per-token proof records.
#[derive(Clone, Debug)]
pub struct VerifiableGenerationResult {
    pub generation: BonsaiGenerationResult,
    pub token_proofs: Vec<VerifiableTokenProof>,
    pub transcript: VerifiablePassTranscript,
}

fn verifiable_logit_digest(logits: &[f32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key("dreggference/verifiable-token/logits/v1");
    hash_f32_row(&mut h, logits);
    h.finalize().into()
}

fn hash_f32_row(hasher: &mut blake3::Hasher, values: &[f32]) {
    hasher.update(&(values.len() as u64).to_le_bytes());
    for &v in values {
        hasher.update(&v.to_bits().to_le_bytes());
    }
}

fn hash_ptq1_weight(hasher: &mut blake3::Hasher, w: &BonsaiPtq1Weight) {
    hasher.update(&(w.k as u64).to_le_bytes());
    hasher.update(&(w.n as u64).to_le_bytes());
    hasher.update(&[u8::from(w.rotated)]);
    let q_tag = match w.quant {
        BonsaiWeightQuant::Ptq1_0 => 0u8,
        BonsaiWeightQuant::Q4_0 => 1u8,
    };
    hasher.update(&[q_tag]);
    hasher.update(&(w.raw_blocks.len() as u64).to_le_bytes());
    hasher.update(&w.raw_blocks);
}

/// Runtime configuration for confidential Ternary Bonsai 2.5 execution.
#[derive(Clone, Debug)]
pub struct BonsaiRunConfig {
    /// Shipping lattice security tier (`Everyday80` default; `Standard128` via `--security 128`).
    pub security: SecurityTier,
    /// Optional test-only ring override (`None` in production).
    pub stream_params_override: Option<StreamParams>,
    /// Public oblivious `ChunkBuf` GDN chunk cadence `W in {8, 16, 32}` (default `32`).
    pub chunk_w: usize,
    /// Enable Decayed Error Feedback (`Gamma_{W-1} R_prev`) on `ChunkBuf` flushes (default `true`).
    pub decayed_ef: bool,
    /// Exact per-token symmetric `absmax` activation bit width (`10` default, or `8`).
    pub act_bits: u8,
    /// Whether to stream `lm_head` over `StreamReinsPIRe` (when `false`, sovereign client evaluates
    /// `lm_head` locally using the same `ColMaxNorm7` + `absmax` quantization).
    pub stream_lm_head: bool,
    /// Public CRS seed for `StreamReinsPIRe`.
    pub crs_seed: Digest,
    /// Upper bound on rows per `StreamSession` query (accounts for prefill * limbs).
    pub max_session_rows: usize,
    /// Multi-row ring-slot batch packing width (`0` or `1` uses unpacked single-row queries;
    /// `R >= 2` enables `PackedStreamBatchQuery` packing `R` activation rows into disjoint
    /// negacyclic coefficient slots under one Galois key with direct `i16` limb fusion).
    pub packed_batch_rows: usize,
}

impl Default for BonsaiRunConfig {
    fn default() -> Self {
        Self {
            security: SecurityTier::Everyday80,
            stream_params_override: None,
            chunk_w: 32,
            decayed_ef: true,
            act_bits: 10,
            stream_lm_head: false,
            crs_seed: STREAM_CRS,
            max_session_rows: 64,
            packed_batch_rows: 0,
        }
    }
}

impl BonsaiRunConfig {
    /// Validate all public runtime parameters without panicking.
    pub fn validate(&self) -> Result<(), InferenceError> {
        if !matches!(self.chunk_w, 8 | 16 | 32) {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "chunk_w {} not in {{8, 16, 32}}",
                self.chunk_w
            )));
        }
        if !(2..=15).contains(&self.act_bits) {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "act_bits {} outside 2..=15",
                self.act_bits
            )));
        }
        if self.max_session_rows == 0 {
            return Err(InferenceError::InvalidMatrixDims(
                "max_session_rows must be >= 1".into(),
            ));
        }
        if self.packed_batch_rows > 1 {
            let ring_n = self.stream_params().n;
            if self.packed_batch_rows > ring_n {
                return Err(InferenceError::InvalidMatrixDims(format!(
                    "packed_batch_rows {} exceeds ring degree {ring_n}",
                    self.packed_batch_rows
                )));
            }
        }
        Ok(())
    }

    pub fn stream_params(&self) -> StreamParams {
        self.stream_params_override
            .unwrap_or_else(|| self.security.stream_profile().params())
    }

    pub fn try_chunk_buf_config(&self) -> Result<ChunkBufConfig, InferenceError> {
        self.validate()?;
        Ok(ChunkBufConfig {
            chunk_size: self.chunk_w,
            decayed_ef: self.decayed_ef,
        })
    }

    pub fn chunk_buf_config(&self) -> ChunkBufConfig {
        ChunkBufConfig {
            chunk_size: self.chunk_w,
            decayed_ef: self.decayed_ef,
        }
    }
}

/// Execution telemetry collected across a confidential Bonsai run.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct BonsaiProjStats {
    pub projections: usize,
    pub stream_queries: usize,
    pub packed_queries: usize,
    pub total_limbs: usize,
    /// Encrypted activation query bytes sent (session key uploads excluded).
    pub query_bytes: usize,
    /// Session Galois key (`KskUpload`) bytes sent.
    pub ksk_upload_bytes: usize,
    /// Compact `b*` + `y_root` response bytes received from worker.
    pub response_bytes: usize,
    pub sk_reads: u64,
    pub verified_receipts: usize,
    pub verified_stream_receipts: usize,
    pub rejected_queries: usize,
    pub rejected_sk_reads: u64,
    /// Post-quantum `Tab` PayWord ticks released strictly after `DirectStreamSketch` verification.
    pub tab_ticks_released: u32,
    /// Projections where `0` `Tab` PayWord ticks were released due to tamper/rejection.
    pub tab_ticks_blocked: u32,
    pub setup_ms: f64,
    pub prestage_ms: f64,
    pub infer_ms: f64,
}

/// One backend pass of a generation run: the prompt pass, then each decode step or speculative
/// round.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BonsaiStepReport {
    /// Token rows the trunk processed in this pass.
    pub rows: usize,
    /// Tokens this pass added to the output.
    pub emitted: usize,
    /// Client wall-clock time of the pass.
    pub wall_ms: f64,
    /// Cumulative backend telemetry when the pass finished.
    pub stats_after: BonsaiProjStats,
}

/// Output of a greedy Bonsai forward / multi-token generation run.
#[derive(Clone, Debug)]
pub struct BonsaiGenerationResult {
    pub prompt_tokens: Vec<u32>,
    pub generated_tokens: Vec<u32>,
    /// Final-step vocabulary logits (`vocab_size`).
    pub final_logits: Vec<f32>,
    /// Optional decoded text (when GGUF carried `tokenizer.ggml.tokens`).
    pub text: Option<String>,
    pub stats: BonsaiProjStats,
    pub steps: Vec<BonsaiStepReport>,
}

// -----------------------------------------------------------------------------------------------
// Bonsai GGUF Model & Weights
// -----------------------------------------------------------------------------------------------

/// Raw GGUF block encoding of a quantized Bonsai projection tensor
/// (canonical [`bonsai_model::fast_lm_head::GgufWeightQuant`]).
pub type BonsaiWeightQuant = GgufWeightQuant;

/// One quantized (`PTQ1_0` or `Q4_0`) linear projection loaded directly from a Bonsai GGUF.
#[derive(Clone, Debug)]
pub struct BonsaiPtq1Weight {
    pub name: String,
    pub k: usize,
    pub n: usize,
    pub rotated: bool,
    pub quant: BonsaiWeightQuant,
    /// Raw GGUF block stream (`PTQ1_0`: `n * (k / 128) * 28 B`; `Q4_0`: `n * (k / 32) * 18 B`).
    pub raw_blocks: Vec<u8>,
}

impl BonsaiPtq1Weight {
    /// Borrow a zero-copy [`GgufWeightView`] for canonical [`bonsai_model::fast_lm_head`] SIMD kernels.
    #[inline]
    pub fn as_weight_view(&self) -> GgufWeightView<'_> {
        GgufWeightView {
            name: &self.name,
            k: self.k,
            n: self.n,
            quant: self.quant,
            raw_blocks: &self.raw_blocks,
        }
    }

    pub fn load<R: Read + std::io::Seek>(
        header: &GgufHeader,
        r: &mut R,
        name: &str,
        hadamard: &PrismHadamardMeta,
    ) -> Result<Self, InferenceError> {
        let t = header
            .find_tensor(name)
            .ok_or_else(|| engine_err(format!("missing tensor '{name}'")))?;
        let (quant, k, n, raw_blocks) = match t.ggml_type {
            GGML_TYPE_PTQ1_0 => {
                let (k, n, raw) = header.read_ptq1_bytes(r, name)?;
                (BonsaiWeightQuant::Ptq1_0, k, n, raw)
            }
            GGML_TYPE_Q4_0 => {
                let (k, n, raw) = header.read_q4_0_bytes(r, name)?;
                (BonsaiWeightQuant::Q4_0, k, n, raw)
            }
            other => {
                return Err(engine_err(format!(
                    "tensor {name}: expected 2-D PTQ1_0 or Q4_0, got ggml_type {other}"
                )));
            }
        };
        Ok(Self {
            name: name.to_string(),
            k,
            n,
            rotated: hadamard.is_rotated(name),
            quant,
            raw_blocks,
        })
    }

    /// Cache-tiled, multi-threaded SIMD FP32 matrix product `Y = X * W^T` (`rows x n`) directly
    /// from packed `PTQ1_0` or `Q4_0` blocks (zero FP32 weight expansion).
    pub fn apply_fp32_rows(&self, x: &[f32], rows: usize) -> Result<Vec<f32>, InferenceError> {
        apply_gguf_fp32_rows_fast(&self.as_weight_view(), x, rows).map_err(InferenceError::Gguf)
    }

    /// Local per-column `ColMaxNorm7` / `ColMaxNorm8` / `ColSharedExp` + exact `absmax` (`b_act`)
    /// SIMD matmul directly from packed `PTQ1_0` or `Q4_0` blocks (used for client-local `lm_head`
    /// when `stream_lm_head == false`; zero weight expansion, bit-exact with scalar reference).
    pub fn apply_col_quant_rows(
        &self,
        x: &[f32],
        rows: usize,
        mode: ScaleQuantMode,
        b_act: u8,
    ) -> Result<Vec<f32>, InferenceError> {
        apply_gguf_col_quant_rows_fast(&self.as_weight_view(), x, rows, mode, b_act)
            .map_err(InferenceError::Gguf)
    }

    /// Fused single-pass quantized `lm_head` (`rows == 1`) + greedy argmax (`(token_id, logit)`),
    /// bit-identical to `argmax_f32(&self.apply_col_quant_rows(x, 1, mode, b_act)?)`.
    pub fn apply_col_quant_argmax(
        &self,
        x: &[f32],
        mode: ScaleQuantMode,
        b_act: u8,
    ) -> Result<(u32, f32), InferenceError> {
        apply_gguf_col_quant_argmax_fast(&self.as_weight_view(), x, mode, b_act)
            .map_err(InferenceError::Gguf)
    }

    /// Fused single-pass quantized `lm_head` (`rows == 1`) + top-K selection (descending).
    pub fn apply_col_quant_topk(
        &self,
        x: &[f32],
        mode: ScaleQuantMode,
        b_act: u8,
        top_k: usize,
    ) -> Result<Vec<(u32, f32)>, InferenceError> {
        apply_gguf_col_quant_topk_fast(&self.as_weight_view(), x, mode, b_act, top_k)
            .map_err(InferenceError::Gguf)
    }

    /// Fused single-pass FP32 `lm_head` (`rows == 1`) + greedy argmax (`(token_id, logit)`).
    pub fn apply_fp32_argmax(&self, x: &[f32]) -> Result<(u32, f32), InferenceError> {
        apply_gguf_fp32_argmax_fast(&self.as_weight_view(), x).map_err(InferenceError::Gguf)
    }

    /// Fused single-pass FP32 `lm_head` (`rows == 1`) + top-K selection (descending).
    pub fn apply_fp32_topk(&self, x: &[f32], top_k: usize) -> Result<Vec<(u32, f32)>, InferenceError> {
        apply_gguf_fp32_topk_fast(&self.as_weight_view(), x, top_k).map_err(InferenceError::Gguf)
    }

    /// Build a `ColMaxNorm7` `IntWeight` (per-column `|w| <= 127`) from either `PTQ1_0` or `Q4_0`.
    pub fn to_col_max_norm7_int_weight(&self) -> Result<IntWeight, InferenceError> {
        match self.quant {
            BonsaiWeightQuant::Ptq1_0 => {
                let qm = quantize_ptq1_columns(
                    &self.raw_blocks,
                    self.k,
                    self.n,
                    ScaleQuantMode::ColMaxNorm7,
                )?;
                qm.to_int_weight(&self.name)
            }
            BonsaiWeightQuant::Q4_0 => {
                let qm = quantize_q4_0_columns(
                    &self.raw_blocks,
                    self.k,
                    self.n,
                    ScaleQuantMode::ColMaxNorm7,
                )?;
                qm.to_int_weight(&self.name)
            }
        }
    }
}

/// Same-input `PTQ1_0` projections fused column-wise into one weight, so the shared input is rotated,
/// quantized, encrypted and sent once per step instead of once per projection.
///
/// `PTQ1_0` stores every output column as its own stream of `k / 128` blocks, `ColMaxNorm7` normalizes
/// every column on its own, and activation quantization depends only on the input: the fused product is
/// the parts' products side by side, bit for bit. The fused name joins the part names with `+`, which is
/// how a `DPW1` worker resolves the matrix from its own GGUF.
#[derive(Clone, Debug)]
pub struct BonsaiFusedProj {
    pub weight: BonsaiPtq1Weight,
    /// Output widths of the parts, in column order.
    pub widths: Vec<usize>,
}

impl BonsaiFusedProj {
    /// Concatenate the column streams of `parts`, which must share `k`, `quant`, and their Hadamard rotation.
    pub fn fuse(parts: Vec<BonsaiPtq1Weight>) -> Result<Self, InferenceError> {
        let first = parts.first().ok_or_else(|| engine_err("cannot fuse an empty projection list"))?;
        let (k, rotated, quant) = (first.k, first.rotated, first.quant);
        for p in &parts[1..] {
            if p.k != k || p.rotated != rotated || p.quant != quant {
                return Err(engine_err(format!(
                    "cannot fuse {} (K={}, rotated={}, quant={:?}) with {} (K={k}, rotated={rotated}, quant={quant:?}): \
                     fused projections need one shared input and block encoding",
                    p.name, p.k, p.rotated, p.quant, first.name
                )));
            }
        }
        let name = parts.iter().map(|p| p.name.as_str()).collect::<Vec<_>>().join("+");
        let widths: Vec<usize> = parts.iter().map(|p| p.n).collect();
        let mut raw_blocks = Vec::with_capacity(parts.iter().map(|p| p.raw_blocks.len()).sum());
        for p in &parts {
            raw_blocks.extend_from_slice(&p.raw_blocks);
        }
        Ok(Self {
            weight: BonsaiPtq1Weight {
                name,
                k,
                n: widths.iter().sum(),
                rotated,
                quant,
                raw_blocks,
            },
            widths,
        })
    }

    /// Split a fused `rows x n` output into each part's `rows x width` output.
    pub fn split_rows<const P: usize>(&self, y: &[f32], rows: usize) -> Result<[Vec<f32>; P], InferenceError> {
        let n = self.weight.n;
        if self.widths.len() != P || y.len() != rows * n {
            return Err(engine_err(format!(
                "{}: cannot split {} values of {} parts into {P} parts of {rows} rows",
                self.weight.name,
                y.len(),
                self.widths.len()
            )));
        }
        let mut outs: [Vec<f32>; P] = std::array::from_fn(|i| Vec::with_capacity(rows * self.widths[i]));
        for row in y.chunks_exact(n) {
            let mut off = 0;
            for (out, &w) in outs.iter_mut().zip(&self.widths) {
                out.extend_from_slice(&row[off..off + w]);
                off += w;
            }
        }
        Ok(outs)
    }
}

/// Gated-DeltaNet mixer weights for one GDN layer (`blk.{l}.*`).
#[derive(Clone, Debug)]
pub struct BonsaiGdnWeights {
    /// `[attn_qkv | attn_gate]`: the `qkv` and output-gate `z` projections of `xn1`.
    pub in_proj: BonsaiFusedProj,
    pub ssm_out: BonsaiPtq1Weight,
    /// `F32` `[qkv_dim, conv_kernel]` causal depthwise conv1d weights (tap `j` multiplies `t - (K-1) + j`).
    pub ssm_conv1d: Vec<f32>,
    /// `F32` `[nv]` negative decay exponent `-exp(A_log)`.
    pub ssm_a: Vec<f32>,
    /// `F32` `[nv]` `dt` bias.
    pub ssm_dt_bias: Vec<f32>,
    /// `F32` `[nv, hidden_size]` unrotated per-head alpha gate projection.
    pub ssm_alpha: Vec<f32>,
    /// `F32` `[nv, hidden_size]` unrotated per-head beta gate projection.
    pub ssm_beta: Vec<f32>,
    /// `F32` `[hd]` per-head gated RMSNorm weight.
    pub ssm_norm: Vec<f32>,
}

/// Full GQA attention mixer weights for one attention layer (`blk.{l}.*`).
#[derive(Clone, Debug)]
pub struct BonsaiAttnWeights {
    /// `[attn_q | attn_k | attn_v]`: query (with its fused output gate), key and value projections of `xn1`.
    pub in_proj: BonsaiFusedProj,
    pub attn_output: BonsaiPtq1Weight,
    pub attn_q_norm: Vec<f32>,
    pub attn_k_norm: Vec<f32>,
    /// Per-head calibrated `R_d` denominator constants used by `MixerMode::BpMaxP4`.
    pub bpmax_rd: Vec<f32>,
}

/// Mixer weights of one Bonsai trunk layer.
#[derive(Clone, Debug)]
pub enum BonsaiMixerWeights {
    Gdn(BonsaiGdnWeights),
    FullAttn(BonsaiAttnWeights),
}

/// Complete weights of one Bonsai trunk layer.
#[derive(Clone, Debug)]
pub struct BonsaiLayerWeights {
    pub layer_idx: usize,
    pub attn_norm: Vec<f32>,
    pub attn_norm_mode: NormMode,
    pub mixer_mode: MixerMode,
    pub mixer: BonsaiMixerWeights,
    pub post_attention_norm: Vec<f32>,
    pub post_norm_mode: NormMode,
    pub ffn_mode: FfnMode,
    /// `[ffn_gate | ffn_up]` of the SwiGLU or BilinearGLU MLP.
    pub ffn_gate_up: BonsaiFusedProj,
    pub ffn_down: BonsaiPtq1Weight,
}

impl BonsaiLayerWeights {
    fn push_weights_into<'a>(&'a self, out: &mut Vec<&'a BonsaiPtq1Weight>) {
        match &self.mixer {
            BonsaiMixerWeights::Gdn(g) => {
                out.push(&g.in_proj.weight);
                out.push(&g.ssm_out);
            }
            BonsaiMixerWeights::FullAttn(a) => {
                out.push(&a.in_proj.weight);
                out.push(&a.attn_output);
            }
        }
        out.push(&self.ffn_gate_up.weight);
        out.push(&self.ffn_down);
    }
}

/// Complete `blk.{num_layers}` / `mtp.*` Multi-Token Prediction (MTP) head weights (e.g. 27B `blk.64`).
#[derive(Clone, Debug)]
pub struct BonsaiMtpWeights {
    pub layer_index: usize,
    pub enorm: Vec<f32>,
    pub hnorm: Vec<f32>,
    pub eh_proj: BonsaiPtq1Weight,
    pub block: BonsaiLayerWeights,
    pub shared_head_norm: Vec<f32>,
}

/// Full Ternary Bonsai 2.5 or `Algebraic3` model (`2B`, `27B`, or synthetic) loaded from GGUF v3 (`PTQ1_0`).
#[derive(Clone, Debug)]
pub struct BonsaiGgufModel {
    pub config: BonsaiConfig,
    pub hadamard: PrismHadamardMeta,
    pub algebraic: AlgebraicProfile,
    pub layers: Vec<BonsaiLayerWeights>,
    pub output_norm: Vec<f32>,
    /// Only an explicit output.weight requires storage distinct from the LM head.
    untied_token_embd_raw: Option<Vec<u8>>,
    pub token_embd_inverse_rotated: bool,
    /// Output LM head (`output.weight` if untied, or tied `token_embd.weight`).
    pub lm_head: BonsaiPtq1Weight,
    pub mtp: Option<BonsaiMtpWeights>,
    pub tokenizer_tokens: Option<Vec<String>>,
}

impl BonsaiGgufModel {
    fn read_f32_checked<R: Read + std::io::Seek>(
        header: &GgufHeader,
        r: &mut R,
        name: &str,
        expected_len: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let v = header.read_f32_tensor(r, name)?;
        if v.len() != expected_len {
            return Err(engine_err(format!(
                "tensor {name}: length {} != expected {expected_len}",
                v.len()
            )));
        }
        if v.iter().any(|x| !x.is_finite()) {
            return Err(engine_err(format!("tensor {name}: contains non-finite value")));
        }
        Ok(v)
    }

    fn load_ptq1_checked<R: Read + std::io::Seek>(
        header: &GgufHeader,
        r: &mut R,
        name: &str,
        hadamard: &PrismHadamardMeta,
        expected_k: usize,
        expected_n: usize,
    ) -> Result<BonsaiPtq1Weight, InferenceError> {
        let w = BonsaiPtq1Weight::load(header, r, name, hadamard)?;
        if w.k != expected_k || w.n != expected_n {
            return Err(engine_err(format!(
                "tensor {name}: PTQ1_0 shape {}x{} != expected {expected_k}x{expected_n}",
                w.k, w.n
            )));
        }
        Ok(w)
    }

    /// Load the SwiGLU `[ffn_gate | ffn_up]` pair of layer `l` as one fused projection.
    fn load_ffn_gate_up<R: Read + std::io::Seek>(
        header: &GgufHeader,
        r: &mut R,
        cfg: &BonsaiConfig,
        hadamard: &PrismHadamardMeta,
        l: usize,
    ) -> Result<BonsaiFusedProj, InferenceError> {
        let (d, inter) = (cfg.hidden_size, cfg.intermediate_size);
        BonsaiFusedProj::fuse(vec![
            Self::load_ptq1_checked(header, r, &format!("blk.{l}.ffn_gate.weight"), hadamard, d, inter)?,
            Self::load_ptq1_checked(header, r, &format!("blk.{l}.ffn_up.weight"), hadamard, d, inter)?,
        ])
    }

    /// Load a complete Bonsai `PTQ1_0` GGUF (`2B`, `27B` + `blk.64` MTP, or synthetic test GGUF).
    pub fn load(path: &Path, load_tokenizer_vocab: bool) -> Result<Self, InferenceError> {
        Self::load_reader(BufReader::new(File::open(path)?), load_tokenizer_vocab)
    }

    /// Parse the exact snapshot the caller authenticated, without reopening
    /// a path that may have changed since it was checked.
    pub fn load_reader<R: Read + std::io::Seek>(
        mut f: R, load_tokenizer_vocab: bool,
    ) -> Result<Self, InferenceError> {
        let header = GgufHeader::read(&mut f)?;
        let config = header.to_bonsai_config()?;
        let algebraic = header.to_algebraic_profile(&config)?;
        let d = config.hidden_size;
        let hadamard = header.hadamard.clone().unwrap_or_else(|| PrismHadamardMeta {
            version: 1,
            block_size: config.hadamard_block as u32,
            transform: "normalized-sylvester-walsh-hadamard".into(),
            axis: "input-last-dimension".into(),
            sign_mode: None,
            tied_output: config.tie_word_embeddings,
            weight_names: Vec::new(),
            inverse_weight_names: Vec::new(),
            sign_widths: Vec::new(),
            sign_values: Vec::new(),
            gdn_v_grouped: false,
        });

        let mut layers = Vec::with_capacity(config.num_layers);
        let mut full_attn_slot = 0usize;
        for l in 0..config.num_layers {
            let attn_slot = if config.is_full_attention(l) {
                let s = full_attn_slot;
                full_attn_slot += 1;
                Some(s)
            } else {
                None
            };
            layers.push(Self::load_layer(&header, &mut f, &config, &hadamard, &algebraic, l, attn_slot)?);
        }

        let output_norm = Self::read_f32_checked(&header, &mut f, "output_norm.weight", d)?;
        let (ek, en, token_embd_raw) = header.read_ptq1_bytes(&mut f, "token_embd.weight")?;
        if ek != d || en != config.vocab_size {
            return Err(engine_err(format!(
                "token_embd.weight shape {ek}x{en} != {d}x{}",
                config.vocab_size
            )));
        }
        let token_embd_inverse_rotated = hadamard.is_inverse_rotated("token_embd.weight");

        let (lm_head, untied_token_embd_raw) = if header.find_tensor("output.weight").is_some() {
            let mut w = Self::load_ptq1_checked(&header, &mut f, "output.weight", &hadamard, d, config.vocab_size)?;
            if header.algebraic.is_some() && hadamard.weight_names.is_empty() {
                // `AlgebraicBonsaiModel::load_from_gguf` stores untied `output.weight` in the
                // forward-rotated Hadamard basis when explicit `weight_names` are omitted.
                w.rotated = true;
            }
            (w, Some(token_embd_raw))
        } else {
            let tied = BonsaiPtq1Weight {
                name: "token_embd.weight".into(),
                k: ek,
                n: en,
                rotated: token_embd_inverse_rotated || hadamard.tied_output,
                quant: BonsaiWeightQuant::Ptq1_0,
                raw_blocks: token_embd_raw,
            };
            (tied, None)
        };

        // Load trailing `blk.<num_layers>` MTP head when stored in any supported quantization
        // (`PTQ1_0` or `Q4_0`, as in the real `27B-mtp` release GGUF).
        let mtp = match config.mtp {
            Some(ref mcfg) if header.mtp_head_is_supported(mcfg.layer_index) => {
                let b = mcfg.layer_index;
                let head = |part: &str| header.mtp_tensor_name(b, part);
                let enorm = Self::read_f32_checked(&header, &mut f, &head("enorm"), d)?;
                let hnorm = Self::read_f32_checked(&header, &mut f, &head("hnorm"), d)?;
                let eh_proj = Self::load_ptq1_checked(
                    &header,
                    &mut f,
                    &head("eh_proj"),
                    &hadamard,
                    2 * d,
                    d,
                )?;
                let shared_head_norm = if header.find_tensor(&head("shared_head_norm")).is_some() {
                    Self::read_f32_checked(&header, &mut f, &head("shared_head_norm"), d)?
                } else {
                    output_norm.clone()
                };
                let mtp_bpmax_rd = algebraic
                    .mtp_bpmax_rd
                    .clone()
                    .unwrap_or_else(|| vec![64.0; config.num_attention_heads]);
                let block = Self::load_attn_layer(
                    &header,
                    &mut f,
                    &config,
                    &hadamard,
                    b,
                    NormMode::RmsNorm,
                    NormMode::RmsNorm,
                    algebraic.mtp_attn_mode,
                    algebraic.mtp_ffn_mode,
                    mtp_bpmax_rd,
                )?;
                Some(BonsaiMtpWeights {
                    layer_index: b,
                    enorm,
                    hnorm,
                    eh_proj,
                    block,
                    shared_head_norm,
                })
            }
            _ => None,
        };

        let tokenizer_tokens = if load_tokenizer_vocab {
            GgufHeader::read_tokenizer_tokens(&mut f)?
        } else {
            None
        };

        Ok(Self {
            config,
            hadamard,
            algebraic,
            layers,
            output_norm,
            untied_token_embd_raw,
            token_embd_inverse_rotated,
            lm_head,
            mtp,
            tokenizer_tokens,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn load_attn_layer<R: Read + std::io::Seek>(
        header: &GgufHeader,
        r: &mut R,
        cfg: &BonsaiConfig,
        hadamard: &PrismHadamardMeta,
        l: usize,
        attn_norm_mode: NormMode,
        post_norm_mode: NormMode,
        mixer_mode: MixerMode,
        ffn_mode: FfnMode,
        bpmax_rd: Vec<f32>,
    ) -> Result<BonsaiLayerWeights, InferenceError> {
        let d = cfg.hidden_size;
        let inter = cfg.intermediate_size;
        let nh = cfg.num_attention_heads;
        let nkv = cfg.num_key_value_heads;
        let ahd = cfg.head_dim;

        let attn_norm = Self::read_f32_checked(header, r, &format!("blk.{l}.attn_norm.weight"), d)?;
        let in_proj = BonsaiFusedProj::fuse(vec![
            Self::load_ptq1_checked(header, r, &format!("blk.{l}.attn_q.weight"), hadamard, d, 2 * nh * ahd)?,
            Self::load_ptq1_checked(header, r, &format!("blk.{l}.attn_k.weight"), hadamard, d, nkv * ahd)?,
            Self::load_ptq1_checked(header, r, &format!("blk.{l}.attn_v.weight"), hadamard, d, nkv * ahd)?,
        ])?;
        let attn_output = Self::load_ptq1_checked(
            header,
            r,
            &format!("blk.{l}.attn_output.weight"),
            hadamard,
            nh * ahd,
            d,
        )?;
        let attn_q_norm =
            Self::read_f32_checked(header, r, &format!("blk.{l}.attn_q_norm.weight"), ahd)?;
        let attn_k_norm =
            Self::read_f32_checked(header, r, &format!("blk.{l}.attn_k_norm.weight"), ahd)?;
        let post_attention_norm =
            Self::read_f32_checked(header, r, &format!("blk.{l}.post_attention_norm.weight"), d)?;
        let ffn_gate_up = Self::load_ffn_gate_up(header, r, cfg, hadamard, l)?;
        let ffn_down = Self::load_ptq1_checked(
            header,
            r,
            &format!("blk.{l}.ffn_down.weight"),
            hadamard,
            inter,
            d,
        )?;
        Ok(BonsaiLayerWeights {
            layer_idx: l,
            attn_norm,
            attn_norm_mode,
            mixer_mode,
            mixer: BonsaiMixerWeights::FullAttn(BonsaiAttnWeights {
                in_proj,
                attn_output,
                attn_q_norm,
                attn_k_norm,
                bpmax_rd,
            }),
            post_attention_norm,
            post_norm_mode,
            ffn_mode,
            ffn_gate_up,
            ffn_down,
        })
    }

    fn load_layer<R: Read + std::io::Seek>(
        header: &GgufHeader,
        r: &mut R,
        cfg: &BonsaiConfig,
        hadamard: &PrismHadamardMeta,
        algebraic: &AlgebraicProfile,
        l: usize,
        full_attn_slot: Option<usize>,
    ) -> Result<BonsaiLayerWeights, InferenceError> {
        let attn_norm_mode = algebraic.attn_norm_mode(l);
        let post_norm_mode = algebraic.post_norm_mode(l);
        let ffn_mode = algebraic.ffn_mode;
        if let Some(slot) = full_attn_slot {
            let bpmax_rd = algebraic.bpmax_rd_for_slot(slot, cfg.num_attention_heads);
            return Self::load_attn_layer(
                header,
                r,
                cfg,
                hadamard,
                l,
                attn_norm_mode,
                post_norm_mode,
                algebraic.attn_mixer_mode,
                ffn_mode,
                bpmax_rd,
            );
        }
        let mixer_mode = algebraic.gdn_mixer_mode;
        let is_power_ret = matches!(mixer_mode, MixerMode::ChunkedPowerRetentionP2 { .. });
        let d = cfg.hidden_size;
        let inter = cfg.intermediate_size;
        let qkv_dim = cfg.qkv_dim();
        let val_dim = cfg.val_dim();
        let nv = cfg.linear_num_value_heads;
        let hd = cfg.linear_head_dim;
        let ck = cfg.linear_conv_kernel_dim;

        let attn_norm = Self::read_f32_checked(header, r, &format!("blk.{l}.attn_norm.weight"), d)?;
        let in_proj = BonsaiFusedProj::fuse(vec![
            Self::load_ptq1_checked(header, r, &format!("blk.{l}.attn_qkv.weight"), hadamard, d, qkv_dim)?,
            Self::load_ptq1_checked(header, r, &format!("blk.{l}.attn_gate.weight"), hadamard, d, val_dim)?,
        ])?;
        let ssm_out = Self::load_ptq1_checked(
            header,
            r,
            &format!("blk.{l}.ssm_out.weight"),
            hadamard,
            val_dim,
            d,
        )?;
        let read_optional_gdn = |r: &mut R, name: &str, expected: usize| -> Result<Vec<f32>, InferenceError> {
            if is_power_ret && header.find_tensor(name).is_none() {
                Ok(Vec::new())
            } else {
                Self::read_f32_checked(header, r, name, expected)
            }
        };
        let ssm_conv1d = read_optional_gdn(r, &format!("blk.{l}.ssm_conv1d.weight"), qkv_dim * ck)?;
        let ssm_a = Self::read_f32_checked(header, r, &format!("blk.{l}.ssm_a"), nv)?;
        let ssm_dt_bias = Self::read_f32_checked(header, r, &format!("blk.{l}.ssm_dt.bias"), nv)?;
        let ssm_alpha = read_optional_gdn(r, &format!("blk.{l}.ssm_alpha.weight"), nv * d)?;
        let ssm_beta = read_optional_gdn(r, &format!("blk.{l}.ssm_beta.weight"), nv * d)?;
        let ssm_norm = Self::read_f32_checked(header, r, &format!("blk.{l}.ssm_norm.weight"), hd)?;
        let post_attention_norm =
            Self::read_f32_checked(header, r, &format!("blk.{l}.post_attention_norm.weight"), d)?;
        let ffn_gate_up = Self::load_ffn_gate_up(header, r, cfg, hadamard, l)?;
        let ffn_down = Self::load_ptq1_checked(
            header,
            r,
            &format!("blk.{l}.ffn_down.weight"),
            hadamard,
            inter,
            d,
        )?;
        Ok(BonsaiLayerWeights {
            layer_idx: l,
            attn_norm,
            attn_norm_mode,
            mixer_mode,
            mixer: BonsaiMixerWeights::Gdn(BonsaiGdnWeights {
                in_proj,
                ssm_out,
                ssm_conv1d,
                ssm_a,
                ssm_dt_bias,
                ssm_alpha,
                ssm_beta,
                ssm_norm,
            }),
            post_attention_norm,
            post_norm_mode,
            ffn_mode,
            ffn_gate_up,
            ffn_down,
        })
    }

    /// True if any trunk layer uses `Algebraic3` operators (`ChunkedPowerRetentionP2`, `BpMaxP4`,
    /// `BilinearGlu`, or folded `TaperNorm` `IdentityScale`/`Identity`).
    pub fn is_algebraic(&self) -> bool {
        self.layers.iter().any(|lw| {
            matches!(
                lw.mixer_mode,
                MixerMode::ChunkedPowerRetentionP2 { .. } | MixerMode::BpMaxP4 { .. }
            ) || lw.ffn_mode == FfnMode::BilinearGlu
                || lw.attn_norm_mode != NormMode::RmsNorm
                || lw.post_norm_mode != NormMode::RmsNorm
        })
    }

    /// True if any GDN trunk layer uses `MixerMode::ChunkedPowerRetentionP2`.
    pub fn uses_power_retention(&self) -> bool {
        self.layers
            .iter()
            .any(|lw| matches!(lw.mixer_mode, MixerMode::ChunkedPowerRetentionP2 { .. }))
    }

    /// Collect references to ONLY the trunk layers' projection weights (excluding `blk.{L}` MTP).
    pub fn trunk_only_weights(&self) -> Vec<&BonsaiPtq1Weight> {
        let mut out = Vec::with_capacity(self.layers.len() * 4);
        for lw in &self.layers {
            lw.push_weights_into(&mut out);
        }
        out
    }

    /// Matrices a worker must own for this inference configuration. The vocabulary projection is
    /// deliberately separate from the trunk lists because client-local decoding must not upload it.
    pub fn worker_weights(&self, include_mtp: bool, stream_lm_head: bool) -> Vec<&BonsaiPtq1Weight> {
        let mut out = if include_mtp { self.trunk_weights() } else { self.trunk_only_weights() };
        if stream_lm_head {
            out.push(&self.lm_head);
        }
        out
    }

    /// Collect references to every trunk (and optional `blk.64` MTP) projection as the backends see it:
    /// one weight per fused group, so 4 per layer.
    pub fn trunk_weights(&self) -> Vec<&BonsaiPtq1Weight> {
        let mut out = Vec::with_capacity(self.layers.len() * 4 + 5);
        for lw in self.layers.iter().chain(self.mtp.as_ref().map(|m| &m.block)) {
            lw.push_weights_into(&mut out);
        }
        if let Some(ref mtp) = self.mtp {
            out.push(&mtp.eh_proj);
        }
        out
    }

    /// Collect references to the `blk.{L}` MTP projection matrices (`eh_proj`, `in_proj`,
    /// `attn_output`, `ffn_gate_up`, `ffn_down`), or empty if this model has no MTP head.
    pub fn mtp_weights(&self) -> Vec<&BonsaiPtq1Weight> {
        let Some(ref mtp) = self.mtp else {
            return Vec::new();
        };
        let mut out = Vec::with_capacity(5);
        out.push(&mtp.eh_proj);
        mtp.block.push_weights_into(&mut out);
        out
    }

    #[inline]
    fn rotate_for_local_lm(&self, xn_out: Vec<f32>, rows: usize) -> Vec<f32> {
        if self.lm_head.rotated {
            self.rotate_forward(&xn_out, rows, self.config.hidden_size)
        } else {
            xn_out
        }
    }

    /// Apply `RMSNorm(hidden_rows, norm_w)` and evaluate `lm_head` across `rows` tokens in one
    /// batched projection call (either streamed over `backend` or evaluated client-locally).
    pub fn lm_head_rows<B: BonsaiProjectionBackend>(
        &self,
        backend: &mut B,
        hidden_rows: &[f32],
        rows: usize,
        norm_w: &[f32],
        stream_lm_head: bool,
        local_lm_quant: Option<(ScaleQuantMode, u8)>,
    ) -> Result<Vec<f32>, InferenceError> {
        let xn_out = rmsnorm_rows(hidden_rows, norm_w, rows, self.config.hidden_size, self.config.rms_norm_eps)?;
        if stream_lm_head {
            run_projection(self, backend, &self.lm_head, &xn_out, rows)
        } else {
            let xr = self.rotate_for_local_lm(xn_out, rows);
            match local_lm_quant {
                Some((mode, b_act)) => self.lm_head.apply_col_quant_rows(&xr, rows, mode, b_act),
                None => self.lm_head.apply_fp32_rows(&xr, rows),
            }
        }
    }

    /// Apply `RMSNorm(hidden, norm_w)` and evaluate single-token `lm_head` fused with greedy
    /// argmax (`(token_id, logit)`), avoiding full-vocabulary logit allocation when `!stream_lm_head`.
    pub fn lm_head_argmax<B: BonsaiProjectionBackend>(
        &self,
        backend: &mut B,
        hidden: &[f32],
        norm_w: &[f32],
        stream_lm_head: bool,
        local_lm_quant: Option<(ScaleQuantMode, u8)>,
    ) -> Result<(u32, f32), InferenceError> {
        let xn_out = rmsnorm_rows(hidden, norm_w, 1, self.config.hidden_size, self.config.rms_norm_eps)?;
        if stream_lm_head {
            let logits = run_projection(self, backend, &self.lm_head, &xn_out, 1)?;
            Ok(argmax_f32_fast(&logits))
        } else {
            let xr = self.rotate_for_local_lm(xn_out, 1);
            match local_lm_quant {
                Some((mode, b_act)) => self.lm_head.apply_col_quant_argmax(&xr, mode, b_act),
                None => self.lm_head.apply_fp32_argmax(&xr),
            }
        }
    }

    /// Apply `RMSNorm(hidden, norm_w)` and evaluate single-token `lm_head` fused with top-K
    /// selection (descending `(token_id, logit)`), avoiding full-vocabulary logit allocation when
    /// `!stream_lm_head`.
    pub fn lm_head_topk<B: BonsaiProjectionBackend>(
        &self,
        backend: &mut B,
        hidden: &[f32],
        norm_w: &[f32],
        stream_lm_head: bool,
        local_lm_quant: Option<(ScaleQuantMode, u8)>,
        top_k: usize,
    ) -> Result<Vec<(u32, f32)>, InferenceError> {
        let xn_out = rmsnorm_rows(hidden, norm_w, 1, self.config.hidden_size, self.config.rms_norm_eps)?;
        if stream_lm_head {
            let logits = run_projection(self, backend, &self.lm_head, &xn_out, 1)?;
            Ok(topk_f32_fast(&logits, top_k))
        } else {
            let xr = self.rotate_for_local_lm(xn_out, 1);
            match local_lm_quant {
                Some((mode, b_act)) => self.lm_head.apply_col_quant_topk(&xr, mode, b_act, top_k),
                None => self.lm_head.apply_fp32_topk(&xr, top_k),
            }
        }
    }

    /// Apply forward Hadamard rotation `H_B(signs * x) / sqrt(B)` row-wise (`rows x k`).
    pub fn rotate_forward(&self, x: &[f32], rows: usize, k: usize) -> Vec<f32> {
        let mut buf = x.to_vec();
        let block = self.hadamard.block_size as usize;
        let owned_ones;
        let signs: &[i8] = match self.hadamard.signs_for_width(k) {
            Some(s) => s,
            None if k <= ONES_SIGN_BUF.len() => &ONES_SIGN_BUF[..k],
            None => {
                owned_ones = vec![1i8; k];
                &owned_ones
            }
        };
        for r in 0..rows {
            signed_fwht_f32(&mut buf[r * k..(r + 1) * k], signs, block);
        }
        buf
    }

    /// Apply inverse Hadamard rotation `signs * (H_B(x) / sqrt(B))` row-wise (`rows x k`).
    pub fn rotate_inverse(&self, x: &[f32], rows: usize, k: usize) -> Vec<f32> {
        let mut buf = x.to_vec();
        let block = self.hadamard.block_size as usize;
        let owned_ones;
        let ones: &[i8] = if k <= ONES_SIGN_BUF.len() {
            &ONES_SIGN_BUF[..k]
        } else {
            owned_ones = vec![1i8; k];
            &owned_ones
        };
        let signs_opt = self.hadamard.signs_for_width(k);
        for r in 0..rows {
            let row = &mut buf[r * k..(r + 1) * k];
            signed_fwht_f32(row, ones, block);
            if let Some(signs) = signs_opt {
                for (v, &s) in row.iter_mut().zip(signs.iter()) {
                    if s < 0 {
                        *v = -*v;
                    }
                }
            }
        }
        buf
    }

    /// Raw PTQ1 embeddings. With tied weights the LM head owns the sole copy.
    pub fn token_embd_raw(&self) -> &[u8] {
        self.untied_token_embd_raw.as_deref().unwrap_or(&self.lm_head.raw_blocks)
    }

    /// Look up and dequantize token embeddings for `token_ids`, applying inverse Hadamard
    /// rotation when `token_embd.weight` is listed in `prism.hadamard.inverse_weight_names`.
    pub fn embed(&self, token_ids: &[u32]) -> Result<Vec<f32>, InferenceError> {
        let d = self.config.hidden_size;
        let kb = d / 128;
        let row_bytes = kb * 28;
        let embeddings = self.token_embd_raw();
        let mut out = vec![0f32; token_ids.len() * d];
        let mut trits = [0i8; 128];
        for (r, &tid) in token_ids.iter().enumerate() {
            let idx = tid as usize;
            if idx >= self.config.vocab_size {
                return Err(engine_err(format!(
                    "token id {tid} >= vocab_size {}",
                    self.config.vocab_size
                )));
            }
            let raw = &embeddings[idx * row_bytes..(idx + 1) * row_bytes];
            let dst = &mut out[r * d..(r + 1) * d];
            for bl in 0..kb {
                let blk = &raw[bl * 28..(bl + 1) * 28];
                let sc = f16_to_f32_fast(u16::from_le_bytes([blk[26], blk[27]]));
                if !sc.is_finite() || sc < 0.0 {
                    return Err(engine_err(format!(
                        "token_embd row {idx} group {bl}: scale {sc} is not finite non-negative"
                    )));
                }
                crate::gguf_import::decode_ptq1_trit_block(&blk[..26], &mut trits);
                let out_blk = &mut dst[bl * 128..(bl + 1) * 128];
                for e in 0..128 {
                    out_blk[e] = f32::from(trits[e]) * sc;
                }
            }
        }
        if self.token_embd_inverse_rotated {
            Ok(self.rotate_inverse(&out, token_ids.len(), d))
        } else {
            Ok(out)
        }
    }

    /// Decode a sequence of token IDs into a readable string using `tokenizer.ggml.tokens`, if loaded.
    pub fn decode_tokens_lossy(&self, ids: &[u32]) -> Option<String> {
        let vocab = self.tokenizer_tokens.as_ref()?;
        let mut s = String::new();
        for &id in ids {
            if let Some(tok) = vocab.get(id as usize) {
                s.push_str(&tok.replace('Ġ', " ").replace('Ċ', "\n"));
            }
        }
        Some(s)
    }

    /// Look up exact token IDs for literal GGUF vocabulary strings (e.g. `["The", "Ġcapital", ...]`).
    pub fn lookup_exact_tokens(&self, pieces: &[&str]) -> Option<Vec<u32>> {
        let vocab = self.tokenizer_tokens.as_ref()?;
        let mut out = Vec::with_capacity(pieces.len());
        for &p in pieces {
            let pos = vocab.iter().position(|t| t == p)?;
            out.push(pos as u32);
        }
        Some(out)
    }

    /// Tokenize prompt text into real vocabulary token IDs (`F1.1e`):
    /// - When GGUF `tokenizer.ggml.tokens` is loaded, converts spaces/newlines to Qwen/GPT-2 BPE
    ///   markers (`'Ġ'`, `'Ċ'`) and runs greedy longest-prefix vocabulary matching with `<0xXX>`
    ///   byte-token fallback.
    /// - When no GGUF vocabulary table is attached (e.g. synthetic test models), maps actual UTF-8
    ///   prompt bytes (`1..=64` tokens) modulo `vocab_size` instead of collapsing to 2 hash bytes.
    pub fn tokenize_text(&self, text: &str) -> Vec<u32> {
        let vocab_size = self.config.vocab_size.max(1);
        if let Some(ref vocab) = self.tokenizer_tokens {
            let mut map: HashMap<&str, u32> = HashMap::with_capacity(vocab.len());
            let mut max_tok_len = 1usize;
            for (idx, tok) in vocab.iter().enumerate() {
                if !tok.is_empty() {
                    map.entry(tok.as_str()).or_insert(idx as u32);
                    max_tok_len = max_tok_len.max(tok.len());
                }
            }
            let encoded = text.replace(' ', "Ġ").replace('\n', "Ċ");
            let mut out = Vec::new();
            let mut pos = 0usize;
            let bytes = encoded.as_bytes();
            while pos < bytes.len() {
                let mut best: Option<(usize, u32)> = None;
                let max_end = (pos + max_tok_len).min(bytes.len());
                let mut end = max_end;
                while end > pos {
                    if encoded.is_char_boundary(end) {
                        if let Some(&id) = map.get(&encoded[pos..end]) {
                            best = Some((end - pos, id));
                            break;
                        }
                    }
                    end -= 1;
                }
                if let Some((advance, id)) = best {
                    out.push(id);
                    pos += advance;
                } else {
                    let b = bytes[pos];
                    let hex_tok = format!("<0x{b:02X}>");
                    let id = map
                        .get(hex_tok.as_str())
                        .copied()
                        .unwrap_or((u32::from(b)) % (vocab_size as u32));
                    out.push(id);
                    pos += 1;
                }
            }
            if !out.is_empty() {
                return out;
            }
        }
        let mut ids: Vec<u32> = text
            .as_bytes()
            .iter()
            .take(64)
            .map(|&b| u32::from(b) % (vocab_size as u32))
            .collect();
        if ids.is_empty() {
            ids.push(1 % (vocab_size as u32));
        }
        ids
    }

    /// Deterministic BLAKE3 commitment to the complete mathematical execution plan:
    /// model geometry, Hadamard rotation metadata, every trunk + embedding + LM-head tensor,
    /// [`VerifiableTokenMode`], `ChunkBuf` cadence/EF settings, trunk `act_bits`, and effective
    /// LM-head quantization plan `(ScaleQuantMode, b_act)`.
    ///
    /// Deliberately independent of transport/parallelism choices (`stream_lm_head`,
    /// `packed_batch_rows`, thread count) so unpacked-local and packed-streamed runs of the same
    /// mathematical model share the exact same `model_plan_digest`.
    pub fn verifiable_model_plan_digest(
        &self,
        mode: VerifiableTokenMode,
        chunk_cfg: ChunkBufConfig,
        act_bits: u8,
        lm_quant: (ScaleQuantMode, u8),
    ) -> [u8; 32] {
        let mut h = blake3::Hasher::new_derive_key("dreggference/verifiable-token/model-plan/v2");
        let mode_tag = match mode {
            VerifiableTokenMode::ChunkBuf => 0u8,
        };
        h.update(&[mode_tag]);
        h.update(&(chunk_cfg.chunk_size as u64).to_le_bytes());
        h.update(&[u8::from(chunk_cfg.decayed_ef), act_bits]);
        let (lm_mode, lm_b_act) = lm_quant;
        match lm_mode {
            ScaleQuantMode::ColMaxNorm7 => h.update(&[0u8, 7u8]),
            ScaleQuantMode::ColMaxNorm8 => h.update(&[1u8, 8u8]),
            ScaleQuantMode::ColSharedExp(m) => h.update(&[2u8, m]),
        };
        h.update(&[lm_b_act]);

        let c = &self.config;
        for v in [
            c.num_layers,
            c.full_attention_interval,
            c.hidden_size,
            c.intermediate_size,
            c.vocab_size,
            c.hadamard_block,
            c.group_size,
            c.linear_num_key_heads,
            c.linear_num_value_heads,
            c.linear_head_dim,
            c.linear_conv_kernel_dim,
            c.num_attention_heads,
            c.num_key_value_heads,
            c.head_dim,
            c.rotary_dim,
        ] {
            h.update(&(v as u64).to_le_bytes());
        }
        h.update(&[u8::from(c.tie_word_embeddings), u8::from(c.gdn_v_grouped)]);
        h.update(&c.rms_norm_eps.to_bits().to_le_bytes());
        h.update(&c.rope_theta.to_bits().to_le_bytes());

        h.update(&self.hadamard.block_size.to_le_bytes());
        h.update(&[
            u8::from(self.hadamard.gdn_v_grouped),
            u8::from(self.hadamard.tied_output),
        ]);
        h.update(&(self.hadamard.sign_widths.len() as u64).to_le_bytes());
        for &w in &self.hadamard.sign_widths {
            h.update(&w.to_le_bytes());
        }
        h.update(&(self.hadamard.sign_values.len() as u64).to_le_bytes());
        for &s in &self.hadamard.sign_values {
            h.update(&[s as u8]);
        }

        h.update(&(self.layers.len() as u64).to_le_bytes());
        for lw in &self.layers {
            h.update(&(lw.layer_idx as u64).to_le_bytes());
            h.update(&[lw.attn_norm_mode as u8, lw.post_norm_mode as u8, lw.ffn_mode as u8]);
            match lw.mixer_mode {
                MixerMode::Gdn => {
                    h.update(&[0u8]);
                }
                MixerMode::SoftmaxGqa => {
                    h.update(&[1u8]);
                }
                MixerMode::ChunkedPowerRetentionP2 { chunk_size } => {
                    h.update(&[2u8]);
                    h.update(&(chunk_size as u64).to_le_bytes());
                }
                MixerMode::BpMaxP4 { shift_c } => {
                    h.update(&[3u8]);
                    h.update(&shift_c.to_bits().to_le_bytes());
                }
            }
            hash_f32_row(&mut h, &lw.attn_norm);
            match &lw.mixer {
                BonsaiMixerWeights::Gdn(g) => {
                    h.update(&[0u8]);
                    hash_ptq1_weight(&mut h, &g.in_proj.weight);
                    hash_ptq1_weight(&mut h, &g.ssm_out);
                    hash_f32_row(&mut h, &g.ssm_conv1d);
                    hash_f32_row(&mut h, &g.ssm_a);
                    hash_f32_row(&mut h, &g.ssm_dt_bias);
                    hash_f32_row(&mut h, &g.ssm_alpha);
                    hash_f32_row(&mut h, &g.ssm_beta);
                    hash_f32_row(&mut h, &g.ssm_norm);
                }
                BonsaiMixerWeights::FullAttn(a) => {
                    h.update(&[1u8]);
                    hash_ptq1_weight(&mut h, &a.in_proj.weight);
                    hash_ptq1_weight(&mut h, &a.attn_output);
                    hash_f32_row(&mut h, &a.attn_q_norm);
                    hash_f32_row(&mut h, &a.attn_k_norm);
                    hash_f32_row(&mut h, &a.bpmax_rd);
                }
            }
            hash_f32_row(&mut h, &lw.post_attention_norm);
            hash_ptq1_weight(&mut h, &lw.ffn_gate_up.weight);
            hash_ptq1_weight(&mut h, &lw.ffn_down);
        }

        hash_f32_row(&mut h, &self.output_norm);
        h.update(&[u8::from(self.token_embd_inverse_rotated)]);
        // The registered plan commits both uses even when they share storage.
        let embeddings = self.token_embd_raw();
        h.update(&(embeddings.len() as u64).to_le_bytes());
        h.update(embeddings);
        hash_ptq1_weight(&mut h, &self.lm_head);
        h.finalize().into()
    }
}

// -----------------------------------------------------------------------------------------------
// Sovereign Client Nonlinearities (`DPW_NONLIN = 0`) & Incremental Recurrent State
// -----------------------------------------------------------------------------------------------

#[inline]
fn silu_f64_mode(x: f64, mode: TokenMathMode) -> f64 {
    match mode {
        TokenMathMode::Platform => bonsai_model::model::silu(x),
        TokenMathMode::Portable => crate::verifiable_math::silu(x),
        TokenMathMode::Probe(p) => p.silu(x),
    }
}

#[inline]
fn sigmoid_f64_mode(x: f64, mode: TokenMathMode) -> f64 {
    match mode {
        TokenMathMode::Platform => bonsai_model::model::sigmoid(x),
        TokenMathMode::Portable => crate::verifiable_math::sigmoid(x),
        TokenMathMode::Probe(p) => p.sigmoid(x),
    }
}

#[inline]
fn softplus_f64_mode(x: f64, mode: TokenMathMode) -> f64 {
    match mode {
        TokenMathMode::Platform => bonsai_model::model::softplus(x),
        TokenMathMode::Portable => crate::verifiable_math::softplus(x),
        TokenMathMode::Probe(p) => p.softplus(x),
    }
}

#[inline]
fn exp_f64_mode(x: f64, mode: TokenMathMode) -> f64 {
    match mode {
        TokenMathMode::Platform => x.exp(),
        TokenMathMode::Portable => crate::verifiable_math::exp(x),
        TokenMathMode::Probe(p) => p.exp(x),
    }
}

#[inline]
fn pow_usize_f64(mut base: f64, mut exp: usize) -> f64 {
    let mut acc = 1.0f64;
    while exp > 0 {
        if (exp & 1) != 0 {
            acc *= base;
        }
        base *= base;
        exp >>= 1;
    }
    acc
}

fn norm_rows_mode(
    x: &[f32],
    w: &[f32],
    rows: usize,
    dim: usize,
    eps: f64,
    mode: NormMode,
) -> Result<Vec<f32>, InferenceError> {
    if x.len() != rows * dim {
        return Err(engine_err(format!("norm input len {} != {rows}*{dim}", x.len())));
    }
    if w.len() != dim {
        return Err(engine_err(format!("norm weight len {} != {dim}", w.len())));
    }
    Ok(bonsai_model::algebraic::apply_norm_mode(x, w, dim, eps, mode))
}

fn rmsnorm_rows(x: &[f32], w: &[f32], rows: usize, dim: usize, eps: f64) -> Result<Vec<f32>, InferenceError> {
    norm_rows_mode(x, w, rows, dim, eps, NormMode::RmsNorm)
}

/// Apply partial NeoX RoPE (`pairs (i, i + rot_dim/2)`) to `[rows, n_heads, head_dim]` at positions `pos0..pos0+rows`.
/// Delegates platform mode directly to canonical [`bonsai_model::trunk::apply_partial_rope_f32`];
/// portable verifiable mode uses bit-reproducible [`crate::verifiable_math`].
fn apply_partial_rope_mode(
    x: &mut [f32],
    rows: usize,
    n_heads: usize,
    head_dim: usize,
    rot_dim: usize,
    theta: f64,
    pos0: usize,
    math: TokenMathMode,
) -> Result<(), InferenceError> {
    let half = rot_dim / 2;
    if half == 0 || rows == 0 || n_heads == 0 {
        return Ok(());
    }
    if matches!(math, TokenMathMode::Platform | TokenMathMode::Probe(_)) {
        bonsai_model::trunk::apply_partial_rope_f32(x, n_heads, head_dim, rot_dim, theta, pos0, rows);
        return Ok(());
    }
    let mut stack_inv = [0f64; 64];
    let mut heap_inv = if half > 64 { vec![0f64; half] } else { Vec::new() };
    let inv_freq: &mut [f64] = if half <= 64 {
        &mut stack_inv[..half]
    } else {
        &mut heap_inv[..half]
    };
    let inv_rot = -2.0 / (rot_dim as f64);
    for (i, slot) in inv_freq.iter_mut().enumerate() {
        *slot = crate::verifiable_math::powf(theta, (i as f64) * inv_rot);
    }

    let mut stack_sc = [(0f64, 0f64); 64];
    let mut heap_sc = if half > 64 { vec![(0f64, 0f64); half] } else { Vec::new() };
    let sc: &mut [(f64, f64)] = if half <= 64 {
        &mut stack_sc[..half]
    } else {
        &mut heap_sc[..half]
    };

    for r in 0..rows {
        let pos = (pos0 + r) as f64;
        for i in 0..half {
            let angle = pos * inv_freq[i];
            sc[i] = crate::verifiable_math::sin_cos(angle).ok_or_else(|| {
                engine_err(format!(
                    "verifiable RoPE angle {angle:e} at position {} is outside the exact sin_cos reduction (|round(2x/pi)| < 2^20)",
                    pos0 + r
                ))
            })?;
        }
        for h in 0..n_heads {
            let base = (r * n_heads + h) * head_dim;
            let (first, second) = x[base..base + 2 * half].split_at_mut(half);
            for i in 0..half {
                let (s, c) = sc[i];
                let x1 = f64::from(first[i]);
                let x2 = f64::from(second[i]);
                first[i] = (x1 * c - x2 * s) as f32;
                second[i] = (x2 * c + x1 * s) as f32;
            }
        }
    }
    Ok(())
}

/// Exact FP32 GDN recurrent state (used strictly by cleartext FP32 reference comparison).
#[derive(Clone, Debug)]
struct ClearFp32GdnState {
    nv: usize,
    nk: usize,
    hd: usize,
    /// `nv` matrices of shape `hd x hd` (`S[h][i * hd + j]`).
    s: Vec<Vec<f32>>,
}

impl ClearFp32GdnState {
    fn new(nv: usize, nk: usize, hd: usize) -> Self {
        Self {
            nv,
            nk,
            hd,
            s: (0..nv).map(|_| vec![0f32; hd * hd]).collect(),
        }
    }

    /// Shared fused 2-pass FP32 GDN update (`S *= alpha`, `delta = (v - S^T k) * beta`,
    /// `S += k delta^T`), optionally fusing readout `o = S^T q` when `q` & `out` are `Some`.
    fn step_impl(
        &mut self,
        q: Option<&[f32]>,
        k: &[f32],
        v: &[f32],
        alpha: &[f32],
        beta: &[f32],
        mut out: Option<&mut [f32]>,
    ) {
        let nk = self.nk;
        let hd = self.hd;
        let step_head = |h: usize, sh: &mut [f32], o_h: Option<&mut [f32]>| {
            let kh = h % nk;
            let a = alpha[h];
            let b = beta[h];
            let k_h = &k[kh * hd..(kh + 1) * hd];
            let v_h = &v[h * hd..(h + 1) * hd];

            let mut stack_buf = [0f32; 256];
            let mut heap_buf = if hd > 256 { vec![0f32; hd] } else { Vec::new() };
            let buf: &mut [f32] = if hd <= 256 {
                &mut stack_buf[..hd]
            } else {
                &mut heap_buf[..hd]
            };

            // Pass 1: decay `S *= a` fused with readout `u = S^T k`.
            for (i, row) in sh.chunks_exact_mut(hd).enumerate() {
                let ki = k_h[i];
                for j in 0..hd {
                    let s_val = row[j] * a;
                    row[j] = s_val;
                    buf[j] += s_val * ki;
                }
            }
            // Transform `u` in-place into `delta = (v - u) * beta`.
            for j in 0..hd {
                buf[j] = (v_h[j] - buf[j]) * b;
            }
            // Pass 2: rank-1 update `S += k * delta^T` (fused with `o = S^T q` when reading out).
            match (q, o_h) {
                (Some(q_all), Some(o_slot)) => {
                    let q_h = &q_all[kh * hd..(kh + 1) * hd];
                    for (i, row) in sh.chunks_exact_mut(hd).enumerate() {
                        let ki = k_h[i];
                        let qi = q_h[i];
                        for j in 0..hd {
                            let s_new = row[j] + ki * buf[j];
                            row[j] = s_new;
                            o_slot[j] += s_new * qi;
                        }
                    }
                }
                _ => {
                    for (i, row) in sh.chunks_exact_mut(hd).enumerate() {
                        let ki = k_h[i];
                        for j in 0..hd {
                            row[j] += ki * buf[j];
                        }
                    }
                }
            }
        };

        match out.as_deref_mut() {
            Some(out_buf) if self.nv >= 8 => {
                self.s
                    .par_iter_mut()
                    .zip(out_buf.par_chunks_exact_mut(hd))
                    .enumerate()
                    .for_each(|(h, (sh, o_h))| step_head(h, sh, Some(o_h)));
            }
            Some(out_buf) => {
                for (h, (sh, o_h)) in self.s.iter_mut().zip(out_buf.chunks_exact_mut(hd)).enumerate() {
                    step_head(h, sh, Some(o_h));
                }
            }
            None if self.nv >= 8 => {
                self.s
                    .par_iter_mut()
                    .enumerate()
                    .for_each(|(h, sh)| step_head(h, sh, None));
            }
            None => {
                for (h, sh) in self.s.iter_mut().enumerate() {
                    step_head(h, sh, None);
                }
            }
        }
    }

    /// Exact fused 2-pass step taking `q = q_tilde / sqrt(hd)` (`nk * hd`), unit-norm `k`, `v`,
    /// `alpha`, `beta` (halves `S[h]` memory traffic and parallelizes across `nv` heads).
    /// Value head `h` pairs with tiled key head `h % nk`.
    fn step(&mut self, q: &[f32], k: &[f32], v: &[f32], alpha: &[f32], beta: &[f32]) -> Vec<f32> {
        let mut out = vec![0f32; self.nv * self.hd];
        self.step_impl(Some(q), k, v, alpha, beta, Some(&mut out));
        out
    }

    /// Replay a state-only FP32 GDN update (bit-identical to `step`'s mutation of `self.s`,
    /// without computing readout `o`) for division-free speculative rollback of FP32 reference mode.
    fn replay_step_state_only(&mut self, k: &[f32], v: &[f32], alpha: &[f32], beta: &[f32]) {
        self.step_impl(None, k, v, alpha, beta, None);
    }

    fn begin_speculative(&self) -> Fp32GdnSpecTrace {
        Fp32GdnSpecTrace {
            s_base: self.s.clone(),
            steps: Vec::new(),
        }
    }

    fn step_speculative(
        &mut self,
        trace: &mut Fp32GdnSpecTrace,
        q: &[f32],
        k: &[f32],
        v: &[f32],
        alpha: &[f32],
        beta: &[f32],
    ) -> Vec<f32> {
        trace.steps.push(Fp32GdnStepInput {
            k: k.to_vec(),
            v: v.to_vec(),
            alpha: alpha.to_vec(),
            beta: beta.to_vec(),
        });
        self.step(q, k, v, alpha, beta)
    }

    fn rollback_speculative(
        &mut self,
        trace: Fp32GdnSpecTrace,
        accepted_steps: usize,
    ) -> Result<(), InferenceError> {
        if accepted_steps > trace.steps.len() {
            return Err(engine_err(format!(
                "FP32 GDN rollback accepted_steps {accepted_steps} > {}",
                trace.steps.len()
            )));
        }
        if accepted_steps == trace.steps.len() {
            return Ok(());
        }
        self.s = trace.s_base;
        for step in &trace.steps[..accepted_steps] {
            self.replay_step_state_only(&step.k, &step.v, &step.alpha, &step.beta);
        }
        Ok(())
    }

    fn state_bit_eq(&self, other: &Self) -> bool {
        self.nv == other.nv
            && self.nk == other.nk
            && self.hd == other.hd
            && self.s.len() == other.s.len()
            && self.s.iter().zip(other.s.iter()).all(|(a, b)| {
                a.len() == b.len()
                    && a.iter()
                        .zip(b.iter())
                        .all(|(&x, &y)| x.to_bits() == y.to_bits())
            })
    }
}

#[derive(Clone, Debug)]
struct Fp32GdnStepInput {
    k: Vec<f32>,
    v: Vec<f32>,
    alpha: Vec<f32>,
    beta: Vec<f32>,
}

/// Division-free speculative rollback trace for exact FP32 reference GDN state.
#[derive(Clone, Debug)]
pub struct Fp32GdnSpecTrace {
    s_base: Vec<Vec<f32>>,
    steps: Vec<Fp32GdnStepInput>,
}

/// Exact rollback checkpoint for causal depthwise `conv1d` (`W = 4`, ring window of `W - 1` rows).
#[derive(Clone, Debug)]
pub struct Conv1dRollbackCheckpoint {
    pub prev_tail: Vec<f32>,
    pub batch_qkv: Vec<f32>,
    pub rows: usize,
    pub qkv_dim: usize,
    pub conv_kernel: usize,
}

impl Conv1dRollbackCheckpoint {
    /// Restore `conv_tail` to the exact causal window after accepting `accepted_rows` (`0..=rows`),
    /// purging all ghost state from rejected draft tokens `accepted_rows..rows`.
    pub fn rollback(&self, conv_tail: &mut [f32], accepted_rows: usize) -> Result<(), InferenceError> {
        if accepted_rows > self.rows {
            return Err(engine_err(format!(
                "conv1d rollback accepted_rows {accepted_rows} > batch rows {}",
                self.rows
            )));
        }
        let pad = self.conv_kernel.saturating_sub(1);
        let qd = self.qkv_dim;
        if conv_tail.len() != pad * qd {
            return Err(engine_err(format!(
                "conv1d rollback tail len {} != {pad}*{qd}",
                conv_tail.len()
            )));
        }
        if accepted_rows == self.rows || pad == 0 {
            return Ok(());
        }
        if accepted_rows == 0 {
            conv_tail.copy_from_slice(&self.prev_tail);
        } else if accepted_rows >= pad {
            conv_tail.copy_from_slice(
                &self.batch_qkv[(accepted_rows - pad) * qd..accepted_rows * qd],
            );
        } else {
            let keep_prev = pad - accepted_rows;
            conv_tail[..keep_prev * qd]
                .copy_from_slice(&self.prev_tail[accepted_rows * qd..pad * qd]);
            conv_tail[keep_prev * qd..pad * qd]
                .copy_from_slice(&self.batch_qkv[..accepted_rows * qd]);
        }
        Ok(())
    }
}

/// Exact speculative rollback checkpoint for a Theorem 2.1 `ChunkedPowerRetentionP2` layer.
#[derive(Clone, Debug)]
pub struct PowerRetentionSpecTrace {
    pub prev_state: PowerRetentionChunkState,
    pub gamma: Vec<f64>,
    pub batch_k: Vec<Vec<f64>>,
    pub batch_v: Vec<Vec<f64>>,
}

/// Recurrent GDN rollback trace across `ChunkBufClear`, exact FP32, or `ChunkedPowerRetentionP2`.
#[derive(Clone, Debug)]
pub enum GdnSpecTrace {
    ChunkBuf(ChunkBufSpecTrace),
    ExactFp32(Fp32GdnSpecTrace),
    PowerRetention(PowerRetentionSpecTrace),
}

/// Complete per-layer rollback trace for one GDN layer (`ChunkBufClear` + causal `conv1d`).
#[derive(Clone, Debug)]
pub struct GdnLayerSpecTrace {
    pub gdn: GdnSpecTrace,
    pub conv: Conv1dRollbackCheckpoint,
}

/// Complete per-layer rollback trace for one full-GQA attention layer.
#[derive(Clone, Copy, Debug)]
pub struct AttnLayerSpecTrace {
    pub prev_seq_len: usize,
    pub kv_stride: usize,
    pub rows: usize,
}

/// Per-layer rollback trace inside [`BonsaiSpecStepCheckpoint`].
#[derive(Clone, Debug)]
pub enum LayerSpecTrace {
    Gdn(GdnLayerSpecTrace),
    FullAttn(AttnLayerSpecTrace),
}

/// Exact division-free checkpoint covering one `T`-token speculative forward across every trunk
/// layer (`ChunkBufClear` GDN, `conv1d` `W = 4` ring tail, GQA KV caches, and RoPE `pos`).
#[derive(Clone, Debug)]
pub struct BonsaiSpecStepCheckpoint {
    pub prev_pos: usize,
    pub batch_rows: usize,
    pub layers: Vec<LayerSpecTrace>,
}

/// Output of a speculative `T`-token (`1 <= T`) packed trunk forward pass.
#[derive(Clone, Debug)]
pub struct SpeculativeForwardOutput {
    /// Final-layer hidden states for ALL `T` candidate tokens (`T * hidden_size`).
    pub all_hidden: Vec<f32>,
    /// Target vocabulary logits for ALL `T` candidate tokens (`T * vocab_size`).
    pub all_logits: Vec<f32>,
    /// Exact division-free checkpoint to commit `k_acc in 0..=T` tokens and roll back `k_acc..T`.
    pub checkpoint: BonsaiSpecStepCheckpoint,
}

/// Recurrent GDN mode inside [`BonsaiModelState`].
#[derive(Clone, Debug)]
enum GdnStateMode {
    /// Production default for stock Bonsai: reciprocal-free `ChunkBuf(W = 32)` fixed-point state.
    ChunkBuf(ChunkBufClear),
    /// Pure FP32 exact reference GDN state (for ground-truth parity checking).
    ExactFp32(ClearFp32GdnState),
    /// `Algebraic3` Theorem 2.1 division-free `ChunkedPowerRetentionP2` state.
    PowerRetention(PowerRetentionChunkState),
}

fn flush_power_retention_chunk(pr: &mut PowerRetentionChunkState, gamma: &[f64], phi_k: &mut [f64]) {
    let w_c = pr.chunk_size;
    let nk = pr.nk;
    let nv = pr.nv;
    let hd = pr.hd;
    for h in 0..nv {
        let kh = h % nk;
        let g_w = pow_usize_f64(gamma[h], w_c);
        let s_mat = &mut pr.s_boundary[h];
        for sv in s_mat.iter_mut() {
            *sv *= g_w;
        }
        for j_idx in 0..w_c {
            let exp_pow = w_c - 1 - j_idx;
            let g_j = pow_usize_f64(gamma[h], exp_pow);
            spow2_f64(&pr.k_buf[j_idx][kh * hd..(kh + 1) * hd], phi_k);
            let vj_h = &pr.v_buf[j_idx][h * hd..(h + 1) * hd];
            for i in 0..hd {
                let scaled_v = g_j * vj_h[i];
                let s_row = &mut s_mat[i * pr.d2..(i + 1) * pr.d2];
                for d_idx in 0..pr.d2 {
                    s_row[d_idx] += scaled_v * phi_k[d_idx];
                }
            }
        }
    }
    pr.k_buf.clear();
    pr.v_buf.clear();
    pr.flushes += 1;
}

fn power_retention_bit_eq(a: &PowerRetentionChunkState, b: &PowerRetentionChunkState) -> bool {
    a.chunk_size == b.chunk_size
        && a.nk == b.nk
        && a.nv == b.nv
        && a.hd == b.hd
        && a.d2 == b.d2
        && a.tokens_seen == b.tokens_seen
        && a.flushes == b.flushes
        && a.s_boundary.len() == b.s_boundary.len()
        && a.s_boundary.iter().zip(b.s_boundary.iter()).all(|(sa, sb)| {
            sa.len() == sb.len() && sa.iter().zip(sb.iter()).all(|(&x, &y)| x.to_bits() == y.to_bits())
        })
        && a.k_buf.len() == b.k_buf.len()
        && a.k_buf.iter().zip(b.k_buf.iter()).all(|(ka, kb)| {
            ka.len() == kb.len() && ka.iter().zip(kb.iter()).all(|(&x, &y)| x.to_bits() == y.to_bits())
        })
        && a.v_buf.len() == b.v_buf.len()
        && a.v_buf.iter().zip(b.v_buf.iter()).all(|(va, vb)| {
            va.len() == vb.len() && va.iter().zip(vb.iter()).all(|(&x, &y)| x.to_bits() == y.to_bits())
        })
}

/// Per-layer GDN state (`ChunkBuf` or FP32 + causal `conv1d` tail).
#[derive(Clone, Debug)]
pub struct BonsaiGdnLayerState {
    mode: GdnStateMode,
    conv_kernel: usize,
    qkv_dim: usize,
    /// Last `conv_kernel - 1` pre-conv `qkv` rows (`(conv_kernel - 1) * qkv_dim`), oldest first.
    conv_tail: Vec<f32>,
}

impl BonsaiGdnLayerState {
    fn new_chunkbuf(cfg: &BonsaiConfig, ccfg: ChunkBufConfig) -> Self {
        let cb = ChunkBufClear::new(
            cfg.linear_num_key_heads,
            cfg.linear_num_value_heads,
            cfg.linear_head_dim,
            ccfg,
        );
        Self {
            mode: GdnStateMode::ChunkBuf(cb),
            conv_kernel: cfg.linear_conv_kernel_dim,
            qkv_dim: cfg.qkv_dim(),
            conv_tail: vec![0f32; cfg.linear_conv_kernel_dim.saturating_sub(1) * cfg.qkv_dim()],
        }
    }

    fn new_exact_fp32(cfg: &BonsaiConfig) -> Self {
        Self {
            mode: GdnStateMode::ExactFp32(ClearFp32GdnState::new(
                cfg.linear_num_value_heads,
                cfg.linear_num_key_heads,
                cfg.linear_head_dim,
            )),
            conv_kernel: cfg.linear_conv_kernel_dim,
            qkv_dim: cfg.qkv_dim(),
            conv_tail: vec![0f32; cfg.linear_conv_kernel_dim.saturating_sub(1) * cfg.qkv_dim()],
        }
    }

    fn new_power_retention(cfg: &BonsaiConfig, chunk_size: usize) -> Self {
        Self {
            mode: GdnStateMode::PowerRetention(PowerRetentionChunkState::new(
                cfg.linear_num_key_heads,
                cfg.linear_num_value_heads,
                cfg.linear_head_dim,
                chunk_size,
            )),
            conv_kernel: cfg.linear_conv_kernel_dim,
            qkv_dim: cfg.qkv_dim(),
            conv_tail: Vec::new(),
        }
    }

    /// Causal depthwise `conv1d` + `SiLU` over `rows` new `qkv` tokens, updating `conv_tail`.
    fn causal_conv1d_silu_mode(&mut self, qkv: &[f32], conv_w: &[f32], rows: usize, math: TokenMathMode) -> Result<Vec<f32>, InferenceError> {
        let ck = self.conv_kernel;
        let qd = self.qkv_dim;
        let pad = ck.saturating_sub(1);
        if qkv.len() != rows * qd {
            return Err(engine_err(format!("conv1d qkv len {} != {rows}*{qd}", qkv.len())));
        }
        if conv_w.len() != qd * ck {
            return Err(engine_err(format!("conv1d weight len {} != {qd}*{ck}", conv_w.len())));
        }

        let mut out = vec![0f32; rows * qd];
        let mut tap_rows: Vec<&[f32]> = Vec::with_capacity(ck);
        for r in 0..rows {
            tap_rows.clear();
            for tap in 0..ck {
                let g = r + tap;
                let row_slice = if g < pad {
                    &self.conv_tail[g * qd..(g + 1) * qd]
                } else {
                    let qr = g - pad;
                    &qkv[qr * qd..(qr + 1) * qd]
                };
                tap_rows.push(row_slice);
            }
            let dst = &mut out[r * qd..(r + 1) * qd];
            for ch in 0..qd {
                let w = &conv_w[ch * ck..(ch + 1) * ck];
                let mut acc = 0f64;
                for tap in 0..ck {
                    acc += f64::from(tap_rows[tap][ch]) * f64::from(w[tap]);
                }
                dst[ch] = silu_f64_mode(acc, math) as f32;
            }
        }

        // Retain the last `pad` rows in-place for subsequent decode steps.
        if pad > 0 && rows > 0 {
            if rows >= pad {
                self.conv_tail.copy_from_slice(&qkv[(rows - pad) * qd..rows * qd]);
            } else {
                self.conv_tail.copy_within(rows * qd..pad * qd, 0);
                self.conv_tail[(pad - rows) * qd..pad * qd].copy_from_slice(qkv);
            }
        }
        Ok(out)
    }

    fn rollback_speculative(
        &mut self,
        trace: GdnLayerSpecTrace,
        accepted_tokens: usize,
    ) -> Result<(), InferenceError> {
        match (&mut self.mode, trace.gdn) {
            (GdnStateMode::ChunkBuf(cb), GdnSpecTrace::ChunkBuf(t)) => {
                trace.conv.rollback(&mut self.conv_tail, accepted_tokens)?;
                cb.try_rollback_speculative(t, accepted_tokens)
                    .map_err(|e| engine_err(format!("ChunkBufClear rollback failed: {e}")))
            }
            (GdnStateMode::ExactFp32(fp), GdnSpecTrace::ExactFp32(t)) => {
                trace.conv.rollback(&mut self.conv_tail, accepted_tokens)?;
                fp.rollback_speculative(t, accepted_tokens)
            }
            (GdnStateMode::PowerRetention(pr), GdnSpecTrace::PowerRetention(t)) => {
                if accepted_tokens > t.batch_k.len() || t.batch_k.len() != t.batch_v.len() {
                    return Err(engine_err("PowerRetention rollback accepted_tokens out of range"));
                }
                *pr = t.prev_state;
                let mut phi_k = vec![0.0f64; pr.d2];
                for r in 0..accepted_tokens {
                    pr.k_buf.push(t.batch_k[r].clone());
                    pr.v_buf.push(t.batch_v[r].clone());
                    pr.tokens_seen += 1;
                    if pr.k_buf.len() == pr.chunk_size {
                        flush_power_retention_chunk(pr, &t.gamma, &mut phi_k);
                    }
                }
                Ok(())
            }
            _ => Err(engine_err("GDN layer state / rollback trace mode mismatch")),
        }
    }

    fn state_bit_eq(&self, other: &Self) -> bool {
        let mode_eq = match (&self.mode, &other.mode) {
            (GdnStateMode::ChunkBuf(a), GdnStateMode::ChunkBuf(b)) => a.state_bit_eq(b),
            (GdnStateMode::ExactFp32(a), GdnStateMode::ExactFp32(b)) => a.state_bit_eq(b),
            (GdnStateMode::PowerRetention(a), GdnStateMode::PowerRetention(b)) => {
                power_retention_bit_eq(a, b)
            }
            _ => false,
        };
        mode_eq
            && self.conv_kernel == other.conv_kernel
            && self.qkv_dim == other.qkv_dim
            && self.conv_tail.len() == other.conv_tail.len()
            && self
                .conv_tail
                .iter()
                .zip(other.conv_tail.iter())
                .all(|(&a, &b)| a.to_bits() == b.to_bits())
    }
}

/// Per-layer GQA KV cache (`k_cache`, `v_cache`).
#[derive(Clone, Debug, Default)]
pub struct BonsaiAttnLayerState {
    pub k_cache: Vec<f32>,
    pub v_cache: Vec<f32>,
    pub seq_len: usize,
}

impl BonsaiAttnLayerState {
    /// Truncate GQA KV cache cursor back to `target_seq_len` (O(1), zero ghost KV entries).
    pub fn truncate_to(
        &mut self,
        target_seq_len: usize,
        kv_stride: usize,
    ) -> Result<(), InferenceError> {
        if target_seq_len > self.seq_len {
            return Err(engine_err(format!(
                "KV cache truncate target {target_seq_len} > current seq_len {}",
                self.seq_len
            )));
        }
        let target_elems = target_seq_len
            .checked_mul(kv_stride)
            .ok_or_else(|| engine_err("KV cache truncate element overflow"))?;
        if target_elems > self.k_cache.len() || target_elems > self.v_cache.len() {
            return Err(engine_err(format!(
                "KV cache truncate target_elems {target_elems} exceeds cache lens ({}, {})",
                self.k_cache.len(),
                self.v_cache.len()
            )));
        }
        self.k_cache.truncate(target_elems);
        self.v_cache.truncate(target_elems);
        self.seq_len = target_seq_len;
        Ok(())
    }

    pub fn state_bit_eq(&self, other: &Self) -> bool {
        self.seq_len == other.seq_len
            && self.k_cache.len() == other.k_cache.len()
            && self.v_cache.len() == other.v_cache.len()
            && self
                .k_cache
                .iter()
                .zip(other.k_cache.iter())
                .all(|(&a, &b)| a.to_bits() == b.to_bits())
            && self
                .v_cache
                .iter()
                .zip(other.v_cache.iter())
                .all(|(&a, &b)| a.to_bits() == b.to_bits())
    }
}

#[derive(Clone, Debug)]
enum BonsaiLayerState {
    Gdn(BonsaiGdnLayerState),
    FullAttn(BonsaiAttnLayerState),
}

/// Isolated replay of one layer, starting at position zero. Feed the complete
/// prefix in the original pass order. The caller authenticates both boundaries.
/// Use a local backend. Drop the replay if an operation fails.
pub struct BonsaiLayerReplay<'a> {
    model: &'a BonsaiGgufModel,
    layer: &'a BonsaiLayerWeights,
    state: BonsaiLayerState,
    pos: usize,
}

impl BonsaiLayerState {
    fn fresh(cfg: &BonsaiConfig, lw: &BonsaiLayerWeights, ccfg: ChunkBufConfig) -> Self {
        match (&lw.mixer, lw.mixer_mode) {
            (BonsaiMixerWeights::FullAttn(_), _) => Self::FullAttn(BonsaiAttnLayerState::default()),
            (BonsaiMixerWeights::Gdn(_), MixerMode::ChunkedPowerRetentionP2 { chunk_size }) => {
                Self::Gdn(BonsaiGdnLayerState::new_power_retention(cfg, chunk_size))
            }
            (BonsaiMixerWeights::Gdn(_), _) => Self::Gdn(BonsaiGdnLayerState::new_chunkbuf(cfg, ccfg)),
        }
    }
}

impl<'a> BonsaiLayerReplay<'a> {
    pub fn new(model: &'a BonsaiGgufModel, index: usize, cfg: ChunkBufConfig) -> Result<Self, InferenceError> {
        let layer = model.layers.get(index).ok_or_else(|| engine_err("invalid replay layer"))?;
        Ok(Self {
            model,
            layer,
            state: BonsaiLayerState::fresh(&model.config, layer, cfg),
            pos: 0,
        })
    }

    pub fn advance<B: BonsaiProjectionBackend>(
        &mut self,
        backend: &mut B,
        x: &[f32],
    ) -> Result<Vec<f32>, InferenceError> {
        let width = self.model.config.hidden_size;
        if width == 0 || x.is_empty() || x.len() % width != 0 || x.iter().any(|v| !v.is_finite()) {
            return Err(engine_err("invalid replay boundary"));
        }
        let rows = x.len() / width;
        let end = self.pos.checked_add(rows).ok_or_else(|| engine_err("position overflow"))?;
        backend.begin_step(rows)?;
        let y = run_layer_mode(
            self.model, backend, self.layer, &mut self.state, x, rows, self.pos,
            TokenMathMode::Portable, None, false,
        )?;
        if let BonsaiLayerState::Gdn(g) = &self.state {
            if matches!(&g.mode, GdnStateMode::ChunkBuf(cb) if cb.wraps != 0) {
                return Err(engine_err("ChunkBuf wrap during replay"));
            }
        }
        if y.len() != x.len() || y.iter().any(|v| !v.is_finite()) {
            return Err(engine_err("invalid replay output"));
        }
        self.pos = end;
        Ok(y)
    }
}

/// Multi-token decode state across all trunk layers (+ optional `blk.64` MTP KV cache).
#[derive(Clone, Debug)]
pub struct BonsaiModelState {
    layers: Vec<BonsaiLayerState>,
    mtp_kv: Option<BonsaiAttnLayerState>,
    pub pos: usize,
}

impl BonsaiModelState {
    fn new_with_gdn(cfg: &BonsaiConfig, make_gdn: impl Fn() -> BonsaiGdnLayerState) -> Self {
        let layers = (0..cfg.num_layers)
            .map(|l| {
                if cfg.is_full_attention(l) {
                    BonsaiLayerState::FullAttn(BonsaiAttnLayerState::default())
                } else {
                    BonsaiLayerState::Gdn(make_gdn())
                }
            })
            .collect();
        let mtp_kv = cfg.mtp.as_ref().map(|_| BonsaiAttnLayerState::default());
        Self {
            layers,
            mtp_kv,
            pos: 0,
        }
    }

    /// Production recurrent state using reciprocal-free `ChunkBuf(W = 32)` GDN + GQA KV caches.
    pub fn new_chunkbuf(cfg: &BonsaiConfig, ccfg: ChunkBufConfig) -> Self {
        Self::new_with_gdn(cfg, || BonsaiGdnLayerState::new_chunkbuf(cfg, ccfg))
    }

    /// Model-aware recurrent state: initializes `PowerRetentionChunkState` for `Algebraic3`
    /// `ChunkedPowerRetentionP2` layers and `ChunkBuf(W = 32)` for stock GDN layers.
    pub fn new_for_model(model: &BonsaiGgufModel, ccfg: ChunkBufConfig) -> Self {
        let cfg = &model.config;
        let layers = model
            .layers
            .iter()
            .map(|lw| BonsaiLayerState::fresh(cfg, lw, ccfg))
            .collect();
        let mtp_kv = cfg.mtp.as_ref().map(|_| BonsaiAttnLayerState::default());
        Self {
            layers,
            mtp_kv,
            pos: 0,
        }
    }

    /// Exact FP32 GDN reference state (for parity testing against `ChunkBuf` + `StreamReinsPIRe`).
    pub fn new_exact_fp32(cfg: &BonsaiConfig) -> Self {
        Self::new_with_gdn(cfg, || BonsaiGdnLayerState::new_exact_fp32(cfg))
    }

    /// Whether any GDN layer carries the `ExactFp32` reference state.
    pub fn uses_exact_fp32_gdn(&self) -> bool {
        self.layers.iter().any(|st| {
            matches!(st, BonsaiLayerState::Gdn(g) if matches!(g.mode, GdnStateMode::ExactFp32(_)))
        })
    }

    /// Total number of `ChunkBuf` wrap-arounds observed across all GDN layers (always `0`!).
    pub fn total_gdn_wraps(&self) -> u64 {
        self.layers
            .iter()
            .map(|st| match st {
                BonsaiLayerState::Gdn(g) => match &g.mode {
                    GdnStateMode::ChunkBuf(cb) => cb.wraps as u64,
                    GdnStateMode::ExactFp32(_) | GdnStateMode::PowerRetention(_) => 0,
                },
                BonsaiLayerState::FullAttn(_) => 0,
            })
            .sum()
    }

    /// Current committed sequence length of the optional `blk.64` MTP KV cache.
    pub fn mtp_kv_len(&self) -> Option<usize> {
        self.mtp_kv.as_ref().map(|kv| kv.seq_len)
    }

    /// Truncate the optional `blk.64` MTP KV cache back to `target_seq_len` (zero ghost entries).
    pub fn rollback_mtp_kv(
        &mut self,
        cfg: &BonsaiConfig,
        target_seq_len: usize,
    ) -> Result<(), InferenceError> {
        let kv = self
            .mtp_kv
            .as_mut()
            .ok_or_else(|| engine_err("state has no MTP KV cache"))?;
        kv.truncate_to(target_seq_len, cfg.attn_kv_dim())
    }

    /// Roll back every trunk layer (`ChunkBufClear` GDN, causal `conv1d`, GQA KV cache) and the
    /// RoPE position cursor to `checkpoint.prev_pos + accepted_tokens` (`0 <= accepted_tokens <= T`),
    /// leaving zero drift and zero ghost state from rejected draft tokens `accepted_tokens..T`.
    pub fn rollback_speculative(
        &mut self,
        checkpoint: BonsaiSpecStepCheckpoint,
        accepted_tokens: usize,
    ) -> Result<(), InferenceError> {
        if accepted_tokens > checkpoint.batch_rows {
            return Err(engine_err(format!(
                "rollback accepted_tokens {accepted_tokens} > batch_rows {}",
                checkpoint.batch_rows
            )));
        }
        if self.pos != checkpoint.prev_pos + checkpoint.batch_rows {
            return Err(engine_err(format!(
                "BonsaiModelState pos {} diverged from checkpoint ({} + {})",
                self.pos, checkpoint.prev_pos, checkpoint.batch_rows
            )));
        }
        if self.layers.len() != checkpoint.layers.len() {
            return Err(engine_err("BonsaiModelState layer count mismatch with checkpoint"));
        }
        for (st, tr) in self.layers.iter_mut().zip(checkpoint.layers.into_iter()) {
            match (st, tr) {
                (BonsaiLayerState::Gdn(gst), LayerSpecTrace::Gdn(gt)) => {
                    gst.rollback_speculative(gt, accepted_tokens)?;
                }
                (BonsaiLayerState::FullAttn(kv), LayerSpecTrace::FullAttn(at)) => {
                    kv.truncate_to(at.prev_seq_len + accepted_tokens, at.kv_stride)?;
                }
                _ => return Err(engine_err("layer state / rollback trace kind mismatch")),
            }
        }
        self.pos = checkpoint.prev_pos + accepted_tokens;
        Ok(())
    }

    /// Bit-for-bit equality check across every trunk layer (`ChunkBufClear` / FP32 GDN + `conv1d`
    /// tail + GQA KV caches) and RoPE position cursor (optionally checking `mtp_kv` when `include_mtp`).
    pub fn state_bit_eq(&self, other: &Self, include_mtp: bool) -> bool {
        if self.pos != other.pos || self.layers.len() != other.layers.len() {
            return false;
        }
        let layers_eq = self.layers.iter().zip(other.layers.iter()).all(|(a, b)| match (a, b) {
            (BonsaiLayerState::Gdn(ga), BonsaiLayerState::Gdn(gb)) => ga.state_bit_eq(gb),
            (BonsaiLayerState::FullAttn(ka), BonsaiLayerState::FullAttn(kb)) => ka.state_bit_eq(kb),
            _ => false,
        });
        if !layers_eq {
            return false;
        }
        if include_mtp {
            match (&self.mtp_kv, &other.mtp_kv) {
                (Some(a), Some(b)) => a.state_bit_eq(b),
                (None, None) => true,
                _ => false,
            }
        } else {
            true
        }
    }
}

// -----------------------------------------------------------------------------------------------
// Pluggable Projection Backends
// -----------------------------------------------------------------------------------------------

/// Pluggable projection executor for every `PTQ1_0` projection in the Bonsai trunk, `blk.64` MTP
/// head, and (optionally) `lm_head`.
pub trait BonsaiProjectionBackend {
    /// Register / pre-setup `weight` (idempotent).
    fn prepare_weight(&mut self, weight: &BonsaiPtq1Weight) -> Result<(), InferenceError>;

    /// Optional wavefront hook invoked once before a `rows`-token forward pass so the backend can
    /// prestage one fresh `StreamSession` across all registered trunk projections in parallel.
    fn begin_step(&mut self, _rows: usize) -> Result<(), InferenceError> {
        Ok(())
    }

    /// Optional subset-prestage hook (e.g. `blk.64` MTP drafting). If an active session already
    /// holds unused prestaged masks for every weight in `weights`, the backend may reuse that
    /// session without uploading another `KskUpload`; otherwise it stages one fresh single-KSK
    /// session strictly for `weights`.
    fn begin_step_for_weights(
        &mut self,
        _weights: &[&BonsaiPtq1Weight],
        _rows: usize,
    ) -> Result<(), InferenceError> {
        Ok(())
    }

    /// Evaluate `Y = X_rot * W^T` where `x_rot` (`rows x weight.k`) is already Hadamard-rotated.
    fn project_rotated(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError>;

    /// Accumulated telemetry.
    fn stats(&self) -> BonsaiProjStats;
}

/// Cleartext exact FP32 reference backend (`trit * f16_scale` without scale or activation quantization).
#[derive(Clone, Debug, Default)]
pub struct ClearFp32Backend {
    stats: BonsaiProjStats,
}

impl BonsaiProjectionBackend for ClearFp32Backend {
    fn prepare_weight(&mut self, _weight: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }

    fn project_rotated(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let t0 = Instant::now();
        let out = weight.apply_fp32_rows(x_rot, rows)?;
        self.stats.projections += 1;
        self.stats.infer_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(out)
    }

    fn stats(&self) -> BonsaiProjStats {
        self.stats
    }
}

/// Compute the largest `limb_max in 1..=127` and constant public limb count `n_limbs` strictly
/// from public `(lp, q_max)` (NEVER reading secret activation norms!). Guarantees `lp.check_window`
/// passes for every activation vector in `[-q_max, q_max]^K` and leaks zero bits of secret norms.
pub fn public_balanced_radix_plan(
    lp: &StreamLayerParams,
    q_max: i32,
) -> Result<(i8, usize, i64), InferenceError> {
    let window = u128::try_from(lp.msg_abs_max).unwrap_or(0);
    if window == 0 || q_max <= 0 {
        return Err(engine_err("StreamReinsPIRe invalid public window or q_max"));
    }
    let k_u = lp.k as u128;
    let l1_u = u128::from(lp.col_l1_max);
    let l2_u = u128::from(lp.col_l2sq_max);
    let w2 = window.saturating_mul(window);
    let cap_hi = q_max.min(127) as i8;
    let mut lmax_opt = None;
    for cand in (1..=cap_hi).rev() {
        let c = cand as u128;
        let ok_l1 = c.saturating_mul(l1_u) <= window;
        let ok_l2 = k_u.saturating_mul(c * c).saturating_mul(l2_u) <= w2;
        if ok_l1 || ok_l2 {
            lmax_opt = Some(cand);
            break;
        }
    }
    let lmax = lmax_opt.ok_or_else(|| {
        engine_err(format!(
            "StreamReinsPIRe public window too small for layer {} (K={}, msg_abs_max={}, col_l1_max={}, col_l2sq_max={})",
            lp.layer, lp.k, lp.msg_abs_max, lp.col_l1_max, lp.col_l2sq_max
        ))
    })?;
    let lm = i64::from(lmax);
    let base = 2 * lm + 1;
    let mut n_limbs = 1usize;
    let mut cap = lm;
    while cap < i64::from(q_max) {
        n_limbs += 1;
        cap = cap.saturating_mul(base).saturating_add(lm);
    }
    Ok((lmax, n_limbs, base))
}

/// Split `qa.data` into balanced-radix `i8` limbs using the strictly-public worst-case plan
/// [`public_balanced_radix_plan`] (zero secret-dependent limb count!).
pub fn choose_balanced_radix_limbs(
    lp: &StreamLayerParams,
    qa: &QuantizedActivations,
    fixed_n_limbs: Option<usize>,
) -> Result<(Vec<i8>, usize, i64, i8), InferenceError> {
    let (lmax, n_limbs_pub, base_pub) = public_balanced_radix_plan(lp, qa.q_max)?;
    let (mut limbs, mut n_limbs, base) =
        split_balanced_radix_i8(&qa.data, qa.rows, qa.k, qa.q_max, lmax)?;
    debug_assert_eq!((n_limbs, base), (n_limbs_pub, base_pub));
    if let Some(target_p) = fixed_n_limbs {
        if n_limbs > target_p {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "layer {} requires {n_limbs} public limbs > prestaged {target_p}",
                lp.layer
            )));
        }
        if n_limbs < target_p {
            limbs.resize(target_p * qa.rows * qa.k, 0i8);
            n_limbs = target_p;
        }
    }
    lp.check_window(&limbs)?;
    Ok((limbs, n_limbs, base, lmax))
}

/// Compute the constant public worst-case limb count for `q_max` under `lp`.
fn worst_case_limbs_for_layer(lp: &StreamLayerParams, q_max: i32) -> Result<usize, InferenceError> {
    Ok(public_balanced_radix_plan(lp, q_max)?.1)
}

struct PreparedStreamLayer {
    int_weight: IntWeight,
    server: StreamServerLayer,
    mask_public: StreamMaskPublic,
    /// Guarded so a burned sketch can be retired and refreshed immediately on tamper rejection.
    sketch: Mutex<DirectStreamSketch>,
}

struct ActiveWavefrontStep {
    rows: usize,
    n_limbs: usize,
    session: StreamSession,
    prestaged: HashMap<String, PrestagedMask>,
}

/// Shared worst-case `i16` balanced-radix planner for both unpacked/packed `StreamLayerParams`
/// and `BsgsSubringLayerParams` (strictly public; zero secret activation dependence).
fn public_balanced_radix_plan_i16_raw(
    tag: &str,
    layer: u64,
    k: usize,
    msg_abs_max: i64,
    col_l1_max: u64,
    col_l2sq_max: u64,
    q_max: i32,
) -> Result<(i16, usize, i64), InferenceError> {
    let window = u128::try_from(msg_abs_max).unwrap_or(0);
    if window == 0 || q_max <= 0 || q_max > i32::from(i16::MAX) {
        return Err(engine_err(format!("{tag} invalid public i16 window or q_max")));
    }
    let k_u = k as u128;
    let l1_u = u128::from(col_l1_max);
    let l2_u = u128::from(col_l2sq_max);
    let w2 = window.saturating_mul(window);
    let fits = |cand: i32| -> bool {
        let c = cand as u128;
        c.saturating_mul(l1_u) <= window || k_u.saturating_mul(c * c).saturating_mul(l2_u) <= w2
    };
    let lmax = if fits(q_max) {
        q_max as i16
    } else {
        let (mut lo, mut hi) = (0i32, q_max);
        while lo + 1 < hi {
            let mid = lo + (hi - lo) / 2;
            if fits(mid) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        if lo == 0 {
            return Err(engine_err(format!(
                "{tag} public i16 window too small for layer {layer} (K={k}, msg_abs_max={msg_abs_max})"
            )));
        }
        lo as i16
    };
    let lm = i64::from(lmax);
    let base = 2 * lm + 1;
    let mut n_limbs = 1usize;
    let mut cap = lm;
    while cap < i64::from(q_max) {
        n_limbs += 1;
        cap = cap.saturating_mul(base).saturating_add(lm);
    }
    Ok((lmax, n_limbs, base))
}

/// Public worst-case `i16` balanced-radix plan derived strictly from `(lp, q_max)` (zero secret
/// activation dependence). Unlike the `i8`-clamped plan, encodes `q_max` directly in `n_limbs = 1`
/// whenever `q_max` fits `lp.msg_abs_max`, halving both uplink and downlink traffic on real Bonsai
/// `ColMaxNorm7` layers at `act_bits = 10` (`q_max = 511`).
pub fn public_balanced_radix_plan_i16(
    lp: &StreamLayerParams,
    q_max: i32,
) -> Result<(i16, usize, i64), InferenceError> {
    public_balanced_radix_plan_i16_raw(
        "StreamReinsPIRe",
        lp.layer,
        lp.k,
        lp.msg_abs_max,
        lp.col_l1_max,
        lp.col_l2sq_max,
        q_max,
    )
}

/// Public worst-case `i16` balanced-radix plan for `BSGS-Epoch-StreamReinsPIRe`, derived strictly
/// from public `(lp, q_max)` (zero secret activation norm leakage).
pub fn public_balanced_radix_plan_bsgs_i16(
    lp: &BsgsSubringLayerParams,
    q_max: i32,
) -> Result<(i16, usize, i64), InferenceError> {
    public_balanced_radix_plan_i16_raw(
        "BSGS StreamReinsPIRe",
        lp.layer,
        lp.k,
        lp.msg_abs_max,
        lp.col_l1_max,
        lp.col_l2sq_max,
        q_max,
    )
}

/// Split quantized `i16` activations (`rows x k`) into `n_limbs` balanced-radix `i16` slices
/// (`limb_idx * rows * k + r * k + c`). Zero-division fast path when `n_limbs == 1`.
pub fn split_balanced_radix_i16(
    data: &[i16],
    rows: usize,
    k: usize,
    lmax: i16,
    n_limbs: usize,
    base: i64,
) -> Result<Vec<i16>, InferenceError> {
    if data.len() != rows * k || n_limbs == 0 {
        return Err(engine_err("split_balanced_radix_i16 shape mismatch"));
    }
    if n_limbs == 1 {
        return Ok(data.to_vec());
    }
    let lm = i64::from(lmax);
    let stride = rows * k;
    let mut out = vec![0i16; n_limbs * stride];
    for idx in 0..stride {
        let mut v = i64::from(data[idx]);
        for p in 0..n_limbs {
            let rem = v.rem_euclid(base);
            let d = if rem > lm { rem - base } else { rem };
            out[p * stride + idx] = d as i16;
            v = (v - d) / base;
        }
        if v != 0 {
            return Err(engine_err("split_balanced_radix_i16 residual overflow"));
        }
    }
    Ok(out)
}

struct PreparedPackedStreamLayer {
    int_weight: IntWeight,
    server: PackedStreamServerLayer,
    mask_public: StreamMaskPublic,
    sketch: Mutex<PackedDirectStreamSketch>,
}

struct ActivePackedStep {
    packed_rows: usize,
    session: StreamSession,
    prestaged: HashMap<String, PackedPrestagedMask>,
}

enum PayWordBackend {
    Tab {
        payer: CheckpointedTabPayer,
        verifier: TabTickVerifier,
    },
    ShieldedPool5 {
        payer: ShieldedPayWordPayer,
        verifier: ShieldedPayWordVerifier,
    },
}

/// Stateful post-quantum `PayWord` micropayment tick session coupled to a confidential
/// `StreamReinsPIRe` backend or stapled verification loop.
///
/// Supports both `DRGTAB01` (`Keccak-256`) tabs and `DRGPOOL5` `ShieldedPayWord` (`DRGPAYW/v1`,
/// `TurboSHAKE128` chain settling via opcode 102 `SETTLE_OR_REFUND_POOL5_PAYWORD`), emitting the
/// exact same `108 B` `DTIK0001` wire frames **strictly after** pre-decrypt sketch or whole-pass
/// `VerifiedReplay` verification passes, and releasing `0` ticks whenever a worker response is
/// tampered or rejected.
pub struct TabTickSession {
    backend: PayWordBackend,
    released_ticks: u32,
    verified_ticks: u32,
    blocked_on_tamper: u32,
    last_tick: Option<TabTickFrame>,
}

impl TabTickSession {
    /// Construct a paired `DRGTAB01` payer + verifier PayWord session bound to
    /// `(tab_id, allowance_id, chain_id)`.
    pub fn new(
        tab_id: TabDigest32,
        allowance_id: TabDigest32,
        chain_id: TabDigest32,
        max_ticks: u32,
        unit_price: u64,
        pay_seed: TabDigest32,
    ) -> Result<Self, InferenceError> {
        let (payer, pay_root) =
            CheckpointedTabPayer::new(tab_id, allowance_id, chain_id, max_ticks, pay_seed)
                .map_err(|e| engine_err(format!("TabTickSession payer init failed: {e}")))?;
        let verifier = TabTickVerifier::new(
            tab_id,
            allowance_id,
            chain_id,
            pay_root,
            max_ticks,
            unit_price,
            DEFAULT_MAX_STEP_TICKS,
        )
        .map_err(|e| engine_err(format!("TabTickSession verifier init failed: {e}")))?;
        Ok(Self {
            backend: PayWordBackend::Tab { payer, verifier },
            released_ticks: 0,
            verified_ticks: 0,
            blocked_on_tamper: 0,
            last_tick: None,
        })
    }

    /// Construct a paired `DRGPOOL5` `ShieldedPayWord` (`DRGPAYW/v1`) payer + verifier session
    /// emitting `108 B` `DTIK0001` frames settleable into `DRGPOOL5` via opcode 102.
    #[allow(clippy::too_many_arguments)]
    pub fn new_shielded_pool5(
        pay_seed: TabDigest32,
        pool_scope: TabDigest32,
        max_ticks: u32,
        unit_price: u64,
        expiry_slot: u64,
        payee_owner_root: TabDigest32,
        payer_refund_owner_root: TabDigest32,
    ) -> Result<Self, InferenceError> {
        let payer = ShieldedPayWordPayer::new(
            pay_seed,
            pool_scope,
            u64::from(max_ticks),
            unit_price,
            expiry_slot,
            payee_owner_root,
            payer_refund_owner_root,
        )
        .map_err(|e| engine_err(format!("ShieldedPayWord payer init failed: {e:?}")))?;
        let verifier = ShieldedPayWordVerifier::new(
            *payer.terms(),
            pool_scope,
            DEFAULT_MAX_STEP_TICKS,
        )
        .map_err(|e| engine_err(format!("ShieldedPayWord verifier init failed: {e:?}")))?;
        Ok(Self {
            backend: PayWordBackend::ShieldedPool5 { payer, verifier },
            released_ticks: 0,
            verified_ticks: 0,
            blocked_on_tamper: 0,
            last_tick: None,
        })
    }

    /// Construct a fresh OS-CSPRNG seeded `DRGTAB01` `TabTickSession` with `max_ticks` ticks at `unit_price`.
    pub fn ephemeral_os_seeded(max_ticks: u32, unit_price: u64) -> Result<Self, InferenceError> {
        let entropy = SeedSource::OsEntropy;
        let tab_id = entropy.draw(b"dreggference/tab-session/tab-id");
        let allowance_id = entropy.draw(b"dreggference/tab-session/allowance-id");
        let chain_id = entropy.draw(b"dreggference/tab-session/chain-id");
        let pay_seed = entropy.draw(b"dreggference/tab-session/pay-seed");
        Self::new(tab_id, allowance_id, chain_id, max_ticks, unit_price, pay_seed)
    }

    /// Construct a fresh OS-CSPRNG seeded `DRGPOOL5` `ShieldedPayWord` session.
    pub fn ephemeral_shielded_pool5_os_seeded(
        max_ticks: u32,
        unit_price: u64,
        expiry_slot: u64,
    ) -> Result<Self, InferenceError> {
        let entropy = SeedSource::OsEntropy;
        let pay_seed = entropy.draw(b"dreggference/shielded-payword/pay-seed");
        let pool_scope = entropy.draw(b"dreggference/shielded-payword/pool-scope");
        let payee_owner_root = entropy.draw(b"dreggference/shielded-payword/payee-owner");
        let payer_refund_owner_root = entropy.draw(b"dreggference/shielded-payword/payer-refund");
        Self::new_shielded_pool5(
            pay_seed,
            pool_scope,
            max_ticks,
            unit_price,
            expiry_slot,
            payee_owner_root,
            payer_refund_owner_root,
        )
    }

    fn issue_and_verify_next_tick(&mut self) -> Result<TabTickFrame, InferenceError> {
        let (frame, delta) = match &mut self.backend {
            PayWordBackend::Tab { payer, verifier } => {
                let frame = payer
                    .next_tick()
                    .map_err(|e| engine_err(format!("TabTickSession payer exhausted/failed: {e}")))?;
                let wire = frame.to_wire_bytes();
                let delta = verifier
                    .verify_wire_tick(&wire)
                    .map_err(|e| engine_err(format!("TabTickSession worker verify failed: {e}")))?;
                (frame, delta)
            }
            PayWordBackend::ShieldedPool5 { payer, verifier } => {
                let next_tick = self
                    .released_ticks
                    .checked_add(1)
                    .ok_or_else(|| engine_err("ShieldedPayWord tick counter overflow"))?;
                let frame = payer
                    .issue_tick(next_tick)
                    .map_err(|e| engine_err(format!("ShieldedPayWord payer exhausted/failed: {e:?}")))?;
                let wire = frame.to_wire_bytes();
                let delta = verifier
                    .verify_wire_tick(&wire)
                    .map_err(|e| engine_err(format!("ShieldedPayWord worker verify failed: {e:?}")))?;
                (frame, delta)
            }
        };
        debug_assert_eq!(delta, 1);
        self.released_ticks = self.released_ticks.saturating_add(1);
        self.verified_ticks = self.verified_ticks.saturating_add(delta);
        self.last_tick = Some(frame);
        Ok(frame)
    }

    /// Release 1 sequential PayWord tick preimage only after a verified receipt and a successful
    /// sketch/decrypt result are presented together.
    pub fn release_verified_tick(
        &mut self,
        verified: VerifiedReceipt,
        sketch_pass: SketchVerifiedOutput,
    ) -> Result<TabTickFrame, InferenceError> {
        let _payment = verified
            .bind_decrypted_output(sketch_pass)
            .map_err(|e| engine_err(e.to_string()))?;
        self.issue_and_verify_next_tick()
    }

    /// Release 1 sequential PayWord tick preimage for a stapled step, ONLY for a whole-pass
    /// verdict from [`StapledReplayVerifier::verify_next_step`]. A projections-only verdict
    /// ([`TransitionRegime::AuditableSpotCheckProjections`]) records a tamper block and releases
    /// `0` ticks: it does not bind the sampled token to the prompt.
    pub fn release_stapled_verified_tick(
        &mut self,
        verdict: &StapledVerdict,
    ) -> Result<TabTickFrame, InferenceError> {
        if !verdict.proves_whole_pass() {
            self.record_tamper_blocked();
            return Err(engine_err(
                "stapled proof rejected before PayWord tick release: verdict is projections-only, \
                 not whole-pass replay",
            ));
        }
        self.issue_and_verify_next_tick()
    }

    /// Record a tampered/rejected worker response without emitting any PayWord preimage (`0` ticks).
    pub fn record_tamper_blocked(&mut self) {
        self.blocked_on_tamper = self.blocked_on_tamper.saturating_add(1);
    }

    #[inline]
    pub fn is_shielded_pool5(&self) -> bool {
        matches!(self.backend, PayWordBackend::ShieldedPool5 { .. })
    }

    #[inline]
    pub fn shielded_terms(&self) -> Option<&Pool5PayWordChannelTerms> {
        match &self.backend {
            PayWordBackend::ShieldedPool5 { payer, .. } => Some(payer.terms()),
            PayWordBackend::Tab { .. } => None,
        }
    }

    #[inline]
    pub fn released_ticks(&self) -> u32 {
        self.released_ticks
    }

    #[inline]
    pub fn verified_ticks(&self) -> u32 {
        self.verified_ticks
    }

    #[inline]
    pub fn blocked_on_tamper(&self) -> u32 {
        self.blocked_on_tamper
    }

    #[inline]
    pub fn remaining_ticks(&self) -> u32 {
        match &self.backend {
            PayWordBackend::Tab { payer, .. } => payer.remaining_ticks(),
            PayWordBackend::ShieldedPool5 { payer, .. } => {
                (payer.terms().max_ticks as u32).saturating_sub(self.released_ticks)
            }
        }
    }

    #[inline]
    pub fn pay_root(&self) -> TabDigest32 {
        match &self.backend {
            PayWordBackend::Tab { payer, .. } => payer.pay_root(),
            PayWordBackend::ShieldedPool5 { payer, .. } => payer.terms().pay_root,
        }
    }

    #[inline]
    pub fn chain_id(&self) -> TabDigest32 {
        match &self.backend {
            PayWordBackend::Tab { payer, .. } => payer.chain_id(),
            PayWordBackend::ShieldedPool5 { payer, .. } => payer.terms().chan_domain(),
        }
    }

    #[inline]
    pub fn max_ticks(&self) -> u32 {
        match &self.backend {
            PayWordBackend::Tab { payer, .. } => payer.max_ticks(),
            PayWordBackend::ShieldedPool5 { payer, .. } => payer.terms().max_ticks as u32,
        }
    }

    #[inline]
    pub fn unit_price(&self) -> u64 {
        match &self.backend {
            PayWordBackend::Tab { verifier, .. } => verifier.unit_price(),
            PayWordBackend::ShieldedPool5 { payer, .. } => payer.terms().unit_price,
        }
    }

    #[inline]
    pub fn accrued_payout(&self) -> Result<u64, InferenceError> {
        match &self.backend {
            PayWordBackend::Tab { verifier, .. } => verifier
                .accrued_payout()
                .map_err(|e| engine_err(format!("TabTickSession payout overflow: {e}"))),
            PayWordBackend::ShieldedPool5 { payer, .. } => u64::from(self.verified_ticks)
                .checked_mul(payer.terms().unit_price)
                .ok_or_else(|| engine_err("ShieldedPayWord payout overflow")),
        }
    }

    #[inline]
    pub fn current_voucher(&self) -> TabTickVoucher {
        match &self.backend {
            PayWordBackend::Tab { verifier, .. } => verifier.current_voucher(),
            PayWordBackend::ShieldedPool5 { verifier, .. } => verifier.current_voucher(),
        }
    }

    #[inline]
    pub fn last_tick(&self) -> Option<TabTickFrame> {
        self.last_tick
    }

    #[inline]
    pub fn verifier(&self) -> Option<&TabTickVerifier> {
        match &self.backend {
            PayWordBackend::Tab { verifier, .. } => Some(verifier),
            PayWordBackend::ShieldedPool5 { .. } => None,
        }
    }

    #[inline]
    pub fn shielded_verifier(&self) -> Option<&ShieldedPayWordVerifier> {
        match &self.backend {
            PayWordBackend::ShieldedPool5 { verifier, .. } => Some(verifier),
            PayWordBackend::Tab { .. } => None,
        }
    }
}

// -----------------------------------------------------------------------------------------------
// `Dispute58` `QAUTH` + `SignedStreamReceipt` Recording & Court Evidence Capture
// -----------------------------------------------------------------------------------------------

/// Configuration enabling canonical 58-bit `Dispute58` `QAUTH` (`DRGCHN/QAUTH/v1`) and
/// `SignedStreamReceipt` (`DRGCHN/SRCPT/v1`) recording on a confidential Bonsai backend.
#[derive(Clone)]
pub struct StreamDisputeConfig {
    /// Channel PDA or bond-direct dispute channel identifier (`32 B`).
    pub channel: [u8; 32],
    /// On-chain `ModelRecord` ID.
    pub model_id: u64,
    /// Per-query fee bound into both `SignedStreamQueryAuth` and `SignedStreamReceipt`.
    pub fee_per_query: u64,
    /// Client Ed25519 signing key for pre-execution `DRGCHN/QAUTH/v1` authorization.
    pub client_sk: SigningKey,
    /// Current Solana slot (sets `QAUTH.min_slot`, worker `issued_slot`, and `observed_slot`).
    pub current_slot: u64,
    /// Maximum allowed slot skew between `issued_slot` and `observed_slot`.
    pub max_slot_skew: u64,
    /// Operator ML-DSA-44 pin. `enable_dispute_recording` fills this from the explicitly supplied
    /// in-process worker key; remote callers must supply the on-chain value themselves.
    pub expected_mldsa44_pk_hash: Option<[u8; 32]>,
    /// When `true`, also retain full [`PendingDispute58Evidence`] bundles for honest accepted
    /// projections (enabling post-hoc audit / honest-exoneration court verification). Rejected
    /// projections ALWAYS capture a complete [`PendingDispute58Evidence`] bundle regardless.
    pub retain_honest_evidence: bool,
}

impl std::fmt::Debug for StreamDisputeConfig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("StreamDisputeConfig")
            .field("model_id", &self.model_id)
            .field("fee_per_query", &self.fee_per_query)
            .field("current_slot", &self.current_slot)
            .field("max_slot_skew", &self.max_slot_skew)
            .field("retain_honest_evidence", &self.retain_honest_evidence)
            .field("client_pubkey", &self.client_sk.verifying_key().to_bytes())
            .finish()
    }
}

/// Stateful `Dispute58` receipt-recording hook shared by [`InProcessStreamReinsPireBackend`],
/// [`DisputeBackedStreamBackend`], and [`TcpDarkPouwWorkerBackend`].
///
/// For every confidential projection:
/// 1. Signs a fresh monotonic [`SignedStreamQueryAuth`] (`QAUTH` binding `query_root`, `ksk_root`,
///    `min_slot`, `seq`, `fee`) before worker execution;
/// 2. Verifies the worker's [`SignedStreamReceipt`] (`DRGCHN/SRCPT/v1`) against `QAUTH` and the
///    wire `b*` BEFORE `DirectStreamSketch` / decryption (`sk_reads == 0` on mismatch);
/// 3. Captures a complete [`PendingDispute58Evidence`] bundle whenever `DirectStreamSketch`
///    rejects a corrupted `Y` (Case B) or corrupted `b*`/packing (Case A) at `sk_reads == 0`.
pub struct StreamDisputeRecorder {
    pub cfg: StreamDisputeConfig,
    next_seq: u64,
    next_matrix_idx: u32,
    matrix_indices: HashMap<String, u32>,
    verified_receipts: Vec<SignedStreamReceipt>,
    honest_evidence: Vec<PendingDispute58Evidence>,
    pending_disputes: Vec<PendingDispute58Evidence>,
    last_qauth: Option<SignedStreamQueryAuth>,
    last_stream_receipt: Option<SignedStreamReceipt>,
}

impl StreamDisputeRecorder {
    pub fn new(cfg: StreamDisputeConfig) -> Self {
        Self {
            cfg,
            next_seq: 1,
            next_matrix_idx: 0,
            matrix_indices: HashMap::new(),
            verified_receipts: Vec::new(),
            honest_evidence: Vec::new(),
            pending_disputes: Vec::new(),
            last_qauth: None,
            last_stream_receipt: None,
        }
    }

    pub fn register_matrix_index(&mut self, weight_name: &str, matrix_idx: u32) {
        self.matrix_indices.insert(weight_name.to_string(), matrix_idx);
        self.next_matrix_idx = self.next_matrix_idx.max(matrix_idx.saturating_add(1));
    }

    pub fn register_model_weights(&mut self, weights: &[&BonsaiPtq1Weight]) {
        for (idx, w) in weights.iter().enumerate() {
            if !self.matrix_indices.contains_key(&w.name) {
                self.register_matrix_index(&w.name, idx as u32);
            }
        }
    }

    pub fn matrix_idx_for(&mut self, weight_name: &str) -> u32 {
        if let Some(&idx) = self.matrix_indices.get(weight_name) {
            idx
        } else {
            let idx = self.next_matrix_idx;
            self.next_matrix_idx = self.next_matrix_idx.saturating_add(1);
            self.matrix_indices.insert(weight_name.to_string(), idx);
            idx
        }
    }

    pub fn set_current_slot(&mut self, slot: u64) {
        self.cfg.current_slot = slot;
    }

    /// Sign a fresh monotonic `DRGCHN/QAUTH/v1` binding `(channel, seq, query_root, ksk_root, min_slot, fee)`.
    pub fn sign_query_auth(
        &mut self,
        query: &StreamQuery,
        upload: &[KskUpload],
    ) -> Result<SignedStreamQueryAuth, InferenceError> {
        let seq = self.next_seq;
        self.next_seq = self.next_seq.saturating_add(1);
        let auth = SignedStreamQueryAuth::sign(
            self.cfg.channel,
            seq,
            query,
            upload,
            self.cfg.current_slot,
            self.cfg.fee_per_query,
            &self.cfg.client_sk,
        )
        .map_err(engine_err)?;
        self.last_qauth = Some(auth);
        Ok(auth)
    }

    /// Pre-decrypt acceptance gate for a worker's [`SignedStreamReceipt`] against `auth` and `resp`.
    pub fn verify_receipt_pre_decrypt(
        &self,
        auth: &SignedStreamQueryAuth,
        receipt: &SignedStreamReceipt,
        resp: &StreamResponse,
        expected: &StreamReceiptExpectation,
    ) -> Result<Option<VerifiedReceipt>, InferenceError> {
        let r = &receipt.receipt;
        if resp.rows == 0
            || resp.b_star.len() != resp.rows.saturating_mul(resp.n_cols)
            || expected.m_rows as usize != resp.rows
            || expected.model_id != self.cfg.model_id
            || (r.worker, r.model_id, r.matrix_idx, r.m_rows)
                != (expected.worker, expected.model_id, expected.matrix_idx, expected.m_rows)
        {
            return Err(InferenceError::StreamRejected(StreamReject::Direct));
        }
        let Some(non_zero_mldsa44_pin) = self.cfg.expected_mldsa44_pk_hash else {
            receipt
                .verify_against_client_auth(auth, resp, self.cfg.current_slot, self.cfg.max_slot_skew)
                .map_err(|_| InferenceError::StreamRejected(StreamReject::Direct))?;
            return Ok(None);
        };
        let verified = VerifiedReceipt::verify(
            receipt,
            VerifiedReceiptExpectation {
                expected_worker_pk: expected.worker,
                expected_model_id: expected.model_id,
                expected_matrix_idx: expected.matrix_idx,
                expected_m_rows: expected.m_rows,
                non_zero_mldsa44_pin,
                max_slot_skew: self.cfg.max_slot_skew,
            },
            auth,
            resp,
            &SlotClock::manual(self.cfg.current_slot),
        )
        .map_err(|_| InferenceError::StreamRejected(StreamReject::Direct))?;
        Ok(Some(verified))
    }

    pub fn record_rejected(&mut self, evidence: PendingDispute58Evidence) {
        self.last_stream_receipt = Some(evidence.receipt);
        self.pending_disputes.push(evidence);
    }

    pub fn record_accepted(
        &mut self,
        honest_evidence: Option<PendingDispute58Evidence>,
        receipt: SignedStreamReceipt,
    ) {
        self.last_stream_receipt = Some(receipt);
        self.verified_receipts.push(receipt);
        if let Some(ev) = honest_evidence {
            self.honest_evidence.push(ev);
        }
    }

    pub fn pending_disputes(&self) -> &[PendingDispute58Evidence] {
        &self.pending_disputes
    }

    pub fn take_pending_disputes(&mut self) -> Vec<PendingDispute58Evidence> {
        std::mem::take(&mut self.pending_disputes)
    }

    pub fn last_pending_dispute(&self) -> Option<&PendingDispute58Evidence> {
        self.pending_disputes.last()
    }

    pub fn honest_evidence(&self) -> &[PendingDispute58Evidence] {
        &self.honest_evidence
    }

    pub fn verified_receipts(&self) -> &[SignedStreamReceipt] {
        &self.verified_receipts
    }

    pub fn last_qauth(&self) -> Option<&SignedStreamQueryAuth> {
        self.last_qauth.as_ref()
    }

    pub fn last_stream_receipt(&self) -> Option<&SignedStreamReceipt> {
        self.last_stream_receipt.as_ref()
    }
}

/// Off-chain Ed448 `QAUTH` (`291 B`) + `WorkerStreamReceipt` (`371 B`) configuration for TCP
/// `dark-pouw-worker` connections ([`TcpDarkPouwWorkerBackend`]).
pub struct WorkerEd448AuthConfig {
    pub channel: [u8; 32],
    pub model_id: u64,
    pub fee_per_query: u64,
    pub client_sk: Ed448SigningKey,
    pub current_slot: u64,
    pub max_slot_skew: u64,
    /// Operator ML-DSA-44 pin; when present, acceptance returns a non-forgeable VerifiedReceipt.
    pub expected_mldsa44_pk_hash: Option<[u8; 32]>,
    pub retain_honest_evidence: bool,
}

impl std::fmt::Debug for WorkerEd448AuthConfig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WorkerEd448AuthConfig")
            .field("model_id", &self.model_id)
            .field("fee_per_query", &self.fee_per_query)
            .field("current_slot", &self.current_slot)
            .field("max_slot_skew", &self.max_slot_skew)
            .field("retain_honest_evidence", &self.retain_honest_evidence)
            .field("client_pubkey", &self.client_sk.verifying_key())
            .finish()
    }
}

/// Captured off-chain Ed448 worker receipt + `QAUTH` + `(query, ksk_upload, response)` evidence
/// from a TCP `dark-pouw-worker`.
#[derive(Clone)]
pub struct PendingWorkerEd448Evidence {
    pub weight_name: String,
    pub layer_id: u64,
    pub model_id: u64,
    pub matrix_idx: u32,
    pub query_index: usize,
    pub sk_reads_at_capture: u64,
    pub reject_reason: Option<StreamReject>,
    pub auth: WorkerQueryAuth,
    pub receipt: WorkerStreamReceipt,
    pub query: StreamQuery,
    pub ksk_upload: Vec<KskUpload>,
    pub response: StreamResponse,
    pub worker_defense: Option<StreamWorkerDefense>,
}

/// JSON-serializable summary of a captured [`PendingWorkerEd448Evidence`] bundle (`57 B` Ed448
/// keys = 114 hex chars, `114 B` Ed448 signatures = 228 hex chars).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PendingWorkerEd448Summary {
    pub weight_name: String,
    pub layer_id: u64,
    pub model_id: u64,
    pub matrix_idx: u32,
    pub query_index: usize,
    pub m_rows: u32,
    pub dim_k: u32,
    pub dim_n: u32,
    pub sk_reads_at_capture: u64,
    pub rejected: bool,
    pub channel_hex: String,
    pub worker_hex: String,
    pub client_pubkey_hex: String,
    pub seq: u64,
    pub min_slot: u64,
    pub issued_slot: u64,
    pub fee: u64,
    pub query_root_hex: String,
    pub ksk_root_hex: String,
    pub y_root_hex: String,
    pub b_star_root_hex: String,
    pub receipt_digest_hex: String,
    pub worker_sig_hex: String,
    pub qauth_sig_hex: String,
}

fn hex_encode_bytes(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

impl PendingWorkerEd448Evidence {
    /// Strict cryptographic admissibility check on captured Ed448 TCP worker evidence:
    /// verifies worker Ed448 signature, client Ed448 `QAUTH` signature, `(query_root, ksk_root,
    /// b_star_root)` parity with `(query, ksk_upload, response)`, and slot freshness.
    pub fn verify_admissibility(&self, observed_slot: u64, max_skew: u64) -> Result<(), String> {
        let b_root = self
            .response
            .dispute58_b_star_root()
            .ok_or_else(|| "non-canonical or empty StreamResponse b*".to_string())?;
        self.receipt
            .verify_against_client_auth(&self.auth, &b_root, observed_slot, max_skew)
            .map_err(|e| e.to_string())?;
        let q_root = self
            .query
            .dispute58_query_root()
            .ok_or_else(|| "non-canonical query residues in evidence".to_string())?;
        if q_root != self.auth.query_root {
            return Err("evidence query_root mismatch against signed Ed448 QAUTH".into());
        }
        let k_root = ksk_upload_dispute58_root(&self.ksk_upload)
            .ok_or_else(|| "non-canonical KSK residues in evidence".to_string())?;
        if k_root != self.auth.ksk_root {
            return Err("evidence ksk_root mismatch against signed Ed448 QAUTH".into());
        }
        Ok(())
    }

    pub fn challenger<'a>(
        &self,
        model: &'a StreamModelCommitments,
    ) -> Result<StreamDisputeChallenger<'a>, String> {
        StreamDisputeChallenger::new(model, &self.query, &self.ksk_upload, &self.response)
    }

    pub fn to_summary(&self) -> PendingWorkerEd448Summary {
        let r = &self.receipt;
        PendingWorkerEd448Summary {
            weight_name: self.weight_name.clone(),
            layer_id: self.layer_id,
            model_id: self.model_id,
            matrix_idx: self.matrix_idx,
            query_index: self.query_index,
            m_rows: r.m_rows,
            dim_k: self.query.k as u32,
            dim_n: self.response.n_cols as u32,
            sk_reads_at_capture: self.sk_reads_at_capture,
            rejected: self.reject_reason.is_some(),
            channel_hex: hex_encode_bytes(&r.channel),
            worker_hex: hex_encode_bytes(r.worker.as_bytes()),
            client_pubkey_hex: hex_encode_bytes(self.auth.client_pubkey.as_bytes()),
            seq: r.seq,
            min_slot: self.auth.min_slot,
            issued_slot: r.issued_slot,
            fee: r.fee,
            query_root_hex: hex_encode_bytes(&r.query_root),
            ksk_root_hex: hex_encode_bytes(&r.ksk_root),
            y_root_hex: hex_encode_bytes(&r.y_root),
            b_star_root_hex: hex_encode_bytes(&r.b_star_root),
            receipt_digest_hex: hex_encode_bytes(&r.digest()),
            worker_sig_hex: hex_encode_bytes(r.signature.as_bytes()),
            qauth_sig_hex: hex_encode_bytes(self.auth.signature.as_bytes()),
        }
    }
}

/// Stateful Ed448 `WorkerQueryAuth` (`291 B`) + `WorkerStreamReceipt` (`371 B`) recorder for
/// [`TcpDarkPouwWorkerBackend`].
pub struct WorkerEd448ReceiptRecorder {
    pub cfg: WorkerEd448AuthConfig,
    slot_clock: Option<SlotClock>,
    next_seq: u64,
    next_matrix_idx: u32,
    matrix_indices: HashMap<String, u32>,
    verified_receipts: Vec<WorkerStreamReceipt>,
    honest_evidence: Vec<PendingWorkerEd448Evidence>,
    pending_disputes: Vec<PendingWorkerEd448Evidence>,
    last_qauth: Option<WorkerQueryAuth>,
    last_stream_receipt: Option<WorkerStreamReceipt>,
}

impl WorkerEd448ReceiptRecorder {
    pub fn new(cfg: WorkerEd448AuthConfig) -> Self {
        Self {
            cfg,
            slot_clock: None,
            next_seq: 1,
            next_matrix_idx: 0,
            matrix_indices: HashMap::new(),
            verified_receipts: Vec::new(),
            honest_evidence: Vec::new(),
            pending_disputes: Vec::new(),
            last_qauth: None,
            last_stream_receipt: None,
        }
    }

    pub fn register_matrix_index(&mut self, weight_name: &str, matrix_idx: u32) {
        self.matrix_indices.insert(weight_name.to_string(), matrix_idx);
        self.next_matrix_idx = self.next_matrix_idx.max(matrix_idx.saturating_add(1));
    }

    pub fn register_model_weights(&mut self, weights: &[&BonsaiPtq1Weight]) {
        for (idx, w) in weights.iter().enumerate() {
            if !self.matrix_indices.contains_key(&w.name) {
                self.register_matrix_index(&w.name, idx as u32);
            }
        }
    }

    pub fn matrix_idx_for(&mut self, weight_name: &str) -> u32 {
        if let Some(&idx) = self.matrix_indices.get(weight_name) {
            idx
        } else {
            let idx = self.next_matrix_idx;
            self.next_matrix_idx = self.next_matrix_idx.saturating_add(1);
            self.matrix_indices.insert(weight_name.to_string(), idx);
            idx
        }
    }

    pub fn set_current_slot(&mut self, slot: u64) {
        self.cfg.current_slot = slot;
    }

    /// Use the same live source for the signed query floor and receipt freshness.
    pub fn set_slot_clock(&mut self, clock: SlotClock) {
        self.slot_clock = Some(clock);
    }

    fn clock(&self) -> SlotClock {
        self.slot_clock.clone().unwrap_or_else(|| SlotClock::manual(self.cfg.current_slot))
    }

    pub fn sign_query_auth(
        &mut self,
        query: &StreamQuery,
        upload: &[KskUpload],
    ) -> Result<WorkerQueryAuth, InferenceError> {
        let seq = self.next_seq;
        self.next_seq = self.next_seq.saturating_add(1);
        let query_root = query
            .dispute58_query_root()
            .ok_or_else(|| engine_err("failed to build Dispute58 query_root"))?;
        let ksk_root = ksk_upload_dispute58_root(upload)
            .ok_or_else(|| engine_err("failed to build Dispute58 ksk_root"))?;
        let auth = WorkerQueryAuth::sign(
            self.cfg.channel,
            seq,
            query_root,
            ksk_root,
            self.cfg.current_slot.max(self.clock().maybe_refresh()),
            self.cfg.fee_per_query,
            &self.cfg.client_sk,
        );
        self.last_qauth = Some(auth);
        Ok(auth)
    }

    pub fn verify_receipt_pre_decrypt(
        &self,
        auth: &WorkerQueryAuth,
        receipt: &WorkerStreamReceipt,
        resp: &StreamResponse,
        expected: &Ed448StreamReceiptExpectation,
    ) -> Result<Option<VerifiedReceipt>, InferenceError> {
        if resp.rows == 0
            || resp.b_star.len() != resp.rows.saturating_mul(resp.n_cols)
            || expected.m_rows as usize != resp.rows
            || expected.model_id != self.cfg.model_id
            || (receipt.worker, receipt.model_id, receipt.matrix_idx, receipt.m_rows)
                != (expected.worker, expected.model_id, expected.matrix_idx, expected.m_rows)
        {
            return Err(InferenceError::StreamRejected(StreamReject::Direct));
        }
        let Some(non_zero_mldsa44_pin) = self.cfg.expected_mldsa44_pk_hash else {
            let b_root = resp
                .dispute58_b_star_root()
                .ok_or(InferenceError::StreamRejected(StreamReject::Direct))?;
            receipt
                .verify_against_client_auth(auth, &b_root, self.clock().maybe_refresh(), self.cfg.max_slot_skew)
                .map_err(|_| InferenceError::StreamRejected(StreamReject::Direct))?;
            return Ok(None);
        };
        let verified = VerifiedReceipt::verify(
            receipt,
            VerifiedReceiptExpectation {
                expected_worker_pk: expected.worker.0,
                expected_model_id: expected.model_id,
                expected_matrix_idx: expected.matrix_idx,
                expected_m_rows: expected.m_rows,
                non_zero_mldsa44_pin,
                max_slot_skew: self.cfg.max_slot_skew,
            },
            auth,
            resp,
            &self.clock(),
        )
        .map_err(|_| InferenceError::StreamRejected(StreamReject::Direct))?;
        Ok(Some(verified))
    }

    pub fn record_rejected(&mut self, evidence: PendingWorkerEd448Evidence) {
        self.last_stream_receipt = Some(evidence.receipt);
        self.pending_disputes.push(evidence);
    }

    pub fn record_accepted(
        &mut self,
        honest_evidence: Option<PendingWorkerEd448Evidence>,
        receipt: WorkerStreamReceipt,
    ) {
        self.last_stream_receipt = Some(receipt);
        self.verified_receipts.push(receipt);
        if let Some(ev) = honest_evidence {
            self.honest_evidence.push(ev);
        }
    }

    pub fn pending_disputes(&self) -> &[PendingWorkerEd448Evidence] {
        &self.pending_disputes
    }

    pub fn take_pending_disputes(&mut self) -> Vec<PendingWorkerEd448Evidence> {
        std::mem::take(&mut self.pending_disputes)
    }

    pub fn last_pending_dispute(&self) -> Option<&PendingWorkerEd448Evidence> {
        self.pending_disputes.last()
    }

    pub fn honest_evidence(&self) -> &[PendingWorkerEd448Evidence] {
        &self.honest_evidence
    }

    pub fn verified_receipts(&self) -> &[WorkerStreamReceipt] {
        &self.verified_receipts
    }

    pub fn last_qauth(&self) -> Option<&WorkerQueryAuth> {
        self.last_qauth.as_ref()
    }

    pub fn last_stream_receipt(&self) -> Option<&WorkerStreamReceipt> {
        self.last_stream_receipt.as_ref()
    }
}

struct InProcessDisputeHook {
    recorder: StreamDisputeRecorder,
    worker_sk: SigningKey,
    receipt_pq: crate::receipt_pq::ReceiptPqKey,
}

/// Test-only worker corruption mode for exercising Case B (`Y` matmul fraud) and Case A (`b*`
/// packing fraud) inside a live `BonsaiEngine` forward pass.
#[cfg(test)]
#[derive(Clone, Debug)]
pub enum InProcessFaultMode {
    /// Case B matmul corruption: worker lies in `Y[row, col] += delta` AND `b*[row, col] += delta`,
    /// committing the lying `Y` into `SignedStreamReceipt::y_root` while keeping packing consistent.
    CorruptY { row: usize, col: usize, delta: u64 },
    /// Case A packing corruption: worker commits the HONEST `Y` into `SignedStreamReceipt::y_root`
    /// but corrupts `b*[row, col] += delta` so `b* - Y != <h_j, ksk_b>`.
    CorruptBStarPacking { row: usize, col: usize, delta: u64 },
}

/// Test-only targeted fault-injection trigger for `InProcessStreamReinsPireBackend`.
#[cfg(test)]
#[derive(Clone, Debug)]
pub struct InProcessFaultInjection {
    pub target_weight: Option<String>,
    pub target_query_1based: Option<usize>,
    pub mode: InProcessFaultMode,
}

#[cfg(test)]
impl InProcessFaultInjection {
    fn matches(&self, weight_name: &str, query_1based: usize) -> bool {
        let w_ok = self
            .target_weight
            .as_deref()
            .is_none_or(|t| t == weight_name);
        let q_ok = self
            .target_query_1based
            .is_none_or(|q| q == query_1based);
        w_ok && q_ok
    }
}

/// In-process confidential `StreamReinsPIRe` backend running real `StreamServerLayer` +
/// `StreamSession` + pre-decrypt `DirectStreamSketch` verification (`sk_reads == 0` on tamper),
/// with optional `Dispute58` `QAUTH` + `SignedStreamReceipt` recording.
pub struct InProcessStreamReinsPireBackend {
    pub cfg: BonsaiRunConfig,
    prepared: HashMap<String, Arc<PreparedStreamLayer>>,
    packed_prepared: HashMap<(String, usize), Arc<PreparedPackedStreamLayer>>,
    commitments: HashMap<String, Arc<StreamModelCommitments>>,
    next_layer_id: u64,
    active_step: Option<ActiveWavefrontStep>,
    active_packed_step: Option<ActivePackedStep>,
    dispute: Option<InProcessDisputeHook>,
    tab_session: Option<TabTickSession>,
    /// Test-only fault injection (absent in production builds).
    #[cfg(test)]
    fault_injection: Option<InProcessFaultInjection>,
    stats: BonsaiProjStats,
}

impl InProcessStreamReinsPireBackend {
    pub fn new(cfg: BonsaiRunConfig) -> Self {
        Self {
            cfg,
            prepared: HashMap::new(),
            packed_prepared: HashMap::new(),
            commitments: HashMap::new(),
            next_layer_id: 1,
            active_step: None,
            active_packed_step: None,
            dispute: None,
            tab_session: None,
            #[cfg(test)]
            fault_injection: None,
            stats: BonsaiProjStats::default(),
        }
    }

    /// Attach a post-quantum `Tab` / `PayWord` micropayment tick session (builder form).
    pub fn with_tab_tick_session(mut self, session: TabTickSession) -> Self {
        self.tab_session = Some(session);
        self
    }

    /// Enable post-quantum `Tab` / `PayWord` micropayment tick metering on this backend.
    pub fn enable_tab_tick_session(&mut self, session: TabTickSession) {
        self.tab_session = Some(session);
    }

    pub fn tab_tick_session(&self) -> Option<&TabTickSession> {
        self.tab_session.as_ref()
    }

    pub fn tab_tick_session_mut(&mut self) -> Option<&mut TabTickSession> {
        self.tab_session.as_mut()
    }

    /// Attach a `Dispute58` `QAUTH` + `SignedStreamReceipt` recorder (builder form).
    pub fn with_dispute_recording(
        mut self,
        dispute_cfg: StreamDisputeConfig,
        worker_sk: SigningKey,
    ) -> Self {
        self.enable_dispute_recording(dispute_cfg, worker_sk);
        self
    }

    /// Enable canonical `Dispute58` `QAUTH` + `SignedStreamReceipt` recording on this backend.
    pub fn enable_dispute_recording(
        &mut self,
        mut dispute_cfg: StreamDisputeConfig,
        worker_sk: SigningKey,
    ) {
        let receipt_pq = crate::receipt_pq::ReceiptPqKey::from_ed25519(&worker_sk);
        dispute_cfg.expected_mldsa44_pk_hash.get_or_insert_with(|| receipt_pq.pk_hash());
        self.dispute = Some(InProcessDisputeHook {
            recorder: StreamDisputeRecorder::new(dispute_cfg),
            receipt_pq,
            worker_sk,
        });
    }

    pub fn dispute_recorder(&self) -> Option<&StreamDisputeRecorder> {
        self.dispute.as_ref().map(|h| &h.recorder)
    }

    pub fn dispute_recorder_mut(&mut self) -> Option<&mut StreamDisputeRecorder> {
        self.dispute.as_mut().map(|h| &mut h.recorder)
    }

    /// The worker key comes from the pinned in-process worker, not from the receipt under review.
    /// Model/matrix/row metadata are the client's independently captured request coordinates.
    pub fn expected_receipt_for(
        &self,
        evidence: &PendingDispute58Evidence,
    ) -> Option<StreamReceiptExpectation> {
        let hook = self.dispute.as_ref()?;
        Some(StreamReceiptExpectation {
            worker: hook.worker_sk.verifying_key().to_bytes(),
            model_id: hook.recorder.cfg.model_id,
            matrix_idx: evidence.matrix_idx,
            m_rows: u32::try_from(evidence.query.rows).ok()?,
        })
    }

    /// Build (and cache) canonical 2-level `Dispute58` `(W, H'_W)` commitments for `weight`,
    /// bound to the exact `layer_id` and `ColMaxNorm7` `IntWeight` prepared on this backend.
    pub fn commitments_for(
        &mut self,
        weight: &BonsaiPtq1Weight,
    ) -> Result<Arc<StreamModelCommitments>, InferenceError> {
        self.prepare_weight(weight)?;
        if let Some(c) = self.commitments.get(&weight.name) {
            return Ok(Arc::clone(c));
        }
        let prep = Arc::clone(self.prepared.get(&weight.name).expect("prepared"));
        let params = self.cfg.stream_params();
        let commits = StreamModelCommitments::from_bonsai_ptq1(
            &weight.raw_blocks,
            weight.k,
            weight.n,
            &prep.int_weight,
            &params,
            &self.cfg.crs_seed,
            prep.server.public.layer,
        )
        .map_err(engine_err)?;
        let arc = Arc::new(commits);
        self.commitments.insert(weight.name.clone(), Arc::clone(&arc));
        Ok(arc)
    }

    /// Arm test-only tamper injection on the N-th query (`1`-based) to test pre-decrypt rejection.
    #[cfg(test)]
    pub fn set_fault_injection_for_test(&mut self, query_1based: Option<usize>) {
        self.fault_injection = query_1based.map(|q| InProcessFaultInjection {
            target_weight: None,
            target_query_1based: Some(q),
            mode: InProcessFaultMode::CorruptBStarPacking {
                row: 0,
                col: 0,
                delta: 1,
            },
        });
    }

    /// Arm test-only Case B (`CorruptY`) or Case A (`CorruptBStarPacking`) fault injection on a
    /// targeted weight tensor and/or 1-based query index.
    #[cfg(test)]
    pub fn set_detailed_fault_for_test(&mut self, spec: Option<InProcessFaultInjection>) {
        self.fault_injection = spec;
    }

    /// Pre-setup `StreamServerLayer` + `DirectStreamSketch` for all `weights` by batching every
    /// block of every layer through `StreamServerLayer::setup_layers` (native `Z_q` slot engine)
    /// under `dark-pouw`'s bounded resident memory budget.
    pub fn prepare_all_parallel(&mut self, weights: &[&BonsaiPtq1Weight]) -> Result<(), InferenceError> {
        self.cfg.validate()?;
        let t0 = Instant::now();
        let mut seen = HashSet::new();
        let mut missing: Vec<(u64, &BonsaiPtq1Weight)> = Vec::new();
        for &w in weights {
            if !self.prepared.contains_key(&w.name) && seen.insert(w.name.as_str()) {
                let id = self.next_layer_id;
                self.next_layer_id += 1;
                missing.push((id, w));
            }
        }
        if missing.is_empty() {
            return Ok(());
        }
        let params = self.cfg.stream_params();
        let crs = self.cfg.crs_seed;
        let max_rows = self.cfg.max_session_rows;

        let int_weights: Result<Vec<(u64, String, IntWeight)>, InferenceError> = missing
            .into_par_iter()
            .map(|(layer_id, w)| {
                let iw = w.to_col_max_norm7_int_weight()?;
                Ok((layer_id, w.name.clone(), iw))
            })
            .collect();
        let int_weights = int_weights?;

        let layer_refs: Vec<(u64, &IntWeight)> = int_weights
            .iter()
            .map(|(layer_id, _, iw)| (*layer_id, iw))
            .collect();
        let setup_layers = StreamServerLayer::setup_layers(&params, &crs, &layer_refs, max_rows)?;

        let built: Result<Vec<(String, PreparedStreamLayer)>, InferenceError> = int_weights
            .into_par_iter()
            .zip(setup_layers.into_par_iter())
            .map(|((_, name, iw), (server, mask_public))| {
                let sketch = DirectStreamSketch::build(&server.public, &iw, &SeedSource::OsEntropy)?;
                Ok((
                    name,
                    PreparedStreamLayer {
                        int_weight: iw,
                        server,
                        mask_public,
                        sketch: Mutex::new(sketch),
                    },
                ))
            })
            .collect();
        for (name, layer) in built? {
            self.prepared.insert(name, Arc::new(layer));
        }
        self.stats.setup_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    /// Wavefront-prestage one fresh `StreamSession` across every prepared projection in one batched
    /// `StreamServerLayer::prestage_masks` pass (transforming the session key once and running all
    /// blocks of all layers side by side under `dark-pouw`'s bounded resident memory budget).
    pub fn prestage_step_parallel(&mut self, rows: usize) -> Result<(), InferenceError> {
        self.cfg.validate()?;
        if self.prepared.is_empty() {
            return Ok(());
        }
        let t0 = Instant::now();
        let q_max = (1i32 << (self.cfg.act_bits - 1)) - 1;
        let mut n_limbs = 1usize;
        for p in self.prepared.values() {
            n_limbs = n_limbs.max(worst_case_limbs_for_layer(&p.server.public, q_max)?);
        }
        let sess_rows = rows
            .checked_mul(n_limbs)
            .ok_or_else(|| InferenceError::InvalidMatrixDims("session rows overflow".into()))?;
        if sess_rows > self.cfg.max_session_rows {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "session rows {sess_rows} ({rows} x {n_limbs} limbs) exceeds max_session_rows {}",
                self.cfg.max_session_rows
            )));
        }
        let params = self.cfg.stream_params();
        let session = StreamSession::new(&params, &self.cfg.crs_seed, sess_rows, &SeedSource::OsEntropy)?;
        self.stats.ksk_upload_bytes += session.upload_bytes();
        let upload = session.upload();

        let entries: Vec<(String, Arc<PreparedStreamLayer>)> = self
            .prepared
            .iter()
            .map(|(k, v)| (k.clone(), Arc::clone(v)))
            .collect();
        let layer_refs: Vec<(&StreamServerLayer, &IntWeight)> = entries
            .iter()
            .map(|(_, prep)| (&prep.server, &prep.int_weight))
            .collect();
        let masks = StreamServerLayer::prestage_masks(&layer_refs, upload)?;
        let prestaged: HashMap<String, PrestagedMask> = entries
            .into_iter()
            .zip(masks)
            .map(|((name, _), pre)| (name, pre))
            .collect();
        self.active_step = Some(ActiveWavefrontStep {
            rows,
            n_limbs,
            session,
            prestaged,
        });
        self.stats.prestage_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    /// Pre-setup one `PTQ1_0` projection for `packed_rows`-way negacyclic ring-slot packing.
    pub fn prepare_packed_weight(
        &mut self,
        weight: &BonsaiPtq1Weight,
        packed_rows: usize,
    ) -> Result<(), InferenceError> {
        self.cfg.validate()?;
        let key = (weight.name.clone(), packed_rows);
        if self.packed_prepared.contains_key(&key) {
            return Ok(());
        }
        let t0 = Instant::now();
        let layer_id = self.next_layer_id;
        self.next_layer_id += 1;
        let params = self.cfg.stream_params();
        let block_cols = default_packed_block_cols(params.n, weight.k, packed_rows)
            .ok_or_else(|| engine_err(format!("invalid packed_rows {packed_rows} for ring {}", params.n)))?;
        let iw = weight.to_col_max_norm7_int_weight()?;
        let (server, mask_public) = PackedStreamServerLayer::setup(
            &params,
            &self.cfg.crs_seed,
            layer_id,
            &iw,
            packed_rows,
            block_cols,
        )?;
        let sketch = PackedDirectStreamSketch::build(&server.public, &iw, &SeedSource::OsEntropy)?;
        self.packed_prepared.insert(
            key,
            Arc::new(PreparedPackedStreamLayer {
                int_weight: iw,
                server,
                mask_public,
                sketch: Mutex::new(sketch),
            }),
        );
        self.stats.setup_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    /// Pre-setup all `weights` in parallel for `packed_rows`-way ring-slot packing.
    pub fn prepare_packed_all_parallel(
        &mut self,
        weights: &[&BonsaiPtq1Weight],
        packed_rows: usize,
    ) -> Result<(), InferenceError> {
        self.cfg.validate()?;
        let t0 = Instant::now();
        let mut seen = HashSet::new();
        let mut missing: Vec<(u64, &BonsaiPtq1Weight)> = Vec::new();
        for &w in weights {
            let key = (w.name.clone(), packed_rows);
            if !self.packed_prepared.contains_key(&key) && seen.insert(w.name.as_str()) {
                let id = self.next_layer_id;
                self.next_layer_id += 1;
                missing.push((id, w));
            }
        }
        if missing.is_empty() {
            return Ok(());
        }
        let params = self.cfg.stream_params();
        let crs = self.cfg.crs_seed;
        let built: Result<Vec<(String, PreparedPackedStreamLayer)>, InferenceError> = missing
            .into_par_iter()
            .map(|(layer_id, w)| {
                let block_cols = default_packed_block_cols(params.n, w.k, packed_rows).ok_or_else(|| {
                    engine_err(format!("invalid packed_rows {packed_rows} for ring {}", params.n))
                })?;
                let iw = w.to_col_max_norm7_int_weight()?;
                let (server, mask_public) = PackedStreamServerLayer::setup(
                    &params,
                    &crs,
                    layer_id,
                    &iw,
                    packed_rows,
                    block_cols,
                )?;
                let sketch =
                    PackedDirectStreamSketch::build(&server.public, &iw, &SeedSource::OsEntropy)?;
                Ok((
                    w.name.clone(),
                    PreparedPackedStreamLayer {
                        int_weight: iw,
                        server,
                        mask_public,
                        sketch: Mutex::new(sketch),
                    },
                ))
            })
            .collect();
        for (name, layer) in built? {
            self.packed_prepared.insert((name, packed_rows), Arc::new(layer));
        }
        self.stats.setup_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    /// Prestage one shared single-KSK [`StreamSession`] across every prepared packed projection
    /// at `packed_rows` (`1` Galois key covers all `packed_rows` rows across all layers!).
    pub fn prestage_packed_step_parallel(&mut self, packed_rows: usize) -> Result<(), InferenceError> {
        self.cfg.validate()?;
        let entries: Vec<(String, Arc<PreparedPackedStreamLayer>)> = self
            .packed_prepared
            .iter()
            .filter_map(|((name, r), prep)| (*r == packed_rows).then(|| (name.clone(), Arc::clone(prep))))
            .collect();
        if entries.is_empty() {
            return Ok(());
        }
        let t0 = Instant::now();
        let params = self.cfg.stream_params();
        let session = StreamSession::new_single(&params, &self.cfg.crs_seed, &SeedSource::OsEntropy)?;
        self.stats.ksk_upload_bytes += session.upload_bytes();
        let single_ksk = &session.upload()[0];

        let masks: Result<Vec<(String, PackedPrestagedMask)>, InferenceError> = entries
            .into_par_iter()
            .map(|(name, prep)| {
                let pre = prep.server.prestage_mask(&prep.int_weight, single_ksk)?;
                Ok((name, pre))
            })
            .collect();
        let prestaged: HashMap<String, PackedPrestagedMask> = masks?.into_iter().collect();
        self.active_packed_step = Some(ActivePackedStep {
            packed_rows,
            session,
            prestaged,
        });
        self.stats.prestage_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    /// Prestage one shared single-KSK [`StreamSession`] strictly for the given `weights` subset
    /// (e.g. the 5 `blk.64` MTP projections) without touching trunk weights.
    pub fn prestage_packed_weights_parallel(
        &mut self,
        weights: &[&BonsaiPtq1Weight],
        packed_rows: usize,
    ) -> Result<(), InferenceError> {
        self.cfg.validate()?;
        if weights.is_empty() {
            return Ok(());
        }
        self.prepare_packed_all_parallel(weights, packed_rows)?;
        let mut seen = HashSet::new();
        let mut entries: Vec<(String, Arc<PreparedPackedStreamLayer>)> =
            Vec::with_capacity(weights.len());
        for &w in weights {
            if seen.insert(w.name.as_str()) {
                if let Some(prep) = self.packed_prepared.get(&(w.name.clone(), packed_rows)) {
                    entries.push((w.name.clone(), Arc::clone(prep)));
                }
            }
        }
        if entries.is_empty() {
            return Ok(());
        }
        let t0 = Instant::now();
        let params = self.cfg.stream_params();
        let session = StreamSession::new_single(&params, &self.cfg.crs_seed, &SeedSource::OsEntropy)?;
        self.stats.ksk_upload_bytes += session.upload_bytes();
        let single_ksk = &session.upload()[0];

        let masks: Result<Vec<(String, PackedPrestagedMask)>, InferenceError> = entries
            .into_par_iter()
            .map(|(name, prep)| {
                let pre = prep.server.prestage_mask(&prep.int_weight, single_ksk)?;
                Ok((name, pre))
            })
            .collect();
        let prestaged: HashMap<String, PackedPrestagedMask> = masks?.into_iter().collect();
        self.active_packed_step = Some(ActivePackedStep {
            packed_rows,
            session,
            prestaged,
        });
        self.stats.prestage_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    fn project_rotated_packed(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
        packed_rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        if self.tab_session.is_some() {
            return Err(engine_err(
                "in-process packed execution has no signed receipt: unbacked tab ticks are forbidden; use DpwPackedGpuClient for paid packed inference",
            ));
        }
        self.prepare_packed_weight(weight, packed_rows)?;
        let t0 = Instant::now();
        let prep = Arc::clone(
            self.packed_prepared
                .get(&(weight.name.clone(), packed_rows))
                .expect("packed prepared"),
        );
        let plp = &prep.server.public;

        // 1. Exact per-token symmetric absmax quantization (NO sigma-clamping!).
        let qa = quantize_activations_absmax(x_rot, rows, weight.k, self.cfg.act_bits)?;
        let (lmax, n_limbs, base) = public_balanced_radix_plan_i16(&plp.base, qa.q_max)?;
        let limbs_i16 = split_balanced_radix_i16(&qa.data, rows, weight.k, lmax, n_limbs, base)?;
        let limb_stride = rows * weight.k;
        let out_limb_stride = rows * weight.n;
        let mut y_limbs = vec![0i64; n_limbs * out_limb_stride];
        let mut reads_delta = 0u64;

        for p_idx in 0..n_limbs {
            let limb_data = &limbs_i16[p_idx * limb_stride..(p_idx + 1) * limb_stride];
            let mut r0 = 0usize;
            while r0 < rows {
                let active_rows = (rows - r0).min(packed_rows);
                let chunk_slice = &limb_data[r0 * weight.k..(r0 + active_rows) * weight.k];

                self.stats.stream_queries += 1;
                self.stats.packed_queries += 1;
                #[cfg(test)]
                let query_index = self.stats.stream_queries;
                #[cfg(test)]
                let active_fault = self
                    .fault_injection
                    .as_ref()
                    .filter(|f| f.matches(&weight.name, query_index))
                    .map(|f| f.mode.clone());

                let use_prestaged = r0 == 0
                    && p_idx == 0
                    && self
                        .active_packed_step
                        .as_ref()
                        .is_some_and(|st| st.packed_rows == packed_rows && st.prestaged.contains_key(&weight.name));

                let (dec_chunk, delta) = if use_prestaged {
                    let st = self.active_packed_step.as_mut().unwrap();
                    let pre = st.prestaged.remove(&weight.name).unwrap();
                    let before_reads = st.session.sk_reads();
                    let (query, pending) =
                        st.session.query_packed_rows_i16(plp, chunk_slice, active_rows)?;
                    self.stats.query_bytes += query.wire_bytes();
                    #[allow(unused_mut)]
                    let (mut resp, _record) = prep
                        .server
                        .apply_prestaged_scan(&prep.int_weight, &query, &pre)
                        .ok_or_else(|| engine_err("PackedStreamServerLayer::apply_prestaged_scan refused query"))?;
                    #[cfg(test)]
                    if let Some(ref mode) = active_fault {
                        apply_in_process_packed_fault(mode, &mut resp);
                    }
                    self.stats.response_bytes += resp.wire_bytes();
                    let dec_res = {
                        let mut sk_guard = prep
                            .sketch
                            .lock()
                            .map_err(|_| engine_err("PreparedPackedStreamLayer sketch mutex poisoned"))?;
                        let res = st.session.verify_and_decrypt_packed(
                            pending,
                            plp,
                            &resp,
                            &prep.mask_public,
                            &sk_guard,
                        );
                        if res.is_err() {
                            if let Ok(fresh) = PackedDirectStreamSketch::build(
                                plp,
                                &prep.int_weight,
                                &SeedSource::OsEntropy,
                            ) {
                                *sk_guard = fresh;
                            }
                        }
                        res
                    };
                    let delta = st.session.sk_reads() - before_reads;
                    match dec_res {
                        Ok(v) => (v, delta),
                        Err(reject) => {
                            self.stats.rejected_queries += 1;
                            self.stats.rejected_sk_reads += delta;
                            if let Some(ref mut tab) = self.tab_session {
                                tab.record_tamper_blocked();
                                self.stats.tab_ticks_blocked += 1;
                            }
                            self.active_packed_step = None;
                            return Err(InferenceError::StreamRejected(reject));
                        }
                    }
                } else {
                    // Every full-row query consumes the layer's packed slots.
                    // Reusing this key on the next limb/chunk would be SecretReuse.
                    let sess = StreamSession::new_single(
                        &self.cfg.stream_params(),
                        &self.cfg.crs_seed,
                        &SeedSource::OsEntropy,
                    )?;
                    self.stats.ksk_upload_bytes += sess.upload_bytes();
                    let before_reads = sess.sk_reads();
                    let (query, pending) =
                        sess.query_packed_rows_i16(plp, chunk_slice, active_rows)?;
                    self.stats.query_bytes += query.wire_bytes();
                    #[allow(unused_mut)]
                    let (mut resp, _record, _mask) = prep
                        .server
                        .respond_packed_rows(&prep.int_weight, &query, &sess.upload()[0])
                        .ok_or_else(|| engine_err("PackedStreamServerLayer::respond_packed_rows refused query"))?;
                    #[cfg(test)]
                    if let Some(ref mode) = active_fault {
                        apply_in_process_packed_fault(mode, &mut resp);
                    }
                    self.stats.response_bytes += resp.wire_bytes();
                    let dec_res = {
                        let mut sk_guard = prep
                            .sketch
                            .lock()
                            .map_err(|_| engine_err("PreparedPackedStreamLayer sketch mutex poisoned"))?;
                        let res = sess.verify_and_decrypt_packed(
                            pending,
                            plp,
                            &resp,
                            &prep.mask_public,
                            &sk_guard,
                        );
                        if res.is_err() {
                            if let Ok(fresh) = PackedDirectStreamSketch::build(
                                plp,
                                &prep.int_weight,
                                &SeedSource::OsEntropy,
                            ) {
                                *sk_guard = fresh;
                            }
                        }
                        res
                    };
                    let delta = sess.sk_reads() - before_reads;
                    match dec_res {
                        Ok(v) => (v, delta),
                        Err(reject) => {
                            self.stats.rejected_queries += 1;
                            self.stats.rejected_sk_reads += delta;
                            if let Some(ref mut tab) = self.tab_session {
                                tab.record_tamper_blocked();
                                self.stats.tab_ticks_blocked += 1;
                            }
                            return Err(InferenceError::StreamRejected(reject));
                        }
                    }
                };

                reads_delta += delta;
                y_limbs[p_idx * out_limb_stride + r0 * weight.n
                    ..p_idx * out_limb_stride + (r0 + active_rows) * weight.n]
                    .copy_from_slice(&dec_chunk);
                r0 += active_rows;
            }
        }

        let y_int = recombine_balanced_radix_i128(&y_limbs, rows, weight.n, n_limbs, base);
        let mut out = vec![0f32; rows * weight.n];
        for r in 0..rows {
            let asc = f64::from(qa.act_scales[r]);
            for col in 0..weight.n {
                out[r * weight.n + col] =
                    (y_int[r * weight.n + col] as f64 * asc * f64::from(prep.int_weight.col_scale[col]))
                        as f32;
            }
        }

        self.stats.projections += 1;
        self.stats.total_limbs += n_limbs;
        self.stats.sk_reads += reads_delta;
        self.stats.infer_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(out)
    }
}

impl BonsaiProjectionBackend for InProcessStreamReinsPireBackend {
    fn prepare_weight(&mut self, weight: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        if self.cfg.packed_batch_rows > 1 {
            return self.prepare_packed_weight(weight, self.cfg.packed_batch_rows);
        }
        if self.prepared.contains_key(&weight.name) {
            return Ok(());
        }
        let t0 = Instant::now();
        let layer_id = self.next_layer_id;
        self.next_layer_id += 1;
        let params = self.cfg.stream_params();
        let iw = weight.to_col_max_norm7_int_weight()?;
        let (server, mask_public) =
            StreamServerLayer::setup(&params, &self.cfg.crs_seed, layer_id, &iw, self.cfg.max_session_rows)?;
        let sketch = DirectStreamSketch::build(&server.public, &iw, &SeedSource::OsEntropy)?;
        self.prepared.insert(
            weight.name.clone(),
            Arc::new(PreparedStreamLayer {
                int_weight: iw,
                server,
                mask_public,
                sketch: Mutex::new(sketch),
            }),
        );
        self.stats.setup_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    fn begin_step(&mut self, rows: usize) -> Result<(), InferenceError> {
        if self.cfg.packed_batch_rows > 1 {
            self.prestage_packed_step_parallel(self.cfg.packed_batch_rows)
        } else {
            self.prestage_step_parallel(rows)
        }
    }

    fn begin_step_for_weights(
        &mut self,
        weights: &[&BonsaiPtq1Weight],
        _rows: usize,
    ) -> Result<(), InferenceError> {
        if self.cfg.packed_batch_rows > 1 && !weights.is_empty() {
            let packed_rows = self.cfg.packed_batch_rows;
            let already_ready = self.active_packed_step.as_ref().is_some_and(|st| {
                st.packed_rows == packed_rows
                    && weights.iter().all(|w| st.prestaged.contains_key(&w.name))
            });
            if already_ready {
                return Ok(());
            }
            return self.prestage_packed_weights_parallel(weights, packed_rows);
        }
        Ok(())
    }

    fn project_rotated(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        if self.cfg.packed_batch_rows > 1 {
            return self.project_rotated_packed(weight, x_rot, rows, self.cfg.packed_batch_rows);
        }
        self.prepare_weight(weight)?;
        let t0 = Instant::now();
        let prep = Arc::clone(self.prepared.get(&weight.name).expect("prepared"));
        let lp = &prep.server.public;

        // 1. Exact per-token symmetric absmax quantization (NO sigma-clamping!).
        let qa = quantize_activations_absmax(x_rot, rows, weight.k, self.cfg.act_bits)?;

        self.stats.stream_queries += 1;
        let query_index = self.stats.stream_queries;
        #[cfg(test)]
        let active_fault = self
            .fault_injection
            .as_ref()
            .filter(|f| f.matches(&weight.name, query_index))
            .map(|f| f.mode.clone());

        // 2. Use wavefront-prestaged session if available for this exact row count & matrix;
        //    otherwise create a fresh one-shot session for this projection.
        let use_wavefront = self
            .active_step
            .as_ref()
            .is_some_and(|st| st.rows == rows && st.prestaged.contains_key(&weight.name));

        let (y_limbs, n_limbs, base, reads_delta) = if use_wavefront {
            let st = self.active_step.as_mut().unwrap();
            let pre = st.prestaged.remove(&weight.name).unwrap();
            let (limbs, n_limbs, base, _lmax) =
                choose_balanced_radix_limbs(lp, &qa, Some(st.n_limbs))?;
            let before_reads = st.session.sk_reads();
            let (query, pending) = st.session.encrypt(lp, &limbs)?;
            self.stats.query_bytes += query.wire_bytes();
            let upload = st.session.upload();
            let auth_and_mat = match self.dispute.as_mut() {
                Some(hook) => {
                    let matrix_idx = hook.recorder.matrix_idx_for(&weight.name);
                    let auth = hook.recorder.sign_query_auth(&query, upload)?;
                    Some((auth, matrix_idx))
                }
                None => None,
            };
            let (mut resp, record) = prep
                .server
                .apply_prestaged_scan(&prep.int_weight, &query, &pre)
                .ok_or_else(|| engine_err("apply_prestaged_scan refused query"))?;
            #[allow(unused_mut)]
            let mut y_row_major = if auth_and_mat.is_some() {
                record.y().to_vec()
            } else {
                Vec::new()
            };
            #[cfg(test)]
            if let Some(ref mode) = active_fault {
                apply_in_process_fault(mode, &mut resp, &mut y_row_major);
            }
            let mut payment_receipt = None;
            let receipt_and_defense = match (self.dispute.as_ref(), auth_and_mat) {
                (Some(hook), Some((auth, matrix_idx))) => {
                    let (signed, defense) = produce_signed_stream_receipt(
                        hook.recorder.cfg.channel,
                        hook.recorder.cfg.model_id,
                        matrix_idx,
                        auth.seq,
                        hook.recorder.cfg.current_slot,
                        hook.recorder.cfg.fee_per_query,
                        &query,
                        upload,
                        &resp,
                        &y_row_major,
                        &hook.worker_sk,
                        &hook.receipt_pq,
                    )
                    .map_err(engine_err)?;
                    let expected = StreamReceiptExpectation {
                        worker: hook.worker_sk.verifying_key().to_bytes(),
                        model_id: hook.recorder.cfg.model_id,
                        matrix_idx,
                        m_rows: resp.rows as u32,
                    };
                    payment_receipt = match hook
                        .recorder
                        .verify_receipt_pre_decrypt(&auth, &signed, &resp, &expected)
                    {
                        Ok(verified) => verified,
                        Err(err) => {
                            self.stats.rejected_queries += 1;
                            self.stats.rejected_sk_reads += st.session.sk_reads() - before_reads;
                            if let Some(ref mut tab) = self.tab_session {
                                tab.record_tamper_blocked();
                                self.stats.tab_ticks_blocked += 1;
                            }
                            self.active_step = None;
                            return Err(err);
                        }
                    };
                    resp.y_root = signed.receipt.y_root;
                    Some((auth, matrix_idx, signed, defense))
                }
                _ => None,
            };
            self.stats.response_bytes += resp.wire_bytes();
            let dec_res = {
                let mut sk_guard = prep
                    .sketch
                    .lock()
                    .map_err(|_| engine_err("PreparedStreamLayer sketch mutex poisoned"))?;
                let res = crate::verified_receipt::sketch_verify_direct(
                    &st.session,
                    pending,
                    lp,
                    &resp,
                    &prep.mask_public,
                    &sk_guard,
                );
                if res.is_err() {
                    // Retire the burned sketch immediately so no subsequent query reuses it.
                    if let Ok(fresh) =
                        DirectStreamSketch::build(lp, &prep.int_weight, &SeedSource::OsEntropy)
                    {
                        *sk_guard = fresh;
                    }
                }
                res
            };
            let delta = st.session.sk_reads() - before_reads;
            let y_limbs = match dec_res {
                Ok((v, sketch_pass)) => {
                    if let (Some(hook), Some((auth, matrix_idx, signed, defense))) =
                        (self.dispute.as_mut(), receipt_and_defense)
                    {
                        let honest_ev = if hook.recorder.cfg.retain_honest_evidence {
                            Some(PendingDispute58Evidence {
                                weight_name: weight.name.clone(),
                                layer_id: lp.layer,
                                model_id: hook.recorder.cfg.model_id,
                                matrix_idx,
                                query_index,
                                sk_reads_at_capture: delta,
                                reject_reason: None,
                                auth,
                                receipt: signed,
                                query,
                                ksk_upload: upload.to_vec(),
                                response: resp,
                                worker_defense: Some(defense),
                            })
                        } else {
                            None
                        };
                        hook.recorder.record_accepted(honest_ev, signed);
                        self.stats.verified_stream_receipts += 1;
                        self.stats.verified_receipts += 1;
                    }
                    if let Some(ref mut tab) = self.tab_session {
                        let verified = payment_receipt.take().ok_or_else(|| {
                            engine_err("refusing an in-process tab tick without VerifiedReceipt")
                        })?;
                        tab.release_verified_tick(verified, sketch_pass)?;
                        self.stats.tab_ticks_released += 1;
                    }
                    v
                }
                Err(reject) => {
                    self.stats.rejected_queries += 1;
                    self.stats.rejected_sk_reads += delta;
                    if let Some(ref mut tab) = self.tab_session {
                        tab.record_tamper_blocked();
                        self.stats.tab_ticks_blocked += 1;
                    }
                    if let (Some(hook), Some((auth, matrix_idx, signed, defense))) =
                        (self.dispute.as_mut(), receipt_and_defense)
                    {
                        hook.recorder.record_rejected(PendingDispute58Evidence {
                            weight_name: weight.name.clone(),
                            layer_id: lp.layer,
                            model_id: hook.recorder.cfg.model_id,
                            matrix_idx,
                            query_index,
                            sk_reads_at_capture: delta,
                            reject_reason: Some(reject),
                            auth,
                            receipt: signed,
                            query,
                            ksk_upload: upload.to_vec(),
                            response: resp,
                            worker_defense: Some(defense),
                        });
                    }
                    self.active_step = None;
                    return Err(InferenceError::StreamRejected(reject));
                }
            };
            (y_limbs, n_limbs, base, delta)
        } else {
            let (limbs, n_limbs, base, _lmax) = choose_balanced_radix_limbs(lp, &qa, None)?;
            let sess_rows = rows
                .checked_mul(n_limbs)
                .ok_or_else(|| InferenceError::InvalidMatrixDims("session rows overflow".into()))?;
            if sess_rows > self.cfg.max_session_rows || sess_rows > lp.max_rows {
                return Err(InferenceError::InvalidMatrixDims(format!(
                    "session rows {sess_rows} exceeds max_session_rows {} / layer max_rows {}",
                    self.cfg.max_session_rows, lp.max_rows
                )));
            }
            let sess = StreamSession::new(
                &self.cfg.stream_params(),
                &self.cfg.crs_seed,
                sess_rows,
                &SeedSource::OsEntropy,
            )?;
            self.stats.ksk_upload_bytes += sess.upload_bytes();
            let before_reads = sess.sk_reads();
            let (query, pending) = sess.encrypt(lp, &limbs)?;
            self.stats.query_bytes += query.wire_bytes();
            let upload = sess.upload();
            let auth_and_mat = match self.dispute.as_mut() {
                Some(hook) => {
                    let matrix_idx = hook.recorder.matrix_idx_for(&weight.name);
                    let auth = hook.recorder.sign_query_auth(&query, upload)?;
                    Some((auth, matrix_idx))
                }
                None => None,
            };
            let (mut resp, record, _mask) = prep
                .server
                .respond(&prep.int_weight, &query, upload)
                .ok_or_else(|| engine_err("StreamServerLayer::respond refused query"))?;
            #[allow(unused_mut)]
            let mut y_row_major = if auth_and_mat.is_some() {
                record.y().to_vec()
            } else {
                Vec::new()
            };
            #[cfg(test)]
            if let Some(ref mode) = active_fault {
                apply_in_process_fault(mode, &mut resp, &mut y_row_major);
            }
            let mut payment_receipt = None;
            let receipt_and_defense = match (self.dispute.as_ref(), auth_and_mat) {
                (Some(hook), Some((auth, matrix_idx))) => {
                    let (signed, defense) = produce_signed_stream_receipt(
                        hook.recorder.cfg.channel,
                        hook.recorder.cfg.model_id,
                        matrix_idx,
                        auth.seq,
                        hook.recorder.cfg.current_slot,
                        hook.recorder.cfg.fee_per_query,
                        &query,
                        upload,
                        &resp,
                        &y_row_major,
                        &hook.worker_sk,
                        &hook.receipt_pq,
                    )
                    .map_err(engine_err)?;
                    let expected = StreamReceiptExpectation {
                        worker: hook.worker_sk.verifying_key().to_bytes(),
                        model_id: hook.recorder.cfg.model_id,
                        matrix_idx,
                        m_rows: resp.rows as u32,
                    };
                    payment_receipt = match hook
                        .recorder
                        .verify_receipt_pre_decrypt(&auth, &signed, &resp, &expected)
                    {
                        Ok(verified) => verified,
                        Err(err) => {
                            self.stats.rejected_queries += 1;
                            self.stats.rejected_sk_reads += sess.sk_reads() - before_reads;
                            if let Some(ref mut tab) = self.tab_session {
                                tab.record_tamper_blocked();
                                self.stats.tab_ticks_blocked += 1;
                            }
                            return Err(err);
                        }
                    };
                    resp.y_root = signed.receipt.y_root;
                    Some((auth, matrix_idx, signed, defense))
                }
                _ => None,
            };
            self.stats.response_bytes += resp.wire_bytes();
            let dec_res = {
                let mut sk_guard = prep
                    .sketch
                    .lock()
                    .map_err(|_| engine_err("PreparedStreamLayer sketch mutex poisoned"))?;
                let res = crate::verified_receipt::sketch_verify_direct(
                    &sess,
                    pending,
                    lp,
                    &resp,
                    &prep.mask_public,
                    &sk_guard,
                );
                if res.is_err() {
                    if let Ok(fresh) =
                        DirectStreamSketch::build(lp, &prep.int_weight, &SeedSource::OsEntropy)
                    {
                        *sk_guard = fresh;
                    }
                }
                res
            };
            let delta = sess.sk_reads() - before_reads;
            let y_limbs = match dec_res {
                Ok((v, sketch_pass)) => {
                    if let (Some(hook), Some((auth, matrix_idx, signed, defense))) =
                        (self.dispute.as_mut(), receipt_and_defense)
                    {
                        let honest_ev = if hook.recorder.cfg.retain_honest_evidence {
                            Some(PendingDispute58Evidence {
                                weight_name: weight.name.clone(),
                                layer_id: lp.layer,
                                model_id: hook.recorder.cfg.model_id,
                                matrix_idx,
                                query_index,
                                sk_reads_at_capture: delta,
                                reject_reason: None,
                                auth,
                                receipt: signed,
                                query,
                                ksk_upload: upload.to_vec(),
                                response: resp,
                                worker_defense: Some(defense),
                            })
                        } else {
                            None
                        };
                        hook.recorder.record_accepted(honest_ev, signed);
                        self.stats.verified_stream_receipts += 1;
                        self.stats.verified_receipts += 1;
                    }
                    if let Some(ref mut tab) = self.tab_session {
                        let verified = payment_receipt.take().ok_or_else(|| {
                            engine_err("refusing an in-process tab tick without VerifiedReceipt")
                        })?;
                        tab.release_verified_tick(verified, sketch_pass)?;
                        self.stats.tab_ticks_released += 1;
                    }
                    v
                }
                Err(reject) => {
                    self.stats.rejected_queries += 1;
                    self.stats.rejected_sk_reads += delta;
                    if let Some(ref mut tab) = self.tab_session {
                        tab.record_tamper_blocked();
                        self.stats.tab_ticks_blocked += 1;
                    }
                    if let (Some(hook), Some((auth, matrix_idx, signed, defense))) =
                        (self.dispute.as_mut(), receipt_and_defense)
                    {
                        hook.recorder.record_rejected(PendingDispute58Evidence {
                            weight_name: weight.name.clone(),
                            layer_id: lp.layer,
                            model_id: hook.recorder.cfg.model_id,
                            matrix_idx,
                            query_index,
                            sk_reads_at_capture: delta,
                            reject_reason: Some(reject),
                            auth,
                            receipt: signed,
                            query,
                            ksk_upload: upload.to_vec(),
                            response: resp,
                            worker_defense: Some(defense),
                        });
                    }
                    return Err(InferenceError::StreamRejected(reject));
                }
            };
            (y_limbs, n_limbs, base, delta)
        };

        // 3. Exact balanced-radix recombination & per-column dequantization.
        let y_int = recombine_balanced_radix_i128(&y_limbs, rows, weight.n, n_limbs, base);
        let mut out = vec![0f32; rows * weight.n];
        for r in 0..rows {
            let asc = f64::from(qa.act_scales[r]);
            for col in 0..weight.n {
                out[r * weight.n + col] =
                    (y_int[r * weight.n + col] as f64 * asc * f64::from(prep.int_weight.col_scale[col]))
                        as f32;
            }
        }

        self.stats.projections += 1;
        self.stats.total_limbs += n_limbs;
        self.stats.sk_reads += reads_delta;
        self.stats.infer_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(out)
    }

    fn stats(&self) -> BonsaiProjStats {
        self.stats
    }
}

#[cfg(test)]
fn apply_in_process_fault(
    mode: &InProcessFaultMode,
    resp: &mut StreamResponse,
    y_row_major: &mut [u64],
) {
    use dreggference_wire::col_dispute::dispute58::addq58;
    if resp.rows == 0 || resp.n_cols == 0 || resp.b_star.is_empty() {
        return;
    }
    match *mode {
        InProcessFaultMode::CorruptY { row, col, delta } => {
            let r = row % resp.rows;
            let c = col % resp.n_cols;
            let idx = r * resp.n_cols + c;
            resp.b_star[idx] = addq58(resp.b_star[idx], delta % Q_STREAM);
            if idx < y_row_major.len() {
                y_row_major[idx] = addq58(y_row_major[idx], delta % Q_STREAM);
            }
        }
        InProcessFaultMode::CorruptBStarPacking { row, col, delta } => {
            let r = row % resp.rows;
            let c = col % resp.n_cols;
            let idx = r * resp.n_cols + c;
            resp.b_star[idx] = addq58(resp.b_star[idx], delta % Q_STREAM);
        }
    }
}

#[cfg(test)]
fn apply_in_process_packed_fault(mode: &InProcessFaultMode, resp: &mut PackedStreamResponse) {
    use dreggference_wire::col_dispute::dispute58::addq58;
    if resp.packed_rows == 0 || resp.n_cols == 0 || resp.b_star.is_empty() {
        return;
    }
    let (row, col, delta) = match *mode {
        InProcessFaultMode::CorruptY { row, col, delta }
        | InProcessFaultMode::CorruptBStarPacking { row, col, delta } => (row, col, delta),
    };
    let r = row % resp.packed_rows;
    let c = col % resp.n_cols;
    let idx = r * resp.n_cols + c;
    resp.b_star[idx] = addq58(resp.b_star[idx], delta % Q_STREAM);
}

// -----------------------------------------------------------------------------------------------
// `InProcessBsgsStreamReinsPireBackend`: `8x4` Acyclic `U = X^32` Module-EpochPIR Backend
// -----------------------------------------------------------------------------------------------

struct PreparedBsgsStreamLayer {
    int_weight: IntWeight,
    server: BsgsSubringServerLayer,
    mask: BsgsPublicMask,
    sketch: Mutex<BsgsSubringSketch>,
}

struct ActiveBsgsEpoch {
    session: BsgsSubringSession,
    prestaged: HashMap<String, BsgsPrestagedMasks>,
    next_slot: HashMap<String, usize>,
}

/// Fault injection mode for testing BSGS constant-time 3-probe pre-decrypt rejection (`sk_reads == 0`).
#[cfg(any(test, feature = "fault-injection"))]
#[derive(Clone, Debug)]
pub enum BsgsFaultMode {
    /// Corrupt one cell `b*[dr, col] += delta mod Q_STREAM`.
    SingleCell { dr: usize, col: usize, delta: u64 },
    /// Cross-row cancelling tamper `b*[dr1, col] += delta`, `b*[dr2, col] -= delta` (must STILL be
    /// caught because `BsgsSubringSketch::verify_slice` checks every row individually!).
    CrossRowCancel { dr1: usize, dr2: usize, col: usize, delta: u64 },
}

/// First-class `BSGS-Epoch-StreamReinsPIRe` (`8x4` acyclic `U = X^32` Module-EpochPIR) confidential
/// backend for `BonsaiEngine`.
///
/// Packs up to `T = 64` (`Everyday80`, `n = 2048`) or `T = 128` (`Standard128`, `n = 4096`) time
/// slots across sequential autoregressive turns or multi-row MTP slices under ONE single
/// [`BsgsSubringSession`] upload (`50.5x–101.1x` fewer key-switch digit NTTs!), enforcing:
/// - full-ring secret guardrail ([`reject_subring_secret`]),
/// - constant-time bitwise-OR 3-probe pre-decrypt sketch verification (`sk_reads == 0` on tamper,
///   strictly BEFORE decryption and BEFORE PayWord tick release), and
/// - single-root (`H'_0`) 16-chunk-shifted `Dispute58` Case A evidence compatibility.
pub struct InProcessBsgsStreamReinsPireBackend {
    pub cfg: BonsaiRunConfig,
    bsgs_config: BsgsSubringConfig,
    prepared: HashMap<String, Arc<PreparedBsgsStreamLayer>>,
    active_epoch: Option<ActiveBsgsEpoch>,
    next_layer_id: u64,
    epoch_rollovers: u64,
    dispute: Option<InProcessDisputeHook>,
    tab_session: Option<TabTickSession>,
    last_bsgs_exchange: Option<(String, BsgsSubringBatchQuery, BsgsSubringKskUpload, BsgsSubringResponse, Vec<u64>)>,
    #[cfg(any(test, feature = "fault-injection"))]
    fault_mode: Option<(usize, BsgsFaultMode)>,
    stats: BonsaiProjStats,
}

impl InProcessBsgsStreamReinsPireBackend {
    /// Construct a shipping `Everyday80` (`T = 64`, `n = 2048`) or `Standard128` (`T = 128`, `n = 4096`)
    /// BSGS Module-EpochPIR backend derived from `cfg.security`.
    pub fn new(cfg: BonsaiRunConfig) -> Result<Self, InferenceError> {
        cfg.validate()?;
        let bsgs_config = BsgsSubringConfig::from_profile(cfg.security.stream_profile())
            .map_err(InferenceError::Stream)?;
        Self::with_bsgs_config(cfg, bsgs_config)
    }

    /// Construct with an explicit [`BsgsSubringConfig`] (e.g. `Everyday80`, `Standard128`, or
    /// `BsgsSubringConfig::insecure_test` in tests).
    pub fn with_bsgs_config(
        cfg: BonsaiRunConfig,
        bsgs_config: BsgsSubringConfig,
    ) -> Result<Self, InferenceError> {
        cfg.validate()?;
        bsgs_config.validate().map_err(InferenceError::Stream)?;
        Ok(Self {
            cfg,
            bsgs_config,
            prepared: HashMap::new(),
            active_epoch: None,
            next_layer_id: 1,
            epoch_rollovers: 0,
            dispute: None,
            tab_session: None,
            last_bsgs_exchange: None,
            #[cfg(any(test, feature = "fault-injection"))]
            fault_mode: None,
            stats: BonsaiProjStats::default(),
        })
    }

    /// Enforce the full-ring secret guardrail (`reject_subring_secret`) and install a fresh
    /// explicit-secret BSGS epoch session (rejects any secret lying in `L = F_q[U]/(U^T + 1)` with
    /// `StreamError::SecretReuse`).
    pub fn start_epoch_from_secrets(
        &mut self,
        noise_seed: Digest,
        s: Vec<i8>,
        u: Vec<i8>,
        v: Vec<i8>,
    ) -> Result<(), InferenceError> {
        reject_subring_secret(&s, self.bsgs_config.d_feat).map_err(InferenceError::Stream)?;
        reject_subring_secret(&u, self.bsgs_config.d_feat).map_err(InferenceError::Stream)?;
        reject_subring_secret(&v, self.bsgs_config.d_feat).map_err(InferenceError::Stream)?;
        let session = BsgsSubringSession::from_secrets(
            &self.bsgs_config,
            &self.cfg.crs_seed,
            noise_seed,
            s,
            u,
            v,
        )
        .map_err(InferenceError::Stream)?;
        self.install_epoch_session(session)
    }

    pub fn with_tab_tick_session(mut self, session: TabTickSession) -> Self {
        self.tab_session = Some(session);
        self
    }

    pub fn tab_tick_session(&self) -> Option<&TabTickSession> {
        self.tab_session.as_ref()
    }

    pub fn with_dispute_recording(
        mut self,
        mut dispute_cfg: StreamDisputeConfig,
        worker_sk: SigningKey,
    ) -> Self {
        let receipt_pq = crate::receipt_pq::ReceiptPqKey::from_ed25519(&worker_sk);
        dispute_cfg
            .expected_mldsa44_pk_hash
            .get_or_insert_with(|| receipt_pq.pk_hash());
        self.dispute = Some(InProcessDisputeHook {
            recorder: StreamDisputeRecorder::new(dispute_cfg),
            receipt_pq,
            worker_sk,
        });
        self
    }

    #[cfg(any(test, feature = "fault-injection"))]
    pub fn set_bsgs_fault_for_test(&mut self, query_1based: usize, mode: BsgsFaultMode) {
        self.fault_mode = Some((query_1based, mode));
    }

    pub const fn bsgs_config(&self) -> &BsgsSubringConfig {
        &self.bsgs_config
    }

    pub const fn t_slots(&self) -> usize {
        self.bsgs_config.t_slots()
    }

    pub fn epoch_rollovers(&self) -> u64 {
        self.epoch_rollovers
    }

    pub fn active_epoch_sk_reads(&self) -> u64 {
        self.active_epoch.as_ref().map_or(0, |e| e.session.sk_reads())
    }

    pub fn digit_ntt_speedup_vs_s4_r8(&self, n_cols: usize) -> f64 {
        self.bsgs_config.digit_ntt_speedup_vs_s4_r8(n_cols)
    }

    /// Return the most recent BSGS `(weight_name, query, ksk, response, y_mod_q)` exchange for
    /// single-root 16-chunk-shifted `Dispute58` Case A court evidence construction.
    pub fn last_bsgs_exchange(
        &self,
    ) -> Option<&(String, BsgsSubringBatchQuery, BsgsSubringKskUpload, BsgsSubringResponse, Vec<u64>)> {
        self.last_bsgs_exchange.as_ref()
    }

    /// Build canonical single-root (`H'_0`) `Dispute58` commitments for a prepared weight.
    pub fn bsgs_model_commitments(
        &mut self,
        weight: &BonsaiPtq1Weight,
    ) -> Result<crate::stream_dispute::BsgsModelCommitments, InferenceError> {
        self.prepare_weight(weight)?;
        let prep = self.prepared.get(&weight.name).expect("prepared bsgs layer");
        crate::stream_dispute::BsgsModelCommitments::from_bonsai_ptq1_bsgs(
            &weight.raw_blocks,
            &prep.server,
        )
        .map_err(engine_err)
    }

    fn install_epoch_session(&mut self, session: BsgsSubringSession) -> Result<(), InferenceError> {
        let t0 = Instant::now();
        self.stats.ksk_upload_bytes += session.ksk().wire_bytes(&self.bsgs_config);
        let ksk = session.ksk();
        let entries: Vec<(String, Arc<PreparedBsgsStreamLayer>)> = self
            .prepared
            .iter()
            .map(|(k, v)| (k.clone(), Arc::clone(v)))
            .collect();
        let prestaged_vec: Result<Vec<(String, BsgsPrestagedMasks)>, InferenceError> = entries
            .into_par_iter()
            .map(|(name, prep)| {
                let pre = prep.server.prestage_ksk(ksk).map_err(InferenceError::Stream)?;
                Ok((name, pre))
            })
            .collect();
        let prestaged: HashMap<String, BsgsPrestagedMasks> = prestaged_vec?.into_iter().collect();
        self.active_epoch = Some(ActiveBsgsEpoch {
            session,
            prestaged,
            next_slot: HashMap::new(),
        });
        self.epoch_rollovers += 1;
        self.stats.prestage_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    /// Prestage one fresh `T`-slot [`BsgsSubringSession`] across all prepared layers in parallel.
    pub fn prestage_epoch_parallel(&mut self) -> Result<(), InferenceError> {
        let session = BsgsSubringSession::new(
            &self.bsgs_config,
            &self.cfg.crs_seed,
            &SeedSource::OsEntropy,
        )
        .map_err(InferenceError::Stream)?;
        self.install_epoch_session(session)
    }

    fn ensure_epoch_slots(
        &mut self,
        weight_name: &str,
        needed_slots: usize,
    ) -> Result<usize, InferenceError> {
        let t_slots = self.bsgs_config.t_slots();
        if needed_slots == 0 || needed_slots > t_slots {
            return Err(engine_err(format!(
                "BSGS slice rows {needed_slots} exceeds T={t_slots} epoch slots"
            )));
        }
        let need_rollover = match &self.active_epoch {
            None => true,
            Some(ep) => {
                let used = ep.next_slot.get(weight_name).copied().unwrap_or(0);
                used + needed_slots > t_slots
            }
        };
        if need_rollover {
            self.prestage_epoch_parallel()?;
        }
        let ep = self.active_epoch.as_mut().expect("active bsgs epoch");
        if !ep.prestaged.contains_key(weight_name) {
            let prep = self.prepared.get(weight_name).expect("prepared bsgs layer");
            let t0 = Instant::now();
            let pre = prep
                .server
                .prestage_ksk(ep.session.ksk())
                .map_err(InferenceError::Stream)?;
            ep.prestaged.insert(weight_name.to_string(), pre);
            self.stats.prestage_ms += t0.elapsed().as_secs_f64() * 1e3;
        }
        let slot_entry = ep.next_slot.entry(weight_name.to_string()).or_insert(0);
        let row_offset = *slot_entry;
        *slot_entry += needed_slots;
        Ok(row_offset)
    }
}

impl BonsaiProjectionBackend for InProcessBsgsStreamReinsPireBackend {
    fn prepare_weight(&mut self, weight: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        if self.prepared.contains_key(&weight.name) {
            return Ok(());
        }
        let t0 = Instant::now();
        let layer_id = self.next_layer_id;
        self.next_layer_id += 1;
        let iw = weight.to_col_max_norm7_int_weight()?;
        let (server, mask, sketch) = BsgsSubringServerLayer::setup_and_build_sketch(
            &self.bsgs_config,
            &self.cfg.crs_seed,
            layer_id,
            &iw,
            &SeedSource::OsEntropy,
        )
        .map_err(InferenceError::Stream)?;
        debug_assert_eq!(sketch.probes(), BSGS_SKETCH_TAU);
        self.prepared.insert(
            weight.name.clone(),
            Arc::new(PreparedBsgsStreamLayer {
                int_weight: iw,
                server,
                mask,
                sketch: Mutex::new(sketch),
            }),
        );
        self.stats.setup_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    fn begin_step(&mut self, _rows: usize) -> Result<(), InferenceError> {
        if self.active_epoch.is_none() && !self.prepared.is_empty() {
            self.prestage_epoch_parallel()?;
        }
        Ok(())
    }

    fn project_rotated(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        self.prepare_weight(weight)?;
        let t0 = Instant::now();
        let prep = Arc::clone(self.prepared.get(&weight.name).expect("prepared bsgs layer"));
        let lp = &prep.server.public;

        let qa = quantize_activations_absmax(x_rot, rows, weight.k, self.cfg.act_bits)?;
        let (lmax, n_limbs, base) = public_balanced_radix_plan_bsgs_i16(lp, qa.q_max)?;
        let limbs_i16 = split_balanced_radix_i16(&qa.data, rows, weight.k, lmax, n_limbs, base)?;
        let t_slots = self.bsgs_config.t_slots();
        let limb_stride = rows * weight.k;
        let out_limb_stride = rows * weight.n;
        let mut y_limbs = vec![0i64; n_limbs * out_limb_stride];
        let mut reads_delta = 0u64;

        for p_idx in 0..n_limbs {
            let limb_data = &limbs_i16[p_idx * limb_stride..(p_idx + 1) * limb_stride];
            let mut r0 = 0usize;
            while r0 < rows {
                let active_rows = (rows - r0).min(t_slots);
                let chunk_slice = &limb_data[r0 * weight.k..(r0 + active_rows) * weight.k];
                let row_offset = self.ensure_epoch_slots(&weight.name, active_rows)?;

                self.stats.stream_queries += 1;
                self.stats.packed_queries += 1;
                #[cfg(any(test, feature = "fault-injection"))]
                let query_index = self.stats.stream_queries;

                let ep = self.active_epoch.as_ref().expect("active bsgs epoch");
                let pre = ep.prestaged.get(&weight.name).expect("prestaged bsgs mask");
                let before_reads = ep.session.sk_reads();

                let (query, pending) = ep
                    .session
                    .query_slice_i16(lp, chunk_slice, row_offset, active_rows)
                    .map_err(InferenceError::Stream)?;
                self.stats.query_bytes += query.wire_bytes();

                #[allow(unused_mut)]
                let (mut resp, y_mod_q) = prep
                    .server
                    .respond_slice_with_scan(&prep.int_weight, &query, pre)
                    .map_err(InferenceError::Stream)?;

                #[cfg(any(test, feature = "fault-injection"))]
                if let Some((target_q, ref fmode)) = self.fault_mode {
                    if target_q == query_index {
                        use dreggference_wire::col_dispute::dispute58::{addq58, subq58};
                        match *fmode {
                            BsgsFaultMode::SingleCell { dr, col, delta } => {
                                let idx = (dr % resp.active_rows) * resp.n_cols + (col % resp.n_cols);
                                resp.b_star[idx] = addq58(resp.b_star[idx], delta % Q_STREAM);
                            }
                            BsgsFaultMode::CrossRowCancel { dr1, dr2, col, delta } => {
                                let c = col % resp.n_cols;
                                let idx1 = (dr1 % resp.active_rows) * resp.n_cols + c;
                                let idx2 = (dr2 % resp.active_rows) * resp.n_cols + c;
                                let d = delta % Q_STREAM;
                                resp.b_star[idx1] = addq58(resp.b_star[idx1], d);
                                resp.b_star[idx2] = subq58(resp.b_star[idx2], d);
                            }
                        }
                    }
                }

                let y_root = dreggference_wire::col_dispute::dispute58::host::build_y58_tree(&y_mod_q)
                    .map(|t| t.root())
                    .unwrap_or([0u8; 32]);
                let b_star_root = resp
                    .dispute58_b_star_root()
                    .ok_or_else(|| engine_err("non-canonical BSGS b* root"))?;
                let query_root = query
                    .dispute58_query_root()
                    .ok_or_else(|| engine_err("non-canonical BSGS query root"))?;
                let ksk_root = ep
                    .session
                    .ksk()
                    .dispute58_ksk_root()
                    .ok_or_else(|| engine_err("non-canonical BSGS ksk root"))?;

                self.stats.response_bytes += resp.wire_bytes();
                let ksk_snapshot = ep.session.ksk().clone();
                // Optional signed receipt verification BEFORE decryption and PayWord tick release.
                let verified_receipt = if let Some(ref mut hook) = self.dispute {
                    let matrix_idx = hook.recorder.matrix_idx_for(&weight.name);
                    let seq = hook.recorder.next_seq;
                    hook.recorder.next_seq = hook.recorder.next_seq.saturating_add(1);
                    let auth = SignedStreamQueryAuth::sign_roots(
                        hook.recorder.cfg.channel,
                        seq,
                        query_root,
                        ksk_root,
                        hook.recorder.cfg.current_slot,
                        hook.recorder.cfg.fee_per_query,
                        &hook.recorder.cfg.client_sk,
                    );
                    let packed_m_rows = encode_packed_m_rows(
                        resp.active_rows as u32,
                        Some(CaseASubringShift {
                            ring_n: self.bsgs_config.n,
                            d_feat: self.bsgs_config.d_feat,
                            slice_offset: resp.row_offset,
                        }),
                    )
                    .ok_or_else(|| engine_err("invalid BSGS shift geometry for StreamReceipt"))?;
                    let receipt = dreggference_wire::receipt::StreamReceipt {
                        tab: hook.recorder.cfg.channel,
                        model_id: hook.recorder.cfg.model_id,
                        matrix_idx,
                        seq,
                        issued_slot: hook.recorder.cfg.current_slot,
                        fee: hook.recorder.cfg.fee_per_query,
                        m_rows: packed_m_rows,
                        query_root,
                        ksk_root,
                        y_root,
                        b_star_root,
                        worker: hook.worker_sk.verifying_key().to_bytes(),
                    };
                    let signed =
                        SignedStreamReceipt::sign_with(receipt, &hook.worker_sk, &hook.receipt_pq);
                    let env = crate::verified_receipt::BsgsVerifiableResponse {
                        response: &resp,
                        y_root,
                    };
                    let expected = VerifiedReceiptExpectation {
                        expected_worker_pk: hook.worker_sk.verifying_key().to_bytes(),
                        expected_model_id: hook.recorder.cfg.model_id,
                        expected_matrix_idx: matrix_idx,
                        expected_m_rows: packed_m_rows,
                        non_zero_mldsa44_pin: hook
                            .recorder
                            .cfg
                            .expected_mldsa44_pk_hash
                            .unwrap_or_else(|| hook.receipt_pq.pk_hash()),
                        max_slot_skew: hook.recorder.cfg.max_slot_skew,
                    };
                    let clock = SlotClock::manual(hook.recorder.cfg.current_slot);
                    match VerifiedReceipt::verify(&signed, expected, &auth, &env, &clock) {
                        Ok(receipt) => Some(receipt),
                        Err(error) => {
                            // The query already consumed the epoch slots. Discard
                            // that epoch, retaining the untouched verifier sketch.
                            let delta = ep.session.sk_reads() - before_reads;
                            debug_assert_eq!(delta, 0);
                            self.stats.rejected_queries += 1;
                            self.stats.rejected_sk_reads += delta;
                            if let Some(tab) = self.tab_session.as_mut() {
                                tab.record_tamper_blocked();
                                self.stats.tab_ticks_blocked += 1;
                            }
                            self.last_bsgs_exchange = Some((
                                weight.name.clone(), query, ksk_snapshot, resp, y_mod_q,
                            ));
                            self.active_epoch = None;
                            return Err(engine_err(error.to_string()));
                        }
                    }
                } else {
                    None
                };

                // Constant-time bitwise-OR 3-probe pre-decrypt sketch verification (`sk_reads == 0`
                // on tamper, strictly BEFORE decryption and BEFORE PayWord tick release!).
                let dec_res = {
                    let mut sk_guard = prep
                        .sketch
                        .lock()
                        .map_err(|_| engine_err("PreparedBsgsStreamLayer sketch mutex poisoned"))?;
                    let res = crate::verified_receipt::sketch_verify_bsgs(
                        &ep.session,
                        pending,
                        lp,
                        &resp,
                        y_root,
                        &prep.mask,
                        &sk_guard,
                    );
                    if res.is_err() {
                        debug_assert!(sk_guard.is_retired());
                        if let Ok(fresh) = prep.server.build_sketch(
                            &prep.int_weight,
                            &SeedSource::OsEntropy,
                            BSGS_SKETCH_TAU,
                        ) {
                            *sk_guard = fresh;
                        }
                    }
                    res
                };

                let delta = ep.session.sk_reads() - before_reads;
                self.last_bsgs_exchange = Some((
                    weight.name.clone(),
                    query,
                    ksk_snapshot,
                    resp,
                    y_mod_q,
                ));

                let (dec_chunk, sketch_pass) = match dec_res {
                    Ok(v) => v,
                    Err(reject) => {
                        debug_assert_eq!(delta, 0, "BSGS pre-decrypt tamper must never read secret v");
                        self.stats.rejected_queries += 1;
                        self.stats.rejected_sk_reads += delta;
                        if let Some(ref mut tab) = self.tab_session {
                            tab.record_tamper_blocked();
                            self.stats.tab_ticks_blocked += 1;
                        }
                        self.active_epoch = None;
                        return Err(InferenceError::StreamRejected(reject));
                    }
                };

                // Release PayWord tick ONLY AFTER both receipt and 3-probe BSGS sketch succeeded!
                if let (Some(ref mut tab), Some(vr)) = (self.tab_session.as_mut(), verified_receipt) {
                    tab.release_verified_tick(vr, sketch_pass)?;
                    self.stats.tab_ticks_released += 1;
                } else if self.tab_session.is_some() {
                    return Err(engine_err(
                        "BSGS PayWord tick release requires dispute recording (signed receipt binding)",
                    ));
                }

                reads_delta += delta;
                y_limbs[p_idx * out_limb_stride + r0 * weight.n
                    ..p_idx * out_limb_stride + (r0 + active_rows) * weight.n]
                    .copy_from_slice(&dec_chunk);
                r0 += active_rows;
            }
        }

        let y_int = recombine_balanced_radix_i128(&y_limbs, rows, weight.n, n_limbs, base);
        let mut out = vec![0f32; rows * weight.n];
        for r in 0..rows {
            let asc = f64::from(qa.act_scales[r]);
            for col in 0..weight.n {
                out[r * weight.n + col] =
                    (y_int[r * weight.n + col] as f64 * asc * f64::from(prep.int_weight.col_scale[col]))
                        as f32;
            }
        }

        self.stats.projections += 1;
        self.stats.total_limbs += n_limbs;
        self.stats.sk_reads += reads_delta;
        self.stats.infer_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(out)
    }

    fn stats(&self) -> BonsaiProjStats {
        self.stats
    }
}

// -----------------------------------------------------------------------------------------------
// Stapled Four-Russians Ternary Sumcheck + 1-Uniform VRF Inference (`--prove=stapled`)
// -----------------------------------------------------------------------------------------------

/// Shared pre-packed & `Standard128` `OuterLab71`-committed weight map reused across HTTP requests
/// (`2.4#1`: eliminates multi-GB weight re-packing and re-hashing on every HTTP request!).
pub type SharedStapledWeightCache = Arc<
    HashMap<
        String,
        (
            Arc<bonsai_model::four_russians_sumcheck::PackedFourRussiansTernary>,
            bonsai_model::four_russians_sumcheck::WeightCommitment,
        ),
    >,
>;

fn require_stapled_ptq1(w: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
    if w.quant != BonsaiWeightQuant::Ptq1_0 {
        return Err(engine_err(format!(
            "stapled prover requires PTQ1_0 weights; '{}' has unsupported quant {:?}",
            w.name, w.quant
        )));
    }
    Ok(())
}

fn pack_stapled_weight(
    w: &BonsaiPtq1Weight,
) -> Result<bonsai_model::four_russians_sumcheck::PackedFourRussiansTernary, InferenceError> {
    bonsai_model::four_russians_sumcheck::PackedFourRussiansTernary::from_ptq1_0_blocks(
        w.n,
        w.k,
        &w.raw_blocks,
    )
    .map_err(|e| engine_err(format!("Four-Russians pack {}: {e}", w.name)))
}

/// Pre-pack and `Standard128` `OuterLab71`-commit every `PTQ1_0` projection in `weights` ONCE at
/// startup, returning `(shared_cache, pinned_model_commitment, expected_projection_count)`.
/// Fails closed if any weight is not `PTQ1_0` (`F1.1d`).
pub fn precommit_stapled_model_weights(
    weights: &[&BonsaiPtq1Weight],
) -> Result<(SharedStapledWeightCache, [u8; 32], usize), InferenceError> {
    build_weight_cache(weights, None)
}

fn build_weight_cache(
    weights: &[&BonsaiPtq1Weight],
    mut rows: Option<&[u8]>,
) -> Result<(SharedStapledWeightCache, [u8; 32], usize), InferenceError> {
    let mut map = HashMap::with_capacity(weights.len());
    let mut entries = Vec::with_capacity(weights.len());
    for &w in weights {
        require_stapled_ptq1(w)?;
        let wc = if let Some((_, wc)) = map.get(&w.name) {
            *wc
        } else {
            let mut packed = pack_stapled_weight(w)?;
            if let Some(input) = rows.as_mut() {
                packed.restore_outerlab_rows(input)
                    .map_err(|e| engine_err(format!("invalid cached OuterLab71 rows for {}: {e}", w.name)))?;
            }
            let wc = packed.commitment();
            map.insert(w.name.clone(), (Arc::new(packed), wc));
            wc
        };
        entries.push((w.name.as_str(), wc));
    }
    if rows.is_some_and(|tail| !tail.is_empty()) {
        return Err(engine_err("trailing OuterLab71 checkpoint bytes"));
    }
    let commit = compute_stapled_model_commitment(&entries);
    Ok((Arc::new(map), commit, entries.len()))
}

/// Recorded witness + proof for one linear projection executed under [`StapledBonsaiBackend`].
pub struct StapledRecordedProjection {
    pub layer_name: String,
    pub weight: Arc<bonsai_model::four_russians_sumcheck::PackedFourRussiansTernary>,
    pub weight_commit: bonsai_model::four_russians_sumcheck::WeightCommitment,
    pub x_fp: Vec<bonsai_model::four_russians_sumcheck::Fp>,
    pub y_fp: Vec<bonsai_model::four_russians_sumcheck::Fp>,
    pub t_tok: usize,
    pub proof: bonsai_model::four_russians_sumcheck::FourRussiansMatMulProof,
}

// Each PTQ1 coefficient has magnitude below 2^16. Under these
// conservative bounds an FP32 output has absolute sum <= 2^76.
// Even 2^20 sequential FP32 additions have rounding growth below
// 2x. With valid shapes and finite scales the discarded reference
// projection therefore cannot be nonfinite. Fall back outside this
// envelope, including cancellation cases with large activations.
fn meter_fp32_finite(weight: &BonsaiPtq1Weight, x: &[f32], rows: usize) -> bool {
    weight.quant == BonsaiWeightQuant::Ptq1_0
        && rows != 0
        && weight.k != 0
        && weight.k <= 1 << 20
        && weight.n != 0
        && weight.k % 128 == 0
        && weight.k.checked_mul(rows) == Some(x.len())
        && weight.n.checked_mul(rows).is_some()
        && weight.n.checked_mul(weight.k / 128 * 28) == Some(weight.raw_blocks.len())
        && x.iter().all(|v| v.abs() <= (1u64 << 40) as f32)
        // Reuse the same GGUF shape validator as the reference kernel.
        && weight.apply_fp32_rows(&[], 0).is_ok()
        && weight.raw_blocks.chunks_exact(28).all(|block| block[27] & 0x7c != 0x7c)
}

// Only the paid clear backend can substitute the shape/finiteness
// check. All other backends retain their original execution and effects.
type MeterGuard<B> = fn(&mut B, &BonsaiPtq1Weight, &[f32], usize) -> bool;

impl StapledBonsaiBackend<ClearFp32Backend> {
    /// Emit only DRGRPLY2 projections. Keep public constructors on the
    /// original audit path for comparison and standalone verification.
    fn for_meter(mut self) -> Self {
        self.meter_guard = Some(|inner, weight, x, rows| {
            let start = Instant::now();
            if !meter_fp32_finite(weight, x, rows) {
                return false;
            }
            inner.stats.projections += 1;
            inner.stats.infer_ms += start.elapsed().as_secs_f64() * 1e3;
            true
        });
        self
    }
}

/// Projection-backend wrapper that executes any underlying [`BonsaiProjectionBackend`] while
/// producing chained Method-of-Four-Russians (`Fp61` / `B61Ext5`) + `Standard128` `OuterLab71` PCS
/// proofs for every `PTQ1_0` linear projection (including `lm_head`!), returning the exact
/// `f16`-scaled proved outputs (never an uncompared side-car) and stapling a non-manipulable
/// 1-uniform VRF inverse-CDF proof into a canonical [`StapledInferenceBundle`] (`b"DRGSTPL1"`).
pub struct StapledBonsaiBackend<B: BonsaiProjectionBackend> {
    pub inner: B,
    pub model_name: String,
    pub act_bits: u8,
    pub domain: Vec<u8>,
    pub max_projections: Option<usize>,
    shared_cache: Option<SharedStapledWeightCache>,
    packed_cache: HashMap<
        String,
        (
            Arc<bonsai_model::four_russians_sumcheck::PackedFourRussiansTernary>,
            bonsai_model::four_russians_sumcheck::WeightCommitment,
        ),
    >,
    // Only the funded meter requests replay-only bundles. All public
    // constructors retain full projection witnesses for independent audit.
    meter_guard: Option<MeterGuard<B>>,
    planned_order: Vec<String>,
    pending_records: Vec<StapledRecordedProjection>,
    pending_links: Vec<StapledLayerLink>,
    step_index: u64,
    prompt_digest: [u8; 32],
    step_chain_digest: [u8; 32],
    temperature_q16: u32,
    expected_projection_count: u32,
    last_logit_scale_f32_bits: u32,
    transcript: Option<bonsai_model::four_russians_sumcheck::FourRussiansTranscript>,
    pinned_model_commitment: [u8; 32],
    /// Omit every projection's `PTQ1_0` group-scale table from emitted bundles (default). The
    /// verifier resolves them from its own weights by `scale_commit`; shipping them costs
    /// `rows * cols / 128` scalars per projection per token.
    pub elide_scale_tables: bool,
}

impl<B: BonsaiProjectionBackend> StapledBonsaiBackend<B> {
    pub fn new(
        inner: B,
        model_name: impl Into<String>,
        act_bits: u8,
        max_projections: Option<usize>,
    ) -> Self {
        Self {
            inner,
            model_name: model_name.into(),
            act_bits,
            domain: STAPLED_BUNDLE_DOMAIN.to_vec(),
            max_projections,
            shared_cache: None,
            packed_cache: HashMap::new(),
            meter_guard: None,
            planned_order: Vec::new(),
            pending_records: Vec::new(),
            pending_links: Vec::new(),
            step_index: 0,
            prompt_digest: [0u8; 32],
            step_chain_digest: [0u8; 32],
            temperature_q16: 65_536,
            expected_projection_count: 0,
            last_logit_scale_f32_bits: 0,
            transcript: None,
            pinned_model_commitment: [0u8; 32],
            elide_scale_tables: true,
        }
    }

    /// Construct a [`StapledBonsaiBackend`] borrowing a startup-cached [`SharedStapledWeightCache`]
    /// (`0` weight re-packing and `0` `OuterLab71` re-committing per HTTP request!).
    pub fn with_shared_cache(
        inner: B,
        model_name: impl Into<String>,
        act_bits: u8,
        max_projections: Option<usize>,
        shared_cache: SharedStapledWeightCache,
        pinned_model_commitment: [u8; 32],
    ) -> Self {
        let mut s = Self::new(inner, model_name, act_bits, max_projections);
        s.shared_cache = Some(shared_cache);
        s.pinned_model_commitment = pinned_model_commitment;
        s
    }

    /// Precompute static `Standard128` `OuterLab71` `WeightCommitment`s for all `PTQ1_0` projections in
    /// `weights` (in exact execution order). Fails closed if any weight is non-`PTQ1_0` (`F1.1d`).
    pub fn precommit_weights(
        &mut self,
        weights: &[&BonsaiPtq1Weight],
    ) -> Result<[u8; 32], InferenceError> {
        let limit = self.max_projections.unwrap_or(weights.len());
        let mut entries: Vec<(&str, bonsai_model::four_russians_sumcheck::WeightCommitment)> =
            Vec::new();
        for &w in weights {
            if entries.len() >= limit {
                break;
            }
            require_stapled_ptq1(w)?;
            let (_, wc) = self.get_or_pack_weight(w)?;
            entries.push((w.name.as_str(), wc));
        }
        let commit = compute_stapled_model_commitment(&entries);
        self.pinned_model_commitment = commit;
        self.plan_order(&weights[..entries.len()]);
        Ok(commit)
    }

    fn plan_order(&mut self, weights: &[&BonsaiPtq1Weight]) {
        if self.planned_order.iter().map(String::as_str).ne(weights.iter().map(|w| w.name.as_str())) {
            self.planned_order = weights.iter().map(|w| w.name.clone()).collect();
        }
    }

    fn get_or_pack_weight(
        &mut self,
        w: &BonsaiPtq1Weight,
    ) -> Result<
        (
            Arc<bonsai_model::four_russians_sumcheck::PackedFourRussiansTernary>,
            bonsai_model::four_russians_sumcheck::WeightCommitment,
        ),
        InferenceError,
    > {
        if let Some(ref shared) = self.shared_cache {
            if let Some(entry) = shared.get(&w.name) {
                return Ok((Arc::clone(&entry.0), entry.1));
            }
        }
        if let Some(entry) = self.packed_cache.get(&w.name) {
            return Ok((Arc::clone(&entry.0), entry.1));
        }
        let packed = pack_stapled_weight(w)?;
        let wc = packed.commitment();
        let arc = Arc::new(packed);
        self.packed_cache.insert(w.name.clone(), (Arc::clone(&arc), wc));
        Ok((arc, wc))
    }

    /// Begin recording a fresh stapled token step bound to all bundle header fields.
    #[allow(clippy::too_many_arguments)]
    pub fn begin_stapled_step(
        &mut self,
        model_commitment: [u8; 32],
        chain: &StapledStepChain,
        step_index: u64,
        temperature_q16: u32,
        expected_projection_count: u32,
        ziv_cert: Option<&ZivFreivaldsRoundingCert>,
    ) {
        let prompt_digest = chain.prompt_digest();
        let step_chain_digest = chain.digest();
        if self.pinned_model_commitment != model_commitment {
            // A caller supplying an independent commitment may have no
            // local plan. The final commitment check still applies.
            self.planned_order.clear();
        }
        self.pinned_model_commitment = model_commitment;
        self.prompt_digest = prompt_digest;
        self.step_chain_digest = step_chain_digest;
        self.step_index = step_index;
        self.temperature_q16 = temperature_q16;
        self.expected_projection_count = expected_projection_count;
        self.last_logit_scale_f32_bits = 0;
        self.pending_records.clear();
        self.pending_links.clear();
        let mut tr = bonsai_model::four_russians_sumcheck::FourRussiansTranscript::new(&self.domain);
        absorb_stapled_bundle_header(
            &mut tr,
            &model_commitment,
            &prompt_digest,
            &step_chain_digest,
            step_index,
            temperature_q16,
            expected_projection_count,
            ziv_cert,
        );
        self.transcript = Some(tr);
    }

    /// Finish the recorded step: derive logits from the final projection's `y_vec` and
    /// `last_logit_scale_f32_bits`, build `ProbMerkleSumTree`, sample `selected_token` by the
    /// 1-uniform VRF inverse-CDF under [`stapled_vrf_binding_digest`], and emit the
    /// [`StapledInferenceBundle`].
    #[allow(clippy::too_many_arguments)]
    pub fn finalize_stapled_bundle(
        &mut self,
        temperature_q16: u32,
        client_nonce: [u8; 32],
        server_commit: bonsai_model::four_russians_sumcheck::VrfServerCommitment,
        server_nonce: [u8; 32],
        ziv_cert: Option<ZivFreivaldsRoundingCert>,
    ) -> Result<(StapledInferenceBundle, Vec<StapledRecordedProjection>, Vec<f32>, [u8; 32], u64), InferenceError> {
        let _tr = self
            .transcript
            .take()
            .ok_or_else(|| engine_err("finalize_stapled_bundle called without begin_stapled_step"))?;
        if self.pending_records.len() != self.expected_projection_count as usize {
            return Err(engine_err("recorded projection count differs from stapled header"));
        }
        if temperature_q16 != self.temperature_q16 {
            return Err(engine_err("sampling temperature differs from stapled header"));
        }
        let pairs: Vec<(&str, bonsai_model::four_russians_sumcheck::WeightCommitment)> = self.pending_records
            .iter()
            .map(|r| (r.layer_name.as_str(), r.proof.weight_commit))
            .collect();
        let actual_commit = compute_stapled_model_commitment(&pairs);
        if actual_commit != self.pinned_model_commitment {
            return Err(engine_err(
                "executed projection sequence differs from pre-committed stapled model_commitment",
            ));
        }
        if self.pending_records.is_empty() {
            return Err(engine_err("no ternary projections recorded for stapled bundle"));
        }
        let logit_scale_bits = self.last_logit_scale_f32_bits;
        let binding = stapled_vrf_binding_digest(
            &self.pinned_model_commitment,
            &self.step_chain_digest,
            temperature_q16,
        );

        let final_proof = &self.pending_records.last().unwrap().proof;
        let derived_logits = derive_logits_from_final_projection(final_proof, logit_scale_bits)
            .map_err(|e| engine_err(e.to_string()))?;
        let probs = quantize_logits_to_vrf_probs(&derived_logits, temperature_q16).map_err(engine_err)?;
        let tree = bonsai_model::four_russians_sumcheck::ProbMerkleSumTree::build(&probs)
            .map_err(|e| engine_err(format!("ProbMerkleSumTree::build: {e}")))?;
        let vrf_sample = bonsai_model::four_russians_sumcheck::prove_vrf_inverse_cdf(
            &tree,
            client_nonce,
            server_commit,
            server_nonce,
            binding,
            self.step_index,
        )
        .map_err(|e| engine_err(format!("prove_vrf_inverse_cdf: {e}")))?;

        let mut records = std::mem::take(&mut self.pending_records);
        let layer_links = std::mem::take(&mut self.pending_links);
        let projections: Vec<StapledProjectionRecord> = if self.meter_guard.is_some() {
            std::mem::take(&mut records)
                .into_iter()
                .map(|r| StapledProjectionRecord { layer_name: r.layer_name, proof: r.proof })
                .collect()
        } else {
            records
                .iter_mut()
                .map(|r| {
                    // Preserve the complete audit record, but avoid allocating
                    // a second scale table just to discard it on the wire.
                    let scales = if self.elide_scale_tables {
                        r.proof.weight_opening.scale_opening.as_mut()
                            .map(|s| std::mem::take(&mut s.scales_fp))
                    } else {
                        None
                    };
                    let mut proof = r.proof.clone();
                    if let Some(scales) = scales {
                        r.proof.weight_opening.scale_opening.as_mut().unwrap().scales_fp = scales;
                        proof.elide_scale_table();
                    }
                    StapledProjectionRecord { layer_name: r.layer_name.clone(), proof }
                })
                .collect()
        };
        let bundle = StapledInferenceBundle {
            version: STAPLED_BUNDLE_VERSION,
            model_name: self.model_name.clone(),
            model_commitment: self.pinned_model_commitment,
            domain: self.domain.clone(),
            step_index: self.step_index,
            prompt_digest: self.prompt_digest,
            step_chain_digest: self.step_chain_digest,
            temperature_q16,
            logit_scale_f32_bits: logit_scale_bits,
            expected_projection_count: self.expected_projection_count,
            selected_token: vrf_sample.token_id as u32,
            projections,
            layer_links,
            vrf_sample,
            ziv_cert,
        };
        Ok((bundle, records, derived_logits, tree.root(), tree.total_mass()))
    }
}

/// The prover and a restarted generation must feed the same dequantized
/// values into the next layer. The inner backend's FP32 result is not used.
struct StapledProjection {
    x_i64: Vec<i64>,
    y_i128: Vec<i128>,
    proved_out: Vec<f32>,
    last_row_scale_bits: u32,
}

fn stapled_projection(
    packed: &bonsai_model::four_russians_sumcheck::PackedFourRussiansTernary,
    weight: &BonsaiPtq1Weight,
    x_rot: &[f32],
    rows: usize,
    act_bits: u8,
) -> Result<StapledProjection, InferenceError> {
    if (packed.cols(), packed.rows()) != (weight.k, weight.n) {
        return Err(engine_err(format!("packed shape mismatch for '{}'", weight.name)));
    }
    let qa = quantize_activations_absmax(x_rot, rows, weight.k, act_bits)?;
    let x_i64: Vec<i64> = qa.data.iter().map(|&v| i64::from(v)).collect();
    let y_i128 = packed.cleartext_gemm_i128(&x_i64, rows);
    let (proved_out, last_row_scale_bits) = stapled_dequantize_proved_output(
        &y_i128,
        &qa.act_scales,
        rows,
        weight.n,
        packed.has_group_scales(),
    );
    Ok(StapledProjection { x_i64, y_i128, proved_out, last_row_scale_bits })
}

impl<B: BonsaiProjectionBackend> BonsaiProjectionBackend for StapledBonsaiBackend<B> {
    fn prepare_weight(&mut self, weight: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        self.inner.prepare_weight(weight)?;
        require_stapled_ptq1(weight)?;
        let _ = self.get_or_pack_weight(weight)?;
        Ok(())
    }

    fn begin_step(&mut self, rows: usize) -> Result<(), InferenceError> {
        self.inner.begin_step(rows)
    }

    fn begin_step_for_weights(
        &mut self,
        weights: &[&BonsaiPtq1Weight],
        rows: usize,
    ) -> Result<(), InferenceError> {
        self.inner.begin_step_for_weights(weights, rows)
    }

    fn project_rotated(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let active_transcript = self.transcript.is_some();
        let should_prove = active_transcript
            && self
                .max_projections
                .map_or(true, |lim| self.pending_records.len() < lim);
        if should_prove {
            let index = self.pending_records.len();
            if index >= self.expected_projection_count as usize
                || (!self.planned_order.is_empty() && self.planned_order.get(index) != Some(&weight.name))
            {
                return Err(engine_err(format!("unexpected stapled projection {index}: {}", weight.name)));
            }
        }
        let inner_out = if should_prove
            && self.meter_guard.is_some_and(|guard| guard(&mut self.inner, weight, x_rot, rows))
        {
            None
        } else {
            Some(self.inner.project_rotated(weight, x_rot, rows)?)
        };
        if active_transcript && weight.quant != BonsaiWeightQuant::Ptq1_0 {
            return Err(engine_err(format!(
                "stapled prover refuses unproven non-PTQ1_0 projection '{}' ({:?})",
                weight.name, weight.quant
            )));
        }
        if should_prove {
            let (packed_w, wc) = self.get_or_pack_weight(weight)?;
            let StapledProjection { x_i64, y_i128, proved_out, last_row_scale_bits } =
                stapled_projection(&packed_w, weight, x_rot, rows, self.act_bits)?;
            let x_fp: Vec<bonsai_model::four_russians_sumcheck::Fp> = x_i64
                .iter()
                .map(|&v| bonsai_model::four_russians_sumcheck::fp_from_i64(v))
                .collect();
            let y_fp: Vec<bonsai_model::four_russians_sumcheck::Fp> = y_i128
                .iter()
                .map(|&v| bonsai_model::four_russians_sumcheck::fp_from_i128(v))
                .collect();

            if rows.checked_mul(weight.n) != Some(proved_out.len())
                || inner_out.as_ref().is_some_and(|values| {
                    values.len() != proved_out.len() || values.iter().any(|v| !v.is_finite())
                })
            {
                return Err(engine_err(format!(
                    "inner backend projection '{}' shape/finiteness diverged from proved PTQ1_0 output",
                    weight.name
                )));
            }
            self.last_logit_scale_f32_bits = last_row_scale_bits;
            drop((inner_out, x_i64, y_i128));

            let tr = self.transcript.as_mut().expect("active stapled transcript");
            if let Some(prev) = self.pending_records.last() {
                let x_commit = bonsai_model::four_russians_sumcheck::commit_fp_matrix(
                    bonsai_model::four_russians_sumcheck::ACTIVATION_COMMIT_DOMAIN,
                    rows,
                    weight.k,
                    &x_fp,
                );
                let link = if prev.proof.y_commit == x_commit {
                    StapledLayerLink::DirectChain
                } else {
                    StapledLayerLink::UnprovedTransition {
                        prev_y_commit: prev.proof.y_commit,
                        next_x_commit: x_commit,
                    }
                };
                absorb_stapled_layer_link(tr, &link);
                self.pending_links.push(link);
            }
            tr.absorb_bytes(b"layer_name", weight.name.as_bytes());
            let (proof, x_fp, y_fp) = if self.meter_guard.is_some() {
                let proof = bonsai_model::four_russians_sumcheck::prove_matmul_sumcheck_for_replay(
                    tr, &packed_w, wc, &x_fp, y_fp, rows,
                );
                (proof, Vec::new(), Vec::new())
            } else {
                let proof = bonsai_model::four_russians_sumcheck::prove_matmul_sumcheck(
                    tr, &packed_w, wc, &x_fp, &y_fp, rows,
                );
                (proof, x_fp, y_fp)
            };
            let proof = proof
                .map_err(|e| engine_err(format!("Four-Russians sumcheck prove {}: {e}", weight.name)))?;
            self.pending_records.push(StapledRecordedProjection {
                layer_name: weight.name.clone(),
                weight: packed_w,
                weight_commit: wc,
                x_fp,
                y_fp,
                t_tok: rows,
                proof,
            });
            return Ok(proved_out);
        }
        Ok(inner_out.expect("unproved projection always invokes the inner backend"))
    }

    fn stats(&self) -> BonsaiProjStats {
        self.inner.stats()
    }
}

/// Complete output of one end-to-end `--prove=stapled` Bonsai forward + VRF sampling pass.
pub struct StapledInferencePassOutput {
    pub bundle: StapledInferenceBundle,
    pub records: Vec<StapledRecordedProjection>,
    pub logits: Vec<f32>,
    pub prob_root: [u8; 32],
    pub total_mass: u64,
}

/// Run a real portable (`forward_tokens_verifiable`, zero host `libm`) forward pass of `model`
/// (including `lm_head`!) through `backend` under `--prove=stapled`, proving every `PTQ1_0` linear
/// projection via hoisted-LUT Four-Russians sumcheck + `Standard128` `OuterLab71` PCS and stapling the
/// 1-uniform VRF inverse-CDF sample into a canonical `b"DRGSTPL1"` bundle.
///
/// `token_ids` are the tokens this step consumes (the whole prompt at step 0, then the previous
/// selected token) and `chain` is the step chain BEFORE this step; the caller advances it with
/// the returned `selected_token`.
#[allow(clippy::too_many_arguments)]
pub fn run_stapled_bonsai_pass<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut StapledBonsaiBackend<B>,
    state: &mut BonsaiModelState,
    token_ids: &[u32],
    chain: &StapledStepChain,
    temperature_q16: u32,
    client_nonce: [u8; 32],
    server_commit: bonsai_model::four_russians_sumcheck::VrfServerCommitment,
    server_nonce: [u8; 32],
    step_index: u64,
    ziv_cert: Option<ZivFreivaldsRoundingCert>,
) -> Result<StapledInferencePassOutput, InferenceError> {
    if token_ids.is_empty() {
        return Err(engine_err("run_stapled_bonsai_pass requires at least 1 input token"));
    }
    let all_weights = model.worker_weights(false, true);
    let expected_proj_count = backend
        .max_projections
        .map_or(all_weights.len(), |lim| lim.min(all_weights.len())) as u32;
    let model_commit = if backend.shared_cache.is_some()
        && backend.pinned_model_commitment != [0u8; 32]
        && backend.max_projections.is_none()
    {
        backend.plan_order(&all_weights);
        backend.pinned_model_commitment
    } else {
        backend.precommit_weights(&all_weights)?
    };
    backend.begin_stapled_step(
        model_commit,
        chain,
        step_index,
        temperature_q16,
        expected_proj_count,
        ziv_cert.as_ref(),
    );
    if backend.meter_guard.is_some() {
        // No DRGVTOK2 consumer here. Still execute the same portable
        // trunk and prove the last row's head. The staple has its own
        // transcript, and derives logits from the proved integer output.
        VerifiableTokenMode::ChunkBuf.validate_lm_head(true, None, state.uses_exact_fp32_gdn())?;
        let (hidden, _) = forward_trunk(
            model, backend, state, token_ids, TokenMathMode::Portable, None, |_, _| {},
        )?;
        let d = model.config.hidden_size;
        let last = &hidden[(token_ids.len() - 1) * d..token_ids.len() * d];
        model.lm_head_rows(backend, last, 1, &model.output_norm, true, None)?;
    } else {
        forward_tokens_verifiable(
            model, backend, state, token_ids, VerifiableTokenMode::ChunkBuf, true, None,
        )?;
    }
    let (bundle, records, logits, prob_root, total_mass) = backend.finalize_stapled_bundle(
        temperature_q16,
        client_nonce,
        server_commit,
        server_nonce,
        ziv_cert,
    )?;
    Ok(StapledInferencePassOutput {
        bundle,
        records,
        logits,
        prob_root,
        total_mass,
    })
}

/// Dequantise a proved projection output exactly as [`StapledBonsaiBackend`] hands it to the
/// rest of the forward pass, and return the `f32` bits of the last row's output scale (the
/// final projection's value is the bundle's `logit_scale`). Shared by the prover and
/// [`StapledReplayVerifier`] so the two cannot drift.
fn stapled_dequantize_proved_output(
    y_i128: &[i128],
    act_scales: &[f32],
    rows: usize,
    n: usize,
    group_scaled: bool,
) -> (Vec<f32>, u32) {
    let inv_shift = if group_scaled {
        bonsai_model::four_russians_sumcheck::PTQ1_0_SCALE_INV_SHIFT_F64
    } else {
        1.0
    };
    let mut out = Vec::with_capacity(rows * n);
    for r in 0..rows {
        let row_scale = f64::from(act_scales[r]) * inv_shift;
        for j in 0..n {
            out.push(((y_i128[r * n + j] as f64) * row_scale) as f32);
        }
    }
    let last_row_scale = ((f64::from(act_scales[rows - 1]).max(1e-12)) * inv_shift) as f32;
    (out, last_row_scale.to_bits())
}

/// A model's stapled-proof commitments, computed by the verifier from its own copy of the
/// weights (never taken from the worker): the projection `model_commitment`, the projection
/// count, and every `PTQ1_0` group-scale table keyed by `scale_commit`, so bundles may omit
/// them.
pub struct StapledReplayModel<'m> {
    // Only the owner that checked the model/cache association can opt in.
    registered: Option<&'m meter::RegisteredWorkerCache>,
    model: &'m BonsaiGgufModel,
    model_commitment: [u8; 32],
    projection_count: usize,
    scale_tables: bonsai_model::four_russians_sumcheck::ScaleTables,
}

impl<'m> StapledReplayModel<'m> {
    /// Pack and commit every projection of `model` (expensive; do it once per model).
    pub fn commit(model: &'m BonsaiGgufModel) -> Result<Self, InferenceError> {
        let weights = model.worker_weights(false, true);
        // A verifier needs the scale tables, but never opens the packed trits itself.
        // Drop each packed matrix before allocating the next one.
        let mut scale_tables = bonsai_model::four_russians_sumcheck::ScaleTables::new();
        let mut entries = Vec::with_capacity(weights.len());
        for w in weights {
            require_stapled_ptq1(w)?;
            let packed = pack_stapled_weight(w)?;
            entries.push((w.name.as_str(), packed.commitment()));
            scale_tables.insert_from_packed(&packed);
        }
        Ok(Self {
            registered: None,
            model,
            model_commitment: compute_stapled_model_commitment(&entries),
            projection_count: entries.len(),
            scale_tables,
        })
    }

    /// Reconstruct verifier tables for a locally registered model without
    /// recomputing its OuterLab71 commitments. The caller must authenticate the
    /// exact model file AND its prior commitment independently of the worker.
    /// Use `commit` when registering a new model or checking the association.
    pub fn from_registered_commitment(
        model: &'m BonsaiGgufModel,
        expected: [u8; 32],
        count: usize,
    ) -> Result<Self, InferenceError> {
        let weights = model.worker_weights(false, true);
        if expected == [0; 32] || count == 0 || weights.len() != count {
            return Err(engine_err("invalid registered Bonsai commitment or projection count"));
        }
        let mut scale_tables = bonsai_model::four_russians_sumcheck::ScaleTables::new();
        for weight in weights {
            require_stapled_ptq1(weight)?;
            scale_tables.insert_from_ptq1_0_blocks(weight.n, weight.k, &weight.raw_blocks)
                .map_err(|e| engine_err(format!("registered scales {}: {e}", weight.name)))?;
        }
        Ok(Self { registered: None, model, model_commitment: expected, projection_count: count, scale_tables })
    }

    /// Reuse a cache this party built itself with [`precommit_stapled_model_weights`].
    pub fn from_precommitted(
        model: &'m BonsaiGgufModel,
        cache: &SharedStapledWeightCache,
        model_commitment: [u8; 32],
        projection_count: usize,
    ) -> Self {
        let mut scale_tables = bonsai_model::four_russians_sumcheck::ScaleTables::new();
        for (packed, _) in cache.values() {
            scale_tables.insert_from_packed(packed);
        }
        Self {
            registered: None,
            model,
            model_commitment,
            projection_count,
            scale_tables,
        }
    }

    pub fn model_commitment(&self) -> [u8; 32] {
        self.model_commitment
    }

    pub fn projection_count(&self) -> usize {
        self.projection_count
    }

    pub fn scale_tables(&self) -> &bonsai_model::four_russians_sumcheck::ScaleTables {
        &self.scale_tables
    }
}

/// Open replay transport. Omit all X vectors and encode Y as exact signed blocks.
/// The magic distinguishes it from a self-contained projection proof.
pub const STAPLED_REPLAY_MAGIC: &[u8; 8] = b"DRGRPLY2";

impl StapledInferenceBundle {
    /// Consume a full bundle, retaining the input commitments, proofs and public outputs.
    /// Only [`StapledReplayVerifier::verify_next_replay_bytes`] can verify this transport.
    pub fn into_replay_bytes(self) -> Vec<u8> {
        self.to_bytes_for::<true>()
    }

    fn decode_replay_bytes(bytes: Vec<u8>) -> Result<Self, StapledBundleError> {
        Self::from_bytes_for::<true>(&bytes)
    }
}

enum ReplayBundle<'b> {
    Full(&'b StapledInferenceBundle),
    Reconstruct(&'b mut StapledInferenceBundle),
}

impl ReplayBundle<'_> {
    fn bundle(&self) -> &StapledInferenceBundle {
        match self {
            Self::Full(b) => b,
            Self::Reconstruct(b) => b,
        }
    }
}

/// Feed projection outputs into the portable pass. Full bundles already passed sumcheck.
/// Compact bundles receive the derived inputs here and must pass sumcheck before release.
struct StapledReplayBackend<'b> {
    source: ReplayBundle<'b>,
    act_bits: u8,
    next: usize,
    last_logit_scale_bits: u32,
}

impl BonsaiProjectionBackend for StapledReplayBackend<'_> {
    fn prepare_weight(&mut self, _weight: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }

    fn project_rotated(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        use bonsai_model::four_russians_sumcheck::{fp_from_i64, fp_to_centered_i64};
        let idx = self.next;
        let records = &self.source.bundle().projections;
        let rec = records.get(idx).ok_or_else(|| {
            engine_err(format!(
                "model executes projection {idx} ('{}') but the bundle proves only {}",
                weight.name,
                records.len()
            ))
        })?;
        let p = &rec.proof;
        if rec.layer_name != weight.name || p.t_tok != rows || p.cols != weight.k || p.rows != weight.n {
            return Err(engine_err(format!(
                "projection {idx}: bundle proves '{}' ({}x{}x{}), model executes '{}' ({rows}x{}x{})",
                rec.layer_name, p.t_tok, p.rows, p.cols, weight.name, weight.n, weight.k
            )));
        }
        let qa = quantize_activations_absmax(x_rot, rows, weight.k, self.act_bits)?;
        // Compact replay reads y before sumcheck. Bound all accesses by the local model.
        if rows.checked_mul(weight.n) != Some(p.y_vec.len()) {
            return Err(engine_err(format!("projection {idx}: wrong output length")));
        }
        let derived = qa.data.iter().map(|&v| fp_from_i64(i64::from(v)));
        if matches!(self.source, ReplayBundle::Full(_)) && !p.x_vec.iter().copied().eq(derived.clone()) {
            return Err(engine_err(format!(
                "projection {idx} ('{}'): proved input is not the activation the model computes",
                weight.name
            )));
        }
        let y_i128: Vec<i128> = p.y_vec.iter().map(|&v| i128::from(fp_to_centered_i64(v))).collect();
        let (out, scale_bits) = stapled_dequantize_proved_output(
            &y_i128,
            &qa.act_scales,
            rows,
            weight.n,
            p.weight_opening.scale_opening.is_some(),
        );
        if let ReplayBundle::Reconstruct(bundle) = &mut self.source {
            bundle.projections[idx].proof.x_vec = derived.collect();
        }
        self.next += 1;
        self.last_logit_scale_bits = scale_bits;
        Ok(out)
    }

    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}

/// Whole-pass verifier for a stapled generation ([`TransitionRegime::VerifiedReplay`]).
///
/// The bundle proves each projection `y = W x`. This verifier closes everything between them:
/// it runs the model's portable forward pass itself (embedding lookup from the prompt tokens,
/// norms, activations, attention, recurrent state, residual adds, re-quantisation), takes each
/// projection's output from the bundle, and requires each projection's proved input to equal the
/// activation it derived. It recomputes `logit_scale` from its own final activation scale and
/// carries the KV/recurrent state and the step chain across steps, so step `k` is bound to the
/// prompt and every earlier sampled token.
///
/// It needs the model's non-projection tensors (and computes the projection commitments from its
/// own weights); it is not a thin client. After a failed step the forward state is unusable and
/// every later call fails.
pub struct StapledReplayVerifier<'a> {
    committed: &'a StapledReplayModel<'a>,
    act_bits: u8,
    state: BonsaiModelState,
    chain: StapledStepChain,
    pending_input: Vec<u32>,
    poisoned: bool,
}

impl<'a> StapledReplayVerifier<'a> {
    /// Start a generation. `prompt_tokens` are the tokens step 0 consumes; `prompt_digest` is the
    /// digest both sides bind into the step chain (token ids for the CLI, the chat messages over
    /// HTTP).
    pub fn new(
        committed: &'a StapledReplayModel<'a>,
        run_cfg: &BonsaiRunConfig,
        prompt_tokens: &[u32],
        prompt_digest: [u8; 32],
    ) -> Result<Self, InferenceError> {
        if prompt_tokens.is_empty() {
            return Err(engine_err("stapled replay needs at least 1 prompt token"));
        }
        Ok(Self {
            committed,
            act_bits: run_cfg.act_bits,
            state: BonsaiModelState::new_for_model(
                committed.model,
                run_cfg.try_chunk_buf_config()?,
            ),
            chain: StapledStepChain::new(prompt_digest),
            pending_input: prompt_tokens.to_vec(),
            poisoned: false,
        })
    }

    /// Chain state the next bundle must carry.
    pub fn chain(&self) -> &StapledStepChain {
        &self.chain
    }

    /// Verify the next step's bundle: the projections-only checks, then the replay.
    pub fn verify_next_step(
        &mut self,
        bundle: &StapledInferenceBundle,
        client_nonce: [u8; 32],
        server_commit: bonsai_model::four_russians_sumcheck::VrfServerCommitment,
        step_index: u64,
        temperature_q16: u32,
    ) -> Result<StapledVerdict, StapledBundleError> {
        self.verify_replaying(
            ReplayBundle::Full(bundle),
            client_nonce,
            server_commit,
            step_index,
            temperature_q16,
        )
    }

    /// Verify a DRGRPLY2 bundle in one portable pass, deriving every x from local state
    /// and the supplied y values. Those outputs remain provisional until *all* the
    /// original projection, draw and scale checks succeed. Discard the verifier on failure.
    pub fn verify_next_replay_bytes(
        &mut self,
        bytes: Vec<u8>,
        client_nonce: [u8; 32],
        server_commit: bonsai_model::four_russians_sumcheck::VrfServerCommitment,
        step_index: u64,
        temperature_q16: u32,
    ) -> Result<StapledVerdict, StapledBundleError> {
        let mut bundle = StapledInferenceBundle::decode_replay_bytes(bytes)?;
        self.verify_replaying(
            ReplayBundle::Reconstruct(&mut bundle),
            client_nonce,
            server_commit,
            step_index,
            temperature_q16,
        )
    }

    fn verify_replaying(
        &mut self,
        source: ReplayBundle<'_>,
        client_nonce: [u8; 32],
        server_commit: bonsai_model::four_russians_sumcheck::VrfServerCommitment,
        step_index: u64,
        temperature_q16: u32,
    ) -> Result<StapledVerdict, StapledBundleError> {
        if self.poisoned {
            return Err(StapledBundleError::ReplayMismatch(
                "an earlier step failed replay; the forward state is no longer usable".into(),
            ));
        }
        let exp = StapledExpectations {
            model_commitment: self.committed.model_commitment,
            client_nonce,
            server_commit,
            step_index,
            temperature_q16,
            chain: self.chain,
            projection_count: Some(self.committed.projection_count),
        };
        let verify = |bundle: &StapledInferenceBundle| {
            verify_stapled_spot_check(bundle, &exp, Some(&self.committed.scale_tables))
        };
        let preverified = match &source {
            ReplayBundle::Full(bundle) => Some(verify(bundle)?),
            ReplayBundle::Reconstruct(_) => None,
        };

        // The replay mutates the KV/recurrent state; only a complete match clears this.
        self.poisoned = true;
        let mut replay = StapledReplayBackend {
            source,
            act_bits: self.act_bits,
            next: 0,
            last_logit_scale_bits: 0,
        };
        forward_tokens_verifiable(
            self.committed.model,
            &mut replay,
            &mut self.state,
            &self.pending_input,
            VerifiableTokenMode::ChunkBuf,
            true,
            None,
        )
        .map_err(|e| StapledBundleError::ReplayMismatch(e.to_string()))?;
        let bundle = replay.source.bundle();
        if replay.next != bundle.projections.len() {
            return Err(StapledBundleError::ReplayMismatch(format!(
                "bundle proves {} projections, the model executed {}",
                bundle.projections.len(),
                replay.next
            )));
        }
        let verdict = match preverified {
            Some(verdict) => verdict,
            None => verify(bundle)?,
        };
        if replay.last_logit_scale_bits != bundle.logit_scale_f32_bits {
            return Err(StapledBundleError::LogitScaleMismatch {
                declared: bundle.logit_scale_f32_bits,
                replayed: replay.last_logit_scale_bits,
            });
        }
        self.poisoned = false;
        self.chain.advance(step_index, bundle.selected_token);
        self.pending_input = vec![bundle.selected_token];
        Ok(verdict.into_verified_replay())
    }
}

/// First-class `Dispute58`-backed confidential `StreamReinsPIRe` backend for `BonsaiEngine`.
///
/// Wraps [`InProcessStreamReinsPireBackend`] with mandatory [`StreamDisputeRecorder`] (`QAUTH`
/// + `SignedStreamReceipt`) so every projection is cryptographically attested and any pre-decrypt
/// `DirectStreamSketch` rejection (`sk_reads == 0`) captures a complete [`PendingDispute58Evidence`]
/// bundle directly drivable through `dreggference-col-dispute` (`Dispute58`) to
/// [`crate::stream_dispute::Verdict::SlashWorker`].
pub struct DisputeBackedStreamBackend {
    inner: InProcessStreamReinsPireBackend,
}

impl DisputeBackedStreamBackend {
    pub fn new(cfg: BonsaiRunConfig, dispute_cfg: StreamDisputeConfig, worker_sk: SigningKey) -> Self {
        Self {
            inner: InProcessStreamReinsPireBackend::new(cfg)
                .with_dispute_recording(dispute_cfg, worker_sk),
        }
    }

    pub fn prepare_all_parallel(&mut self, weights: &[&BonsaiPtq1Weight]) -> Result<(), InferenceError> {
        self.recorder_mut().register_model_weights(weights);
        self.inner.prepare_all_parallel(weights)
    }

    pub fn commitments_for(
        &mut self,
        weight: &BonsaiPtq1Weight,
    ) -> Result<Arc<StreamModelCommitments>, InferenceError> {
        self.inner.commitments_for(weight)
    }

    pub fn recorder(&self) -> &StreamDisputeRecorder {
        self.inner
            .dispute_recorder()
            .expect("DisputeBackedStreamBackend always has recorder")
    }

    pub fn recorder_mut(&mut self) -> &mut StreamDisputeRecorder {
        self.inner
            .dispute_recorder_mut()
            .expect("DisputeBackedStreamBackend always has recorder")
    }

    pub fn pending_disputes(&self) -> &[PendingDispute58Evidence] {
        self.recorder().pending_disputes()
    }

    pub fn honest_evidence(&self) -> &[PendingDispute58Evidence] {
        self.recorder().honest_evidence()
    }

    pub fn expected_receipt_for(&self, evidence: &PendingDispute58Evidence) -> StreamReceiptExpectation {
        self.inner
            .expected_receipt_for(evidence)
            .expect("DisputeBackedStreamBackend always has a pinned dispute worker")
    }

    /// Drive a captured [`PendingDispute58Evidence`] bundle for `weight` all the way through
    /// `StreamDisputeChallenger` and the 2-round `(Coarse, Fine)` `Dispute58` court processor.
    #[allow(clippy::too_many_arguments)]
    pub fn adjudicate_evidence(
        &mut self,
        weight: &BonsaiPtq1Weight,
        evidence: &PendingDispute58Evidence,
        court_id: Address,
        program_id: Address,
        challenger: Address,
        start_slot: u64,
        strategy: WorkerCourtStrategy,
        explicit_cell: Option<(usize, usize)>,
        force_case: Option<CaseKind>,
    ) -> Result<Dispute58CourtOutcome, InferenceError> {
        let expected = self.expected_receipt_for(evidence);
        let commits = self.commitments_for(weight)?;
        let chal = evidence.challenger(&commits).map_err(engine_err)?;
        let observed_slot = self.recorder().cfg.current_slot;
        let max_skew = self.recorder().cfg.max_slot_skew;
        chal.drive_dispute58_court(
            evidence,
            &expected,
            court_id,
            program_id,
            challenger,
            start_slot,
            observed_slot,
            max_skew,
            strategy,
            explicit_cell,
            force_case,
        )
        .map_err(engine_err)
    }

    #[cfg(test)]
    pub fn set_detailed_fault_for_test(&mut self, spec: Option<InProcessFaultInjection>) {
        self.inner.set_detailed_fault_for_test(spec);
    }
}

impl BonsaiProjectionBackend for DisputeBackedStreamBackend {
    fn prepare_weight(&mut self, weight: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        self.inner.prepare_weight(weight)
    }

    fn begin_step(&mut self, rows: usize) -> Result<(), InferenceError> {
        self.inner.begin_step(rows)
    }

    fn begin_step_for_weights(
        &mut self,
        weights: &[&BonsaiPtq1Weight],
        rows: usize,
    ) -> Result<(), InferenceError> {
        self.inner.begin_step_for_weights(weights, rows)
    }

    fn project_rotated(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        self.inner.project_rotated(weight, x_rot, rows)
    }

    fn stats(&self) -> BonsaiProjStats {
        self.inner.stats()
    }
}

// -----------------------------------------------------------------------------------------------
// TCP `llama-dark-pouw-worker` (`DPW1` binary framing + strict Ed448 WorkerReceipt)
// -----------------------------------------------------------------------------------------------

/// Environment variable pinning the remote worker's 57-byte Ed448 public key (114 hex chars),
/// matching `dark-pouw/dark-pouw-hook.cpp`.
pub const DPW_WORKER_PUBKEY_ENV: &str = "DPW_WORKER_PUBKEY";

/// Parse and strictly validate a 57-byte (`114`-hex-char) RFC 8032 Ed448 worker public key,
/// rejecting wrong lengths, invalid hex, non-canonical field encodings, and small-order points.
pub fn parse_dpw_worker_pubkey_hex(s: &str) -> Result<[u8; ED448_PUBLIC_KEY_LEN], InferenceError> {
    let trimmed = s.trim();
    let hex_str = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
        .unwrap_or(trimmed);
    let expected_hex = ED448_PUBLIC_KEY_LEN * 2;
    if hex_str.len() != expected_hex {
        return Err(engine_err(format!(
            "worker Ed448 pubkey must be {expected_hex} hex chars ({ED448_PUBLIC_KEY_LEN} bytes), got {} chars",
            hex_str.len()
        )));
    }
    let mut out = [0u8; ED448_PUBLIC_KEY_LEN];
    for (i, slot) in out.iter_mut().enumerate() {
        let pair = hex_str
            .get(i * 2..i * 2 + 2)
            .ok_or_else(|| engine_err("non-ASCII hex in worker Ed448 pubkey"))?;
        *slot = u8::from_str_radix(pair, 16)
            .map_err(|e| engine_err(format!("invalid hex in worker Ed448 pubkey: {e}")))?;
    }
    Ed448VerifyingKey::from_bytes(out)
        .map_err(|_| engine_err("worker Ed448 pubkey is non-canonical or small-order"))?;
    Ok(out)
}

/// Read `DPW_WORKER_PUBKEY` (114 hex chars = 57-byte canonical Ed448 key) from the process
/// environment if set and non-empty.
pub fn dpw_worker_pubkey_from_env() -> Result<Option<[u8; ED448_PUBLIC_KEY_LEN]>, InferenceError> {
    match std::env::var(DPW_WORKER_PUBKEY_ENV) {
        Ok(val) if !val.trim().is_empty() => parse_dpw_worker_pubkey_hex(&val).map(Some),
        _ => Ok(None),
    }
}

/// `DPW1` wire constants matching `dark-pouw/dpw-split.h`.
pub const DPW_WIRE_MAGIC: u32 = 0x3157_5044; // "DPW1"
pub const DPW_WIRE_VERSION: u32 = 1;
pub const DPW_MSG_HELLO: u32 = 1;
pub const DPW_MSG_REGISTER: u32 = 2;
pub const DPW_MSG_SESSION: u32 = 3;
pub const DPW_MSG_STREAM_QUERY: u32 = 4;
pub const DPW_MSG_OPEN_Y_COL: u32 = 11;
pub const DPW_MSG_RECEIPT_INFO: u32 = 12;
/// Client-signed Ed448 `DRGCHN/QAUTH/v1` pre-execution frame (`291 B`, pipelined before `DPW_MSG_STREAM_QUERY`).
pub const DPW_MSG_STREAM_QUERY_AUTH: u32 = 13;
pub const DPW_MSG_OK: u32 = 100;
pub const DPW_MSG_ERROR: u32 = 101;
const DPW_SCHEME_STREAM: u8 = 1;

fn dpw_write_frame<W: Write>(w: &mut W, msg_type: u32, payload: &[u8]) -> Result<(), InferenceError> {
    let mut hdr = [0u8; 16];
    hdr[0..4].copy_from_slice(&DPW_WIRE_MAGIC.to_le_bytes());
    hdr[4..8].copy_from_slice(&msg_type.to_le_bytes());
    hdr[8..16].copy_from_slice(&(payload.len() as u64).to_le_bytes());
    w.write_all(&hdr)?;
    if !payload.is_empty() {
        w.write_all(payload)?;
    }
    w.flush()?;
    Ok(())
}

const DPW_MAX_CTRL_FRAME_BYTES: usize = 64 * 1024;
const DPW_MAX_RECEIPT_INFO_BYTES: usize = 4 * 1024;
#[cfg(test)]
const DPW_MAX_DEFAULT_FRAME_BYTES: usize = 256 * 1024 * 1024;
const DPW_READ_CHUNK_BYTES: usize = 1024 * 1024;

fn dpw_read_frame_bounded<R: Read>(
    r: &mut R,
    max_len: usize,
) -> Result<(u32, Vec<u8>), InferenceError> {
    let mut hdr = [0u8; 16];
    r.read_exact(&mut hdr)?;
    let magic = u32::from_le_bytes(hdr[0..4].try_into().unwrap());
    if magic != DPW_WIRE_MAGIC {
        return Err(engine_err(format!("DPW1 bad frame magic 0x{magic:08x}")));
    }
    let msg_type = u32::from_le_bytes(hdr[4..8].try_into().unwrap());
    let len_u64 = u64::from_le_bytes(hdr[8..16].try_into().unwrap());
    if len_u64 > max_len as u64 {
        return Err(engine_err(format!(
            "DPW1 oversized frame {len_u64} bytes (max {max_len})"
        )));
    }
    let len = len_u64 as usize;
    if len == 0 {
        return Ok((msg_type, Vec::new()));
    }
    // Grow incrementally in <= 1 MiB chunks so a peer advertising a large frame and dropping the
    // connection cannot force a single upfront multi-hundred-MiB allocation.
    let mut payload = Vec::with_capacity(len.min(DPW_READ_CHUNK_BYTES));
    let mut remaining = len;
    while remaining > 0 {
        let step = remaining.min(DPW_READ_CHUNK_BYTES);
        let old_len = payload.len();
        payload.resize(old_len + step, 0);
        r.read_exact(&mut payload[old_len..old_len + step])?;
        remaining -= step;
    }
    Ok((msg_type, payload))
}

#[cfg(test)]
fn dpw_read_frame<R: Read>(r: &mut R) -> Result<(u32, Vec<u8>), InferenceError> {
    dpw_read_frame_bounded(r, DPW_MAX_DEFAULT_FRAME_BYTES)
}

fn dpw_put_str(out: &mut Vec<u8>, s: &str) {
    out.extend_from_slice(&(s.len() as u32).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
}

fn dpw_read_str(buf: &[u8], off: &mut usize) -> Result<String, InferenceError> {
    if *off + 4 > buf.len() {
        return Err(engine_err("DPW1 truncated string length"));
    }
    let n = u32::from_le_bytes(buf[*off..*off + 4].try_into().unwrap()) as usize;
    *off += 4;
    if *off + n > buf.len() {
        return Err(engine_err("DPW1 truncated string bytes"));
    }
    let s = String::from_utf8(buf[*off..*off + n].to_vec())
        .map_err(|_| engine_err("DPW1 non-UTF8 string"))?;
    *off += n;
    Ok(s)
}

/// Canonical `DPW1` wire weight digest matching `zc_weight::w_digest()` in
/// `dark-pouw/zero-custodian.cpp` (verified by `dark-pouw/dpw-split.cpp::do_register` and hashed
/// into `compute_group_manifest_root` during `DPW_MSG_REGISTER`).
pub fn dpw_wire_weight_digest_i8(w: &[i8], k: usize, n: usize) -> Digest {
    debug_assert_eq!(w.len(), k * n);
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/zc/w-digest/cpp/v1");
    h.absorb_u64(k as u64);
    h.absorb_u64(n as u64);
    // SAFETY: `i8` and `u8` have identical 1-byte layout with no padding.
    let raw = unsafe { std::slice::from_raw_parts(w.as_ptr() as *const u8, w.len()) };
    h.absorb(raw);
    h.digest()
}

/// Deterministic SHA-256 manifest root for a single-member `stream` `group_desc`
/// matching `dpw::compute_group_manifest_root` in `dark-pouw/dpw-split.cpp`.
pub fn compute_dpw_group_manifest_root(
    gid: u64,
    params: &StreamParams,
    seed: &Digest,
    layer_id: u64,
    name: &str,
    k: usize,
    n: usize,
    w_digest: &Digest,
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(WORKER_MANIFEST_DOMAIN);
    h.update([DPW_SCHEME_STREAM]);
    h.update(gid.to_le_bytes());
    h.update(127u32.to_le_bytes()); // L = 127
    h.update(seed);
    h.update((params.n as u32).to_le_bytes());
    h.update(params.z_bits.to_le_bytes());
    h.update((params.ell as u32).to_le_bytes());
    h.update([u8::from(params.is_production())]);
    h.update(1u32.to_le_bytes()); // chunks = 1
    h.update(layer_id.to_le_bytes());
    h.update(1u32.to_le_bytes()); // members = 1
    h.update((name.len() as u32).to_le_bytes());
    h.update(name.as_bytes());
    h.update((k as u64).to_le_bytes());
    h.update((n as u64).to_le_bytes());
    h.update(1u32.to_le_bytes()); // gain = 1
    h.update(w_digest);
    h.finalize().into()
}

/// Worker identity & receipt ring metadata returned by `MSG_HELLO` / `MSG_RECEIPT_INFO`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DpwWorkerInfo {
    pub backend: String,
    pub worker_pubkey: [u8; ED448_PUBLIC_KEY_LEN],
    pub manifest_root: [u8; 32],
}

struct RegisteredTcpLayer {
    gid: u64,
    layer_id: u64,
    col_scale: Vec<f32>,
    public: StreamLayerParams,
    mask_public: StreamMaskPublic,
    sketch: DirectStreamSketch,
    group_manifest_root: [u8; 32],
}

/// Convert a slice of Bonsai `PTQ1_0` projection weights into transcoded [`Ptq1MatrixWorker`]s
/// matching `ColMaxNorm7` integer weights bit-for-bit, ready to host on [`crate::http_node::WorkerHttpServer`].
pub fn ptq1_workers_from_bonsai_weights(
    weights: &[&BonsaiPtq1Weight],
) -> Result<Vec<Ptq1MatrixWorker>, InferenceError> {
    weights
        .par_iter()
        .map(|w| {
            if w.quant != BonsaiWeightQuant::Ptq1_0 {
                return Err(engine_err(format!(
                    "ptq1_workers_from_bonsai_weights requires PTQ1_0, got {:?} for {}",
                    w.quant, w.name
                )));
            }
            let (tiles, _stats) = transcode_tensor(&w.raw_blocks, w.k, w.n)?;
            Ptq1MatrixWorker::new_with_k(1, w.k as u32, w.n as u32)?.with_weight_tiles(tiles)
        })
        .collect()
}

/// Client-side post-quantum `Tab` / `PayWord` micropayment payer streaming `108 B`
/// [`TabTickFrame`] (`DTIK0001`) frames over pooled `DRGBIN01` sockets (`OP_PAY_TAB_TICK`)
/// strictly AFTER pre-decrypt [`PackedDirectStreamSketch`] verification succeeds.
pub struct DrgBinTabPayer {
    payer: CheckpointedTabPayer,
    unit_price: u64,
    sent_ticks: u32,
    server_confirmed_ticks: u32,
    blocked_on_tamper: u32,
    last_tick: Option<TabTickFrame>,
    last_ack: Option<PayTabTickBinResp>,
    /// Ed25519 key the worker knows as the escrow's payer; signs the binds of staged sessions.
    session_key: Option<SigningKey>,
}

/// The bind of one packed session to the escrow `tab` its queries are billed to, if the payer
/// holds the escrow's session key.
fn packed_session_bind(
    payer: Option<&DrgBinTabPayer>,
    tab: [u8; 32],
    session_id: &str,
    upload: &KskUpload,
    min_slot: u64,
) -> Result<Option<SessionBind>, InferenceError> {
    let Some(key) = payer.and_then(|p| p.session_key.as_ref()) else {
        return Ok(None);
    };
    let ksk_root = ksk_upload_dispute58_root(std::slice::from_ref(upload))
        .ok_or_else(|| engine_err("non-canonical packed KSK residues"))?;
    Ok(Some(SessionBind::sign_payer_at(
        tab, session_id, &ksk_root, min_slot, key,
    )))
}

impl DrgBinTabPayer {
    /// Construct a paired `(client_payer, server_verifier)` sharing `(tab_id, allowance_id, chain_id, pay_root)`
    /// with zero shared mutable state between client and remote TCP worker.
    pub fn new(
        tab_id: TabDigest32,
        allowance_id: TabDigest32,
        chain_id: TabDigest32,
        max_ticks: u32,
        unit_price: u64,
        pay_seed: TabDigest32,
    ) -> Result<(Self, TabTickVerifier), InferenceError> {
        let (payer, pay_root) =
            CheckpointedTabPayer::new(tab_id, allowance_id, chain_id, max_ticks, pay_seed)
                .map_err(|e| engine_err(format!("DrgBinTabPayer init failed: {e}")))?;
        let verifier = TabTickVerifier::new(
            tab_id,
            allowance_id,
            chain_id,
            pay_root,
            max_ticks,
            unit_price,
            DEFAULT_MAX_STEP_TICKS,
        )
        .map_err(|e| engine_err(format!("DrgBinTabPayer verifier init failed: {e}")))?;
        Ok((
            Self {
                payer,
                unit_price,
                sent_ticks: 0,
                server_confirmed_ticks: 0,
                blocked_on_tamper: 0,
                last_tick: None,
                last_ack: None,
                session_key: None,
            },
            verifier,
        ))
    }

    /// Sign session binds with `payer`, the Ed25519 key the worker knows as the escrow's payer.
    /// A worker that bills stages key material only for sessions bound to an escrow.
    pub fn with_session_payer(mut self, payer: SigningKey) -> Self {
        self.session_key = Some(payer);
        self
    }

    /// Public key of the session payer, as the worker must register it with the escrow.
    pub fn session_payer(&self) -> Option<[u8; 32]> {
        self.session_key
            .as_ref()
            .map(|key| key.verifying_key().to_bytes())
    }

    /// Construct a fresh OS-CSPRNG seeded `(client_payer, server_verifier)` pair.
    pub fn ephemeral_os_seeded(
        max_ticks: u32,
        unit_price: u64,
    ) -> Result<(Self, TabTickVerifier), InferenceError> {
        let entropy = SeedSource::OsEntropy;
        let tab_id = entropy.draw(b"dreggference/drgbin-tab/tab-id");
        let allowance_id = entropy.draw(b"dreggference/drgbin-tab/allowance-id");
        let chain_id = entropy.draw(b"dreggference/drgbin-tab/chain-id");
        let pay_seed = entropy.draw(b"dreggference/drgbin-tab/pay-seed");
        let session_key =
            SigningKey::from_bytes(&entropy.draw(b"dreggference/drgbin-tab/session-key"));
        let (payer, verifier) =
            Self::new(tab_id, allowance_id, chain_id, max_ticks, unit_price, pay_seed)?;
        Ok((payer.with_session_payer(session_key), verifier))
    }

    #[inline]
    pub fn tab_id(&self) -> TabDigest32 {
        self.payer.tab_id()
    }

    #[inline]
    pub fn allowance_id(&self) -> TabDigest32 {
        self.payer.allowance_id()
    }

    #[inline]
    pub fn chain_id(&self) -> TabDigest32 {
        self.payer.chain_id()
    }

    #[inline]
    pub fn pay_root(&self) -> TabDigest32 {
        self.payer.pay_root()
    }

    #[inline]
    pub fn max_ticks(&self) -> u32 {
        self.payer.max_ticks()
    }

    #[inline]
    pub fn unit_price(&self) -> u64 {
        self.unit_price
    }

    #[inline]
    pub fn sent_ticks(&self) -> u32 {
        self.sent_ticks
    }

    #[inline]
    pub fn server_confirmed_ticks(&self) -> u32 {
        self.server_confirmed_ticks
    }

    #[inline]
    pub fn blocked_on_tamper(&self) -> u32 {
        self.blocked_on_tamper
    }

    #[inline]
    pub fn remaining_ticks(&self) -> u32 {
        self.payer.remaining_ticks()
    }

    #[inline]
    pub fn last_tick(&self) -> Option<TabTickFrame> {
        self.last_tick
    }

    #[inline]
    pub fn last_ack(&self) -> Option<PayTabTickBinResp> {
        self.last_ack
    }
}

/// Configuration for packed multi-row `DRGBIN01` TCP execution on [`TcpDarkPouwWorkerBackend`].
pub struct DrgBinPackedConfig {
    pub channel: [u8; 32],
    pub user_pk: [u8; 32],
    pub deposit_cap: u64,
    pub fee_per_query: u64,
    /// Solana `Dispute58` court program ID bound into worker's per-row `DRGD58OP1` open signatures.
    pub court_id: Address,
    /// Client Ed448 signing key for pre-execution `WorkerQueryAuth` (`291 B`).
    pub client_ed448_sk: Ed448SigningKey,
    pub current_slot: u64,
    pub max_slot_skew: u64,
    /// Operator ML-DSA-44 pin required for verified recourse and every tab payment.
    pub expected_mldsa44_pk_hash: Option<[u8; 32]>,
    /// When `true`, also retain full [`PendingPackedDispute58Evidence`] for honest projections.
    pub retain_honest_evidence: bool,
}

impl std::fmt::Debug for DrgBinPackedConfig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DrgBinPackedConfig")
            .field("deposit_cap", &self.deposit_cap)
            .field("fee_per_query", &self.fee_per_query)
            .field("court_id", &self.court_id)
            .field("current_slot", &self.current_slot)
            .field("max_slot_skew", &self.max_slot_skew)
            .field("retain_honest_evidence", &self.retain_honest_evidence)
            .field("client_ed448_pk", &self.client_ed448_sk.verifying_key())
            .finish()
    }
}

struct RegisteredPackedDrgBinLayer {
    matrix_idx: u16,
    layer_id: u64,
    col_scale: Vec<f32>,
    plp: PackedStreamLayerParams,
    mask_public: StreamMaskPublic,
    sketch: PackedDirectStreamSketch,
    w_mat_root: [u8; 32],
    h_mat_roots_per_row: Vec<[u8; 32]>,
}

struct ActiveDrgBinPackedStep {
    session_id: String,
    packed_rows: usize,
    session: StreamSession,
    used_layers: HashSet<String>,
}

struct DrgBinTransportState {
    client: HttpWorkerClient,
    worker_ed25519_pk: [u8; 32],
    model_id: u64,
    num_layers: usize,
    packed_cfg: DrgBinPackedConfig,
    matrix_indices: HashMap<String, u16>,
    next_matrix_idx: u16,
    packed_layers: HashMap<(String, usize), RegisteredPackedDrgBinLayer>,
    packed_commitments: HashMap<(String, usize), Arc<PackedModelCommitments>>,
    active_packed_step: Option<ActiveDrgBinPackedStep>,
    tab_payer: Option<DrgBinTabPayer>,
    next_seq: u64,
    next_packed_sid: u64,
    pending_packed_disputes: Vec<PendingPackedDispute58Evidence>,
    honest_packed_evidence: Vec<PendingPackedDispute58Evidence>,
    slot_clock: Option<SlotClock>,
}

impl DrgBinTransportState {
    /// The slot to sign `QAUTH.min_slot` at and to judge receipt freshness by.
    fn live_slot(&self) -> u64 {
        match &self.slot_clock {
            Some(c) => {
                c.observe(self.packed_cfg.current_slot);
                c.now()
            }
            None => self.packed_cfg.current_slot,
        }
    }
}

enum TcpWorkerTransport {
    Dpw1(TcpStream),
    DrgBin(Box<DrgBinTransportState>),
}

/// TCP client backend supporting BOTH:
/// - `DPW1` binary protocol (`connect` / `connect_pinned`) to `llama-dark-pouw-worker`, AND
/// - Pooled `TCP_NODELAY` `DRGBIN01` packed multi-row protocol (`connect_drgbin`) to
///   [`crate::http_node::WorkerHttpServer`] with single-KSK `OP_STAGE_PACKED_KSK`,
///   `OP_QUERY_PACKED_COMPACT` (`WorkerEd448Signer` receipt + per-row `DRGD58OP1` open sigs),
///   strict pre-decrypt [`PackedDirectStreamSketch`] verification (`sk_reads == 0` on tamper),
///   and post-verify `108 B` `OP_PAY_TAB_TICK` (`DTIK0001`) PQ PayWord tick streaming!
struct ActiveTcpWavefrontStep {
    sid: u64,
    rows: usize,
    n_limbs: usize,
    session: StreamSession,
    used_layers: HashSet<String>,
}

pub struct TcpDarkPouwWorkerBackend {
    pub cfg: BonsaiRunConfig,
    transport: TcpWorkerTransport,
    broken: bool,
    pub worker_info: DpwWorkerInfo,
    /// Optional client-pinned global manifest root (when `None`, strictly enforces the
    /// client-computed per-group `group_manifest_root` and never trusts worker HELLO override).
    expected_manifest_root: Option<[u8; 32]>,
    registered: HashMap<String, RegisteredTcpLayer>,
    commitments: HashMap<String, Arc<StreamModelCommitments>>,
    worker_auth_recorder: Option<WorkerEd448ReceiptRecorder>,
    active_step: Option<ActiveTcpWavefrontStep>,
    next_gid: u64,
    next_sid: u64,
    last_receipt_seq: u64,
    pub last_receipt: Option<WorkerReceipt>,
    stats: BonsaiProjStats,
}

impl TcpDarkPouwWorkerBackend {
    /// Connect to a `llama-dark-pouw-worker` TCP endpoint (`host:port`), perform `MSG_HELLO`,
    /// and strictly verify the worker's pinned 57-byte Ed448 verifying key.
    pub fn connect(
        addr: &str,
        cfg: BonsaiRunConfig,
        expected_worker_pubkey: [u8; ED448_PUBLIC_KEY_LEN],
    ) -> Result<Self, InferenceError> {
        Self::connect_pinned(addr, cfg, expected_worker_pubkey, None)
    }

    /// Connect with mandatory pinning of the worker's 57-byte Ed448 verifying key and optional
    /// pinning of a global manifest root.
    pub fn connect_pinned(
        addr: &str,
        cfg: BonsaiRunConfig,
        expected_worker_pubkey: [u8; ED448_PUBLIC_KEY_LEN],
        expected_manifest_root: Option<[u8; 32]>,
    ) -> Result<Self, InferenceError> {
        cfg.validate()?;
        Ed448VerifyingKey::from_bytes(expected_worker_pubkey)
            .map_err(|_| engine_err("pinned DPW1 worker Ed448 pubkey is non-canonical or small-order"))?;
        let mut stream = TcpStream::connect(addr)?;
        let _ = stream.set_nodelay(true);

        let hello_payload = DPW_WIRE_VERSION.to_le_bytes();
        dpw_write_frame(&mut stream, DPW_MSG_HELLO, &hello_payload)?;
        let (rtype, reply) = dpw_read_frame_bounded(&mut stream, DPW_MAX_CTRL_FRAME_BYTES)?;
        if rtype == DPW_MSG_ERROR {
            let mut off = 0;
            let msg = dpw_read_str(&reply, &mut off).unwrap_or_else(|_| "worker error".into());
            return Err(engine_err(format!("DPW1 HELLO refused: {msg}")));
        }
        if rtype != DPW_MSG_OK {
            return Err(engine_err(format!("DPW1 unexpected HELLO reply type {rtype}")));
        }
        let mut off = 0usize;
        let backend = dpw_read_str(&reply, &mut off)?;
        if off + ED448_PUBLIC_KEY_LEN + 32 > reply.len() {
            return Err(engine_err("DPW1 truncated HELLO identity payload"));
        }
        let worker_pubkey: [u8; ED448_PUBLIC_KEY_LEN] =
            reply[off..off + ED448_PUBLIC_KEY_LEN].try_into().unwrap();
        off += ED448_PUBLIC_KEY_LEN;
        let manifest_root: [u8; 32] = reply[off..off + 32].try_into().unwrap();
        Ed448VerifyingKey::from_bytes(worker_pubkey)
            .map_err(|_| engine_err("DPW1 worker HELLO Ed448 pubkey is non-canonical or small-order"))?;
        if worker_pubkey != expected_worker_pubkey {
            return Err(engine_err("DPW1 worker Ed448 pubkey mismatch against pinned key"));
        }
        if let Some(pin_root) = expected_manifest_root {
            if manifest_root != pin_root {
                return Err(engine_err("DPW1 worker manifest_root mismatch against client-pinned root"));
            }
        }
        Ok(Self {
            cfg,
            transport: TcpWorkerTransport::Dpw1(stream),
            broken: false,
            worker_info: DpwWorkerInfo {
                backend,
                worker_pubkey,
                manifest_root,
            },
            expected_manifest_root,
            registered: HashMap::new(),
            commitments: HashMap::new(),
            worker_auth_recorder: None,
            active_step: None,
            next_gid: 1,
            next_sid: 1,
            last_receipt_seq: 0,
            last_receipt: None,
            stats: BonsaiProjStats::default(),
        })
    }

    /// Connect to a remote `WorkerHttpServer` over a pooled `TCP_NODELAY` `DRGBIN01` socket for
    /// multi-row packed `StreamReinsPIRe` (`OP_STAGE_PACKED_KSK`, `OP_QUERY_PACKED_COMPACT`) and
    /// PQ PayWord tick streaming (`OP_PAY_TAB_TICK`), pinning BOTH the worker's `57 B` Ed448 key
    /// AND its `32 B` Solana Ed25519 bond key.
    pub fn connect_drgbin(
        base_url_or_addr: &str,
        cfg: BonsaiRunConfig,
        expected_worker_ed448_pk: [u8; ED448_PUBLIC_KEY_LEN],
        expected_worker_ed25519_pk: [u8; 32],
        expected_manifest_root: Option<[u8; 32]>,
        packed_cfg: DrgBinPackedConfig,
    ) -> Result<Self, InferenceError> {
        cfg.validate()?;
        if cfg.packed_batch_rows == 0 {
            return Err(engine_err(
                "connect_drgbin requires cfg.packed_batch_rows >= 1 (use 4 or 8 for packed multi-row)",
            ));
        }
        Ed448VerifyingKey::from_bytes(expected_worker_ed448_pk)
            .map_err(|_| engine_err("pinned DRGBIN01 worker Ed448 pubkey is non-canonical"))?;
        Ed25519VerifyingKey::from_bytes(&expected_worker_ed25519_pk)
            .map_err(|_| engine_err("pinned DRGBIN01 worker Ed25519 pubkey is invalid"))?;
        let client = HttpWorkerClient::new(base_url_or_addr);
        let info = client
            .info_bin()
            .map_err(|e| engine_err(format!("DRGBIN01 OP_INFO failed: {e}")))?;
        if !info.drgbin_enabled {
            return Err(engine_err("remote worker does not advertise DRGBIN01 support"));
        }
        let advertised_ed448_hex = info.ed448_pubkey_hex.as_deref().ok_or_else(|| {
            engine_err("DRGBIN01 worker has no persistent WorkerEd448Signer configured")
        })?;
        let advertised_ed448 = hex_decode_fixed::<ED448_PUBLIC_KEY_LEN>(advertised_ed448_hex)
            .map_err(engine_err)?;
        if advertised_ed448 != expected_worker_ed448_pk {
            return Err(engine_err(
                "DRGBIN01 worker Ed448 pubkey mismatch against pinned key",
            ));
        }
        let advertised_ed25519: Address = info
            .worker_pubkey
            .parse()
            .map_err(|e| engine_err(format!("DRGBIN01 worker_pubkey parse error: {e}")))?;
        if advertised_ed25519.to_bytes() != expected_worker_ed25519_pk {
            return Err(engine_err(
                "DRGBIN01 worker Ed25519 pubkey mismatch against pinned key",
            ));
        }
        let manifest_root = hex_decode_fixed::<32>(&info.weight_root_hex).map_err(engine_err)?;
        if let Some(pin_root) = expected_manifest_root {
            if manifest_root != pin_root {
                return Err(engine_err(
                    "DRGBIN01 worker manifest_root mismatch against client-pinned root",
                ));
            }
        }
        let drgbin = DrgBinTransportState {
            client,
            worker_ed25519_pk: expected_worker_ed25519_pk,
            model_id: info.model_id,
            num_layers: info.num_layers as usize,
            packed_cfg,
            matrix_indices: HashMap::new(),
            next_matrix_idx: 0,
            packed_layers: HashMap::new(),
            packed_commitments: HashMap::new(),
            active_packed_step: None,
            tab_payer: None,
            next_seq: 1,
            next_packed_sid: 1,
            pending_packed_disputes: Vec::new(),
            honest_packed_evidence: Vec::new(),
            slot_clock: None,
        };
        Ok(Self {
            cfg,
            transport: TcpWorkerTransport::DrgBin(Box::new(drgbin)),
            broken: false,
            worker_info: DpwWorkerInfo {
                backend: "drgbin01-packed".into(),
                worker_pubkey: expected_worker_ed448_pk,
                manifest_root,
            },
            expected_manifest_root,
            registered: HashMap::new(),
            commitments: HashMap::new(),
            worker_auth_recorder: None,
            active_step: None,
            next_gid: 1,
            next_sid: 1,
            last_receipt_seq: 0,
            last_receipt: None,
            stats: BonsaiProjStats::default(),
        })
    }

    /// Attach a client-side post-quantum `Tab` / `PayWord` [`DrgBinTabPayer`] to stream `108 B`
    /// `TabTickFrame`s via `OP_PAY_TAB_TICK` strictly after pre-decrypt verification succeeds.
    pub fn enable_drgbin_tab_payer(&mut self, payer: DrgBinTabPayer) -> Result<(), InferenceError> {
        match &mut self.transport {
            TcpWorkerTransport::DrgBin(st) => {
                if st.packed_cfg.expected_mldsa44_pk_hash.is_none() {
                    return Err(engine_err(
                        "refusing a DRGBIN tab without the operator's ML-DSA-44 pin",
                    ));
                }
                st.packed_cfg.channel = payer.tab_id();
                if let Some(session_key) = payer.session_key.as_ref() {
                    let query_pk = st.packed_cfg.client_ed448_sk.verifying_key().0;
                    let payer_sig = session_key
                        .sign(&qauth_key_bind_message(&payer.tab_id(), &query_pk))
                        .to_bytes();
                    st.client
                        .bind_tab_qauth(&payer.tab_id(), &query_pk, &payer_sig)
                        .map_err(|e| engine_err(format!("DRGBIN QAUTH key binding failed: {e}")))?;
                }
                st.tab_payer = Some(payer);
                Ok(())
            }
            TcpWorkerTransport::Dpw1(_) => Err(engine_err(
                "enable_drgbin_tab_payer requires a DRGBIN01 connection (connect_drgbin)",
            )),
        }
    }

    /// Sign and check `DRGBIN01` packed receipts against the live slot of `clock` instead of the
    /// fixed `DrgBinPackedConfig::current_slot`. A `DPW1` connection has no packed QAUTH to drive.
    pub fn set_slot_clock(&mut self, clock: SlotClock) -> Result<(), InferenceError> {
        match &mut self.transport {
            TcpWorkerTransport::DrgBin(st) => {
                st.slot_clock = Some(clock);
                Ok(())
            }
            TcpWorkerTransport::Dpw1(_) => Err(engine_err("set_slot_clock requires a DRGBIN01 connection")),
        }
    }

    /// Continue the `DRGBIN01` channel's `QAUTH` sequence from a persisted value (never backward).
    pub fn resume_drgbin_seq(&mut self, seq: u64) {
        if let TcpWorkerTransport::DrgBin(st) = &mut self.transport {
            st.next_seq = st.next_seq.max(seq);
        }
    }

    /// The `DRGBIN01` channel's next `QAUTH` sequence number (persist it with the channel).
    pub fn drgbin_next_seq(&self) -> Option<u64> {
        match &self.transport {
            TcpWorkerTransport::DrgBin(st) => Some(st.next_seq),
            TcpWorkerTransport::Dpw1(_) => None,
        }
    }

    pub fn drgbin_tab_payer(&self) -> Option<&DrgBinTabPayer> {
        match &self.transport {
            TcpWorkerTransport::DrgBin(st) => st.tab_payer.as_ref(),
            TcpWorkerTransport::Dpw1(_) => None,
        }
    }

    pub fn drgbin_tcp_connections_opened(&self) -> Option<u64> {
        match &self.transport {
            TcpWorkerTransport::DrgBin(st) => Some(st.client.tcp_connections_opened()),
            TcpWorkerTransport::Dpw1(_) => None,
        }
    }

    pub fn drgbin_bin_uplink_bytes(&self) -> Option<u64> {
        match &self.transport {
            TcpWorkerTransport::DrgBin(st) => Some(st.client.bin_uplink_bytes()),
            TcpWorkerTransport::Dpw1(_) => None,
        }
    }

    pub fn drgbin_bin_downlink_bytes(&self) -> Option<u64> {
        match &self.transport {
            TcpWorkerTransport::DrgBin(st) => Some(st.client.bin_downlink_bytes()),
            TcpWorkerTransport::Dpw1(_) => None,
        }
    }

    pub fn pending_packed_disputes(&self) -> &[PendingPackedDispute58Evidence] {
        match &self.transport {
            TcpWorkerTransport::DrgBin(st) => &st.pending_packed_disputes,
            TcpWorkerTransport::Dpw1(_) => &[],
        }
    }

    pub fn take_pending_packed_disputes(&mut self) -> Vec<PendingPackedDispute58Evidence> {
        match &mut self.transport {
            TcpWorkerTransport::DrgBin(st) => std::mem::take(&mut st.pending_packed_disputes),
            TcpWorkerTransport::Dpw1(_) => Vec::new(),
        }
    }

    pub fn honest_packed_evidence(&self) -> &[PendingPackedDispute58Evidence] {
        match &self.transport {
            TcpWorkerTransport::DrgBin(st) => &st.honest_packed_evidence,
            TcpWorkerTransport::Dpw1(_) => &[],
        }
    }

    /// Map ordered Bonsai projection weights onto `WorkerHttpServer` `matrix_idx = 0..weights.len()`.
    pub fn register_drgbin_weights(
        &mut self,
        weights: &[&BonsaiPtq1Weight],
    ) -> Result<(), InferenceError> {
        let TcpWorkerTransport::DrgBin(ref mut st) = self.transport else {
            return Err(engine_err("register_drgbin_weights requires connect_drgbin"));
        };
        if weights.len() > st.num_layers {
            return Err(engine_err(format!(
                "cannot register {} weights against DRGBIN01 worker with {} matrices",
                weights.len(),
                st.num_layers
            )));
        }
        for (idx, w) in weights.iter().enumerate() {
            let m_idx = u16::try_from(idx)
                .map_err(|_| engine_err("matrix_idx overflows u16"))?;
            st.matrix_indices.insert(w.name.clone(), m_idx);
            st.next_matrix_idx = st.next_matrix_idx.max(m_idx.saturating_add(1));
        }
        Ok(())
    }

    /// Pre-setup `PackedStreamServerLayer`, `PackedDirectStreamSketch`, and trusted client-side
    /// `(w_mat_root, h_mat_roots_per_row)` commitments in parallel across all `weights` for a
    /// `DRGBIN01` packed connection.
    pub fn prepare_packed_all_parallel(
        &mut self,
        weights: &[&BonsaiPtq1Weight],
        packed_rows: usize,
    ) -> Result<(), InferenceError> {
        self.cfg.validate()?;
        let t0 = Instant::now();
        let params = self.cfg.stream_params();
        let crs = self.cfg.crs_seed;
        let missing: Vec<(u16, &BonsaiPtq1Weight)> = {
            let TcpWorkerTransport::DrgBin(ref mut st) = self.transport else {
                return Err(engine_err(
                    "TcpDarkPouwWorkerBackend::prepare_packed_all_parallel requires connect_drgbin",
                ));
            };
            let mut seen = HashSet::new();
            let mut list = Vec::new();
            for &w in weights {
                let m_idx = if let Some(&existing) = st.matrix_indices.get(&w.name) {
                    existing
                } else {
                    let next = st.next_matrix_idx;
                    if usize::from(next) >= st.num_layers {
                        return Err(engine_err(format!(
                            "weight '{}' matrix_idx {next} >= worker num_layers {}",
                            w.name, st.num_layers
                        )));
                    }
                    st.next_matrix_idx = next.saturating_add(1);
                    st.matrix_indices.insert(w.name.clone(), next);
                    next
                };
                if !st.packed_layers.contains_key(&(w.name.clone(), packed_rows))
                    && seen.insert(w.name.as_str())
                {
                    list.push((m_idx, w));
                }
            }
            list
        };
        if missing.is_empty() {
            return Ok(());
        }
        let built: Result<Vec<(String, RegisteredPackedDrgBinLayer)>, InferenceError> = missing
            .into_par_iter()
            .map(|(matrix_idx, w)| {
                let layer_id = u64::from(matrix_idx);
                let block_cols = default_packed_block_cols(params.n, w.k, packed_rows)
                    .ok_or_else(|| {
                        engine_err(format!(
                            "invalid packed_rows {packed_rows} for ring {}",
                            params.n
                        ))
                    })?;
                let iw = w.to_col_max_norm7_int_weight()?;
                let (server, mask_public) = PackedStreamServerLayer::setup(
                    &params,
                    &crs,
                    layer_id,
                    &iw,
                    packed_rows,
                    block_cols,
                )?;
                let sketch =
                    PackedDirectStreamSketch::build(&server.public, &iw, &SeedSource::OsEntropy)?;
                let (tiles, _stats) = transcode_tensor(&w.raw_blocks, w.k, w.n)?;
                let (w_mat_tree, _, _) =
                    build_w_mat_tree_from_ptq1_tiles(&tiles, w.k, w.n, true)
                        .ok_or_else(|| engine_err("failed to build Dispute58 W root"))?;
                let h_mat_roots_per_row = packed_h_matrix_roots_ntt(
                    &params,
                    &crs,
                    layer_id,
                    &iw,
                    packed_rows,
                    block_cols,
                )?;
                Ok((
                    w.name.clone(),
                    RegisteredPackedDrgBinLayer {
                        matrix_idx,
                        layer_id,
                        col_scale: iw.col_scale,
                        plp: server.public,
                        mask_public,
                        sketch,
                        w_mat_root: w_mat_tree.root(),
                        h_mat_roots_per_row,
                    },
                ))
            })
            .collect();
        if let TcpWorkerTransport::DrgBin(ref mut st) = self.transport {
            for (name, layer) in built? {
                st.packed_layers.insert((name, packed_rows), layer);
            }
        }
        self.stats.setup_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    /// Build (and cache) full [`PackedModelCommitments`] (`W` + per-row `H'_{W, packed, 0..R}`)
    /// for a `DRGBIN01` packed weight so [`crate::stream_dispute::PackedStreamDisputeChallenger`]
    /// can pinpoint any corrupted `(row_slot, col)` and convict the worker on `Dispute58`.
    pub fn packed_commitments_for(
        &mut self,
        weight: &BonsaiPtq1Weight,
        packed_rows: usize,
    ) -> Result<Arc<PackedModelCommitments>, InferenceError> {
        self.prepare_packed_all_parallel(&[weight], packed_rows)?;
        let (layer_id, block_cols) = {
            let TcpWorkerTransport::DrgBin(ref st) = self.transport else {
                return Err(engine_err("packed_commitments_for requires connect_drgbin"));
            };
            let key = (weight.name.clone(), packed_rows);
            if let Some(c) = st.packed_commitments.get(&key) {
                return Ok(Arc::clone(c));
            }
            let reg = st.packed_layers.get(&key).expect("prepared above");
            (reg.layer_id, reg.plp.block_cols)
        };
        let iw = weight.to_col_max_norm7_int_weight()?;
        let params = self.cfg.stream_params();
        let commits = PackedModelCommitments::from_bonsai_ptq1_packed(
            &weight.raw_blocks,
            weight.k,
            weight.n,
            &iw,
            &params,
            &self.cfg.crs_seed,
            layer_id,
            packed_rows,
            block_cols,
        )
        .map_err(engine_err)?;
        let arc = Arc::new(commits);
        if let TcpWorkerTransport::DrgBin(ref mut st) = self.transport {
            st.packed_commitments
                .insert((weight.name.clone(), packed_rows), Arc::clone(&arc));
        }
        Ok(arc)
    }

    /// Configure TCP socket read/write timeouts so hung remote workers fail fast instead of stalling.
    pub fn set_io_timeout(&self, timeout: Option<Duration>) -> Result<(), InferenceError> {
        match &self.transport {
            TcpWorkerTransport::Dpw1(stream) => {
                stream.set_read_timeout(timeout)?;
                stream.set_write_timeout(timeout)?;
                Ok(())
            }
            TcpWorkerTransport::DrgBin(_) => Ok(()),
        }
    }

    fn ensure_connected(&self) -> Result<(), InferenceError> {
        if self.broken {
            return Err(engine_err(
                "TCP connection closed after prior transport or framing error",
            ));
        }
        Ok(())
    }

    fn mark_broken(&mut self) {
        self.broken = true;
        self.active_step = None;
        if let TcpWorkerTransport::Dpw1(ref stream) = self.transport {
            let _ = stream.shutdown(Shutdown::Both);
        }
    }

    fn write_frame_checked(&mut self, msg_type: u32, payload: &[u8]) -> Result<(), InferenceError> {
        self.ensure_connected()?;
        let res = match &mut self.transport {
            TcpWorkerTransport::Dpw1(stream) => dpw_write_frame(stream, msg_type, payload),
            TcpWorkerTransport::DrgBin(_) => {
                return Err(engine_err("DPW1 frame attempted on DRGBIN01 transport"));
            }
        };
        if let Err(err) = res {
            self.mark_broken();
            return Err(err);
        }
        Ok(())
    }

    fn read_frame_checked(&mut self, max_len: usize) -> Result<(u32, Vec<u8>), InferenceError> {
        self.ensure_connected()?;
        let res = match &mut self.transport {
            TcpWorkerTransport::Dpw1(stream) => dpw_read_frame_bounded(stream, max_len),
            TcpWorkerTransport::DrgBin(_) => {
                return Err(engine_err("DPW1 read attempted on DRGBIN01 transport"));
            }
        };
        match res {
            Ok(v) => Ok(v),
            Err(err) => {
                self.mark_broken();
                Err(err)
            }
        }
    }

    fn begin_step_drgbin(&mut self, rows: usize) -> Result<(), InferenceError> {
        self.cfg.validate()?;
        if rows == 0 {
            return Ok(());
        }
        let packed_rows = self.cfg.packed_batch_rows.max(1);
        let params = self.cfg.stream_params();
        let crs = self.cfg.crs_seed;
        let t0 = Instant::now();
        let session = StreamSession::new_single(&params, &crs, &SeedSource::OsEntropy)?;
        let ksk_bytes = session.upload_bytes();
        let TcpWorkerTransport::DrgBin(ref mut st) = self.transport else {
            return Err(engine_err("begin_step_drgbin requires DRGBIN01 transport"));
        };
        let sid_num = st.next_packed_sid;
        st.next_packed_sid = sid_num.saturating_add(1);
        let session_id = format!("drgbin-packed-{sid_num}");
        let min_slot = st.live_slot();
        let bind = packed_session_bind(
            st.tab_payer.as_ref(),
            st.packed_cfg.channel,
            &session_id,
            &session.upload()[0],
            min_slot,
        )?;
        st.client
            .stage_packed_ksk_bin(
                0,
                &session_id,
                packed_rows as u32,
                0,
                &session.upload()[0],
                bind.as_ref(),
            )
            .map_err(|e| engine_err(format!("DRGBIN01 OP_STAGE_PACKED_KSK failed: {e}")))?;
        st.active_packed_step = Some(ActiveDrgBinPackedStep {
            session_id,
            packed_rows,
            session,
            used_layers: HashSet::new(),
        });
        self.stats.ksk_upload_bytes += ksk_bytes;
        self.stats.prestage_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    fn project_rotated_drgbin_packed(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let packed_rows = self.cfg.packed_batch_rows.max(1);
        self.prepare_packed_all_parallel(&[weight], packed_rows)?;
        let t0 = Instant::now();
        let params = self.cfg.stream_params();
        let crs = self.cfg.crs_seed;

        let (matrix_idx, layer_id, plp, w_mat_root, h_mat_roots_per_row) = {
            let TcpWorkerTransport::DrgBin(ref st) = self.transport else {
                return Err(engine_err("project_rotated_drgbin_packed requires DRGBIN01"));
            };
            let reg = st
                .packed_layers
                .get(&(weight.name.clone(), packed_rows))
                .expect("prepared above");
            (
                reg.matrix_idx,
                reg.layer_id,
                reg.plp,
                reg.w_mat_root,
                reg.h_mat_roots_per_row.clone(),
            )
        };

        // 1. Exact per-token symmetric absmax quantization + direct i16 limb fusion.
        let qa = quantize_activations_absmax(x_rot, rows, weight.k, self.cfg.act_bits)?;
        let (lmax, n_limbs, base) = public_balanced_radix_plan_i16(&plp.base, qa.q_max)?;
        let limbs_i16 = split_balanced_radix_i16(&qa.data, rows, weight.k, lmax, n_limbs, base)?;
        let limb_stride = rows * weight.k;
        let out_limb_stride = rows * weight.n;
        let mut y_limbs = vec![0i64; n_limbs * out_limb_stride];
        let mut reads_delta = 0u64;
        let expected_worker_ed448 = self.worker_info.worker_pubkey;

        for p_idx in 0..n_limbs {
            let limb_data = &limbs_i16[p_idx * limb_stride..(p_idx + 1) * limb_stride];
            let mut r0 = 0usize;
            while r0 < rows {
                let active_rows = (rows - r0).min(packed_rows);
                let chunk_slice = &limb_data[r0 * weight.k..(r0 + active_rows) * weight.k];
                self.stats.stream_queries += 1;
                self.stats.packed_queries += 1;
                let query_index = self.stats.stream_queries;

                let TcpWorkerTransport::DrgBin(ref mut st) = self.transport else {
                    unreachable!("checked above");
                };
                let use_wavefront = p_idx == 0
                    && r0 == 0
                    && st.active_packed_step.as_ref().is_some_and(|step| {
                        step.packed_rows == packed_rows && !step.used_layers.contains(&weight.name)
                    });

                let (session_id, before_reads, query, pending, upload_ksk, one_shot_session) =
                    if use_wavefront {
                        let step = st.active_packed_step.as_mut().unwrap();
                        step.used_layers.insert(weight.name.clone());
                        let before_reads = step.session.sk_reads();
                        let (query, pending) =
                            step.session
                                .query_packed_rows_i16(&plp, chunk_slice, active_rows)?;
                        let upload_ksk = step.session.upload()[0].clone();
                        (
                            step.session_id.clone(),
                            before_reads,
                            query,
                            pending,
                            upload_ksk,
                            None,
                        )
                    } else {
                        let sess = StreamSession::new_single(&params, &crs, &SeedSource::OsEntropy)?;
                        self.stats.ksk_upload_bytes += sess.upload_bytes();
                        let sid_num = st.next_packed_sid;
                        st.next_packed_sid = sid_num.saturating_add(1);
                        let sid_str = format!("drgbin-packed-{sid_num}");
                        let upload_ksk = sess.upload()[0].clone();
                        let bind = packed_session_bind(
                            st.tab_payer.as_ref(),
                            st.packed_cfg.channel,
                            &sid_str,
                            &upload_ksk,
                            st.live_slot(),
                        )?;
                        st.client
                            .stage_packed_ksk_bin(
                                matrix_idx,
                                &sid_str,
                                packed_rows as u32,
                                plp.block_cols as u32,
                                &upload_ksk,
                                bind.as_ref(),
                            )
                            .map_err(|e| {
                                engine_err(format!("DRGBIN01 one-shot OP_STAGE_PACKED_KSK failed: {e}"))
                            })?;
                        let before_reads = sess.sk_reads();
                        let (query, pending) =
                            sess.query_packed_rows_i16(&plp, chunk_slice, active_rows)?;
                        (sid_str, before_reads, query, pending, upload_ksk, Some(sess))
                    };

                self.stats.query_bytes += query.wire_bytes();
                let seq = st.next_seq;
                st.next_seq = seq.saturating_add(1);
                let min_slot = st.live_slot();
                let q_batch_root = query
                    .dispute58_query_root()
                    .ok_or_else(|| engine_err("non-canonical packed query residues"))?;
                let ksk_root = ksk_upload_dispute58_root(std::slice::from_ref(&upload_ksk))
                    .ok_or_else(|| engine_err("non-canonical packed KSK residues"))?;
                let qauth = WorkerQueryAuth::sign(
                    st.packed_cfg.channel,
                    seq,
                    q_batch_root,
                    ksk_root,
                    min_slot,
                    st.packed_cfg.fee_per_query,
                    &st.packed_cfg.client_ed448_sk,
                );
                let req = QueryPackedCompactBinReq {
                    tab: st.packed_cfg.channel,
                    seq,
                    fee: st.packed_cfg.fee_per_query,
                    court_id: st.packed_cfg.court_id.to_bytes(),
                    min_slot,
                    session_id,
                    qauth: Some(qauth),
                    query: query.clone(),
                };

                let (reply, _wire_bytes) = st
                    .client
                    .query_packed_compact_bin(matrix_idx, &req)
                    .map_err(|e| engine_err(format!("DRGBIN01 OP_QUERY_PACKED_COMPACT failed: {e}")))?;
                self.stats.response_bytes += reply.resp.wire_bytes();

                // Strict pre-decrypt Ed448 WorkerStreamReceipt + anti-equivocation commitment +
                // ALL `packed_rows` DRGD58OP1 Ed25519 open signatures verification (sk_reads == 0!).
                let reject_receipt = |st: &mut DrgBinTransportState,
                                      stats: &mut BonsaiProjStats,
                                      use_wf: bool|
                 -> InferenceError {
                    if use_wf {
                        st.active_packed_step = None;
                    }
                    stats.rejected_queries += 1;
                    if let Some(ref mut payer) = st.tab_payer {
                        payer.blocked_on_tamper = payer.blocked_on_tamper.saturating_add(1);
                        stats.tab_ticks_blocked += 1;
                    }
                    InferenceError::StreamRejected(StreamReject::Direct)
                };

                let Some(ed448_bundle) = reply.ed448_bundle else {
                    return Err(reject_receipt(st, &mut self.stats, use_wavefront));
                };
                if ed448_bundle.receipt.worker.0 != expected_worker_ed448
                    || ed448_bundle.receipt.model_id != st.model_id
                    || ed448_bundle.receipt.matrix_idx != u32::from(matrix_idx)
                    || ed448_bundle.receipt.m_rows != packed_rows as u32
                    || ed448_bundle.receipt.y_root != reply.resp.y_root
                {
                    return Err(reject_receipt(st, &mut self.stats, use_wavefront));
                }
                let max_skew = st.packed_cfg.max_slot_skew;
                let rc = &ed448_bundle.receipt;
                let verified_receipt = if let Some(non_zero_mldsa44_pin) = st.packed_cfg.expected_mldsa44_pk_hash {
                    let clock = st
                        .slot_clock
                        .clone()
                        .unwrap_or_else(|| SlotClock::manual(st.live_slot()));
                    Some(
                        VerifiedReceipt::verify(
                            rc,
                            VerifiedReceiptExpectation {
                                expected_worker_pk: expected_worker_ed448,
                                expected_model_id: st.model_id,
                                expected_matrix_idx: u32::from(matrix_idx),
                                expected_m_rows: packed_rows as u32,
                                non_zero_mldsa44_pin,
                                max_slot_skew: max_skew,
                            },
                            &qauth,
                            &reply.resp,
                            &clock,
                        )
                        .map_err(|_| reject_receipt(st, &mut self.stats, use_wavefront))?,
                    )
                } else {
                    let b_batch_root = match reply.resp.dispute58_b_star_root() {
                        Some(r) => r,
                        None => return Err(reject_receipt(st, &mut self.stats, use_wavefront)),
                    };
                    let observed = st.live_slot();
                    if rc.verify_against_client_auth(&qauth, &b_batch_root, observed, max_skew).is_err() {
                        if rc
                            .verify_against_client_auth(&qauth, &b_batch_root, observed, crate::stream_failover::SLOT_WINDOW_PROBE_SKEW)
                            .is_err()
                        {
                            return Err(reject_receipt(st, &mut self.stats, use_wavefront));
                        }
                        let refreshed = st.slot_clock.as_ref().map_or(observed, |c| c.refresh());
                        if rc.verify_against_client_auth(&qauth, &b_batch_root, refreshed, max_skew).is_err() {
                            if use_wavefront {
                                st.active_packed_step = None;
                            }
                            return Err(engine_err(format!(
                                "SlotSkew: receipt issued_slot {} outside {max_skew} of client slot {refreshed}",
                                rc.issued_slot
                            )));
                        }
                    }
                    None
                };
                let commit_env = ed448_bundle.receipt.to_fraud_envelope(
                    ed448_bundle.epoch,
                    ed448_bundle.pq_root,
                    Ed448Signature(ed448_bundle.commitment_sig),
                    &[],
                );
                if !ed448_bundle.verify_commitment_pq()
                    || crate::worker_ed448::verify_stream_column_envelope(&commit_env).is_err()
                {
                    return Err(reject_receipt(st, &mut self.stats, use_wavefront));
                }

                // Verify ALL `packed_rows` per-row DRGD58OP1 Ed25519 open signatures against
                // client-trusted `(w_mat_root, h_mat_roots_per_row)` BEFORE sketch or decryption!
                if reply.per_row_y_roots.len() != packed_rows
                    || reply.per_row_d58_open_sigs.len() != packed_rows
                {
                    return Err(reject_receipt(st, &mut self.stats, use_wavefront));
                }
                let worker_ed25519_vk = Ed25519VerifyingKey::from_bytes(&st.worker_ed25519_pk)
                    .map_err(|_| engine_err("invalid worker Ed25519 pubkey"))?;
                let rc_digest = ed448_bundle.receipt.digest();
                let case_a_len = (params.ell * params.n) as u32;
                for r in 0..packed_rows {
                    let y_row_root = reply.per_row_y_roots[r];
                    let Some(b_row_root) = reply.resp.dispute58_row_b_star_root(r) else {
                        return Err(reject_receipt(st, &mut self.stats, use_wavefront));
                    };
                    let Some(q_row_root) = query.dispute58_row_query_root(r) else {
                        return Err(reject_receipt(st, &mut self.stats, use_wavefront));
                    };
                    if y_row_root == [0u8; 32] || y_row_root == b_row_root {
                        return Err(reject_receipt(st, &mut self.stats, use_wavefront));
                    }
                    let (_body, open_msg) = packed_row_open_statement(
                        &st.packed_cfg.court_id,
                        ScaleMode::ColMaxNorm7Int,
                        0,
                        &rc_digest,
                        &st.worker_ed25519_pk,
                        &w_mat_root,
                        &h_mat_roots_per_row[r],
                        &q_row_root,
                        &ksk_root,
                        &y_row_root,
                        &b_row_root,
                        weight.k as u32,
                        weight.n as u32,
                        case_a_len,
                    );
                    if worker_ed25519_vk
                        .verify_strict(
                            &open_msg,
                            &Ed25519Signature::from_bytes(&reply.per_row_d58_open_sigs[r]),
                        )
                        .is_err()
                    {
                        return Err(reject_receipt(st, &mut self.stats, use_wavefront));
                    }
                }

                // Strict pre-decrypt PackedDirectStreamSketch verification (`sk_reads == 0` on tamper)!
                let (dec_res, delta) = {
                    let sess_ref: &StreamSession = match one_shot_session.as_ref() {
                        Some(s) => s,
                        None => &st.active_packed_step.as_ref().expect("wavefront").session,
                    };
                    let reg = st
                        .packed_layers
                        .get(&(weight.name.clone(), packed_rows))
                        .expect("prepared");
                    let res = crate::verified_receipt::sketch_verify_packed(
                        sess_ref,
                        pending,
                        &reg.plp,
                        &reply.resp,
                        &reg.mask_public,
                        &reg.sketch,
                    );
                    let delta = sess_ref.sk_reads() - before_reads;
                    (res, delta)
                };

                let (dec_chunk, sketch_pass) = match dec_res {
                    Ok(v) => v,
                    Err(reject) => {
                        if use_wavefront {
                            st.active_packed_step = None;
                        }
                        // Retire & refresh burned PackedDirectStreamSketch immediately!
                        if let Ok(iw) = weight.to_col_max_norm7_int_weight() {
                            if let Ok(fresh) = PackedDirectStreamSketch::build(
                                &plp,
                                &iw,
                                &SeedSource::OsEntropy,
                            ) {
                                if let Some(reg) =
                                    st.packed_layers.get_mut(&(weight.name.clone(), packed_rows))
                                {
                                    reg.sketch = fresh;
                                }
                            }
                        }
                        self.stats.rejected_queries += 1;
                        self.stats.rejected_sk_reads += delta;
                        // STRICT INVARIANT: 0 TabTickFrames sent on tamper!
                        if let Some(ref mut payer) = st.tab_payer {
                            payer.blocked_on_tamper = payer.blocked_on_tamper.saturating_add(1);
                            self.stats.tab_ticks_blocked += 1;
                        }
                        st.pending_packed_disputes.push(PendingPackedDispute58Evidence {
                            weight_name: weight.name.clone(),
                            layer_id,
                            model_id: st.model_id,
                            matrix_idx: u32::from(matrix_idx),
                            query_index,
                            sk_reads_at_capture: delta,
                            reject_reason: Some(reject),
                            court_id: st.packed_cfg.court_id,
                            worker_ed25519: st.worker_ed25519_pk,
                            qauth,
                            worker_receipt: ed448_bundle.receipt,
                            ed448_commitment_sig: ed448_bundle.commitment_sig,
                            ed448_commitment_pq: ed448_bundle.commitment_pq(),
                            ed448_epoch: ed448_bundle.epoch,
                            ed448_pq_root: ed448_bundle.pq_root,
                            query,
                            upload_ksk,
                            response: reply.resp,
                            per_row_y_roots: reply.per_row_y_roots,
                            per_row_d58_open_sigs: reply.per_row_d58_open_sigs,
                            per_row_worker_defense: None,
                        });
                        return Err(InferenceError::StreamRejected(reject));
                    }
                };

                // ONLY AFTER pre-decrypt PackedDirectStreamSketch passed: stream 108 B TabTickFrame
                // (`DTIK0001`, `OP_PAY_TAB_TICK`) over the pooled DRGBIN01 TCP socket!
                if let Some(ref mut payer) = st.tab_payer {
                    let verified = verified_receipt.ok_or_else(|| {
                        engine_err("refusing a DRGBIN tab tick without VerifiedReceipt")
                    })?;
                    let _payment = verified
                        .bind_decrypted_output(sketch_pass)
                        .map_err(|e| engine_err(e.to_string()))?;
                    let tick_frame = payer
                        .payer
                        .next_tick()
                        .map_err(|e| engine_err(format!("DrgBinTabPayer exhausted/failed: {e}")))?;
                    let ack = st
                        .client
                        .pay_tab_tick_bin(&tick_frame)
                        .map_err(|e| engine_err(format!("DRGBIN01 OP_PAY_TAB_TICK failed: {e}")))?;
                    if ack.delta_ticks != 1 || ack.highest_tick != tick_frame.tick {
                        return Err(engine_err(format!(
                            "DRGBIN01 OP_PAY_TAB_TICK ack mismatch: got delta={} highest={}, want delta=1 tick={}",
                            ack.delta_ticks, ack.highest_tick, tick_frame.tick
                        )));
                    }
                    payer.sent_ticks = payer.sent_ticks.saturating_add(1);
                    payer.server_confirmed_ticks =
                        payer.server_confirmed_ticks.saturating_add(ack.delta_ticks);
                    payer.last_tick = Some(tick_frame);
                    payer.last_ack = Some(ack);
                    self.stats.tab_ticks_released += 1;
                }

                if st.packed_cfg.retain_honest_evidence {
                    st.honest_packed_evidence.push(PendingPackedDispute58Evidence {
                        weight_name: weight.name.clone(),
                        layer_id,
                        model_id: st.model_id,
                        matrix_idx: u32::from(matrix_idx),
                        query_index,
                        sk_reads_at_capture: delta,
                        reject_reason: None,
                        court_id: st.packed_cfg.court_id,
                        worker_ed25519: st.worker_ed25519_pk,
                        qauth,
                        worker_receipt: ed448_bundle.receipt,
                        ed448_commitment_sig: ed448_bundle.commitment_sig,
                        ed448_commitment_pq: ed448_bundle.commitment_pq(),
                        ed448_epoch: ed448_bundle.epoch,
                        ed448_pq_root: ed448_bundle.pq_root,
                        query,
                        upload_ksk,
                        response: reply.resp,
                        per_row_y_roots: reply.per_row_y_roots,
                        per_row_d58_open_sigs: reply.per_row_d58_open_sigs,
                        per_row_worker_defense: None,
                    });
                }

                self.stats.verified_stream_receipts += 1;
                self.stats.verified_receipts += 1;
                reads_delta += delta;
                y_limbs[p_idx * out_limb_stride + r0 * weight.n
                    ..p_idx * out_limb_stride + (r0 + active_rows) * weight.n]
                    .copy_from_slice(&dec_chunk);
                r0 += active_rows;
            }
        }

        let col_scale = {
            let TcpWorkerTransport::DrgBin(ref st) = self.transport else {
                unreachable!();
            };
            &st.packed_layers
                .get(&(weight.name.clone(), packed_rows))
                .expect("prepared")
                .col_scale
        };
        let y_int = recombine_balanced_radix_i128(&y_limbs, rows, weight.n, n_limbs, base);
        let mut out = vec![0f32; rows * weight.n];
        for r in 0..rows {
            let asc = f64::from(qa.act_scales[r]);
            for col in 0..weight.n {
                out[r * weight.n + col] =
                    (y_int[r * weight.n + col] as f64 * asc * f64::from(col_scale[col])) as f32;
            }
        }

        self.stats.projections += 1;
        self.stats.total_limbs += n_limbs;
        self.stats.sk_reads += reads_delta;
        self.stats.infer_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(out)
    }

    /// Enable strict Ed448 `WorkerQueryAuth` (`DPW_MSG_STREAM_QUERY_AUTH`, `291 B`) +
    /// `WorkerStreamReceipt` (`DRGCHN/SRCPT/v1`, `371 B`) recording on this TCP worker connection.
    ///
    /// When enabled, every `DPW_MSG_STREAM_QUERY` sends a signed `291 B` Ed448 `QAUTH` frame,
    /// requires a matching trailing `371 B` `WorkerStreamReceipt` from the pinned Ed448 worker
    /// BEFORE decryption, and captures a complete [`PendingWorkerEd448Evidence`] bundle on any
    /// `DirectStreamSketch` rejection at `sk_reads == 0`.
    pub fn enable_worker_ed448_receipts(&mut self, cfg: WorkerEd448AuthConfig) {
        self.worker_auth_recorder = Some(WorkerEd448ReceiptRecorder::new(cfg));
    }

    pub fn worker_auth_recorder(&self) -> Option<&WorkerEd448ReceiptRecorder> {
        self.worker_auth_recorder.as_ref()
    }

    pub fn worker_auth_recorder_mut(&mut self) -> Option<&mut WorkerEd448ReceiptRecorder> {
        self.worker_auth_recorder.as_mut()
    }

    /// Build (and cache) canonical 2-level `Dispute58` `(W, H'_W)` commitments for a registered
    /// remote `BonsaiPtq1Weight`.
    pub fn commitments_for(
        &mut self,
        weight: &BonsaiPtq1Weight,
    ) -> Result<Arc<StreamModelCommitments>, InferenceError> {
        self.prepare_weight(weight)?;
        if let Some(c) = self.commitments.get(&weight.name) {
            return Ok(Arc::clone(c));
        }
        let layer_id = self.registered.get(&weight.name).expect("registered").layer_id;
        let iw = weight.to_col_max_norm7_int_weight()?;
        let params = self.cfg.stream_params();
        let commits = StreamModelCommitments::from_bonsai_ptq1(
            &weight.raw_blocks,
            weight.k,
            weight.n,
            &iw,
            &params,
            &self.cfg.crs_seed,
            layer_id,
        )
        .map_err(engine_err)?;
        let arc = Arc::new(commits);
        self.commitments.insert(weight.name.clone(), Arc::clone(&arc));
        Ok(arc)
    }

    /// Query `MSG_RECEIPT_INFO` (`worker_pubkey[57] || u8 has_manifest_root || manifest_root[32] ||
    /// u64 last_seq || u32 ring_capacity || u32 ring_size` = `106 B`).
    pub fn receipt_info(&mut self) -> Result<([u8; ED448_PUBLIC_KEY_LEN], u64, u32, u32), InferenceError> {
        self.write_frame_checked(DPW_MSG_RECEIPT_INFO, &[])?;
        let (rtype, reply) = self.read_frame_checked(DPW_MAX_RECEIPT_INFO_BYTES)?;
        const EXPECTED_LEN: usize = ED448_PUBLIC_KEY_LEN + 1 + 32 + 8 + 4 + 4; // 106 B
        if rtype != DPW_MSG_OK || reply.len() < EXPECTED_LEN {
            return Err(engine_err("DPW1 RECEIPT_INFO failed"));
        }
        let pk: [u8; ED448_PUBLIC_KEY_LEN] = reply[0..ED448_PUBLIC_KEY_LEN].try_into().unwrap();
        Ed448VerifyingKey::from_bytes(pk)
            .map_err(|_| engine_err("DPW1 RECEIPT_INFO Ed448 pubkey is non-canonical or small-order"))?;
        let seq_off = ED448_PUBLIC_KEY_LEN + 1 + 32; // 90
        let last_seq = u64::from_le_bytes(reply[seq_off..seq_off + 8].try_into().unwrap());
        let cap = u32::from_le_bytes(reply[seq_off + 8..seq_off + 12].try_into().unwrap());
        let sz = u32::from_le_bytes(reply[seq_off + 12..seq_off + 16].try_into().unwrap());
        Ok((pk, last_seq, cap, sz))
    }

    fn send_register(
        &mut self,
        gid: u64,
        layer_id: u64,
        iw: &IntWeight,
        w_digest: &Digest,
    ) -> Result<f64, InferenceError> {
        let params = self.cfg.stream_params();
        let mut payload = Vec::with_capacity(128 + iw.name.len());
        payload.push(DPW_SCHEME_STREAM);
        payload.extend_from_slice(&gid.to_le_bytes());
        payload.extend_from_slice(&127u32.to_le_bytes()); // L = 127
        payload.extend_from_slice(&self.cfg.crs_seed);
        payload.extend_from_slice(&(params.n as u32).to_le_bytes());
        payload.extend_from_slice(&0u32.to_le_bytes()); // d = 0 for stream
        payload.extend_from_slice(&params.z_bits.to_le_bytes());
        payload.extend_from_slice(&(params.ell as u32).to_le_bytes());
        payload.push(u8::from(params.is_production()));
        payload.extend_from_slice(&1u32.to_le_bytes()); // chunks = 1
        payload.extend_from_slice(&layer_id.to_le_bytes());
        payload.extend_from_slice(&1u32.to_le_bytes()); // members = 1
        dpw_put_str(&mut payload, &iw.name);
        payload.extend_from_slice(&(iw.k as u64).to_le_bytes());
        payload.extend_from_slice(&(iw.n as u64).to_le_bytes());
        payload.extend_from_slice(&1u32.to_le_bytes()); // gain = 1
        payload.extend_from_slice(w_digest);

        self.write_frame_checked(DPW_MSG_REGISTER, &payload)?;
        let (rtype, reply) = self.read_frame_checked(DPW_MAX_CTRL_FRAME_BYTES)?;
        if rtype == DPW_MSG_ERROR {
            let mut off = 0;
            let msg = dpw_read_str(&reply, &mut off).unwrap_or_else(|_| "register error".into());
            return Err(engine_err(format!("DPW1 REGISTER {} failed: {msg}", iw.name)));
        }
        if rtype != DPW_MSG_OK || reply.len() < 8 {
            return Err(engine_err("DPW1 malformed REGISTER reply"));
        }
        Ok(f64::from_le_bytes(reply[0..8].try_into().unwrap()))
    }

    fn send_session(&mut self, sid: u64, session: &StreamSession) -> Result<(), InferenceError> {
        let params = session.params();
        let q_bits = stream_q_bits();
        let mut payload = Vec::with_capacity(64 + session.upload_bytes());
        payload.extend_from_slice(&sid.to_le_bytes());
        payload.extend_from_slice(&(params.n as u32).to_le_bytes());
        payload.extend_from_slice(&params.z_bits.to_le_bytes());
        payload.extend_from_slice(&(params.ell as u32).to_le_bytes());
        payload.push(u8::from(params.is_production()));
        payload.extend_from_slice(&self.cfg.crs_seed);
        payload.extend_from_slice(&(session.rows() as u32).to_le_bytes());
        let mut flat = Vec::with_capacity(params.ell * params.n);
        for ksk in session.upload() {
            flat.clear();
            for poly in &ksk.b {
                flat.extend_from_slice(poly);
            }
            payload.extend_from_slice(&pack_bits(&flat, q_bits));
        }
        self.write_frame_checked(DPW_MSG_SESSION, &payload)
    }

    /// Pre-setup and register all `weights` in one batched `StreamServerLayer::setup_layers` pass
    /// before issuing `DPW_MSG_REGISTER` frames on the TCP worker (or packed layers on `DRGBIN01`).
    pub fn prepare_all_parallel(&mut self, weights: &[&BonsaiPtq1Weight]) -> Result<(), InferenceError> {
        if matches!(self.transport, TcpWorkerTransport::DrgBin(_)) {
            let packed_rows = self.cfg.packed_batch_rows.max(1);
            return self.prepare_packed_all_parallel(weights, packed_rows);
        }
        self.cfg.validate()?;
        self.ensure_connected()?;
        let t0 = Instant::now();
        let mut seen = HashSet::new();
        let mut missing: Vec<(u64, u64, &BonsaiPtq1Weight)> = Vec::new();
        for &w in weights {
            if !self.registered.contains_key(&w.name) && seen.insert(w.name.as_str()) {
                let gid = self.next_gid;
                self.next_gid += 1;
                let layer_id = match self.worker_auth_recorder.as_mut() {
                    Some(rec) => u64::from(rec.matrix_idx_for(&w.name)),
                    None => gid,
                };
                missing.push((gid, layer_id, w));
            }
        }
        if missing.is_empty() {
            return Ok(());
        }
        let params = self.cfg.stream_params();
        let crs = self.cfg.crs_seed;
        let max_rows = self.cfg.max_session_rows;
        let int_weights: Result<Vec<(u64, u64, String, IntWeight)>, InferenceError> = missing
            .into_par_iter()
            .map(|(gid, layer_id, w)| {
                let iw = w.to_col_max_norm7_int_weight()?;
                Ok((gid, layer_id, w.name.clone(), iw))
            })
            .collect();
        let int_weights = int_weights?;
        let layer_refs: Vec<(u64, &IntWeight)> = int_weights
            .iter()
            .map(|(_, layer_id, _, iw)| (*layer_id, iw))
            .collect();
        let setup_layers = StreamServerLayer::setup_layers(&params, &crs, &layer_refs, max_rows)?;
        let prepared_meta: Result<Vec<_>, InferenceError> = int_weights
            .into_par_iter()
            .zip(setup_layers.into_par_iter())
            .map(|((gid, layer_id, name, iw), (server, mask_public))| {
                let sketch = DirectStreamSketch::build(&server.public, &iw, &SeedSource::OsEntropy)?;
                let w_digest = dpw_wire_weight_digest_i8(&iw.w, iw.k, iw.n);
                let group_manifest_root = compute_dpw_group_manifest_root(
                    gid,
                    &params,
                    &crs,
                    layer_id,
                    &iw.name,
                    iw.k,
                    iw.n,
                    &w_digest,
                );
                Ok((gid, layer_id, name, iw, server.public, mask_public, sketch, w_digest, group_manifest_root))
            })
            .collect();
        for (gid, layer_id, name, iw, public, mask_public, sketch, w_digest, group_manifest_root) in prepared_meta? {
            let _remote_setup_ms = self.send_register(gid, layer_id, &iw, &w_digest)?;
            self.registered.insert(
                name,
                RegisteredTcpLayer {
                    gid,
                    layer_id,
                    col_scale: iw.col_scale,
                    public,
                    mask_public,
                    sketch,
                    group_manifest_root,
                },
            );
        }
        self.stats.setup_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }
}

impl BonsaiProjectionBackend for TcpDarkPouwWorkerBackend {
    fn prepare_weight(&mut self, weight: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        if matches!(self.transport, TcpWorkerTransport::DrgBin(_)) {
            let packed_rows = self.cfg.packed_batch_rows.max(1);
            return self.prepare_packed_all_parallel(&[weight], packed_rows);
        }
        if self.registered.contains_key(&weight.name) {
            return Ok(());
        }
        self.ensure_connected()?;
        let t0 = Instant::now();
        let gid = self.next_gid;
        self.next_gid += 1;
        let layer_id = match self.worker_auth_recorder.as_mut() {
            Some(rec) => u64::from(rec.matrix_idx_for(&weight.name)),
            None => gid,
        };
        let params = self.cfg.stream_params();
        let iw = weight.to_col_max_norm7_int_weight()?;
        let (server, mask_public) = StreamServerLayer::setup(
            &params,
            &self.cfg.crs_seed,
            layer_id,
            &iw,
            self.cfg.max_session_rows,
        )?;
        let sketch = DirectStreamSketch::build(&server.public, &iw, &SeedSource::OsEntropy)?;
        let w_digest = dpw_wire_weight_digest_i8(&iw.w, iw.k, iw.n);
        let _remote_setup_ms = self.send_register(gid, layer_id, &iw, &w_digest)?;
        let group_manifest_root = compute_dpw_group_manifest_root(
            gid,
            &params,
            &self.cfg.crs_seed,
            layer_id,
            &iw.name,
            iw.k,
            iw.n,
            &w_digest,
        );
        self.registered.insert(
            weight.name.clone(),
            RegisteredTcpLayer {
                gid,
                layer_id,
                col_scale: iw.col_scale,
                public: server.public,
                mask_public,
                sketch,
                group_manifest_root,
            },
        );
        self.stats.setup_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    /// Stage one shared `DPW_MSG_SESSION` across all registered layers for this token step so the
    /// remote worker's background packer prestages masks ahead of layer queries (~N-layer KSK
    /// upload reduction per token). Each layer may consume the active session at most once.
    fn begin_step(&mut self, rows: usize) -> Result<(), InferenceError> {
        if matches!(self.transport, TcpWorkerTransport::DrgBin(_)) {
            return self.begin_step_drgbin(rows);
        }
        self.cfg.validate()?;
        self.active_step = None;
        if self.registered.is_empty() || rows == 0 {
            return Ok(());
        }
        self.ensure_connected()?;
        let t0 = Instant::now();
        let q_max = (1i32 << (self.cfg.act_bits - 1)) - 1;
        let mut n_limbs = 1usize;
        for reg in self.registered.values() {
            n_limbs = n_limbs.max(worst_case_limbs_for_layer(&reg.public, q_max)?);
        }
        let sess_rows = rows
            .checked_mul(n_limbs)
            .ok_or_else(|| InferenceError::InvalidMatrixDims("session rows overflow".into()))?;
        if sess_rows > self.cfg.max_session_rows {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "TCP session rows {sess_rows} ({rows} x {n_limbs} limbs) exceeds max_session_rows {}",
                self.cfg.max_session_rows
            )));
        }
        let sid = self.next_sid;
        self.next_sid += 1;
        let session = StreamSession::new(
            &self.cfg.stream_params(),
            &self.cfg.crs_seed,
            sess_rows,
            &SeedSource::OsEntropy,
        )?;
        self.send_session(sid, &session)?;
        self.active_step = Some(ActiveTcpWavefrontStep {
            sid,
            rows,
            n_limbs,
            session,
            used_layers: HashSet::new(),
        });
        self.stats.prestage_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    fn begin_step_for_weights(
        &mut self,
        weights: &[&BonsaiPtq1Weight],
        rows: usize,
    ) -> Result<(), InferenceError> {
        if let TcpWorkerTransport::DrgBin(ref st) = self.transport {
            let packed_rows = self.cfg.packed_batch_rows.max(1);
            let already_ready = st.active_packed_step.as_ref().is_some_and(|step| {
                step.packed_rows == packed_rows
                    && weights.iter().all(|w| !step.used_layers.contains(&w.name))
            });
            if already_ready {
                return Ok(());
            }
            return self.begin_step_drgbin(rows);
        }
        Ok(())
    }

    fn project_rotated(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        if matches!(self.transport, TcpWorkerTransport::DrgBin(_)) {
            return self.project_rotated_drgbin_packed(weight, x_rot, rows);
        }
        self.ensure_connected()?;
        self.prepare_weight(weight)?;
        let t0 = Instant::now();
        let qa = quantize_activations_absmax(x_rot, rows, weight.k, self.cfg.act_bits)?;

        let (gid, layer_id, lp, group_manifest_root) = {
            let reg = self.registered.get(&weight.name).expect("registered");
            (reg.gid, reg.layer_id, reg.public, reg.group_manifest_root)
        };

        // Reuse the wavefront session staged by `begin_step(rows)` at most once per layer; fall
        // back seamlessly to a one-shot session when called directly or when `rows` differs.
        let use_wavefront = self.active_step.as_ref().is_some_and(|st| {
            st.rows == rows
                && !st.used_layers.contains(&weight.name)
                && rows.checked_mul(st.n_limbs).is_some_and(|sr| sr <= lp.max_rows)
        });

        let (sid, sess_rows, n_limbs, base, before_reads, query, pending, one_shot_session) =
            if use_wavefront {
                let st = self.active_step.as_mut().unwrap();
                st.used_layers.insert(weight.name.clone());
                let (limbs, n_limbs, base, _lmax) =
                    choose_balanced_radix_limbs(&lp, &qa, Some(st.n_limbs))?;
                let sess_rows = rows * n_limbs;
                let before_reads = st.session.sk_reads();
                let (query, pending) = st.session.encrypt(&lp, &limbs)?;
                (st.sid, sess_rows, n_limbs, base, before_reads, query, pending, None)
            } else {
                let (limbs, n_limbs, base, _lmax) = choose_balanced_radix_limbs(&lp, &qa, None)?;
                let sess_rows = rows
                    .checked_mul(n_limbs)
                    .ok_or_else(|| InferenceError::InvalidMatrixDims("session rows overflow".into()))?;
                if sess_rows > self.cfg.max_session_rows || sess_rows > lp.max_rows {
                    return Err(InferenceError::InvalidMatrixDims(format!(
                        "TCP session rows {sess_rows} ({rows} x {n_limbs} limbs) exceeds max_session_rows {} / layer max_rows {}",
                        self.cfg.max_session_rows, lp.max_rows
                    )));
                }
                let sid = self.next_sid;
                self.next_sid += 1;
                let session = StreamSession::new(
                    &self.cfg.stream_params(),
                    &self.cfg.crs_seed,
                    sess_rows,
                    &SeedSource::OsEntropy,
                )?;
                self.send_session(sid, &session)?;
                let before_reads = session.sk_reads();
                let (query, pending) = session.encrypt(&lp, &limbs)?;
                (sid, sess_rows, n_limbs, base, before_reads, query, pending, Some(session))
            };

        // Optional off-chain Ed448 pre-execution QAUTH (`DPW_MSG_STREAM_QUERY_AUTH`, 291 B).
        let qauth_and_mat = match self.worker_auth_recorder.as_mut() {
            Some(rec) => {
                let matrix_idx = u32::try_from(layer_id)
                    .map_err(|_| engine_err("DPW1 layer_id overflows u32 matrix_idx"))?;
                let upload: &[KskUpload] = match one_shot_session.as_ref() {
                    Some(s) => s.upload(),
                    None => self.active_step.as_ref().expect("wavefront active").session.upload(),
                };
                let auth = rec.sign_query_auth(&query, upload)?;
                let auth_wire = auth.to_bytes();
                debug_assert_eq!(auth_wire.len(), WORKER_QAUTH_WIRE_BYTES);
                self.write_frame_checked(DPW_MSG_STREAM_QUERY_AUTH, &auth_wire)?;
                Some((auth, matrix_idx))
            }
            None => None,
        };

        // Build exact MSG_STREAM_QUERY payload (`sid | gid | rows | pack_bits(b_mod_q, q_bits)`).
        let q_bits = stream_q_bits();
        let b_mod_q: Vec<u64> = query.b.iter().map(|&v| res_q_stream_i64(v)).collect();
        let mut q_payload = Vec::with_capacity(20 + (b_mod_q.len() * q_bits as usize).div_ceil(8));
        q_payload.extend_from_slice(&sid.to_le_bytes());
        q_payload.extend_from_slice(&gid.to_le_bytes());
        q_payload.extend_from_slice(&(sess_rows as u32).to_le_bytes());
        q_payload.extend_from_slice(&pack_bits(&b_mod_q, q_bits));
        let query_sha256: [u8; 32] = Sha256::digest(&q_payload).into();
        self.stats.query_bytes += q_payload.len();

        let blocks = lp.blocks();
        let padded_cols = blocks * lp.params.n;
        let bs_count = sess_rows * padded_cols;
        let bs_bytes = (bs_count * q_bits as usize).div_ceil(8);
        let base_expected_len = 24 + bs_bytes + WORKER_RECEIPT_WIRE_BYTES;
        let expected_len = if qauth_and_mat.is_some() {
            base_expected_len + WORKER_STREAM_RECEIPT_WIRE_BYTES
        } else {
            base_expected_len
        };

        self.write_frame_checked(DPW_MSG_STREAM_QUERY, &q_payload)?;
        let (rtype, reply) = self.read_frame_checked(expected_len.max(DPW_MAX_CTRL_FRAME_BYTES))?;
        if rtype == DPW_MSG_ERROR {
            if use_wavefront {
                self.active_step = None;
            }
            let mut off = 0;
            let msg = dpw_read_str(&reply, &mut off).unwrap_or_else(|_| "query error".into());
            return Err(engine_err(format!("DPW1 STREAM_QUERY failed: {msg}")));
        }
        if rtype != DPW_MSG_OK {
            self.mark_broken();
            return Err(engine_err(format!("DPW1 unexpected STREAM_QUERY reply {rtype}")));
        }
        if reply.len() != expected_len {
            self.mark_broken();
            return Err(engine_err(format!(
                "DPW1 reply length {} != expected {expected_len}",
                reply.len()
            )));
        }

        // Strict pre-decrypt Ed448 WorkerReceipt (315 B) verification!
        let b_star_raw = &reply[24..24 + bs_bytes];
        let b_star_sha256: [u8; 32] = Sha256::digest(b_star_raw).into();
        let receipt = match WorkerReceipt::from_bytes(&reply[24 + bs_bytes..base_expected_len]) {
            Some(r) => r,
            None => {
                if use_wavefront {
                    self.active_step = None;
                }
                return Err(engine_err("DPW1 malformed WorkerReceipt"));
            }
        };
        if !receipt.verify_strict() {
            if use_wavefront {
                self.active_step = None;
            }
            self.stats.rejected_queries += 1;
            return Err(InferenceError::StreamRejected(StreamReject::Direct));
        }
        if receipt.worker_pubkey != self.worker_info.worker_pubkey
            || receipt.layer_idx != layer_id
            || receipt.query_sha256 != query_sha256
            || receipt.b_star_sha256 != b_star_sha256
        {
            if use_wavefront {
                self.active_step = None;
            }
            self.stats.rejected_queries += 1;
            return Err(InferenceError::StreamRejected(StreamReject::Direct));
        }
        // Never let an unpinned worker HELLO manifest_root override client-computed group_manifest_root!
        let expected_mroot = self.expected_manifest_root.unwrap_or(group_manifest_root);
        if receipt.manifest_root != expected_mroot {
            if use_wavefront {
                self.active_step = None;
            }
            self.stats.rejected_queries += 1;
            return Err(InferenceError::StreamRejected(StreamReject::Direct));
        }
        // Strictly monotonic receipt sequence number (blocks replay / rollback before decryption!).
        if receipt.seq <= self.last_receipt_seq {
            if use_wavefront {
                self.active_step = None;
            }
            self.stats.rejected_queries += 1;
            return Err(InferenceError::StreamRejected(StreamReject::Direct));
        }

        let bs_padded = unpack_bits(b_star_raw, q_bits, bs_count)
            .ok_or_else(|| engine_err("DPW1 failed to unpack b*"))?;
        let mut b_star_live = Vec::with_capacity(sess_rows * lp.n_cols);
        for r in 0..sess_rows {
            b_star_live.extend_from_slice(&bs_padded[r * padded_cols..r * padded_cols + lp.n_cols]);
        }
        let mut resp = StreamResponse {
            rows: sess_rows,
            n_cols: lp.n_cols,
            b_star: b_star_live,
            y_root: receipt.y_col_merkle_root,
        };

        // Strict pre-decrypt Ed448 WorkerStreamReceipt (371 B) verification (when enabled)!
        let verified_stream_receipt = match (self.worker_auth_recorder.as_ref(), qauth_and_mat) {
            (Some(rec), Some((auth, matrix_idx))) => {
                let signed_stream = match WorkerStreamReceipt::from_bytes(&reply[base_expected_len..]) {
                    Some(s) => s,
                    None => {
                        if use_wavefront {
                            self.active_step = None;
                        }
                        return Err(engine_err("DPW1 malformed trailing WorkerStreamReceipt"));
                    }
                };
                let expected = Ed448StreamReceiptExpectation {
                    worker: Ed448VerifyingKey::from_bytes(self.worker_info.worker_pubkey)
                        .map_err(|e| engine_err(format!("invalid pinned worker Ed448 key: {e}")))?,
                    model_id: rec.cfg.model_id,
                    matrix_idx,
                    m_rows: sess_rows as u32,
                };
                // The legacy WorkerReceipt authenticates the column tree.
                // The signed stream reply carries the distinct Dispute58 Y
                // tree used by the verifier, response fingerprint and court.
                resp.y_root = signed_stream.y_root;
                if let Err(err) =
                    rec.verify_receipt_pre_decrypt(&auth, &signed_stream, &resp, &expected)
                {
                    if use_wavefront {
                        self.active_step = None;
                    }
                    self.stats.rejected_queries += 1;
                    return Err(err);
                }
                Some((auth, matrix_idx, signed_stream))
            }
            _ => None,
        };

        self.stats.stream_queries += 1;
        let query_index = self.stats.stream_queries;

        // Pre-decrypt DirectStreamSketch check + RLWE decryption!
        let (dec_res, reads_delta, upload_vec) = {
            let sess_ref: &StreamSession = match one_shot_session.as_ref() {
                Some(s) => s,
                None => &self.active_step.as_ref().expect("wavefront active").session,
            };
            let reg = self.registered.get(&weight.name).expect("registered");
            let res = sess_ref.verify_and_decrypt(pending, &lp, &resp, &reg.mask_public, &reg.sketch);
            let reads_delta = sess_ref.sk_reads() - before_reads;
            let need_upload = res.is_err()
                || self
                    .worker_auth_recorder
                    .as_ref()
                    .is_some_and(|r| r.cfg.retain_honest_evidence);
            let upload_vec = if need_upload && verified_stream_receipt.is_some() {
                sess_ref.upload().to_vec()
            } else {
                Vec::new()
            };
            (res, reads_delta, upload_vec)
        };

        let y_limbs = match dec_res {
            Ok(v) => v,
            Err(reject) => {
                if use_wavefront {
                    self.active_step = None;
                }
                // Retire and immediately replace the burned sketch so no future query reuses it.
                if let Ok(iw) = weight.to_col_max_norm7_int_weight() {
                    if let Ok(fresh) = DirectStreamSketch::build(&lp, &iw, &SeedSource::OsEntropy) {
                        if let Some(reg) = self.registered.get_mut(&weight.name) {
                            reg.sketch = fresh;
                        }
                    }
                }
                self.stats.rejected_queries += 1;
                self.stats.rejected_sk_reads += reads_delta;
                if let (Some(rec), Some((auth, matrix_idx, signed_stream))) =
                    (self.worker_auth_recorder.as_mut(), verified_stream_receipt)
                {
                    rec.record_rejected(PendingWorkerEd448Evidence {
                        weight_name: weight.name.clone(),
                        layer_id,
                        model_id: rec.cfg.model_id,
                        matrix_idx,
                        query_index,
                        sk_reads_at_capture: reads_delta,
                        reject_reason: Some(reject),
                        auth,
                        receipt: signed_stream,
                        query,
                        ksk_upload: upload_vec,
                        response: resp,
                        worker_defense: None,
                    });
                }
                return Err(InferenceError::StreamRejected(reject));
            }
        };

        let col_scale = &self.registered.get(&weight.name).expect("registered").col_scale;
        let y_int = recombine_balanced_radix_i128(&y_limbs, rows, weight.n, n_limbs, base);
        let mut out = vec![0f32; rows * weight.n];
        for r in 0..rows {
            let asc = f64::from(qa.act_scales[r]);
            for col in 0..weight.n {
                out[r * weight.n + col] =
                    (y_int[r * weight.n + col] as f64 * asc * f64::from(col_scale[col])) as f32;
            }
        }

        if let (Some(rec), Some((auth, matrix_idx, signed_stream))) =
            (self.worker_auth_recorder.as_mut(), verified_stream_receipt)
        {
            let honest_ev = if rec.cfg.retain_honest_evidence {
                Some(PendingWorkerEd448Evidence {
                    weight_name: weight.name.clone(),
                    layer_id,
                    model_id: rec.cfg.model_id,
                    matrix_idx,
                    query_index,
                    sk_reads_at_capture: reads_delta,
                    reject_reason: None,
                    auth,
                    receipt: signed_stream,
                    query,
                    ksk_upload: upload_vec,
                    response: resp,
                    worker_defense: None,
                })
            } else {
                None
            };
            rec.record_accepted(honest_ev, signed_stream);
            self.stats.verified_stream_receipts += 1;
        }

        self.last_receipt_seq = receipt.seq;
        self.last_receipt = Some(receipt);
        self.stats.projections += 1;
        self.stats.total_limbs += n_limbs;
        self.stats.sk_reads += reads_delta;
        self.stats.verified_receipts += 1;
        self.stats.infer_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(out)
    }

    fn stats(&self) -> BonsaiProjStats {
        self.stats
    }
}

// -----------------------------------------------------------------------------------------------
// Griefless Multi-Worker Failover (`GrieflessStreamWorkerPool` <-> `BonsaiProjectionBackend`)
// -----------------------------------------------------------------------------------------------

/// Layer-registration hook extending [`StreamWorker`] for workers managed by
/// [`GrieflessBonsaiBackend`]. Workers that load model layers out-of-band can rely on the default
/// no-op; [`TcpDarkPouwStreamWorker`] sends `DPW_MSG_REGISTER` and [`InProcessBonsaiStreamWorker`]
/// prepares all layers in one batched `StreamServerLayer::setup_layers` pass.
pub trait BonsaiStreamWorker<S: StreamAuthScheme = L1Ed25519Auth>: StreamWorker<S> {
    fn register_layers(
        &self,
        params: &StreamParams,
        crs: &Digest,
        max_rows: usize,
        layers: &[(u64, &StreamLayerParams, &IntWeight)],
    ) -> Result<(), InferenceError> {
        let _ = (params, crs, max_rows, layers);
        Ok(())
    }
}

struct StreamWorkerArcAdapter<W: StreamWorker<S> + ?Sized, S: StreamAuthScheme = L1Ed25519Auth>(
    Arc<W>,
    std::marker::PhantomData<fn() -> S>,
);

impl<W: StreamWorker<S> + ?Sized, S: StreamAuthScheme> StreamWorker<S>
    for StreamWorkerArcAdapter<W, S>
{
    fn worker_key(&self) -> S::WorkerKey {
        self.0.worker_key()
    }

    fn mldsa44_pin(&self) -> [u8; 32] {
        self.0.mldsa44_pin()
    }

    fn stage(&self, session_id: u64, upload: &[KskUpload]) -> Result<(), String> {
        self.0.stage(session_id, upload)
    }

    fn query(
        &self,
        session_id: u64,
        query: &StreamQuery,
        auth: &S::QueryAuth,
    ) -> Result<WorkerReply<S>, String> {
        self.0.query(session_id, query, auth)
    }

    fn drop_session(&self, session_id: u64) {
        self.0.drop_session(session_id)
    }
}

struct RegisteredTcpPoolLayer {
    gid: u64,
    layer_id: u64,
    public: StreamLayerParams,
    group_manifest_root: [u8; 32],
}

struct TcpStreamWorkerConn {
    stream: TcpStream,
    broken: bool,
    layers: HashMap<u64, RegisteredTcpPoolLayer>,
    last_receipt_seq: u64,
}

impl TcpStreamWorkerConn {
    fn mark_broken(&mut self) {
        self.broken = true;
        let _ = self.stream.shutdown(Shutdown::Both);
    }
}

/// Thread-safe `DPW1` TCP [`StreamWorker<WorkerEd448Auth>`] driving a remote
/// `llama-dark-pouw-worker` inside a [`GrieflessStreamWorkerPool<WorkerEd448Auth>`].
///
/// Enforces pinned 57-byte Ed448 identity at `DPW_MSG_HELLO`, sends `291 B` Ed448
/// `DPW_MSG_STREAM_QUERY_AUTH` before every `DPW_MSG_STREAM_QUERY`, verifies both the strict
/// monotonic `315 B` Ed448 `WorkerReceipt` and the trailing `371 B` `WorkerStreamReceipt`, and
/// respects socket deadlines so hung remote workers fail over cleanly without leaking threads.
pub struct TcpDarkPouwStreamWorker {
    pub cfg: BonsaiRunConfig,
    pub worker_info: DpwWorkerInfo,
    expected_manifest_root: Option<[u8; 32]>,
    /// The operator's bonded ML-DSA-44 receipt-key hash, pinned by the client.
    expected_mldsa44_pk_hash: [u8; 32],
    addr: String,
    io_timeout: Option<Duration>,
    conn: Mutex<TcpStreamWorkerConn>,
}

impl TcpDarkPouwStreamWorker {
    /// Connect to a remote `DPW1` worker (`host:port`), verify its pinned 57-byte Ed448 verifying
    /// key (and optional global `manifest_root`), and apply optional socket read/write timeouts.
    /// `expected_mldsa44_pk_hash` is the operator's bonded ML-DSA-44 receipt key (nonzero): every
    /// receipt the failover pool accepts from this worker must carry it.
    pub fn connect_pinned(
        addr: &str,
        cfg: BonsaiRunConfig,
        expected_worker_pubkey: [u8; ED448_PUBLIC_KEY_LEN],
        expected_mldsa44_pk_hash: [u8; 32],
        expected_manifest_root: Option<[u8; 32]>,
        io_timeout: Option<Duration>,
    ) -> Result<Arc<Self>, InferenceError> {
        cfg.validate()?;
        if expected_mldsa44_pk_hash == [0u8; 32] {
            return Err(engine_err("pinned DPW1 worker ML-DSA-44 receipt key hash is zero"));
        }
        Ed448VerifyingKey::from_bytes(expected_worker_pubkey)
            .map_err(|_| engine_err("pinned DPW1 worker Ed448 pubkey is non-canonical or small-order"))?;
        let mut stream = TcpStream::connect(addr)?;
        let _ = stream.set_nodelay(true);
        if let Some(t) = io_timeout {
            let _ = stream.set_read_timeout(Some(t));
            let _ = stream.set_write_timeout(Some(t));
        }

        let hello_payload = DPW_WIRE_VERSION.to_le_bytes();
        dpw_write_frame(&mut stream, DPW_MSG_HELLO, &hello_payload)?;
        let (rtype, reply) = dpw_read_frame_bounded(&mut stream, DPW_MAX_CTRL_FRAME_BYTES)?;
        if rtype == DPW_MSG_ERROR {
            let mut off = 0;
            let msg = dpw_read_str(&reply, &mut off).unwrap_or_else(|_| "worker error".into());
            return Err(engine_err(format!("DPW1 HELLO refused ({addr}): {msg}")));
        }
        if rtype != DPW_MSG_OK {
            return Err(engine_err(format!("DPW1 unexpected HELLO reply type {rtype} ({addr})")));
        }
        let mut off = 0usize;
        let backend = dpw_read_str(&reply, &mut off)?;
        if off + ED448_PUBLIC_KEY_LEN + 32 > reply.len() {
            return Err(engine_err("DPW1 truncated HELLO identity payload"));
        }
        let worker_pubkey: [u8; ED448_PUBLIC_KEY_LEN] =
            reply[off..off + ED448_PUBLIC_KEY_LEN].try_into().unwrap();
        off += ED448_PUBLIC_KEY_LEN;
        let manifest_root: [u8; 32] = reply[off..off + 32].try_into().unwrap();
        Ed448VerifyingKey::from_bytes(worker_pubkey)
            .map_err(|_| engine_err(format!("DPW1 worker HELLO Ed448 pubkey is non-canonical or small-order ({addr})")))?;
        if worker_pubkey != expected_worker_pubkey {
            return Err(engine_err(format!(
                "DPW1 worker Ed448 pubkey mismatch against pinned key ({addr})"
            )));
        }
        if let Some(pin_root) = expected_manifest_root {
            if manifest_root != pin_root {
                return Err(engine_err(format!(
                    "DPW1 worker manifest_root mismatch against client-pinned root ({addr})"
                )));
            }
        }
        Ok(Arc::new(Self {
            cfg,
            worker_info: DpwWorkerInfo {
                backend,
                worker_pubkey,
                manifest_root,
            },
            expected_manifest_root,
            expected_mldsa44_pk_hash,
            addr: addr.to_string(),
            io_timeout,
            conn: Mutex::new(TcpStreamWorkerConn {
                stream,
                broken: false,
                layers: HashMap::new(),
                last_receipt_seq: 0,
            }),
        }))
    }
}

impl BonsaiStreamWorker<WorkerEd448Auth> for TcpDarkPouwStreamWorker {
    fn register_layers(
        &self,
        params: &StreamParams,
        crs: &Digest,
        _max_rows: usize,
        layers: &[(u64, &StreamLayerParams, &IntWeight)],
    ) -> Result<(), InferenceError> {
        let mut guard = self.conn.lock().map_err(|_| engine_err("TCP worker mutex poisoned"))?;
        if guard.broken {
            return Err(engine_err(
                "DPW1 TCP worker connection closed after prior transport or framing error",
            ));
        }
        for &(layer_id, lp, iw) in layers {
            if guard.layers.contains_key(&layer_id) {
                continue;
            }
            let gid = layer_id;
            let w_digest = dpw_wire_weight_digest_i8(&iw.w, iw.k, iw.n);
            let mut payload = Vec::with_capacity(128 + iw.name.len());
            payload.push(DPW_SCHEME_STREAM);
            payload.extend_from_slice(&gid.to_le_bytes());
            payload.extend_from_slice(&127u32.to_le_bytes()); // L = 127
            payload.extend_from_slice(crs);
            payload.extend_from_slice(&(params.n as u32).to_le_bytes());
            payload.extend_from_slice(&0u32.to_le_bytes()); // d = 0 for stream
            payload.extend_from_slice(&params.z_bits.to_le_bytes());
            payload.extend_from_slice(&(params.ell as u32).to_le_bytes());
            payload.push(u8::from(params.is_production()));
            payload.extend_from_slice(&1u32.to_le_bytes()); // chunks = 1
            payload.extend_from_slice(&layer_id.to_le_bytes());
            payload.extend_from_slice(&1u32.to_le_bytes()); // members = 1
            dpw_put_str(&mut payload, &iw.name);
            payload.extend_from_slice(&(iw.k as u64).to_le_bytes());
            payload.extend_from_slice(&(iw.n as u64).to_le_bytes());
            payload.extend_from_slice(&1u32.to_le_bytes()); // gain = 1
            payload.extend_from_slice(&w_digest);

            if let Err(err) = dpw_write_frame(&mut guard.stream, DPW_MSG_REGISTER, &payload) {
                guard.mark_broken();
                return Err(err);
            }
            let (rtype, reply) =
                match dpw_read_frame_bounded(&mut guard.stream, DPW_MAX_CTRL_FRAME_BYTES) {
                    Ok(v) => v,
                    Err(err) => {
                        guard.mark_broken();
                        return Err(err);
                    }
                };
            if rtype == DPW_MSG_ERROR {
                let mut off = 0;
                let msg = dpw_read_str(&reply, &mut off).unwrap_or_else(|_| "register error".into());
                return Err(engine_err(format!("DPW1 REGISTER {} failed: {msg}", iw.name)));
            }
            if rtype != DPW_MSG_OK || reply.len() < 8 {
                guard.mark_broken();
                return Err(engine_err("DPW1 malformed REGISTER reply"));
            }
            let group_manifest_root = compute_dpw_group_manifest_root(
                gid,
                params,
                crs,
                layer_id,
                &iw.name,
                iw.k,
                iw.n,
                &w_digest,
            );
            guard.layers.insert(
                layer_id,
                RegisteredTcpPoolLayer {
                    gid,
                    layer_id,
                    public: *lp,
                    group_manifest_root,
                },
            );
        }
        Ok(())
    }
}

impl TcpDarkPouwStreamWorker {
    /// The highest receipt sequence this worker reports having signed (`MSG_RECEIPT_INFO`), from
    /// its pinned identity. A restarted client resumes its channel sequence above it with
    /// [`crate::stream_failover::GrieflessStreamWorkerPool::resume_seq`]: a reused sequence is an
    /// equivocation the worker's signer refuses.
    pub fn last_signed_seq(&self) -> Result<u64, InferenceError> {
        let mut guard = self.conn.lock().map_err(|_| engine_err("TCP worker mutex poisoned"))?;
        if guard.broken {
            return Err(engine_err("DPW1 TCP worker connection closed after a prior error"));
        }
        if let Err(err) = dpw_write_frame(&mut guard.stream, DPW_MSG_RECEIPT_INFO, &[]) {
            guard.mark_broken();
            return Err(err);
        }
        let (rtype, reply) = match dpw_read_frame_bounded(&mut guard.stream, DPW_MAX_RECEIPT_INFO_BYTES) {
            Ok(v) => v,
            Err(err) => {
                guard.mark_broken();
                return Err(err);
            }
        };
        const LEN: usize = ED448_PUBLIC_KEY_LEN + 1 + 32 + 8 + 4 + 4;
        if rtype != DPW_MSG_OK || reply.len() < LEN {
            return Err(engine_err("DPW1 RECEIPT_INFO failed"));
        }
        if reply[..ED448_PUBLIC_KEY_LEN] != self.worker_info.worker_pubkey {
            return Err(engine_err("DPW1 RECEIPT_INFO names another worker than the pinned one"));
        }
        let at = ED448_PUBLIC_KEY_LEN + 1 + 32;
        Ok(u64::from_le_bytes(reply[at..at + 8].try_into().expect("8 bytes")))
    }
}

impl StreamWorker<WorkerEd448Auth> for TcpDarkPouwStreamWorker {
    fn worker_key(&self) -> [u8; ED448_PUBLIC_KEY_LEN] {
        self.worker_info.worker_pubkey
    }

    fn mldsa44_pin(&self) -> [u8; 32] {
        self.expected_mldsa44_pk_hash
    }

    fn reconnect(&self) -> Result<(), String> {
        // Establish and pin the replacement outside the old connection lock. Registered groups
        // are worker-global, so retain their gid/layer map across the fresh HELLO.
        let fresh = Self::connect_pinned(
            &self.addr,
            self.cfg.clone(),
            self.worker_info.worker_pubkey,
            self.expected_mldsa44_pk_hash,
            self.expected_manifest_root,
            self.io_timeout,
        )
        .map_err(|e| e.to_string())?;
        let fresh = Arc::try_unwrap(fresh).map_err(|_| "fresh TCP worker unexpectedly shared".to_string())?;
        let fresh_conn = fresh
            .conn
            .into_inner()
            .map_err(|_| "fresh TCP worker mutex poisoned".to_string())?;
        let mut guard = self.conn.lock().unwrap_or_else(|e| e.into_inner());
        let layers = std::mem::take(&mut guard.layers);
        let last_receipt_seq = guard.last_receipt_seq;
        *guard = TcpStreamWorkerConn {
            stream: fresh_conn.stream,
            broken: false,
            layers,
            last_receipt_seq,
        };
        Ok(())
    }

    fn stage(&self, session_id: u64, upload: &[KskUpload]) -> Result<(), String> {
        let params = self.cfg.stream_params();
        let q_bits = stream_q_bits();
        let upload_bytes = upload.len() * params.upload_bytes_per_row();
        let mut payload = Vec::with_capacity(64 + upload_bytes);
        payload.extend_from_slice(&session_id.to_le_bytes());
        payload.extend_from_slice(&(params.n as u32).to_le_bytes());
        payload.extend_from_slice(&params.z_bits.to_le_bytes());
        payload.extend_from_slice(&(params.ell as u32).to_le_bytes());
        payload.push(u8::from(params.is_production()));
        payload.extend_from_slice(&self.cfg.crs_seed);
        payload.extend_from_slice(&(upload.len() as u32).to_le_bytes());
        let mut flat = Vec::with_capacity(params.ell * params.n);
        for ksk in upload {
            flat.clear();
            for poly in &ksk.b {
                flat.extend_from_slice(poly);
            }
            payload.extend_from_slice(&pack_bits(&flat, q_bits));
        }
        let mut guard = self.conn.lock().map_err(|_| "TCP worker mutex poisoned".to_string())?;
        if guard.broken {
            return Err("DPW1 TCP worker connection closed after prior transport error".into());
        }
        if let Err(e) = dpw_write_frame(&mut guard.stream, DPW_MSG_SESSION, &payload) {
            guard.mark_broken();
            return Err(e.to_string());
        }
        Ok(())
    }

    fn query(
        &self,
        session_id: u64,
        query: &StreamQuery,
        auth: &WorkerQueryAuth,
    ) -> Result<WorkerReply<WorkerEd448Auth>, String> {
        let mut guard = self.conn.lock().map_err(|_| "TCP worker mutex poisoned".to_string())?;
        if guard.broken {
            return Err("DPW1 TCP worker connection closed after prior transport error".into());
        }
        let (gid, layer_id, lp, group_manifest_root) = {
            let reg = guard
                .layers
                .get(&query.layer)
                .ok_or_else(|| format!("DPW1 layer {} not registered on worker", query.layer))?;
            (reg.gid, reg.layer_id, reg.public, reg.group_manifest_root)
        };
        if query.rows == 0
            || query.rows > lp.max_rows
            || query.b.len() != query.rows.saturating_mul(lp.k)
        {
            return Err(format!(
                "DPW1 query shape mismatch: rows={} max_rows={} b.len()={} expected {}",
                query.rows,
                lp.max_rows,
                query.b.len(),
                query.rows.saturating_mul(lp.k)
            ));
        }
        let auth_wire = auth.to_bytes();
        debug_assert_eq!(auth_wire.len(), WORKER_QAUTH_WIRE_BYTES);
        if let Err(e) = dpw_write_frame(&mut guard.stream, DPW_MSG_STREAM_QUERY_AUTH, &auth_wire) {
            guard.mark_broken();
            return Err(e.to_string());
        }

        let q_bits = stream_q_bits();
        let b_mod_q: Vec<u64> = query.b.iter().map(|&v| res_q_stream_i64(v)).collect();
        let mut q_payload = Vec::with_capacity(20 + (b_mod_q.len() * q_bits as usize).div_ceil(8));
        q_payload.extend_from_slice(&session_id.to_le_bytes());
        q_payload.extend_from_slice(&gid.to_le_bytes());
        q_payload.extend_from_slice(&(query.rows as u32).to_le_bytes());
        q_payload.extend_from_slice(&pack_bits(&b_mod_q, q_bits));
        let query_sha256: [u8; 32] = Sha256::digest(&q_payload).into();

        let blocks = lp.blocks();
        let padded_cols = blocks * lp.params.n;
        let bs_count = query.rows * padded_cols;
        let bs_bytes = (bs_count * q_bits as usize).div_ceil(8);
        let base_expected_len = 24 + bs_bytes + WORKER_RECEIPT_WIRE_BYTES;
        let expected_len = base_expected_len + WORKER_STREAM_RECEIPT_WIRE_BYTES;

        if let Err(e) = dpw_write_frame(&mut guard.stream, DPW_MSG_STREAM_QUERY, &q_payload) {
            guard.mark_broken();
            return Err(e.to_string());
        }
        let (rtype, reply) = match dpw_read_frame_bounded(
            &mut guard.stream,
            expected_len.max(DPW_MAX_CTRL_FRAME_BYTES),
        ) {
            Ok(v) => v,
            Err(e) => {
                guard.mark_broken();
                return Err(e.to_string());
            }
        };
        if rtype == DPW_MSG_ERROR {
            let mut off = 0;
            let msg = dpw_read_str(&reply, &mut off).unwrap_or_else(|_| "query error".into());
            return Err(format!("DPW1 STREAM_QUERY failed: {msg}"));
        }
        if rtype != DPW_MSG_OK {
            guard.mark_broken();
            return Err(format!("DPW1 unexpected STREAM_QUERY reply {rtype}"));
        }
        if reply.len() != expected_len {
            guard.mark_broken();
            return Err(format!(
                "DPW1 reply length {} != expected {expected_len}",
                reply.len()
            ));
        }

        let b_star_raw = &reply[24..24 + bs_bytes];
        let b_star_sha256: [u8; 32] = Sha256::digest(b_star_raw).into();
        let receipt = WorkerReceipt::from_bytes(&reply[24 + bs_bytes..base_expected_len])
            .ok_or_else(|| "DPW1 malformed WorkerReceipt".to_string())?;
        if !receipt.verify_strict() {
            return Err("DPW1 WorkerReceipt Ed448 signature invalid".into());
        }
        if receipt.worker_pubkey != self.worker_info.worker_pubkey
            || receipt.layer_idx != layer_id
            || receipt.query_sha256 != query_sha256
            || receipt.b_star_sha256 != b_star_sha256
        {
            return Err("DPW1 WorkerReceipt binding mismatch".into());
        }
        let expected_mroot = self.expected_manifest_root.unwrap_or(group_manifest_root);
        if receipt.manifest_root != expected_mroot {
            return Err("DPW1 WorkerReceipt manifest_root mismatch".into());
        }
        if receipt.seq <= guard.last_receipt_seq {
            return Err("DPW1 WorkerReceipt sequence number is not strictly monotonic".into());
        }

        let bs_padded = unpack_bits(b_star_raw, q_bits, bs_count)
            .ok_or_else(|| "DPW1 failed to unpack b*".to_string())?;
        let mut b_star_live = Vec::with_capacity(query.rows * lp.n_cols);
        for r in 0..query.rows {
            b_star_live.extend_from_slice(&bs_padded[r * padded_cols..r * padded_cols + lp.n_cols]);
        }
        let signed_stream = WorkerStreamReceipt::from_bytes(&reply[base_expected_len..])
            .ok_or_else(|| "DPW1 malformed trailing WorkerStreamReceipt".to_string())?;
        guard.last_receipt_seq = receipt.seq;

        let resp = StreamResponse {
            rows: query.rows,
            n_cols: lp.n_cols,
            b_star: b_star_live,
            y_root: signed_stream.y_root,
        };
        Ok(WorkerReply {
            resp,
            receipt: signed_stream,
        })
    }

    // DPW1 has no release opcode. The C++ stream miner evicts beyond 32
    // sessions (dpw-split.cpp, do_session), and its receipt tracker beyond
    // MAX_TRACKED_SESSIONS (dark-pouw-worker.cpp, track_session). Closing
    // the connection here would discard other still-active sessions.
    fn drop_session(&self, _session_id: u64) {}
}

/// Test-only worker fault mode for [`InProcessBonsaiStreamWorker`].
#[cfg(test)]
#[derive(Clone, Debug)]
pub enum InProcessPoolFaultMode {
    /// Case B matmul fraud: corrupts `Y[row, col] += delta` and `b*[row, col] += delta` before signing.
    CorruptY { row: usize, col: usize, delta: u64 },
    /// Case A packing fraud: commits honest `Y`, corrupts `b*[row, col] += delta` before signing.
    CorruptBStarPacking { row: usize, col: usize, delta: u64 },
    /// Signs honest `b*`, then tampers `b*[0]` post-signature so receipt verification fails pre-sketch.
    ForgedReceipt,
    /// Delays answering by `Duration` to exercise pool hedging or hard-deadline quarantine.
    Straggle(Duration),
}

#[cfg(test)]
#[derive(Clone, Debug)]
pub struct InProcessPoolFault {
    pub target_weight: Option<String>,
    pub target_query_1based: Option<usize>,
    pub mode: InProcessPoolFaultMode,
}

#[cfg(test)]
impl InProcessPoolFault {
    fn matches(&self, weight_name: &str, query_1based: usize) -> bool {
        let w_ok = self.target_weight.as_deref().is_none_or(|t| t == weight_name);
        let q_ok = self.target_query_1based.is_none_or(|q| q == query_1based);
        w_ok && q_ok
    }
}

struct InProcessStagedSession {
    upload: Vec<KskUpload>,
    prestaged: HashMap<u64, PrestagedMask>,
}

/// In-process [`StreamWorker`] backed by batched `StreamServerLayer::setup_layers` and
/// `StreamServerLayer::prestage_masks`, producing canonical signed `DRGCHN/SRCPT/v1` receipts and
/// retaining [`StreamWorkerDefense`] state for full `Dispute58` adjudication.
pub struct InProcessBonsaiStreamWorker {
    sk: SigningKey,
    receipt_pq: crate::receipt_pq::ReceiptPqKey,
    model_id: u64,
    layers: Mutex<HashMap<u64, (StreamServerLayer, IntWeight)>>,
    staged: Mutex<HashMap<u64, InProcessStagedSession>>,
    defenses: Mutex<HashMap<Digest, StreamWorkerDefense>>,
    #[cfg(test)]
    query_count: Mutex<usize>,
    #[cfg(test)]
    fault: Mutex<Option<InProcessPoolFault>>,
}

impl InProcessBonsaiStreamWorker {
    pub fn new(sk: SigningKey, model_id: u64) -> Arc<Self> {
        Arc::new(Self {
            receipt_pq: crate::receipt_pq::ReceiptPqKey::from_ed25519(&sk),
            sk,
            model_id,
            layers: Mutex::new(HashMap::new()),
            staged: Mutex::new(HashMap::new()),
            defenses: Mutex::new(HashMap::new()),
            #[cfg(test)]
            query_count: Mutex::new(0),
            #[cfg(test)]
            fault: Mutex::new(None),
        })
    }

    /// The signed receipt digest identifies the channel, sequence, query
    /// and actual response, even across clients using the same sequence.
    pub fn take_defense(&self, receipt_digest: Digest) -> Option<StreamWorkerDefense> {
        self.defenses.lock().ok()?.remove(&receipt_digest)
    }

    #[cfg(test)]
    pub fn set_fault_for_test(&self, fault: Option<InProcessPoolFault>) {
        *self.fault.lock().unwrap() = fault;
    }
}

impl BonsaiStreamWorker for InProcessBonsaiStreamWorker {
    fn register_layers(
        &self,
        params: &StreamParams,
        crs: &Digest,
        max_rows: usize,
        layers: &[(u64, &StreamLayerParams, &IntWeight)],
    ) -> Result<(), InferenceError> {
        let mut guard = self.layers.lock().map_err(|_| engine_err("worker layer mutex poisoned"))?;
        let missing: Vec<(u64, &IntWeight)> = layers
            .iter()
            .filter(|(id, _, _)| !guard.contains_key(id))
            .map(|&(id, _, iw)| (id, iw))
            .collect();
        if missing.is_empty() {
            return Ok(());
        }
        let built = StreamServerLayer::setup_layers(params, crs, &missing, max_rows)?;
        for ((layer_id, iw), (server, _mask)) in missing.into_iter().zip(built) {
            guard.insert(layer_id, (server, iw.clone()));
        }
        Ok(())
    }
}

impl StreamWorker for InProcessBonsaiStreamWorker {
    fn worker_key(&self) -> [u8; 32] {
        self.sk.verifying_key().to_bytes()
    }

    fn mldsa44_pin(&self) -> [u8; 32] {
        self.receipt_pq.pk_hash()
    }

    fn stage(&self, session_id: u64, upload: &[KskUpload]) -> Result<(), String> {
        let guard = self.layers.lock().map_err(|_| "worker layer mutex poisoned".to_string())?;
        let mut ordered: Vec<(u64, &StreamServerLayer, &IntWeight)> = guard
            .iter()
            .map(|(&id, (srv, iw))| (id, srv, iw))
            .collect();
        ordered.sort_by_key(|(id, _, _)| *id);
        let prestaged = if ordered.is_empty() {
            HashMap::new()
        } else {
            let refs: Vec<(&StreamServerLayer, &IntWeight)> =
                ordered.iter().map(|(_, srv, iw)| (*srv, *iw)).collect();
            let masks = StreamServerLayer::prestage_masks(&refs, upload)
                .map_err(|e| format!("prestage_masks: {e:?}"))?;
            ordered
                .into_iter()
                .zip(masks)
                .map(|((id, _, _), pre)| (id, pre))
                .collect()
        };
        drop(guard);
        let mut st = self.staged.lock().map_err(|_| "worker staged mutex poisoned".to_string())?;
        st.insert(
            session_id,
            InProcessStagedSession {
                upload: upload.to_vec(),
                prestaged,
            },
        );
        Ok(())
    }

    fn query(
        &self,
        session_id: u64,
        query: &StreamQuery,
        auth: &SignedStreamQueryAuth,
    ) -> Result<WorkerReply, String> {
        if !auth.verify() {
            return Err("invalid client QAUTH signature".into());
        }
        let layers = self.layers.lock().map_err(|_| "worker layer mutex poisoned".to_string())?;
        let (server, iw) = layers
            .get(&query.layer)
            .ok_or_else(|| format!("unknown layer {}", query.layer))?;
        let weight_name = iw.name.clone();

        #[cfg(test)]
        let active_fault = {
            let mut qc = self.query_count.lock().unwrap();
            *qc += 1;
            let qidx = *qc;
            self.fault
                .lock()
                .unwrap()
                .as_ref()
                .filter(|f| f.matches(&weight_name, qidx))
                .map(|f| f.mode.clone())
        };
        #[cfg(not(test))]
        let _ = &weight_name;

        #[cfg(test)]
        if let Some(InProcessPoolFaultMode::Straggle(d)) = active_fault {
            drop(layers);
            std::thread::sleep(d);
            return self.query_after_sleep(session_id, query, auth);
        }

        let staged = self.staged.lock().map_err(|_| "worker staged mutex poisoned".to_string())?;
        let sess = staged
            .get(&session_id)
            .ok_or_else(|| format!("unknown session {session_id}"))?;
        let (mut resp, scan) = match sess.prestaged.get(&query.layer) {
            Some(pre) => server
                .apply_prestaged_scan(iw, query, pre)
                .ok_or_else(|| "apply_prestaged_scan refused query".to_string())?,
            None => {
                let (r, rec, _) = server
                    .respond(iw, query, &sess.upload)
                    .ok_or_else(|| "StreamServerLayer::respond refused query".to_string())?;
                (r, rec)
            }
        };
        #[allow(unused_mut)]
        let mut y_vals = scan.y().to_vec();

        #[cfg(test)]
        if let Some(ref mode) = active_fault {
            use dreggference_wire::col_dispute::dispute58::addq58;
            match *mode {
                InProcessPoolFaultMode::CorruptY { row, col, delta } => {
                    let r = row % resp.rows;
                    let c = col % resp.n_cols;
                    let idx = r * resp.n_cols + c;
                    resp.b_star[idx] = addq58(resp.b_star[idx], delta % Q_STREAM);
                    y_vals[idx] = addq58(y_vals[idx], delta % Q_STREAM);
                }
                InProcessPoolFaultMode::CorruptBStarPacking { row, col, delta } => {
                    let r = row % resp.rows;
                    let c = col % resp.n_cols;
                    let idx = r * resp.n_cols + c;
                    resp.b_star[idx] = addq58(resp.b_star[idx], delta % Q_STREAM);
                }
                InProcessPoolFaultMode::ForgedReceipt | InProcessPoolFaultMode::Straggle(_) => {}
            }
        }

        let (receipt, defense) = produce_signed_stream_receipt(
            auth.channel,
            self.model_id,
            query.layer as u32,
            auth.seq,
            auth.min_slot,
            auth.fee,
            query,
            &sess.upload,
            &resp,
            &y_vals,
            &self.sk,
            &self.receipt_pq,
        )?;
        resp.y_root = receipt.receipt.y_root;

        #[cfg(test)]
        if let Some(InProcessPoolFaultMode::ForgedReceipt) = active_fault {
            use dreggference_wire::col_dispute::dispute58::addq58;
            if !resp.b_star.is_empty() {
                resp.b_star[0] = addq58(resp.b_star[0], 1);
            }
        }

        drop(staged);
        drop(layers);
        self.defenses
            .lock()
            .map_err(|_| "worker defenses mutex poisoned".to_string())?
            .entry(receipt.digest())
            .or_insert(defense);
        Ok(WorkerReply { resp, receipt })
    }

    fn drop_session(&self, session_id: u64) {
        if let Ok(mut st) = self.staged.lock() {
            st.remove(&session_id);
        }
    }
}

#[cfg(test)]
impl InProcessBonsaiStreamWorker {
    fn query_after_sleep(
        &self,
        session_id: u64,
        query: &StreamQuery,
        auth: &SignedStreamQueryAuth,
    ) -> Result<WorkerReply, String> {
        let layers = self.layers.lock().map_err(|_| "worker layer mutex poisoned".to_string())?;
        let (server, iw) = layers
            .get(&query.layer)
            .ok_or_else(|| format!("unknown layer {}", query.layer))?;
        let staged = self.staged.lock().map_err(|_| "worker staged mutex poisoned".to_string())?;
        let sess = staged
            .get(&session_id)
            .ok_or_else(|| format!("unknown session {session_id}"))?;
        let (mut resp, scan) = match sess.prestaged.get(&query.layer) {
            Some(pre) => server
                .apply_prestaged_scan(iw, query, pre)
                .ok_or_else(|| "apply_prestaged_scan refused query".to_string())?,
            None => {
                let (r, rec, _) = server
                    .respond(iw, query, &sess.upload)
                    .ok_or_else(|| "StreamServerLayer::respond refused query".to_string())?;
                (r, rec)
            }
        };
        let (receipt, defense) = produce_signed_stream_receipt(
            auth.channel,
            self.model_id,
            query.layer as u32,
            auth.seq,
            auth.min_slot,
            auth.fee,
            query,
            &sess.upload,
            &resp,
            scan.y(),
            &self.sk,
            &self.receipt_pq,
        )?;
        resp.y_root = receipt.receipt.y_root;
        drop(staged);
        drop(layers);
        self.defenses
            .lock()
            .map_err(|_| "worker defenses mutex poisoned".to_string())?
            .entry(receipt.digest())
            .or_insert(defense);
        Ok(WorkerReply { resp, receipt })
    }
}

struct BonsaiSketchSupplyState {
    preloaded: BTreeMap<u64, Vec<DirectStreamSketch>>,
    weights: BTreeMap<u64, Arc<IntWeight>>,
    on_demand: bool,
}

/// [`SketchSupply`] serving preloaded sketches first and (when enabled) minting fresh independent
/// replacement sketches from shared public `Arc<IntWeight>`s via OS entropy whenever a prior
/// sketch retires.
pub struct BonsaiSketchSupply {
    state: Arc<Mutex<BonsaiSketchSupplyState>>,
}

impl SketchSupply for BonsaiSketchSupply {
    fn fresh_sketch(&mut self, lp: &StreamLayerParams) -> Result<DirectStreamSketch, String> {
        let mut st = self
            .state
            .lock()
            .map_err(|_| "BonsaiSketchSupply mutex poisoned".to_string())?;
        if let Some(sk) = st.preloaded.get_mut(&lp.layer).and_then(Vec::pop) {
            return Ok(sk);
        }
        if !st.on_demand {
            return Err(format!("sketch stock for layer {} is exhausted", lp.layer));
        }
        let iw = st
            .weights
            .get(&lp.layer)
            .map(Arc::clone)
            .ok_or_else(|| format!("no registered public weight for layer {}", lp.layer))?;
        drop(st);
        DirectStreamSketch::build(lp, &iw, &SeedSource::OsEntropy)
            .map_err(|e| format!("DirectStreamSketch::build(layer={}): {e:?}", lp.layer))
    }
}

struct PreparedPoolBonsaiLayer {
    layer_id: u64,
    public: StreamLayerParams,
    col_scale: Vec<f32>,
}

/// First-class [`BonsaiProjectionBackend`] driven by [`GrieflessStreamWorkerPool`].
///
/// Combines batched `StreamServerLayer::setup_layers` / `prestage_masks` with
/// griefless primary + standby failover:
/// - Warm spare sessions are prestaged across live workers in [`BonsaiProjectionBackend::begin_step`];
/// - A primary fault (Case B `Y` fraud, Case A `b*` packing fraud, forged receipt, or deadline
///   timeout) transparently fails over to the next live standby under a fresh `StreamSession` +
///   `QAUTH` with **0 user-visible aborts** and `rejected_sk_reads == 0`;
/// - Suspended primaries are judged between tokens via [`Self::judge`] (invoked automatically at
///   the start of each subsequent step and callable explicitly after generation), populating
///   [`PendingSlashOutbox`] with court-admissible [`crate::stream_failover::SlashEvidence`] /
///   [`crate::stream_failover::Dispute58Bundle`] against any cheating worker.
pub struct GrieflessBonsaiBackend<
    W: BonsaiStreamWorker<S> + ?Sized + 'static = dyn BonsaiStreamWorker<L1Ed25519Auth>,
    S: StreamAuthScheme = L1Ed25519Auth,
> {
    pub cfg: BonsaiRunConfig,
    pool: GrieflessStreamWorkerPool<S>,
    workers: Vec<Arc<W>>,
    sketch_state: Arc<Mutex<BonsaiSketchSupplyState>>,
    layers: HashMap<String, PreparedPoolBonsaiLayer>,
    layer_names: HashMap<u64, String>,
    commitments: HashMap<String, Arc<StreamModelCommitments>>,
    next_layer_id: u64,
    active_step: Option<(usize, usize)>,
    current_slot: u64,
    stats: BonsaiProjStats,
    row_bucket: RowBucket,
}

impl<W: BonsaiStreamWorker<S> + ?Sized + 'static, S: StreamAuthScheme> GrieflessBonsaiBackend<W, S> {
    /// Construct a griefless multi-worker Bonsai backend from an ordered worker roster
    /// (`workers[0]` is primary, `workers[1..]` are standbys).
    pub fn new<K: ClientSigningKey<Scheme = S>>(
        cfg: BonsaiRunConfig,
        failover_cfg: FailoverConfig,
        client_sk: K,
        workers: Vec<Arc<W>>,
        current_slot: u64,
    ) -> Result<Self, InferenceError> {
        cfg.validate()?;
        if workers.is_empty() {
            return Err(engine_err("GrieflessBonsaiBackend requires at least 1 worker"));
        }
        if failover_cfg.params != cfg.stream_params() {
            return Err(engine_err(
                "GrieflessBonsaiBackend: failover_cfg.params disagrees with cfg.stream_params()",
            ));
        }
        if failover_cfg.crs != cfg.crs_seed {
            return Err(engine_err(
                "GrieflessBonsaiBackend: failover_cfg.crs disagrees with cfg.crs_seed",
            ));
        }
        let sketch_state = Arc::new(Mutex::new(BonsaiSketchSupplyState {
            preloaded: BTreeMap::new(),
            weights: BTreeMap::new(),
            on_demand: true,
        }));
        let supply = Box::new(BonsaiSketchSupply {
            state: Arc::clone(&sketch_state),
        });
        let dyn_workers: Vec<Arc<dyn StreamWorker<S>>> = workers
            .iter()
            .map(|w| {
                Arc::new(StreamWorkerArcAdapter(
                    Arc::clone(w),
                    std::marker::PhantomData,
                )) as Arc<dyn StreamWorker<S>>
            })
            .collect();
        let pool = GrieflessStreamWorkerPool::new(
            failover_cfg,
            client_sk.into_client_sk(),
            dyn_workers,
            supply,
        );
        Ok(Self {
            cfg,
            pool,
            workers,
            sketch_state,
            layers: HashMap::new(),
            layer_names: HashMap::new(),
            commitments: HashMap::new(),
            next_layer_id: 1,
            active_step: None,
            current_slot,
            stats: BonsaiProjStats::default(),
            row_bucket: RowBucket::default(),
        })
    }

    /// Pre-setup all `weights` in one batched `StreamServerLayer::setup_layers` pass, register
    /// every layer across all pool workers, seed initial sketches, and attach lazy `Dispute58`
    /// commitment builders to [`GrieflessStreamWorkerPool`].
    pub fn prepare_all_parallel(&mut self, weights: &[&BonsaiPtq1Weight]) -> Result<(), InferenceError> {
        self.cfg.validate()?;
        let t0 = Instant::now();
        let mut seen = HashSet::new();
        let mut missing: Vec<(u64, &BonsaiPtq1Weight)> = Vec::new();
        for &w in weights {
            if !self.layers.contains_key(&w.name) && seen.insert(w.name.as_str()) {
                let id = self.next_layer_id;
                self.next_layer_id += 1;
                missing.push((id, w));
            }
        }
        if missing.is_empty() {
            return Ok(());
        }
        let params = self.cfg.stream_params();
        let crs = self.cfg.crs_seed;
        let max_rows = self.cfg.max_session_rows;

        let transcoded: Result<Vec<(u64, &BonsaiPtq1Weight, IntWeight)>, InferenceError> = missing
            .into_par_iter()
            .map(|(layer_id, w)| {
                let iw = w.to_col_max_norm7_int_weight()?;
                Ok((layer_id, w, iw))
            })
            .collect();
        let transcoded = transcoded?;

        let setup_refs: Vec<(u64, &IntWeight)> = transcoded
            .iter()
            .map(|(layer_id, _, iw)| (*layer_id, iw))
            .collect();
        let setup_out = StreamServerLayer::setup_layers(&params, &crs, &setup_refs, max_rows)?;

        let reg_refs: Vec<(u64, &StreamLayerParams, &IntWeight)> = transcoded
            .iter()
            .zip(setup_out.iter())
            .map(|((layer_id, _, iw), (server, _))| (*layer_id, &server.public, iw))
            .collect();
        // Register layers across all live (non-quarantined) workers in parallel; quarantine any
        // worker whose registration fails rather than aborting startup as long as >= 1 survives.
        let reg_results: Vec<(usize, Result<(), InferenceError>)> = std::thread::scope(|s| {
            let handles: Vec<_> = self
                .workers
                .iter()
                .enumerate()
                .filter(|(idx, _)| {
                    !matches!(self.pool.worker_status(*idx), Some(WorkerStatus::Quarantined(_)))
                })
                .map(|(idx, worker)| {
                    let reg_refs = &reg_refs;
                    s.spawn(move || (idx, worker.register_layers(&params, &crs, max_rows, reg_refs)))
                })
                .collect();
            handles
                .into_iter()
                .map(|h| {
                    h.join()
                        .unwrap_or_else(|_| (usize::MAX, Err(engine_err("register_layers panicked"))))
                })
                .collect()
        });
        let mut live_ok = 0usize;
        let mut last_reg_err: Option<InferenceError> = None;
        for (idx, res) in reg_results {
            match res {
                Ok(()) => live_ok += 1,
                Err(err) => {
                    if idx < self.workers.len() {
                        self.pool
                            .quarantine_worker(idx, QuarantineReason::StageFailed(err.to_string()));
                    }
                    last_reg_err = Some(err);
                }
            }
        }
        if live_ok == 0 {
            return Err(last_reg_err.unwrap_or_else(|| {
                engine_err("GrieflessBonsaiBackend: no live workers available for register_layers")
            }));
        }

        // Build initial independent sketches in parallel across layers and share one Arc<IntWeight>
        // between sketch replenishment, lazy Dispute58 commitment builders, and `commitments_for`.
        let sketches: Result<Vec<DirectStreamSketch>, InferenceError> = transcoded
            .par_iter()
            .zip(setup_out.par_iter())
            .map(|((_, _, iw), (server, _))| {
                DirectStreamSketch::build(&server.public, iw, &SeedSource::OsEntropy)
                    .map_err(InferenceError::from)
            })
            .collect();
        let sketches = sketches?;

        let mut sk_guard = self
            .sketch_state
            .lock()
            .map_err(|_| engine_err("BonsaiSketchSupply mutex poisoned"))?;
        for (((layer_id, w, iw), (server, mask_public)), initial_sketch) in transcoded
            .into_iter()
            .zip(setup_out)
            .zip(sketches)
        {
            let lp = server.public;
            let col_scale = iw.col_scale.clone();
            let iw_arc = Arc::new(iw);
            sk_guard.preloaded.entry(layer_id).or_default().push(initial_sketch);
            sk_guard.weights.insert(layer_id, Arc::clone(&iw_arc));

            let raw_blocks = w.raw_blocks.clone();
            let (dim_k, dim_n) = (w.k, w.n);
            let iw_for_commit = Arc::clone(&iw_arc);
            self.pool.add_layer_lazy(lp, mask_public, move || {
                let commits = StreamModelCommitments::from_bonsai_ptq1(
                    &raw_blocks,
                    dim_k,
                    dim_n,
                    &iw_for_commit,
                    &params,
                    &crs,
                    layer_id,
                )?;
                Ok(Arc::new(commits))
            });

            self.layer_names.insert(layer_id, w.name.clone());
            self.layers.insert(
                w.name.clone(),
                PreparedPoolBonsaiLayer {
                    layer_id,
                    public: lp,
                    col_scale,
                },
            );
        }
        drop(sk_guard);

        self.stats.setup_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    /// Judge all suspended workers against the public `Dispute58` commitments, quarantining
    /// convicted liars and populating [`Self::outbox`].
    pub fn judge(&mut self) -> Result<Vec<JudgementRecord<S>>, InferenceError> {
        self.pool
            .judge()
            .map_err(|e| engine_err(format!("GrieflessStreamWorkerPool::judge: {e}")))
    }

    /// Build (and cache) canonical 2-level `Dispute58` `(W, H'_W)` commitments for `weight`,
    /// ready for [`crate::stream_failover::SlashEvidence::package`] -> `Dispute58Bundle`.
    pub fn commitments_for(
        &mut self,
        weight: &BonsaiPtq1Weight,
    ) -> Result<Arc<StreamModelCommitments>, InferenceError> {
        self.prepare_weight(weight)?;
        if let Some(c) = self.commitments.get(&weight.name) {
            return Ok(Arc::clone(c));
        }
        let layer_id = self.layers.get(&weight.name).expect("prepared").layer_id;
        let cached_iw = self
            .sketch_state
            .lock()
            .ok()
            .and_then(|st| st.weights.get(&layer_id).map(Arc::clone));
        let iw_arc = match cached_iw {
            Some(iw) => iw,
            None => Arc::new(weight.to_col_max_norm7_int_weight()?),
        };
        let params = self.cfg.stream_params();
        let commits = StreamModelCommitments::from_bonsai_ptq1(
            &weight.raw_blocks,
            weight.k,
            weight.n,
            &iw_arc,
            &params,
            &self.cfg.crs_seed,
            layer_id,
        )
        .map_err(engine_err)?;
        let arc = Arc::new(commits);
        self.commitments.insert(weight.name.clone(), Arc::clone(&arc));
        Ok(arc)
    }

    /// Raise the slot every projection observes (an attached [`SlotClock`] keeps moving on its own).
    pub fn set_current_slot(&mut self, slot: u64) {
        self.current_slot = self.current_slot.max(slot);
    }

    /// Read the live slot from `clock` on every attempt (see [`GrieflessStreamWorkerPool::set_slot_clock`]).
    pub fn set_slot_clock(&mut self, clock: SlotClock) {
        self.pool.set_slot_clock(clock);
    }

    /// Pad every projection's row count to `bucket` before encryption.
    pub fn set_row_bucket(&mut self, bucket: RowBucket) {
        self.row_bucket = bucket;
    }

    /// Continue the channel's `QAUTH` sequence from a persisted value (never backward).
    pub fn resume_seq(&mut self, seq: u64) {
        self.pool.resume_seq(seq);
    }

    pub fn next_seq(&self) -> u64 {
        self.pool.next_seq()
    }

    /// Rows to send for `rows` real rows: the bucket, unless that exceeds the session budget.
    fn bucket_rows(&self, rows: usize) -> usize {
        pad_speculative_rows_to_bucket(rows, self.row_bucket, self.cfg.max_session_rows)
    }

    pub fn pool(&self) -> &GrieflessStreamWorkerPool<S> {
        &self.pool
    }

    pub fn pool_mut(&mut self) -> &mut GrieflessStreamWorkerPool<S> {
        &mut self.pool
    }

    pub fn outbox(&self) -> &PendingSlashOutbox<S> {
        self.pool.outbox()
    }

    pub fn outbox_mut(&mut self) -> &mut PendingSlashOutbox<S> {
        self.pool.outbox_mut()
    }

    pub fn failover_stats(&self) -> FailoverStats {
        self.pool.stats()
    }

    pub fn weight_name_for_layer(&self, layer_id: u64) -> Option<&str> {
        self.layer_names.get(&layer_id).map(String::as_str)
    }
}

impl<W: BonsaiStreamWorker<L1Ed25519Auth> + ?Sized + 'static>
    GrieflessBonsaiBackend<W, L1Ed25519Auth>
{
    /// Convert a convicted [`crate::stream_failover::SlashEvidence`] from [`Self::outbox`] into a
    /// [`PendingDispute58Evidence`] bundle for JSON export or full `Dispute58` court adjudication.
    pub fn slash_evidence_to_pending(
        &self,
        ev: &crate::stream_failover::SlashEvidence<L1Ed25519Auth>,
        worker_defense: Option<StreamWorkerDefense>,
    ) -> PendingDispute58Evidence {
        PendingDispute58Evidence {
            weight_name: self
                .weight_name_for_layer(ev.layer)
                .unwrap_or("unknown")
                .to_string(),
            layer_id: ev.layer,
            model_id: ev.receipt.receipt.model_id,
            matrix_idx: ev.receipt.receipt.matrix_idx,
            query_index: ev.auth.seq as usize,
            sk_reads_at_capture: 0,
            reject_reason: Some(StreamReject::Direct),
            auth: ev.auth,
            receipt: ev.receipt,
            query: ev.query.clone(),
            ksk_upload: ev.upload.clone(),
            response: ev.resp.clone(),
            worker_defense,
        }
    }
}

impl<W: BonsaiStreamWorker<WorkerEd448Auth> + ?Sized + 'static>
    GrieflessBonsaiBackend<W, WorkerEd448Auth>
{
    /// Convert a convicted Ed448 [`crate::stream_failover::SlashEvidence<WorkerEd448Auth>`] from
    /// [`Self::outbox`] into a [`PendingWorkerEd448Evidence`] bundle for JSON export or court
    /// adjudication.
    pub fn slash_evidence_to_worker_ed448_pending(
        &self,
        ev: &crate::stream_failover::SlashEvidence<WorkerEd448Auth>,
        worker_defense: Option<StreamWorkerDefense>,
    ) -> PendingWorkerEd448Evidence {
        PendingWorkerEd448Evidence {
            weight_name: self
                .weight_name_for_layer(ev.layer)
                .unwrap_or("unknown")
                .to_string(),
            layer_id: ev.layer,
            model_id: ev.receipt.model_id,
            matrix_idx: ev.receipt.matrix_idx,
            query_index: ev.auth.seq as usize,
            sk_reads_at_capture: 0,
            reject_reason: Some(StreamReject::Direct),
            auth: ev.auth,
            receipt: ev.receipt,
            query: ev.query.clone(),
            ksk_upload: ev.upload.clone(),
            response: ev.resp.clone(),
            worker_defense,
        }
    }
}

impl<W: BonsaiStreamWorker<S> + ?Sized + 'static, S: StreamAuthScheme> BonsaiProjectionBackend
    for GrieflessBonsaiBackend<W, S>
{
    fn prepare_weight(&mut self, weight: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        if self.layers.contains_key(&weight.name) {
            return Ok(());
        }
        self.prepare_all_parallel(&[weight])
    }

    fn begin_step(&mut self, rows: usize) -> Result<(), InferenceError> {
        self.cfg.validate()?;
        let rows = self.bucket_rows(rows);
        if self.pool.pending_judgements() > 0 {
            if let Err(e) = self.judge() {
                // A failed honest recomputation keeps its worker suspended; it must not prevent
                // later judgements or every subsequent generation step from making progress.
                eprintln!("[bonsai] judgement remains unresolved: {e}");
            }
        }
        if self.layers.is_empty() {
            return Ok(());
        }
        let t0 = Instant::now();
        let q_max = (1i32 << (self.cfg.act_bits - 1)) - 1;
        let mut n_limbs = 1usize;
        for layer in self.layers.values() {
            n_limbs = n_limbs.max(worst_case_limbs_for_layer(&layer.public, q_max)?);
        }
        let sess_rows = rows
            .checked_mul(n_limbs)
            .ok_or_else(|| InferenceError::InvalidMatrixDims("session rows overflow".into()))?;
        if sess_rows > self.cfg.max_session_rows {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "session rows {sess_rows} ({rows} x {n_limbs} limbs) exceeds max_session_rows {}",
                self.cfg.max_session_rows
            )));
        }
        self.pool.set_rows(sess_rows);
        self.pool
            .prepare()
            .map_err(|e| engine_err(format!("GrieflessStreamWorkerPool::prepare: {e}")))?;
        self.active_step = Some((rows, n_limbs));
        self.stats.prestage_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(())
    }

    fn project_rotated(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        // Send a bucketed row count (padding repeats the last row; its outputs are dropped), so
        // workers do not see how many speculative drafts each round accepted.
        let padded = self.bucket_rows(rows);
        if padded != rows && x_rot.len() == rows * weight.k {
            let x_pad = pad_rows_repeat_last(x_rot, rows, weight.k, padded);
            let mut out = self.project_rotated(weight, &x_pad, padded)?;
            out.truncate(rows * weight.n);
            return Ok(out);
        }
        self.prepare_weight(weight)?;
        let t0 = Instant::now();
        let qa = quantize_activations_absmax(x_rot, rows, weight.k, self.cfg.act_bits)?;

        let (layer_id, lp) = {
            let l = self.layers.get(&weight.name).expect("prepared");
            (l.layer_id, l.public)
        };
        let fixed_limbs = self
            .active_step
            .filter(|&(step_rows, _)| step_rows == rows)
            .map(|(_, n_limbs)| n_limbs);
        let (limbs, n_limbs, base, _lmax) = choose_balanced_radix_limbs(&lp, &qa, fixed_limbs)?;
        let sess_rows = rows
            .checked_mul(n_limbs)
            .ok_or_else(|| InferenceError::InvalidMatrixDims("session rows overflow".into()))?;
        if sess_rows > self.cfg.max_session_rows || sess_rows > lp.max_rows {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "pool session rows {sess_rows} ({rows} x {n_limbs} limbs) exceeds max_session_rows {} / layer max_rows {}",
                self.cfg.max_session_rows, lp.max_rows
            )));
        }
        if self.pool.config().rows != sess_rows {
            self.pool.set_rows(sess_rows);
        }

        let before_stats = self.pool.stats();
        let proj = self
            .pool
            .project(layer_id, &limbs, self.current_slot)
            .map_err(|e| engine_err(format!("GrieflessStreamWorkerPool::project: {e}")))?;
        let after_stats = self.pool.stats();

        let y_int = recombine_balanced_radix_i128(&proj.output, rows, weight.n, n_limbs, base);
        let col_scale = &self.layers.get(&weight.name).expect("prepared").col_scale;
        let mut out = vec![0f32; rows * weight.n];
        for r in 0..rows {
            let asc = f64::from(qa.act_scales[r]);
            for col in 0..weight.n {
                out[r * weight.n + col] =
                    (y_int[r * weight.n + col] as f64 * asc * f64::from(col_scale[col])) as f32;
            }
        }

        let failed_attempts = proj
            .attempts
            .iter()
            .filter(|a| !matches!(a.outcome, AttemptOutcome::Served | AttemptOutcome::HedgeLost))
            .count();
        self.stats.projections += 1;
        self.stats.stream_queries += proj.attempts.len();
        self.stats.total_limbs += n_limbs;
        self.stats.query_bytes += after_stats
            .query_bytes
            .saturating_sub(before_stats.query_bytes) as usize;
        self.stats.rejected_queries += failed_attempts;
        self.stats.sk_reads += after_stats.sk_reads.saturating_sub(before_stats.sk_reads);
        self.stats.rejected_sk_reads += after_stats
            .rejected_sk_reads
            .saturating_sub(before_stats.rejected_sk_reads);
        self.stats.verified_receipts += 1;
        self.stats.verified_stream_receipts += 1;
        self.stats.infer_ms += t0.elapsed().as_secs_f64() * 1e3;
        Ok(out)
    }

    fn stats(&self) -> BonsaiProjStats {
        self.stats
    }
}

// -----------------------------------------------------------------------------------------------
// Pluggable 3PC `bonsai-model` `StreamReinsPIReExecutor` Bridge
// -----------------------------------------------------------------------------------------------

/// Bridges `dreggference-node`'s confidential `StreamReinsPIRe` engine into `bonsai-model`'s
/// 3PC `StreamReinsPIReBackend<E>` (`ProjectionBackend<ZmExt2>`).
///
/// Uses **per-column normalized `ColMaxNorm7`** (`m_{g,j} in [-127, 127]` inside a single
/// `IntWeight` plane, preserving full 7-bit intra-column precision across realistic small scales
/// `0.003..0.05` and arbitrary cross-column dynamic range) and applies the public fixed-point
/// `col_scale[j]` locally on the imported `ZmExt2` share (`post_col_scales`, 0 extra rounds).
pub struct Node3pcStreamReinsPireExecutor {
    pub modulus: u64,
    pub params: StreamParams,
    pub crs_seed: Digest,
    pub act_shift: u32,
    pub export_vb: u32,
    /// Target extra fractional bits for public per-column fixed-point multipliers `col_scale_fp[j]`
    /// (default `12`, capped publicly to fit `ZmExt2`'s 58-bit headroom).
    pub col_scale_frac: u32,
    pub queries_run: usize,
    pub sk_reads: u64,
    /// Layers set up so far (`StreamServerLayer::setup` + `DirectStreamSketch::build` runs).
    pub layer_setups: usize,
    /// Prepared layers keyed by projection: a `ProjDescriptor` names one projection of the model this
    /// executor serves, so every token after the first reuses its layer setup and sketch.
    prepared: HashMap<(usize, bonsai_model::ProjKind), Prepared3pcLayer>,
    next_layer_id: u64,
}

/// One projection's `ColMaxNorm7` weight, server layer, sketch and public balanced-radix plan.
struct Prepared3pcLayer {
    k: usize,
    n: usize,
    f_col: u32,
    int_weight: IntWeight,
    col_scale_fp: Vec<i128>,
    server: StreamServerLayer,
    mask_public: StreamMaskPublic,
    sketch: DirectStreamSketch,
    limb_max: i64,
    base: i64,
    n_limbs: usize,
}

impl Node3pcStreamReinsPireExecutor {
    pub fn new(params: StreamParams) -> Self {
        Self {
            modulus: M31,
            params,
            crs_seed: STREAM_CRS,
            act_shift: 9,
            export_vb: 20,
            col_scale_frac: 12,
            queries_run: 0,
            sk_reads: 0,
            layer_setups: 0,
            prepared: HashMap::new(),
            next_layer_id: 1,
        }
    }

    #[inline]
    fn effective_col_scale_frac(&self, desc: ProjDescriptor) -> u32 {
        let headroom = 57u32.saturating_sub(desc.out_vb.saturating_sub(self.act_shift));
        self.col_scale_frac.min(headroom)
    }

    /// The prepared layer for `desc`, set up on first use (or again when `proj`'s shape, the column-scale
    /// precision, or the needed session rows outgrow the cached one).
    fn prepared_layer(&mut self, desc: ProjDescriptor, proj: &ProjR, t: usize) -> &Prepared3pcLayer {
        let f_col = self.effective_col_scale_frac(desc);
        let max_rows = (t * 32).max(32);
        let key = (desc.layer, desc.kind);
        let fresh = self.prepared.get(&key).is_some_and(|p| {
            p.k == proj.k && p.n == proj.n && p.f_col == f_col && t * p.n_limbs <= p.server.public.max_rows
        });
        if !fresh {
            let (iw, col_scale_fp) =
                proj_r_to_col_max_norm7(proj, f_col, &format!("l{}_{:?}", desc.layer, desc.kind));
            let layer_id = self.next_layer_id;
            self.next_layer_id += 1;
            let (mut server, mut mask_public) =
                StreamServerLayer::setup(&self.params, &self.crs_seed, layer_id, &iw, max_rows)
                    .expect("Node3pcStreamReinsPireExecutor: StreamServerLayer::setup");
            // Strictly public worst-case limb count from (lp, modulus / 2): never depends on the secret share.
            let (mut limb_max, mut base, mut n_limbs) =
                public_mod_q_limb_plan(&server.public, self.modulus / 2);
            let needed_rows = t.checked_mul(n_limbs).expect("3PC session rows overflow");
            if needed_rows > server.public.max_rows {
                let (s2, m2) = StreamServerLayer::setup(
                    &self.params,
                    &self.crs_seed,
                    layer_id,
                    &iw,
                    needed_rows.max(32),
                )
                .expect("Node3pcStreamReinsPireExecutor: StreamServerLayer::setup (resized)");
                let plan2 = public_mod_q_limb_plan(&s2.public, self.modulus / 2);
                server = s2;
                mask_public = m2;
                limb_max = plan2.0;
                base = plan2.1;
                n_limbs = plan2.2;
            }
            let sketch = DirectStreamSketch::build(&server.public, &iw, &SeedSource::OsEntropy)
                .expect("Node3pcStreamReinsPireExecutor: DirectStreamSketch::build");
            self.layer_setups += 1;
            self.prepared.insert(
                key,
                Prepared3pcLayer {
                    k: proj.k,
                    n: proj.n,
                    f_col,
                    int_weight: iw,
                    col_scale_fp,
                    server,
                    mask_public,
                    sketch,
                    limb_max,
                    base,
                    n_limbs,
                },
            );
        }
        &self.prepared[&key]
    }
}

/// Balanced-radix `(limb_max, base, n_limbs)` covering every `|x| <= max_abs_x` inside `lp`'s window.
fn public_mod_q_limb_plan(lp: &StreamLayerParams, max_abs_x: u64) -> (i64, i64, usize) {
    let window = u128::try_from(lp.msg_abs_max).unwrap_or(0);
    let k_u = lp.k as u128;
    let l1_u = u128::from(lp.col_l1_max);
    let l2_u = u128::from(lp.col_l2sq_max);
    let w2 = window.saturating_mul(window);
    let lmax = (1..=127i8)
        .rev()
        .find(|&cand| {
            let c = cand as u128;
            c.saturating_mul(l1_u) <= window || k_u.saturating_mul(c * c).saturating_mul(l2_u) <= w2
        })
        .expect("balanced-radix public limb bound fits StreamReinsPIRe");
    let lm = i64::from(lmax);
    let base = 2 * lm + 1;
    let mut n_limbs = 1usize;
    let mut cap = lm as u64;
    while cap < max_abs_x {
        n_limbs += 1;
        cap = cap.saturating_mul(base as u64).saturating_add(lm as u64);
    }
    (lm, base, n_limbs)
}

/// Normalize a `bonsai-model` `ProjR` (`proj.q` at `2^FQ`) per output column into a single
/// `ColMaxNorm7` `IntWeight` (`m_{g,j} in [-127, 127]`, `wmax <= 127`) and exact public fixed-point
/// per-column multipliers `col_scale_fp[j] = round(q_max_j * 2^{f_col} / 127)` (`2^(FQ + f_col)`).
fn proj_r_to_col_max_norm7(
    proj: &ProjR,
    f_col: u32,
    tag: &str,
) -> (IntWeight, Vec<i128>) {
    let (n, k) = (proj.n, proj.k);
    let ng = k / GROUP;
    let f_col_scale = (1u64 << f_col) as f64;
    let inv_2_fq = 1.0 / ((1u64 << bonsai_model::layer::FQ) as f64);

    // Pass 1 (parallel over output columns `row`, sequential over `proj.codes`): compute per-column
    // scales, group multipliers `m_table[row * ng + g]`, and exact L1/L2/max/RMS norms with zero
    // full `n * k` scratch allocation.
    let mut m_table = vec![0i8; n * ng];
    let mut col_scale_fp = vec![0i128; n];
    let mut col_scale_f32 = vec![0f32; n];
    let row_stats: Vec<(u64, u64, u32, f64, usize)> = m_table
        .par_chunks_exact_mut(ng)
        .zip(col_scale_fp.par_iter_mut())
        .zip(col_scale_f32.par_iter_mut())
        .enumerate()
        .map(|(row, ((m_row, cs_fp_out), cs_f32_out))| {
            let q_row = &proj.q[row * ng..(row + 1) * ng];
            let mut q_max: i128 = 0;
            for &qv in q_row {
                q_max = q_max.max(qv.abs());
            }
            if q_max == 0 {
                return (0u64, 0u64, 0u32, 0f64, 0usize);
            }
            let q_max_f = q_max as f64;
            let cs_fp = ((q_max_f * f_col_scale) / 127.0).round() as i128;
            *cs_fp_out = cs_fp;
            *cs_f32_out = ((q_max_f * inv_2_fq) / 127.0) as f32;

            let mut l2 = 0u64;
            let mut l1 = 0u64;
            let mut r_wmax = 0u32;
            let mut r_rel_sq = 0f64;
            let mut r_nz = 0usize;
            for g in 0..ng {
                let qraw = q_row[g];
                let m = ((qraw as f64 * 127.0) / q_max_f).round().clamp(-127.0, 127.0) as i8;
                m_row[g] = m;
                if qraw != 0 {
                    let approx = (f64::from(m) * (cs_fp as f64)) / f_col_scale;
                    let rel = (approx - qraw as f64).abs() / (qraw.abs() as f64);
                    r_rel_sq += rel * rel;
                    r_nz += 1;
                }
                if m == 0 {
                    continue;
                }
                let k0 = g * GROUP;
                match &proj.codes {
                    Codes::I8(c) => {
                        let slice = &c[row * k + k0..row * k + k0 + GROUP];
                        for &t in slice {
                            let val = t.wrapping_mul(m);
                            let a = val.unsigned_abs() as u64;
                            l2 = l2.wrapping_add(a.wrapping_mul(a));
                            l1 = l1.wrapping_add(a);
                            r_wmax = r_wmax.max(a as u32);
                        }
                    }
                    Codes::Packed(words) => {
                        let wpr = k / 16;
                        let g_words = &words[row * wpr + k0 / 16..row * wpr + (k0 + GROUP) / 16];
                        for &word in g_words {
                            for s in 0..16 {
                                let t = (((word >> (2 * s)) & 3) as i8).wrapping_sub(1);
                                let val = t.wrapping_mul(m);
                                let a = val.unsigned_abs() as u64;
                                l2 = l2.wrapping_add(a.wrapping_mul(a));
                                l1 = l1.wrapping_add(a);
                                r_wmax = r_wmax.max(a as u32);
                            }
                        }
                    }
                }
            }
            (l2, l1, r_wmax, r_rel_sq, r_nz)
        })
        .collect();

    let mut col_l2sq_max = 0u64;
    let mut col_l1_max = 0u64;
    let mut wmax = 0u32;
    let mut sum_rel_sq = 0f64;
    let mut nonzero_groups = 0usize;
    for (l2, l1, rw, rsq, rnz) in row_stats {
        col_l2sq_max = col_l2sq_max.max(l2);
        col_l1_max = col_l1_max.max(l1);
        wmax = wmax.max(rw);
        sum_rel_sq += rsq;
        nonzero_groups += rnz;
    }

    // Pass 2 (parallel across input groups `g`, L1-tiled 64 columns at a time into row-major `w[kk*n + row]`):
    // avoids stride-`n` L1/TLB thrashing while producing the exact same `w`.
    let mut w = vec![0i8; k * n];
    const COL_TILE: usize = 64;
    w.par_chunks_exact_mut(GROUP * n)
        .enumerate()
        .for_each(|(g, w_blk)| {
            let k0 = g * GROUP;
            let mut tile = [0i8; COL_TILE * GROUP];
            let mut row0 = 0usize;
            while row0 < n {
                let cols = (n - row0).min(COL_TILE);
                for c in 0..cols {
                    let row = row0 + c;
                    let m = m_table[row * ng + g];
                    let dst = &mut tile[c * GROUP..(c + 1) * GROUP];
                    if m == 0 {
                        dst.fill(0);
                        continue;
                    }
                    match &proj.codes {
                        Codes::I8(codes) => {
                            let src = &codes[row * k + k0..row * k + k0 + GROUP];
                            for j in 0..GROUP {
                                dst[j] = src[j].wrapping_mul(m);
                            }
                        }
                        Codes::Packed(words) => {
                            let wpr = k / 16;
                            let g_words =
                                &words[row * wpr + k0 / 16..row * wpr + (k0 + GROUP) / 16];
                            for (wi, &word) in g_words.iter().enumerate() {
                                for s in 0..16 {
                                    let t = (((word >> (2 * s)) & 3) as i8).wrapping_sub(1);
                                    dst[wi * 16 + s] = t.wrapping_mul(m);
                                }
                            }
                        }
                    }
                }
                for j in 0..GROUP {
                    let out_row = &mut w_blk[j * n + row0..j * n + row0 + cols];
                    for c in 0..cols {
                        out_row[c] = tile[c * GROUP + j];
                    }
                }
                row0 += cols;
            }
        });

    let rms_err = (sum_rel_sq / (nonzero_groups.max(1) as f64)).sqrt();
    let iw = IntWeight {
        name: format!("{tag}_cmn7"),
        k,
        n,
        w,
        col_scale: col_scale_f32,
        lq: 7,
        col_l2sq_max,
        wmax,
        col_l1_max,
        scale_rel_err_rms: rms_err,
    };
    (iw, col_scale_fp)
}

impl StreamReinsPIReExecutor for Node3pcStreamReinsPireExecutor {
    fn modulus(&self) -> u64 {
        self.modulus
    }

    fn quant_params(&self, _desc: ProjDescriptor) -> (u32, u32, u32) {
        // scale_shift = 0: full 7-bit per-column ColMaxNorm7 inside the ring, with exact public
        // col_scale_fp[j] applied via `post_col_scales` on the imported ZmExt2 share.
        (self.act_shift, 0, self.export_vb)
    }

    fn post_col_scales(&self, desc: ProjDescriptor, proj: &ProjR) -> Option<(Vec<i128>, u32)> {
        let f_col = self.effective_col_scale_frac(desc);
        if let Some(p) = self.prepared.get(&(desc.layer, desc.kind)) {
            if p.k == proj.k && p.n == proj.n && p.f_col == f_col {
                return Some((p.col_scale_fp.clone(), f_col));
            }
        }
        let ng = proj.k / GROUP;
        let f_col_scale = (1u64 << f_col) as f64;
        let mut scales = vec![0i128; proj.n];
        for (row, dst) in scales.iter_mut().enumerate() {
            let mut q_max: i128 = 0;
            for g in 0..ng {
                q_max = q_max.max(proj.q[row * ng + g].abs());
            }
            if q_max != 0 {
                *dst = ((q_max as f64 * f_col_scale) / 127.0).round() as i128;
            }
        }
        Some((scales, f_col))
    }

    fn matvec_mod_q(
        &mut self,
        desc: ProjDescriptor,
        proj: &ProjR,
        x_q: &[u64],
        t: usize,
    ) -> Vec<u64> {
        let (k, n) = (proj.k, proj.n);
        let qi = self.modulus as i128;
        let (modulus, params, crs_seed) = (self.modulus, self.params, self.crs_seed);
        let half_q = (modulus / 2) as i64;
        let x_centered: Vec<i64> = x_q
            .iter()
            .map(|&v| if v as i64 > half_q { v as i64 - modulus as i64 } else { v as i64 })
            .collect();

        let prep = self.prepared_layer(desc, proj, t);
        let (server, mask_public, sketch, iw) = (&prep.server, &prep.mask_public, &prep.sketch, &prep.int_weight);
        let lp = &server.public;
        let (lm, base, n_limbs) = (prep.limb_max, prep.base, prep.n_limbs);
        assert!(
            t * n_limbs <= lp.max_rows,
            "3PC StreamReinsPIRe session rows {} exceed max_rows {}",
            t * n_limbs,
            lp.max_rows
        );
        let mut limbs = vec![0i8; n_limbs * t * k];
        for r in 0..t {
            for j in 0..k {
                let mut v = x_centered[r * k + j];
                for p in 0..n_limbs {
                    let rem = v.rem_euclid(base);
                    let d = if rem > lm { rem - base } else { rem };
                    limbs[(p * t + r) * k + j] = d as i8;
                    v = (v - d) / base;
                }
                debug_assert_eq!(v, 0);
            }
        }
        lp.check_window(&limbs).expect("public balanced-radix bound satisfies check_window");
        let session = StreamSession::new(&params, &crs_seed, t * n_limbs, &SeedSource::OsEntropy)
            .expect("StreamSession::new");
        let (query, pending) = session.encrypt(lp, &limbs).expect("StreamSession::encrypt");
        let (resp, _rec, _mask) = server
            .respond(iw, &query, session.upload())
            .expect("StreamServerLayer::respond");
        let y_limbs = session
            .verify_and_decrypt(pending, lp, &resp, mask_public, sketch)
            .expect("DirectStreamSketch + verify_and_decrypt");
        self.queries_run += 1;
        self.sk_reads += session.sk_reads();

        let y_int = recombine_balanced_radix_i128(&y_limbs, t, n, n_limbs, base);
        y_int.into_iter().map(|v| v.rem_euclid(qi) as u64).collect()
    }
}

// -----------------------------------------------------------------------------------------------
// End-to-End Forward, Multi-Token Generation, and `blk.64` MTP Drafting
// -----------------------------------------------------------------------------------------------

/// Execute one projection through `backend`, applying forward Hadamard rotation if `weight.rotated`.
fn run_projection<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    weight: &BonsaiPtq1Weight,
    x: &[f32],
    rows: usize,
) -> Result<Vec<f32>, InferenceError> {
    if weight.rotated {
        let xr = model.rotate_forward(x, rows, weight.k);
        backend.project_rotated(weight, &xr, rows)
    } else {
        backend.project_rotated(weight, x, rows)
    }
}

/// Execute a fused same-input projection group as ONE backend projection and split its columns back
/// into the `P` parts' outputs.
fn run_fused_projection<B: BonsaiProjectionBackend, const P: usize>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    fused: &BonsaiFusedProj,
    x: &[f32],
    rows: usize,
) -> Result<[Vec<f32>; P], InferenceError> {
    let y = run_projection(model, backend, &fused.weight, x, rows)?;
    fused.split_rows(&y, rows)
}

/// The gated GDN readout in the head order `ssm_out` is stored in, delegating to canonical
/// [`bonsai_model::model::reorder_gdn_v_for_ssm_out`] (with zero-copy move when ungrouped).
fn gdn_out_activation(
    model: &BonsaiGgufModel,
    gated: Vec<f32>,
    rows: usize,
    key_heads: usize,
    value_heads: usize,
    head_dim: usize,
) -> Vec<f32> {
    if !model.hadamard.gdn_v_grouped || value_heads / key_heads.max(1) <= 1 {
        return gated;
    }
    bonsai_model::model::reorder_gdn_v_for_ssm_out(&gated, rows, key_heads, value_heads, head_dim, true)
}

/// Evaluate an unrotated F32 linear layer `x * W^T` where `W` is row-major `[out_dim, in_dim]`.
fn f32_linear_rows(
    x: &[f32],
    w: &[f32],
    rows: usize,
    in_dim: usize,
    out_dim: usize,
) -> Result<Vec<f32>, InferenceError> {
    if x.len() != rows * in_dim || w.len() != out_dim * in_dim {
        return Err(engine_err(format!(
            "f32_linear_rows shape mismatch: x={} w={} expected rows={rows} in={in_dim} out={out_dim}",
            x.len(),
            w.len()
        )));
    }
    let mut out = vec![0f32; rows * out_dim];
    for r in 0..rows {
        let xr = &x[r * in_dim..(r + 1) * in_dim];
        for o in 0..out_dim {
            let wr = &w[o * in_dim..(o + 1) * in_dim];
            let mut acc = 0f64;
            for i in 0..in_dim {
                acc += f64::from(xr[i]) * f64::from(wr[i]);
            }
            out[r * out_dim + o] = acc as f32;
        }
    }
    Ok(out)
}

/// Run one full-GQA attention mixer (`SoftmaxGqa` or `Algebraic3` `BpMaxP4`) + KV cache update
/// (shared by trunk attention layers and `blk.64` MTP).
#[allow(clippy::too_many_arguments)]
fn run_full_attention_mixer_mode<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    attn: &BonsaiAttnWeights,
    mixer_mode: MixerMode,
    kv: &mut BonsaiAttnLayerState,
    xn1: &[f32],
    rows: usize,
    pos0: usize,
    math: TokenMathMode,
) -> Result<Vec<f32>, InferenceError> {
    let cfg = &model.config;
    let nh = cfg.num_attention_heads;
    let nkv = cfg.num_key_value_heads;
    let ahd = cfg.head_dim;
    let gqa = cfg.attn_gqa_ratio();

    let [qg, k_raw, v_att] = run_fused_projection(model, backend, &attn.in_proj, xn1, rows)?;

    // Split fused `[rows, nh, 2, ahd]` into `q_raw` and `gate`.
    let mut q_raw = vec![0f32; rows * nh * ahd];
    let mut gate = vec![0f32; rows * nh * ahd];
    for r in 0..rows {
        for h in 0..nh {
            let src = ((r * nh + h) * 2) * ahd;
            let dst = (r * nh + h) * ahd;
            q_raw[dst..dst + ahd].copy_from_slice(&qg[src..src + ahd]);
            gate[dst..dst + ahd].copy_from_slice(&qg[src + ahd..src + 2 * ahd]);
        }
    }

    let qk_norm_mode = match mixer_mode {
        MixerMode::BpMaxP4 { .. } => NormMode::IdentityScale,
        _ => NormMode::RmsNorm,
    };
    let mut q = norm_rows_mode(&q_raw, &attn.attn_q_norm, rows * nh, ahd, cfg.rms_norm_eps, qk_norm_mode)?;
    let mut k = norm_rows_mode(&k_raw, &attn.attn_k_norm, rows * nkv, ahd, cfg.rms_norm_eps, qk_norm_mode)?;
    apply_partial_rope_mode(&mut q, rows, nh, ahd, cfg.rotary_dim, cfg.rope_theta, pos0, math)?;
    apply_partial_rope_mode(&mut k, rows, nkv, ahd, cfg.rotary_dim, cfg.rope_theta, pos0, math)?;

    // Append `(k, v_att)` to KV cache.
    kv.k_cache.extend_from_slice(&k);
    kv.v_cache.extend_from_slice(&v_att);
    let total_len = kv.seq_len + rows;
    kv.seq_len = total_len;

    // Causal GQA attention (`SoftmaxGqa` or division-free `Algebraic3` `BpMaxP4`).
    let scale = 1.0 / (ahd as f64).sqrt();
    let mut gated = vec![0f32; rows * nh * ahd];
    let mut scores = Vec::with_capacity(total_len);
    let mut acc = vec![0f64; ahd];
    for r in 0..rows {
        let max_s = pos0 + r + 1;
        for h in 0..nh {
            let kvh = h / gqa;
            let q_vec = &q[(r * nh + h) * ahd..(r * nh + h + 1) * ahd];
            scores.clear();
            let mut smax = f64::NEG_INFINITY;
            for s in 0..max_s {
                let k_vec = &kv.k_cache[(s * nkv + kvh) * ahd..(s * nkv + kvh + 1) * ahd];
                let mut dot = 0f64;
                for d in 0..ahd {
                    dot += f64::from(q_vec[d]) * f64::from(k_vec[d]);
                }
                let sc = dot * scale;
                scores.push(sc);
                smax = smax.max(sc);
            }
            acc.fill(0.0);
            match mixer_mode {
                MixerMode::BpMaxP4 { shift_c } => {
                    let inv_rd = 1.0 / f64::from(attn.bpmax_rd.get(h).copied().unwrap_or(64.0)).max(1e-6);
                    for (s, &sc) in scores.iter().enumerate() {
                        let sq = (sc + shift_c) * (sc + shift_c);
                        let w = (sq * sq) * inv_rd;
                        let v_vec = &kv.v_cache[(s * nkv + kvh) * ahd..(s * nkv + kvh + 1) * ahd];
                        for d in 0..ahd {
                            acc[d] += w * f64::from(v_vec[d]);
                        }
                    }
                    let g_vec = &gate[(r * nh + h) * ahd..(r * nh + h + 1) * ahd];
                    let dst = &mut gated[(r * nh + h) * ahd..(r * nh + h + 1) * ahd];
                    for d in 0..ahd {
                        dst[d] = (acc[d] * (0.5 + 0.25 * f64::from(g_vec[d]))) as f32;
                    }
                }
                _ => {
                    let mut denom = 0f64;
                    for sc in &mut scores {
                        *sc = exp_f64_mode(*sc - smax, math);
                        denom += *sc;
                    }
                    let inv_d = 1.0 / denom;
                    for (s, &sc) in scores.iter().enumerate() {
                        let w = sc * inv_d;
                        let v_vec = &kv.v_cache[(s * nkv + kvh) * ahd..(s * nkv + kvh + 1) * ahd];
                        for d in 0..ahd {
                            acc[d] += w * f64::from(v_vec[d]);
                        }
                    }
                    let g_vec = &gate[(r * nh + h) * ahd..(r * nh + h + 1) * ahd];
                    let dst = &mut gated[(r * nh + h) * ahd..(r * nh + h + 1) * ahd];
                    for d in 0..ahd {
                        dst[d] = (acc[d] * sigmoid_f64_mode(f64::from(g_vec[d]), math)) as f32;
                    }
                }
            }
        }
    }

    run_projection(model, backend, &attn.attn_output, &gated, rows)
}

/// Evaluate residual add + post-attention norm (`RmsNorm`/`IdentityScale`/`Identity`) +
/// `SwiGLU` or `BilinearGLU` MLP + residual add for one layer.
fn run_layer_ffn_tail_mode<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    lw: &BonsaiLayerWeights,
    x: &[f32],
    attn_out: &[f32],
    rows: usize,
    math: TokenMathMode,
) -> Result<Vec<f32>, InferenceError> {
    let cfg = &model.config;
    let d = cfg.hidden_size;
    let mut h1 = vec![0f32; rows * d];
    for i in 0..rows * d {
        h1[i] = x[i] + attn_out[i];
    }
    math.resid(&mut h1);

    ffn_from_residual(model, backend, lw, &h1, rows, math)
}

impl BonsaiGgufModel {
    /// Recompute a single feed-forward transition from its post-mixer residual.
    /// Use a local backend with the agreed quantization. This checks no mixer,
    /// prefix or sampling, and the caller must authenticate the residual.
    pub fn replay_ffn_row<B: BonsaiProjectionBackend>(
        &self,
        backend: &mut B,
        index: usize,
        residual: &[f32],
    ) -> Result<Vec<f32>, InferenceError> {
        let lw = self.layers.get(index).ok_or_else(|| engine_err("invalid FFN layer"))?;
        if residual.len() != self.config.hidden_size || residual.iter().any(|v| !v.is_finite()) {
            return Err(engine_err("invalid FFN residual"));
        }
        backend.begin_step(1)?;
        let y = ffn_from_residual(self, backend, lw, residual, 1, TokenMathMode::Portable)?;
        if y.iter().any(|v| !v.is_finite()) {
            return Err(engine_err("invalid FFN result"));
        }
        Ok(y)
    }
}

fn ffn_from_residual<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    lw: &BonsaiLayerWeights,
    h1: &[f32],
    rows: usize,
    math: TokenMathMode,
) -> Result<Vec<f32>, InferenceError> {
    let cfg = &model.config;
    let d = cfg.hidden_size;
    let mut xn2 = norm_rows_mode(h1, &lw.post_attention_norm, rows, d, cfg.rms_norm_eps, lw.post_norm_mode)?;
    math.act(&mut xn2);
    let [gt, up] = run_fused_projection(model, backend, &lw.ffn_gate_up, &xn2, rows)?;
    let act: Vec<f32> = match lw.ffn_mode {
        FfnMode::BilinearGlu => gt
            .iter()
            .zip(up.iter())
            .map(|(&g, &u)| (f64::from(g) * f64::from(u)) as f32)
            .collect(),
        FfnMode::SwiGlu => gt
            .iter()
            .zip(up.iter())
            .map(|(&g, &u)| (silu_f64_mode(f64::from(g), math) * f64::from(u)) as f32)
            .collect(),
    };
    let dn = run_projection(model, backend, &lw.ffn_down, &act, rows)?;
    let mut h2 = vec![0f32; rows * d];
    for i in 0..rows * d {
        h2[i] = h1[i] + dn[i];
    }
    math.resid(&mut h2);
    Ok(h2)
}

/// Single-source trunk layer executor (`GDN` / `ChunkedPowerRetentionP2` or `SoftmaxGqa` / `BpMaxP4`
/// + `SwiGLU` / `BilinearGLU` MLP) over `rows` tokens.
///
/// When `spec_trace` is `Some(slot)`, records an exact division-free [`LayerSpecTrace`] and
/// atomically rolls back this layer's own recurrent/KV state mutations (`accepted = 0`) if any
/// downstream projection inside the layer returns `Err` (e.g., `StreamReject::Direct` on tamper).
/// When `spec_trace` is `None`, executes with zero rollback-checkpoint allocation overhead.
#[allow(clippy::too_many_arguments)]
fn run_layer_mode<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    lw: &BonsaiLayerWeights,
    st: &mut BonsaiLayerState,
    x: &[f32],
    rows: usize,
    pos0: usize,
    math: TokenMathMode,
    spec_trace: Option<&mut Option<LayerSpecTrace>>,
    defer_final_flush: bool,
) -> Result<Vec<f32>, InferenceError> {
    let cfg = &model.config;
    let d = cfg.hidden_size;
    let mut xn1 = norm_rows_mode(x, &lw.attn_norm, rows, d, cfg.rms_norm_eps, lw.attn_norm_mode)?;
    math.act(&mut xn1);

    match (&lw.mixer, st) {
        (BonsaiMixerWeights::Gdn(gdn), BonsaiLayerState::Gdn(gst)) => {
            let nk = cfg.linear_num_key_heads;
            let nv = cfg.linear_num_value_heads;
            let hd = cfg.linear_head_dim;
            let kdim = cfg.key_dim();
            let vdim = cfg.val_dim();
            let qkv_dim = cfg.qkv_dim();

            if matches!(lw.mixer_mode, MixerMode::ChunkedPowerRetentionP2 { .. }) {
                let GdnStateMode::PowerRetention(pr) = &mut gst.mode else {
                    return Err(engine_err(format!(
                        "layer {} uses ChunkedPowerRetentionP2 but state is not PowerRetention; \
                         construct state via BonsaiModelState::new_for_model",
                        lw.layer_idx
                    )));
                };
                let [qkv, z] = run_fused_projection(model, backend, &gdn.in_proj, &xn1, rows)?;
                let inv_sqrt_hd = 1.0 / (hd as f64).sqrt();
                let gamma: Vec<f64> = gdn
                    .ssm_a
                    .iter()
                    .map(|&a| exp_f64_mode(f64::from(a).clamp(-4.0, -1e-4), math))
                    .collect();
                let beta_scale: Vec<f64> = gdn.ssm_dt_bias.iter().map(|&b| f64::from(b)).collect();

                let mut pr_trace = spec_trace.is_some().then(|| PowerRetentionSpecTrace {
                    prev_state: pr.clone(),
                    gamma: gamma.clone(),
                    batch_k: Vec::with_capacity(rows),
                    batch_v: Vec::with_capacity(rows),
                });

                let mut core = vec![0f32; rows * vdim];
                let mut phi_q = vec![vec![0.0f64; pr.d2]; nk];
                let mut phi_k = vec![0.0f64; pr.d2];
                for r in 0..rows {
                    let row = &qkv[r * qkv_dim..(r + 1) * qkv_dim];
                    let q_step: Vec<f64> = row[..kdim].iter().map(|&v| f64::from(v) * inv_sqrt_hd).collect();
                    let k_step: Vec<f64> = row[kdim..2 * kdim].iter().map(|&v| f64::from(v) * inv_sqrt_hd).collect();
                    let mut v_step = vec![0.0f64; vdim];
                    for h in 0..nv {
                        let bs = beta_scale[h];
                        for i in 0..hd {
                            v_step[h * hd + i] = f64::from(row[2 * kdim + h * hd + i]) * bs;
                        }
                    }

                    // 1. Read-only chunk-boundary contribution: gamma^{m+1} * S_{nW} * SPOW_2(q_step)
                    let m = pr.k_buf.len();
                    for kh in 0..nk {
                        spow2_f64(&q_step[kh * hd..(kh + 1) * hd], &mut phi_q[kh]);
                    }
                    let mut y_step = vec![0.0f64; vdim];
                    for h in 0..nv {
                        let kh = h % nk;
                        let g_pow = pow_usize_f64(gamma[h], m + 1);
                        let s_mat = &pr.s_boundary[h];
                        let pq = &phi_q[kh];
                        for i in 0..hd {
                            let s_row = &s_mat[i * pr.d2..(i + 1) * pr.d2];
                            let mut dot = 0.0f64;
                            for d_idx in 0..pr.d2 {
                                dot += s_row[d_idx] * pq[d_idx];
                            }
                            y_step[h * hd + i] = g_pow * dot;
                        }
                    }

                    // 2. Intra-chunk quadratic `(q_i^T k_j)^2 v_j`
                    if let Some(ref mut tr) = pr_trace {
                        tr.batch_k.push(k_step.clone());
                        tr.batch_v.push(v_step.clone());
                    }
                    pr.k_buf.push(k_step);
                    pr.v_buf.push(v_step);
                    let cur_len = pr.k_buf.len();
                    for j_idx in 0..cur_len {
                        let exp_pow = cur_len - 1 - j_idx;
                        let k_j = &pr.k_buf[j_idx];
                        let v_j = &pr.v_buf[j_idx];
                        for h in 0..nv {
                            let kh = h % nk;
                            let mut dot = 0.0f64;
                            for i in 0..hd {
                                dot += q_step[kh * hd + i] * k_j[kh * hd + i];
                            }
                            let coeff = pow_usize_f64(gamma[h], exp_pow) * (dot * dot);
                            for i in 0..hd {
                                y_step[h * hd + i] += coeff * v_j[h * hd + i];
                            }
                        }
                    }

                    for i in 0..vdim {
                        core[r * vdim + i] = y_step[i] as f32;
                    }
                    pr.tokens_seen += 1;

                    // 3. 1/W amortized boundary rollover at chunk boundary `len == W`
                    if pr.k_buf.len() == pr.chunk_size {
                        flush_power_retention_chunk(pr, &gamma, &mut phi_k);
                    }
                }

                let post_res = (|| -> Result<Vec<f32>, InferenceError> {
                    // Division-free folded linear `ssm_norm * linear gate Z`
                    let mut gated = vec![0f32; rows * vdim];
                    for r in 0..rows {
                        for h in 0..nv {
                            let base = (r * nv + h) * hd;
                            for i in 0..hd {
                                let scaled = f64::from(core[base + i]) * f64::from(gdn.ssm_norm[i]);
                                gated[base + i] = (scaled * f64::from(z[base + i])) as f32;
                            }
                        }
                    }
                    let gated = gdn_out_activation(model, gated, rows, nk, nv, hd);
                    let attn_out = run_projection(model, backend, &gdn.ssm_out, &gated, rows)?;
                    run_layer_ffn_tail_mode(model, backend, lw, x, &attn_out, rows, math)
                })();
                return if let Some(slot) = spec_trace {
                    let layer_trace = GdnLayerSpecTrace {
                        gdn: GdnSpecTrace::PowerRetention(
                            pr_trace.expect("pr_trace recorded when spec_trace is Some"),
                        ),
                        conv: Conv1dRollbackCheckpoint {
                            prev_tail: Vec::new(),
                            batch_qkv: Vec::new(),
                            rows,
                            qkv_dim,
                            conv_kernel: 0,
                        },
                    };
                    match post_res {
                        Ok(h2) => {
                            *slot = Some(LayerSpecTrace::Gdn(layer_trace));
                            Ok(h2)
                        }
                        Err(err) => {
                            let _ = gst.rollback_speculative(layer_trace, 0);
                            Err(err)
                        }
                    }
                } else {
                    post_res
                };
            }

            if matches!(gst.mode, GdnStateMode::PowerRetention(_)) {
                return Err(engine_err(format!(
                    "layer {} uses stock GDN but state was initialized for PowerRetention",
                    lw.layer_idx
                )));
            }

            let [qkv, z] = run_fused_projection(model, backend, &gdn.in_proj, &xn1, rows)?;
            let a_raw = f32_linear_rows(&xn1, &gdn.ssm_alpha, rows, d, nv)?;
            let b_raw = f32_linear_rows(&xn1, &gdn.ssm_beta, rows, d, nv)?;

            let conv_ckpt = spec_trace.is_some().then(|| Conv1dRollbackCheckpoint {
                prev_tail: gst.conv_tail.clone(),
                batch_qkv: qkv.clone(),
                rows,
                qkv_dim,
                conv_kernel: gst.conv_kernel,
            });
            let conv_act = gst.causal_conv1d_silu_mode(&qkv, &gdn.ssm_conv1d, rows, math)?;

            let mut gdn_trace = spec_trace.is_some().then(|| match &gst.mode {
                GdnStateMode::ChunkBuf(cb) => GdnSpecTrace::ChunkBuf(cb.begin_speculative()),
                GdnStateMode::ExactFp32(fp) => GdnSpecTrace::ExactFp32(fp.begin_speculative()),
                GdnStateMode::PowerRetention(_) => unreachable!("PowerRetention handled above"),
            });

            let mut core = vec![0f32; rows * vdim];
            let inv_sqrt_hd = 1.0 / (hd as f64).sqrt();
            let mut q_unit = vec![0f32; kdim];
            let mut k_unit = vec![0f32; kdim];
            let mut q_scaled = if matches!(gst.mode, GdnStateMode::ExactFp32(_)) {
                vec![0f32; kdim]
            } else {
                Vec::new()
            };
            let mut alpha = vec![0f32; nv];
            let mut beta = vec![0f32; nv];
            for r in 0..rows {
                let ca = &conv_act[r * qkv_dim..(r + 1) * qkv_dim];
                let q_slice = &ca[..kdim];
                let k_slice = &ca[kdim..2 * kdim];
                let v_slice = &ca[2 * kdim..qkv_dim];

                for kh in 0..nk {
                    let mut qss = 0f64;
                    let mut kss = 0f64;
                    for i in 0..hd {
                        let qv = f64::from(q_slice[kh * hd + i]);
                        let kv = f64::from(k_slice[kh * hd + i]);
                        qss += qv * qv;
                        kss += kv * kv;
                    }
                    let qinv = 1.0 / (qss + cfg.rms_norm_eps).sqrt();
                    let kinv = 1.0 / (kss + cfg.rms_norm_eps).sqrt();
                    for i in 0..hd {
                        q_unit[kh * hd + i] = (f64::from(q_slice[kh * hd + i]) * qinv) as f32;
                        k_unit[kh * hd + i] = (f64::from(k_slice[kh * hd + i]) * kinv) as f32;
                    }
                }

                // Both `ChunkBufClear` and `ClearFp32GdnState` pair tiled value head `h` directly
                // with key head `h % nk`.
                for h in 0..nv {
                    beta[h] = sigmoid_f64_mode(f64::from(b_raw[r * nv + h]), math) as f32;
                    let g = f64::from(gdn.ssm_a[h])
                        * softplus_f64_mode(f64::from(a_raw[r * nv + h]) + f64::from(gdn.ssm_dt_bias[h]), math);
                    alpha[h] = exp_f64_mode(g, math) as f32;
                }

                let step_out = match (&mut gst.mode, &mut gdn_trace) {
                    (GdnStateMode::ChunkBuf(cb), None) => {
                        // Unit-norm `q_tilde = sqrt(hd) * q` -> readout `o_tilde = sqrt(hd) * o`.
                        cb.step_layer_f32(&q_unit, &k_unit, v_slice, &alpha, &beta)
                    }
                    (GdnStateMode::ChunkBuf(cb), Some(GdnSpecTrace::ChunkBuf(tr))) => {
                        cb.step_speculative_for_decision(
                            tr, &q_unit, &k_unit, v_slice, &alpha, &beta, defer_final_flush && r + 1 == rows,
                        )
                    }
                    (GdnStateMode::ExactFp32(fp), None) => {
                        for (dst, &v) in q_scaled.iter_mut().zip(q_unit.iter()) {
                            *dst = (f64::from(v) * inv_sqrt_hd) as f32;
                        }
                        fp.step(&q_scaled, &k_unit, v_slice, &alpha, &beta)
                    }
                    (GdnStateMode::ExactFp32(fp), Some(GdnSpecTrace::ExactFp32(tr))) => {
                        for (dst, &v) in q_scaled.iter_mut().zip(q_unit.iter()) {
                            *dst = (f64::from(v) * inv_sqrt_hd) as f32;
                        }
                        fp.step_speculative(tr, &q_scaled, &k_unit, v_slice, &alpha, &beta)
                    }
                    _ => unreachable!("gdn_trace constructed from gst.mode"),
                };
                core[r * vdim..(r + 1) * vdim].copy_from_slice(&step_out);
            }

            // Gated RMSNorm: fold `128` into `eps_scaled = hd * eps` for ChunkBuf's unit-norm readout!
            let ssm_eps = match gst.mode {
                GdnStateMode::ChunkBuf(_) => (hd as f64) * cfg.rms_norm_eps,
                GdnStateMode::ExactFp32(_) => cfg.rms_norm_eps,
                GdnStateMode::PowerRetention(_) => unreachable!("PowerRetention handled above"),
            };
            let post_res = (|| -> Result<Vec<f32>, InferenceError> {
                let normed = rmsnorm_rows(&core, &gdn.ssm_norm, rows * nv, hd, ssm_eps)?;
                let mut gated = vec![0f32; rows * vdim];
                for i in 0..rows * vdim {
                    gated[i] = (f64::from(normed[i]) * silu_f64_mode(f64::from(z[i]), math)) as f32;
                }
                let gated = gdn_out_activation(model, gated, rows, nk, nv, hd);
                let attn_out = run_projection(model, backend, &gdn.ssm_out, &gated, rows)?;
                run_layer_ffn_tail_mode(model, backend, lw, x, &attn_out, rows, math)
            })();
            if let Some(slot) = spec_trace {
                let layer_trace = GdnLayerSpecTrace {
                    gdn: gdn_trace.expect("gdn_trace recorded when spec_trace is Some"),
                    conv: conv_ckpt.expect("conv_ckpt recorded when spec_trace is Some"),
                };
                match post_res {
                    Ok(h2) => {
                        *slot = Some(LayerSpecTrace::Gdn(layer_trace));
                        Ok(h2)
                    }
                    Err(err) => {
                        let _ = gst.rollback_speculative(layer_trace, 0);
                        Err(err)
                    }
                }
            } else {
                post_res
            }
        }
        (BonsaiMixerWeights::FullAttn(attn), BonsaiLayerState::FullAttn(kv)) => {
            let prev_seq_len = kv.seq_len;
            let kv_stride = cfg.attn_kv_dim();
            let post_res = (|| -> Result<Vec<f32>, InferenceError> {
                let attn_out = run_full_attention_mixer_mode(
                    model,
                    backend,
                    attn,
                    lw.mixer_mode,
                    kv,
                    &xn1,
                    rows,
                    pos0,
                    math,
                )?;
                run_layer_ffn_tail_mode(model, backend, lw, x, &attn_out, rows, math)
            })();
            if let Some(slot) = spec_trace {
                match post_res {
                    Ok(h2) => {
                        *slot = Some(LayerSpecTrace::FullAttn(AttnLayerSpecTrace {
                            prev_seq_len,
                            kv_stride,
                            rows,
                        }));
                        Ok(h2)
                    }
                    Err(err) => {
                        let _ = kv.truncate_to(prev_seq_len, kv_stride);
                        Err(err)
                    }
                }
            } else {
                post_res
            }
        }
        _ => Err(engine_err("layer mixer / state mismatch")),
    }
}

struct ForwardTokenOutput {
    hidden: Vec<f32>,
    logits: Vec<f32>,
    activation_digest: Option<[u8; 32]>,
    logit_digest: Option<[u8; 32]>,
    checkpoint: Option<BonsaiSpecStepCheckpoint>,
}

/// Ordinary speculative callers may discard a checkpoint or stack several
/// before rolling back. Only the conveyor's immediate decision can defer the
/// final write, and must resolve the checkpoint even for full acceptance.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum SpeculativeFlush {
    Eager,
    OnDecision,
}

/// Shared state transition for live generation and recovery of a paid
/// prefix. Only live callers consume the hidden outputs and request an
/// activation transcript or a speculative checkpoint.
fn forward_trunk<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    state: &mut BonsaiModelState,
    token_ids: &[u32],
    math: TokenMathMode,
    speculative: Option<SpeculativeFlush>,
    mut boundary: impl FnMut(usize, &[f32]),
) -> Result<(Vec<f32>, Vec<LayerSpecTrace>), InferenceError> {
    if token_ids.is_empty() {
        let fn_name = if speculative.is_some() {
            "forward_tokens_speculative"
        } else {
            "forward_tokens"
        };
        return Err(engine_err(format!("{fn_name} requires at least 1 token")));
    }
    if model.layers.len() != state.layers.len() {
        return Err(engine_err("model / state layer count mismatch"));
    }
    let rows = token_ids.len();
    let pos0 = state.pos;
    backend.begin_step(rows)?;
    let mut x = model.embed(token_ids)?;
    boundary(0, &x);

    let mut layer_traces = if speculative.is_some() {
        Vec::with_capacity(model.layers.len())
    } else {
        Vec::new()
    };
    for (idx, (lw, st)) in model.layers.iter().zip(state.layers.iter_mut()).enumerate() {
        let mut trace_slot: Option<LayerSpecTrace> = None;
        let res = run_layer_mode(
            model,
            backend,
            lw,
            st,
            &x,
            rows,
            pos0,
            math,
            speculative.map(|_| &mut trace_slot),
            speculative == Some(SpeculativeFlush::OnDecision),
        );
        match res {
            Ok(next_x) => {
                x = next_x;
                if speculative.is_some() {
                    layer_traces.push(trace_slot.expect("layer trace recorded in speculative mode"));
                }
                boundary(idx + 1, &x);
            }
            Err(err) => {
                if speculative.is_some() {
                    // Roll back all already-executed prefix layers `0..idx` atomically (`k_acc = 0`).
                    for (prev_st, tr) in state.layers[..idx].iter_mut().zip(layer_traces.into_iter()) {
                        match (prev_st, tr) {
                            (BonsaiLayerState::Gdn(gst), LayerSpecTrace::Gdn(gt)) => {
                                let _ = gst.rollback_speculative(gt, 0);
                            }
                            (BonsaiLayerState::FullAttn(kv), LayerSpecTrace::FullAttn(at)) => {
                                let _ = kv.truncate_to(at.prev_seq_len, at.kv_stride);
                            }
                            _ => {}
                        }
                    }
                }
                return Err(err);
            }
        }
    }
    state.pos += rows;
    Ok((x, layer_traces))
}

fn activation_transcript(token_ids: &[u32]) -> blake3::Hasher {
    let mut h = blake3::Hasher::new_derive_key("dreggference/verifiable-token/activations/v1");
    h.update(&(token_ids.len() as u64).to_le_bytes());
    for &id in token_ids {
        h.update(&id.to_le_bytes());
    }
    h
}

/// Single-source trunk forward engine shared by sequential, verifiable whole-token, and
/// speculative MTP multi-token execution.
#[allow(clippy::too_many_arguments)]
fn forward_tokens_impl<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    state: &mut BonsaiModelState,
    token_ids: &[u32],
    stream_lm_head: bool,
    local_lm_quant: Option<(ScaleQuantMode, u8)>,
    math: TokenMathMode,
    speculative: Option<SpeculativeFlush>,
) -> Result<ForwardTokenOutput, InferenceError> {
    let rows = token_ids.len();
    let d = model.config.hidden_size;
    let pos0 = state.pos;
    let mut transcript = match math {
        TokenMathMode::Portable => Some(activation_transcript(token_ids)),
        TokenMathMode::Platform | TokenMathMode::Probe(_) => None,
    };

    let (x, layer_traces) = forward_trunk(
        model, backend, state, token_ids, math, speculative, |_, x| {
            if let Some(h) = transcript.as_mut() {
                hash_f32_row(h, x);
            }
        },
    )?;
    if speculative.is_some() {
        let checkpoint = BonsaiSpecStepCheckpoint {
            prev_pos: pos0,
            batch_rows: rows,
            layers: layer_traces,
        };
        let all_logits = match model.lm_head_rows(
            backend,
            &x,
            rows,
            &model.output_norm,
            stream_lm_head,
            local_lm_quant,
        ) {
            Ok(l) => l,
            Err(err) => {
                let _ = state.rollback_speculative(checkpoint, 0);
                return Err(err);
            }
        };
        return Ok(ForwardTokenOutput {
            hidden: x,
            logits: all_logits,
            activation_digest: None,
            logit_digest: None,
            checkpoint: Some(checkpoint),
        });
    }

    let last_hidden = x[(rows - 1) * d..rows * d].to_vec();
    let logits = model.lm_head_rows(
        backend,
        &last_hidden,
        1,
        &model.output_norm,
        stream_lm_head,
        local_lm_quant,
    )?;
    let activation_digest = transcript.map(|h| h.finalize().into());
    let logit_digest = match math {
        TokenMathMode::Portable => Some(verifiable_logit_digest(&logits)),
        TokenMathMode::Platform | TokenMathMode::Probe(_) => None,
    };
    Ok(ForwardTokenOutput {
        hidden: last_hidden,
        logits,
        activation_digest,
        logit_digest,
        checkpoint: None,
    })
}

/// Forward `token_ids` (`1 <= T`) speculatively through all trunk layers in ONE packed multi-row
/// pass per projection matrix (`1` shared `KskUpload`), returning ALL `T` final hidden states,
/// ALL `T` target logit rows, and an exact division-free [`BonsaiSpecStepCheckpoint`] to commit
/// `k_acc in 0..=T` tokens and roll back `k_acc..T`.
///
/// Transactionally atomic on error: if any projection fails (e.g., `StreamReject::Direct` on
/// worker tamper), all mutated trunk layers are rolled back to `accepted = 0` before returning `Err`.
pub fn forward_tokens_speculative<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    state: &mut BonsaiModelState,
    token_ids: &[u32],
    stream_lm_head: bool,
    local_lm_quant: Option<(ScaleQuantMode, u8)>,
) -> Result<SpeculativeForwardOutput, InferenceError> {
    forward_tokens_speculative_mode(
        model, backend, state, token_ids, stream_lm_head, local_lm_quant, SpeculativeFlush::Eager,
    )
}

pub(crate) fn forward_tokens_speculative_mode<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    state: &mut BonsaiModelState,
    token_ids: &[u32],
    stream_lm_head: bool,
    local_lm_quant: Option<(ScaleQuantMode, u8)>,
    flush: SpeculativeFlush,
) -> Result<SpeculativeForwardOutput, InferenceError> {
    let out = forward_tokens_impl(
        model,
        backend,
        state,
        token_ids,
        stream_lm_head,
        local_lm_quant,
        TokenMathMode::Platform,
        Some(flush),
    )?;
    Ok(SpeculativeForwardOutput {
        all_hidden: out.hidden,
        all_logits: out.logits,
        checkpoint: out.checkpoint.expect("speculative checkpoint"),
    })
}

/// Forward `token_ids` through all trunk layers, updating `state` and returning `(last_hidden, logits)`.
pub fn forward_tokens<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    state: &mut BonsaiModelState,
    token_ids: &[u32],
    stream_lm_head: bool,
    local_lm_quant: Option<(ScaleQuantMode, u8)>,
) -> Result<(Vec<f32>, Vec<f32>), InferenceError> {
    let out = forward_tokens_impl(
        model,
        backend,
        state,
        token_ids,
        stream_lm_head,
        local_lm_quant,
        TokenMathMode::Platform,
        None,
    )?;
    Ok((out.hidden, out.logits))
}

/// [`forward_tokens`] under a candidate reference computation ([`probe::Policy`]), for
/// measuring its distance from the float model. Not a served path.
pub fn forward_tokens_probe<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    state: &mut BonsaiModelState,
    token_ids: &[u32],
    policy: probe::Policy,
) -> Result<(Vec<f32>, Vec<f32>), InferenceError> {
    let out = forward_tokens_impl(
        model, backend, state, token_ids, false, None, TokenMathMode::Probe(policy), None,
    )?;
    Ok((out.hidden, out.logits))
}

/// Reproduce one whole token with portable arithmetic and bit commitments to every layer activation.
pub fn forward_tokens_verifiable<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    state: &mut BonsaiModelState,
    token_ids: &[u32],
    mode: VerifiableTokenMode,
    stream_lm_head: bool,
    local_lm_quant: Option<(ScaleQuantMode, u8)>,
) -> Result<(Vec<f32>, Vec<f32>, [u8; 32], [u8; 32]), InferenceError> {
    mode.validate_lm_head(stream_lm_head, local_lm_quant, state.uses_exact_fp32_gdn())?;
    let out = forward_tokens_impl(
        model,
        backend,
        state,
        token_ids,
        stream_lm_head,
        local_lm_quant,
        TokenMathMode::Portable,
        None,
    )?;
    Ok((
        out.hidden,
        out.logits,
        out.activation_digest.expect("portable transcript"),
        out.logit_digest.expect("portable logit digest"),
    ))
}

/// Run one `blk.64` Multi-Token Prediction (MTP) speculative draft step on `(embed_next, hidden_prev)`
/// (`rows x D`), routing `eh_proj` and all `blk.{L}` projections through `backend`.
/// Returns `(mtp_hidden, draft_logits_last)`.
pub fn forward_mtp<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    state: &mut BonsaiModelState,
    embed_next: &[f32],
    hidden_prev: &[f32],
    rows: usize,
    stream_lm_head: bool,
    local_lm_quant: Option<(ScaleQuantMode, u8)>,
) -> Result<(Vec<f32>, Vec<f32>), InferenceError> {
    let mtp = model
        .mtp
        .as_ref()
        .ok_or_else(|| engine_err("model has no blk.64 MTP head"))?;
    let kv = state
        .mtp_kv
        .as_mut()
        .ok_or_else(|| engine_err("state has no MTP KV cache"))?;
    if rows == 0 {
        return Err(engine_err("forward_mtp requires at least 1 row"));
    }
    let cfg = &model.config;
    let d = cfg.hidden_size;
    if embed_next.len() != rows * d || hidden_prev.len() != rows * d {
        return Err(engine_err("MTP input shape mismatch"));
    }

    let en = rmsnorm_rows(embed_next, &mtp.enorm, rows, d, cfg.rms_norm_eps)?;
    let hn = rmsnorm_rows(hidden_prev, &mtp.hnorm, rows, d, cfg.rms_norm_eps)?;
    let mut eh_in = Vec::with_capacity(rows * 2 * d);
    for r in 0..rows {
        eh_in.extend_from_slice(&en[r * d..(r + 1) * d]);
        eh_in.extend_from_slice(&hn[r * d..(r + 1) * d]);
    }
    let fused = run_projection(model, backend, &mtp.eh_proj, &eh_in, rows)?;

    let pos0 = kv.seq_len;
    let kv_stride = cfg.attn_kv_dim();
    let xn1 = norm_rows_mode(&fused, &mtp.block.attn_norm, rows, d, cfg.rms_norm_eps, mtp.block.attn_norm_mode)?;
    let BonsaiMixerWeights::FullAttn(ref attn) = mtp.block.mixer else {
        return Err(engine_err("MTP block must be full attention"));
    };
    let step_res = (|| -> Result<(Vec<f32>, Vec<f32>), InferenceError> {
        let attn_out = run_full_attention_mixer_mode(
            model,
            backend,
            attn,
            mtp.block.mixer_mode,
            kv,
            &xn1,
            rows,
            pos0,
            TokenMathMode::Platform,
        )?;
        let mtp_hidden = run_layer_ffn_tail_mode(
            model,
            backend,
            &mtp.block,
            &fused,
            &attn_out,
            rows,
            TokenMathMode::Platform,
        )?;

        let last = &mtp_hidden[(rows - 1) * d..rows * d];
        let logits = model.lm_head_rows(
            backend,
            last,
            1,
            &mtp.shared_head_norm,
            stream_lm_head,
            local_lm_quant,
        )?;
        Ok((mtp_hidden, logits))
    })();
    match step_res {
        Ok(res) => Ok(res),
        Err(err) => {
            let _ = kv.truncate_to(pos0, kv_stride);
            Err(err)
        }
    }
}

#[inline]
pub fn argmax_f32(v: &[f32]) -> u32 {
    argmax_f32_fast(v).0
}

/// Top-K `(token_id, logit)` pairs sorted descending (matching [`argmax_f32`] tie-breaking and NaN filtering).
#[inline]
pub fn topk_f32(v: &[f32], top_k: usize) -> Vec<(u32, f32)> {
    topk_f32_fast(v, top_k)
}

/// Cosine similarity between two equal-length `f32` slices computed in `f64`
/// (delegating to canonical [`bonsai_model::model::cosine`]).
#[inline]
pub fn cosine_f32(a: &[f32], b: &[f32]) -> f64 {
    assert_eq!(a.len(), b.len());
    bonsai_model::model::cosine(a, b)
}

/// Multi-token greedy generation using `ChunkBuf(W = 32)` GDN + GQA KV cache over `backend`.
pub fn generate_greedy<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    prompt_tokens: &[u32],
    max_new: usize,
    cfg: &BonsaiRunConfig,
    use_exact_fp32_gdn: bool,
    local_lm_quant: Option<(ScaleQuantMode, u8)>,
) -> Result<BonsaiGenerationResult, InferenceError> {
    cfg.validate()?;
    let mut state = if use_exact_fp32_gdn && !model.uses_power_retention() {
        BonsaiModelState::new_exact_fp32(&model.config)
    } else {
        BonsaiModelState::new_for_model(model, cfg.try_chunk_buf_config()?)
    };
    let mut steps = Vec::with_capacity(max_new.max(1));
    let t_step = std::time::Instant::now();
    let (_, mut logits) = forward_tokens(
        model,
        backend,
        &mut state,
        prompt_tokens,
        cfg.stream_lm_head,
        local_lm_quant,
    )?;
    steps.push(BonsaiStepReport {
        rows: prompt_tokens.len(),
        emitted: max_new.min(1),
        wall_ms: t_step.elapsed().as_secs_f64() * 1e3,
        stats_after: backend.stats(),
    });
    let mut generated = Vec::with_capacity(max_new);
    if max_new > 0 {
        let mut next = argmax_f32(&logits);
        generated.push(next);
        for _ in 1..max_new {
            let t_step = std::time::Instant::now();
            let (_, step_logits) = forward_tokens(
                model,
                backend,
                &mut state,
                &[next],
                cfg.stream_lm_head,
                local_lm_quant,
            )?;
            logits = step_logits;
            next = argmax_f32(&logits);
            generated.push(next);
            steps.push(BonsaiStepReport {
                rows: 1,
                emitted: 1,
                wall_ms: t_step.elapsed().as_secs_f64() * 1e3,
                stats_after: backend.stats(),
            });
        }
    }
    if state.total_gdn_wraps() != 0 {
        return Err(engine_err(format!(
            "ChunkBuf GDN observed {} wrap-arounds",
            state.total_gdn_wraps()
        )));
    }
    let mut all_ids = prompt_tokens.to_vec();
    all_ids.extend_from_slice(&generated);
    let text = model.decode_tokens_lossy(&all_ids);
    Ok(BonsaiGenerationResult {
        prompt_tokens: prompt_tokens.to_vec(),
        generated_tokens: generated,
        final_logits: logits,
        text,
        stats: backend.stats(),
        steps,
    })
}

/// Multi-token deterministic generation (greedy when `temperature_q16 == 0`, seeded Gumbel-max
/// when `temperature_q16 > 0`) producing a hash-chained `DRGVTOK2` [`VerifiablePassTranscript`]
/// whose every emitted token is reproducible bit-for-bit by an independent verifier.
#[allow(clippy::too_many_arguments)]
pub fn generate_sampled_verifiable<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    prompt_tokens: &[u32],
    max_new: usize,
    cfg: &BonsaiRunConfig,
    local_lm_quant: Option<(ScaleQuantMode, u8)>,
    mode: VerifiableTokenMode,
    seed_32b: [u8; 32],
    temperature_q16: u32,
) -> Result<VerifiableGenerationResult, InferenceError> {
    cfg.validate()?;
    mode.validate_lm_head(cfg.stream_lm_head, local_lm_quant, false)?;
    let chunk_cfg = cfg.try_chunk_buf_config()?;
    let effective_lm_quant = if cfg.stream_lm_head {
        (ScaleQuantMode::ColMaxNorm7, cfg.act_bits)
    } else {
        local_lm_quant.expect("validate_lm_head guarantees Some when !stream_lm_head")
    };
    let model_plan_digest =
        model.verifiable_model_plan_digest(mode, chunk_cfg, cfg.act_bits, effective_lm_quant);
    let mut transcript = VerifiablePassTranscript::new(
        model_plan_digest,
        (temperature_q16 > 0).then_some(seed_32b),
        temperature_q16,
    );
    let mut state = BonsaiModelState::new_for_model(model, chunk_cfg);
    let mut steps = Vec::with_capacity(max_new.max(1));
    let t_step = Instant::now();
    let pos0 = state.pos as u64;
    let (_, mut logits, activation_digest, logit_digest) = forward_tokens_verifiable(
        model,
        backend,
        &mut state,
        prompt_tokens,
        mode,
        cfg.stream_lm_head,
        local_lm_quant,
    )?;
    steps.push(BonsaiStepReport {
        rows: prompt_tokens.len(),
        emitted: max_new.min(1),
        wall_ms: t_step.elapsed().as_secs_f64() * 1e3,
        stats_after: backend.stats(),
    });
    let mut generated = Vec::with_capacity(max_new);
    if max_new > 0 {
        let prompt_last = *prompt_tokens.last().expect("prompt_tokens validated non-empty");
        let mut next = sample_verifiable_token(&logits, &seed_32b, 0, temperature_q16);
        generated.push(next);
        transcript.push_pass(pos0, prompt_last, activation_digest, logit_digest, next);
        for step_idx in 1..max_new {
            let t_step = Instant::now();
            let step_pos = state.pos as u64;
            let input_token = next;
            let (_, step_logits, activation_digest, logit_digest) = forward_tokens_verifiable(
                model,
                backend,
                &mut state,
                &[input_token],
                mode,
                cfg.stream_lm_head,
                local_lm_quant,
            )?;
            logits = step_logits;
            next = sample_verifiable_token(&logits, &seed_32b, step_idx as u64, temperature_q16);
            generated.push(next);
            transcript.push_pass(step_pos, input_token, activation_digest, logit_digest, next);
            steps.push(BonsaiStepReport {
                rows: 1,
                emitted: 1,
                wall_ms: t_step.elapsed().as_secs_f64() * 1e3,
                stats_after: backend.stats(),
            });
        }
    }
    if state.total_gdn_wraps() != 0 {
        return Err(engine_err(format!(
            "ChunkBuf GDN observed {} wrap-arounds",
            state.total_gdn_wraps()
        )));
    }
    let mut all_ids = prompt_tokens.to_vec();
    all_ids.extend_from_slice(&generated);
    let text = model.decode_tokens_lossy(&all_ids);
    let token_proofs = transcript.passes.clone();
    Ok(VerifiableGenerationResult {
        generation: BonsaiGenerationResult {
            prompt_tokens: prompt_tokens.to_vec(),
            generated_tokens: generated,
            final_logits: logits,
            text,
            stats: backend.stats(),
            steps,
        },
        token_proofs,
        transcript,
    })
}

/// Multi-token greedy generation whose every emitted token is reproducible bit-for-bit by an
/// independent party using the same model bytes, prompt and [`VerifiableTokenMode`].
pub fn generate_greedy_verifiable<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    prompt_tokens: &[u32],
    max_new: usize,
    cfg: &BonsaiRunConfig,
    local_lm_quant: Option<(ScaleQuantMode, u8)>,
    mode: VerifiableTokenMode,
) -> Result<VerifiableGenerationResult, InferenceError> {
    generate_sampled_verifiable(
        model,
        backend,
        prompt_tokens,
        max_new,
        cfg,
        local_lm_quant,
        mode,
        [0u8; 32],
        0,
    )
}

// -----------------------------------------------------------------------------------------------
// Unit Tests + Live 24-Layer Bonsai-2-2B GGUF Confidential Parity Test
// -----------------------------------------------------------------------------------------------

// Share exactly the engine test weights with local SDK integration tests and the lab.
mod fixtures {
    use super::*;

    pub(super) fn lcg(seed: &mut u64) -> u64 {
        *seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *seed >> 33
    }

    pub(super) fn pack_trits_128(trits: &[i8; 128]) -> [u8; 26] {
        bonsai_model::algebraic::pack_ptq1_0_block(trits, 0)[..26]
            .try_into()
            .unwrap()
    }

    pub(super) fn f32_to_f16_pos(val: f32) -> u16 {
        if val <= 0.0 {
            return 0;
        }
        bonsai_model::algebraic::f32_to_f16(val)
    }

    pub(crate) fn synth_ptq1_weight(name: &str, k: usize, n: usize, scale: f32, rotated: bool, seed: &mut u64) -> BonsaiPtq1Weight {
        let kb = k / 128;
        let mut raw = Vec::with_capacity(n * kb * 28);
        for col in 0..n {
            let col_mult = 0.5 + ((col % 7) as f32) * 0.25;
            for _bl in 0..kb {
                let mut trits = [0i8; 128];
                for t in &mut trits {
                    *t = (lcg(seed) % 3) as i8 - 1;
                }
                let jitter = 0.8 + 0.4 * ((lcg(seed) % 100) as f32 / 100.0);
                let d_bits = f32_to_f16_pos(scale * col_mult * jitter);
                raw.extend_from_slice(&pack_trits_128(&trits));
                raw.extend_from_slice(&d_bits.to_le_bytes());
            }
        }
        BonsaiPtq1Weight {
            name: name.to_string(),
            k,
            n,
            rotated,
            quant: BonsaiWeightQuant::Ptq1_0,
            raw_blocks: raw,
        }
    }

    pub(super) fn synth_f32_vec(len: usize, lo: f32, hi: f32, seed: &mut u64) -> Vec<f32> {
        (0..len)
            .map(|_| {
                let u = (lcg(seed) % 10_000) as f32 / 10_000.0;
                lo + u * (hi - lo)
            })
            .collect()
    }

    /// Build a complete synthetic Bonsai 2.5 model (`4` layers: `3 GDN + 1 GQA` + `blk.4` MTP head).
    pub fn synth_bonsai_model(with_mtp: bool, seed: &mut u64) -> BonsaiGgufModel {
        let mut cfg = BonsaiConfig::tiny_test();
        if !with_mtp {
            cfg.mtp = None;
        }
        synth_bonsai_model_with(cfg, seed, synth_ptq1_weight)
    }

    pub(crate) type SynthWeight = fn(&str, usize, usize, f32, bool, &mut u64) -> BonsaiPtq1Weight;

    /// Synthetic `PTQ1_0` weight from uniformly random packed trit bytes (no per-byte inversion search),
    /// for model-sized benchmarks.
    #[cfg(test)]
    pub(super) fn synth_ptq1_weight_fast(name: &str, k: usize, n: usize, scale: f32, rotated: bool, seed: &mut u64) -> BonsaiPtq1Weight {
        let kb = k / 128;
        let mut raw = Vec::with_capacity(n * kb * 28);
        for col in 0..n {
            let col_mult = 0.5 + ((col % 7) as f32) * 0.25;
            for _bl in 0..kb {
                for _ in 0..13 {
                    raw.extend_from_slice(&(lcg(seed) as u16).to_le_bytes());
                }
                let jitter = 0.8 + 0.4 * ((lcg(seed) % 100) as f32 / 100.0);
                raw.extend_from_slice(&f32_to_f16_pos(scale * col_mult * jitter).to_le_bytes());
            }
        }
        BonsaiPtq1Weight {
            name: name.to_string(),
            k,
            n,
            rotated,
            quant: BonsaiWeightQuant::Ptq1_0,
            raw_blocks: raw,
        }
    }

    /// Build a complete synthetic `Algebraic3` Bonsai model (`ChunkedPowerRetentionP2` +
    /// `BpMaxP4` + `BilinearGlu` + `TaperNorm` periodic anchors).
    #[cfg(test)]
    pub(crate) fn synth_algebraic3_model(with_mtp: bool, seed: &mut u64) -> BonsaiGgufModel {
        let mut model = synth_bonsai_model(with_mtp, seed);
        let cfg = &model.config;
        let anchors = AlgebraicProfile::default_anchor_barriers(cfg.num_layers);
        let attn_norm_modes = vec![NormMode::IdentityScale; cfg.num_layers];
        let post_norm_modes: Vec<NormMode> = (0..cfg.num_layers)
            .map(|l| if anchors.contains(&l) { NormMode::RmsNorm } else { NormMode::IdentityScale })
            .collect();
        let bpmax_rd: Vec<f32> = (0..cfg.num_full_attention_layers() * cfg.num_attention_heads)
            .map(|i| 48.0 + (i as f32) * 8.0)
            .collect();
        let profile = AlgebraicProfile {
            version: 1,
            stage: "algebraic3-tiny".into(),
            gdn_mixer_mode: MixerMode::ChunkedPowerRetentionP2 { chunk_size: 4 },
            attn_mixer_mode: MixerMode::BpMaxP4 { shift_c: 4.0 },
            ffn_mode: FfnMode::BilinearGlu,
            norm_policy: bonsai_model::NormPolicy::PeriodicAnchors {
                anchor_barriers: anchors,
                attn_norm_modes,
                post_norm_modes,
            },
            chunk_size: 4,
            anchor_cadence: Some(2),
            bpmax_shift_c: 4.0,
            bpmax_rd,
            mtp_attn_mode: if with_mtp { MixerMode::BpMaxP4 { shift_c: 4.0 } } else { MixerMode::SoftmaxGqa },
            mtp_ffn_mode: if with_mtp { FfnMode::BilinearGlu } else { FfnMode::SwiGlu },
            mtp_bpmax_rd: with_mtp.then(|| vec![64.0; cfg.num_attention_heads]),
        };
        let mut full_attn_slot = 0usize;
        for (l, lw) in model.layers.iter_mut().enumerate() {
            lw.attn_norm_mode = profile.attn_norm_mode(l);
            lw.post_norm_mode = profile.post_norm_mode(l);
            lw.ffn_mode = profile.ffn_mode;
            match &mut lw.mixer {
                BonsaiMixerWeights::Gdn(_) => {
                    lw.mixer_mode = profile.gdn_mixer_mode;
                }
                BonsaiMixerWeights::FullAttn(a) => {
                    lw.mixer_mode = profile.attn_mixer_mode;
                    a.bpmax_rd = profile.bpmax_rd_for_slot(full_attn_slot, cfg.num_attention_heads);
                    full_attn_slot += 1;
                }
            }
        }
        if let Some(ref mut mtp) = model.mtp {
            mtp.block.mixer_mode = profile.mtp_attn_mode;
            mtp.block.ffn_mode = profile.mtp_ffn_mode;
            if let BonsaiMixerWeights::FullAttn(ref mut a) = mtp.block.mixer {
                a.bpmax_rd = profile
                    .mtp_bpmax_rd
                    .clone()
                    .unwrap_or_else(|| vec![64.0; cfg.num_attention_heads]);
            }
        }
        model.algebraic = profile;
        model
    }

    pub(crate) fn synth_bonsai_model_with(cfg: BonsaiConfig, seed: &mut u64, synth_ptq1_weight: SynthWeight) -> BonsaiGgufModel {
        let with_mtp = cfg.mtp.is_some();
        let d = cfg.hidden_size;
        let inter = cfg.intermediate_size;
        let qkv_d = cfg.qkv_dim();
        let v_d = cfg.val_dim();
        let nh = cfg.num_attention_heads;
        let nkv = cfg.num_key_value_heads;
        let ahd = cfg.head_dim;
        let nv = cfg.linear_num_value_heads;
        let hd = cfg.linear_head_dim;

        let signs_d: Vec<i8> = (0..d).map(|i| if (i + lcg(seed) as usize) % 2 == 0 { 1 } else { -1 }).collect();
        let signs_i: Vec<i8> = (0..inter).map(|i| if (i + lcg(seed) as usize) % 2 == 0 { 1 } else { -1 }).collect();
        let mut sign_values = Vec::with_capacity(d + inter);
        sign_values.extend_from_slice(&signs_d);
        sign_values.extend_from_slice(&signs_i);
        let hadamard = PrismHadamardMeta {
            version: 2,
            block_size: cfg.hadamard_block as u32,
            transform: "normalized-sylvester-walsh-hadamard".into(),
            axis: "input-last-dimension".into(),
            sign_mode: Some("explicit".into()),
            tied_output: true,
            weight_names: Vec::new(),
            inverse_weight_names: vec!["token_embd.weight".into()],
            sign_widths: vec![d as u32, inter as u32],
            sign_values,
            gdn_v_grouped: false,
        };

        let algebraic = AlgebraicProfile::stock(&cfg);
        let make_attn = |l: usize, seed: &mut u64| -> BonsaiLayerWeights {
            BonsaiLayerWeights {
                layer_idx: l,
                attn_norm: vec![1.0; d],
                attn_norm_mode: NormMode::RmsNorm,
                mixer_mode: MixerMode::SoftmaxGqa,
                mixer: BonsaiMixerWeights::FullAttn(BonsaiAttnWeights {
                    in_proj: BonsaiFusedProj::fuse(vec![
                        synth_ptq1_weight(&format!("blk.{l}.attn_q.weight"), d, 2 * nh * ahd, 0.04, true, seed),
                        synth_ptq1_weight(&format!("blk.{l}.attn_k.weight"), d, nkv * ahd, 0.04, true, seed),
                        synth_ptq1_weight(&format!("blk.{l}.attn_v.weight"), d, nkv * ahd, 0.04, true, seed),
                    ])
                    .unwrap(),
                    attn_output: synth_ptq1_weight(&format!("blk.{l}.attn_output.weight"), nh * ahd, d, 0.04, true, seed),
                    attn_q_norm: vec![1.0; ahd],
                    attn_k_norm: vec![1.0; ahd],
                    bpmax_rd: vec![16.0; nh],
                }),
                post_attention_norm: vec![1.0; d],
                post_norm_mode: NormMode::RmsNorm,
                ffn_mode: FfnMode::SwiGlu,
                ffn_gate_up: BonsaiFusedProj::fuse(vec![
                    synth_ptq1_weight(&format!("blk.{l}.ffn_gate.weight"), d, inter, 0.04, true, seed),
                    synth_ptq1_weight(&format!("blk.{l}.ffn_up.weight"), d, inter, 0.04, true, seed),
                ])
                .unwrap(),
                ffn_down: synth_ptq1_weight(&format!("blk.{l}.ffn_down.weight"), inter, d, 0.03, true, seed),
            }
        };

        let mut layers = Vec::new();
        for l in 0..cfg.num_layers {
            if cfg.is_full_attention(l) {
                layers.push(make_attn(l, seed));
            } else {
                layers.push(BonsaiLayerWeights {
                    layer_idx: l,
                    attn_norm: vec![1.0; d],
                    attn_norm_mode: NormMode::RmsNorm,
                    mixer_mode: MixerMode::Gdn,
                    mixer: BonsaiMixerWeights::Gdn(BonsaiGdnWeights {
                        in_proj: BonsaiFusedProj::fuse(vec![
                            synth_ptq1_weight(&format!("blk.{l}.attn_qkv.weight"), d, qkv_d, 0.04, true, seed),
                            synth_ptq1_weight(&format!("blk.{l}.attn_gate.weight"), d, v_d, 0.04, true, seed),
                        ])
                        .unwrap(),
                        ssm_out: synth_ptq1_weight(&format!("blk.{l}.ssm_out.weight"), v_d, d, 0.04, true, seed),
                        ssm_conv1d: synth_f32_vec(qkv_d * cfg.linear_conv_kernel_dim, -0.3, 0.3, seed),
                        ssm_a: vec![-0.4; nv],
                        ssm_dt_bias: vec![0.1; nv],
                        ssm_alpha: synth_f32_vec(nv * d, -0.05, 0.05, seed),
                        ssm_beta: synth_f32_vec(nv * d, -0.05, 0.05, seed),
                        ssm_norm: vec![1.0; hd],
                    }),
                    post_attention_norm: vec![1.0; d],
                    post_norm_mode: NormMode::RmsNorm,
                    ffn_mode: FfnMode::SwiGlu,
                    ffn_gate_up: BonsaiFusedProj::fuse(vec![
                        synth_ptq1_weight(&format!("blk.{l}.ffn_gate.weight"), d, inter, 0.04, true, seed),
                        synth_ptq1_weight(&format!("blk.{l}.ffn_up.weight"), d, inter, 0.04, true, seed),
                    ])
                    .unwrap(),
                    ffn_down: synth_ptq1_weight(&format!("blk.{l}.ffn_down.weight"), inter, d, 0.03, true, seed),
                });
            }
        }

        let emb = synth_ptq1_weight("token_embd.weight", d, cfg.vocab_size, 0.06, true, seed);
        let mtp = if with_mtp {
            let b = cfg.num_layers;
            Some(BonsaiMtpWeights {
                layer_index: b,
                enorm: vec![1.0; d],
                hnorm: vec![1.0; d],
                eh_proj: synth_ptq1_weight("mtp.eh_proj.weight", 2 * d, d, 0.04, true, seed),
                block: make_attn(b, seed),
                shared_head_norm: vec![1.0; d],
            })
        } else {
            None
        };

        BonsaiGgufModel {
            config: cfg,
            hadamard,
            algebraic,
            layers,
            output_norm: vec![1.0; d],
            untied_token_embd_raw: None,
            token_embd_inverse_rotated: true,
            lm_head: emb,
            mtp,
            tokenizer_tokens: None,
        }
    }
}

/// A four-layer Bonsai with vocabulary 64 whose ternary weights are drawn from a seed. It is
/// the engine's test model, and what the protocol lab's public agent thinks with where the
/// registered 2B weights are absent. Its output means nothing. Every path that runs it is the
/// one the registered model runs.
pub use fixtures::synth_bonsai_model;

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    pub(crate) use super::fixtures::*;
    use std::net::TcpListener;
    use std::thread;

    use bonsai_model::{
        LocalShareMatmul, ProjDescriptor, ProjKind, ProjR, ProjectionBackend, StreamReinsPIReBackend,
    };
    use dark_3pc_core::mpc::ring::{Aw, ZmExt2};
    use dark_3pc_core::mpc::Party;
    use dark_3pc_core::net::Mesh;
    use dark_pouw::stream_reinspire::{open_y_col, verify_y_col_opening, y_col_merkle_root};
    use dreggference_wire::col_dispute::dispute58::{
        addq58, Dispute58Status, FaultKind, DISPUTE58_CLOSED_MAGIC,
    };
    use crate::stream_dispute::{Verdict, DISPUTE58_LEGACY_TX_MTU};

    /// Flip one trit of `weight` (block 0 of column 0, trit 0) by one quantization step.
    fn perturb_one_ptq1_trit(weight: &mut BonsaiPtq1Weight) {
        assert_eq!(weight.quant, BonsaiWeightQuant::Ptq1_0);
        let mut trits = [0i8; 128];
        crate::gguf_import::decode_ptq1_trit_block(&weight.raw_blocks[..26], &mut trits);
        trits[0] = if trits[0] < 1 { trits[0] + 1 } else { 0 };
        weight.raw_blocks[..26].copy_from_slice(&pack_trits_128(&trits));
    }

    #[test]
    fn tied_embeddings_share_storage_and_untied_heads_are_independent() {
        let mut model = synth_verifiable_model(47);
        let plan = |m: &BonsaiGgufModel| {
            m.verifiable_model_plan_digest(
                VerifiableTokenMode::ChunkBuf,
                BonsaiRunConfig::default().chunk_buf_config(),
                10,
                (ScaleQuantMode::ColMaxNorm7, 10),
            )
        };
        let original = model.embed(&[0, 1]).unwrap();
        let digest = plan(&model);
        assert!(std::ptr::eq(model.token_embd_raw(), model.lm_head.raw_blocks.as_slice()));

        // Recreate the old two-buffer representation without changing the plan.
        model.untied_token_embd_raw = Some(model.lm_head.raw_blocks.clone());
        assert_eq!(plan(&model), digest);
        assert!(!std::ptr::eq(model.token_embd_raw(), model.lm_head.raw_blocks.as_slice()));
        perturb_one_ptq1_trit(&mut model.lm_head);
        assert_eq!(model.embed(&[0, 1]).unwrap(), original);
        assert_ne!(plan(&model), digest);
    }

    fn synth_verifiable_model(seed: u64) -> BonsaiGgufModel {
        let mut seed = seed;
        synth_bonsai_model(false, &mut seed)
    }

    fn verifiable_run_cfg(packed_batch_rows: usize, stream_lm_head: bool) -> BonsaiRunConfig {
        BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            stream_params_override: Some(StreamParams::insecure_test(128)),
            chunk_w: 8,
            decayed_ef: true,
            act_bits: 10,
            stream_lm_head,
            crs_seed: STREAM_CRS,
            max_session_rows: 64,
            packed_batch_rows,
        }
    }

    /// Unpacked one-row-per-query sessions, the local `ColMaxNorm7` LM head, batched
    /// `setup_layers` preparation, on a 4-thread pool.
    fn verifiable_run_unpacked(model: &BonsaiGgufModel, prompt: &[u32], max_new: usize) -> VerifiableGenerationResult {
        let cfg = verifiable_run_cfg(0, false);
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        pool.install(|| {
            let mut be = InProcessStreamReinsPireBackend::new(cfg.clone());
            be.prepare_all_parallel(&model.trunk_weights()).unwrap();
            let local_lm = Some((ScaleQuantMode::ColMaxNorm7, cfg.act_bits));
            generate_greedy_verifiable(model, &mut be, prompt, max_new, &cfg, local_lm, VerifiableTokenMode::ChunkBuf)
                .unwrap()
        })
    }

    /// Packed `R = 8` ring-slot queries with fused `i16` limbs, the LM head streamed through the
    /// same encrypted path, on a 1-thread pool.
    fn verifiable_run_packed(model: &BonsaiGgufModel, prompt: &[u32], max_new: usize) -> VerifiableGenerationResult {
        let cfg = verifiable_run_cfg(8, true);
        let pool = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap();
        pool.install(|| {
            let mut be = InProcessStreamReinsPireBackend::new(cfg.clone());
            let mut weights = model.trunk_weights();
            weights.push(&model.lm_head);
            be.prepare_packed_all_parallel(&weights, 8).unwrap();
            generate_greedy_verifiable(model, &mut be, prompt, max_new, &cfg, None, VerifiableTokenMode::ChunkBuf)
                .unwrap()
        })
    }

    #[test]
    fn verifiable_whole_token_two_instances_match_bit_for_bit_and_detect_one_trit() {
        let prompt = [1u32, 5, 11, 23, 7, 19, 3];
        let max_new = 4;
        // Two models constructed independently from the same seed: no shared weight buffers.
        let model_a = synth_verifiable_model(0xB05A_7E57);
        let model_b = synth_verifiable_model(0xB05A_7E57);

        let a = verifiable_run_unpacked(&model_a, &prompt, max_new);
        let b = verifiable_run_packed(&model_b, &prompt, max_new);
        assert_eq!(a.token_proofs.len(), max_new);
        assert_eq!(a.generation.generated_tokens.len(), max_new);
        assert_eq!(a.token_proofs, b.token_proofs, "per-token activation/logit commitments must be bit-identical");
        assert_eq!(a.transcript, b.transcript, "chained DRGVTOK2 transcripts must be bit-identical");
        assert_eq!(a.transcript.verify().unwrap(), a.transcript.final_pass_digest);
        assert_eq!(a.generation.generated_tokens, b.generation.generated_tokens);
        assert_eq!(
            a.generation.final_logits.iter().map(|v| v.to_bits()).collect::<Vec<_>>(),
            b.generation.final_logits.iter().map(|v| v.to_bits()).collect::<Vec<_>>(),
        );
        for (i, (p, &t)) in a.token_proofs.iter().zip(&a.generation.generated_tokens).enumerate() {
            assert_eq!(p.token_id, t);
            assert!(p.verify_digest(), "pass {i} digest must verify under DRGVTOK2");
            if i == 0 {
                assert_eq!(p.prev_pass_digest, [0u8; 32]);
                assert_eq!(p.pos, 0);
                assert_eq!(p.input_token, *prompt.last().unwrap());
            } else {
                assert_eq!(p.prev_pass_digest, a.token_proofs[i - 1].pass_digest);
                assert_eq!(p.pos, (prompt.len() + i - 1) as u64);
                assert_eq!(p.input_token, a.token_proofs[i - 1].token_id);
            }
        }
        // Each pass commits to a different prefix, so no digest repeats across tokens.
        let mut digests: Vec<[u8; 32]> = a.token_proofs.iter().map(|p| p.activation_digest).collect();
        digests.sort();
        digests.dedup();
        assert_eq!(digests.len(), max_new);
        // The packed path really ran differently: it sent packed queries, the unpacked one did not.
        assert!(b.generation.stats.packed_queries > 0);
        assert_eq!(a.generation.stats.packed_queries, 0);

        // Tamper controls on DRGVTOK2 transcript verification: breaking any link or field fails.
        for tamper in 0..7u8 {
            let mut bad = a.transcript.clone();
            match tamper {
                0 => bad.passes[1].prev_pass_digest[0] ^= 1,
                1 => bad.passes[0].model_plan_digest[0] ^= 1,
                2 => bad.passes[1].pos = bad.passes[0].pos,
                3 => bad.passes[1].input_token ^= 1,
                4 => bad.passes[1].token_id ^= 1,
                5 => bad.passes[1].pass_digest[0] ^= 1,
                _ => bad.final_pass_digest[0] ^= 1,
            }
            assert!(bad.verify().is_err(), "tamper case {tamper} went undetected");
        }

        // Negative control: one ternary step in one layer-0 `ffn_down` weight of the second
        // instance must change model_plan_digest, every activation commitment, and every pass_digest.
        let mut model_c = synth_verifiable_model(0xB05A_7E57);
        perturb_one_ptq1_trit(&mut model_c.layers[0].ffn_down);
        assert_ne!(model_c.layers[0].ffn_down.raw_blocks, model_a.layers[0].ffn_down.raw_blocks);
        let c = verifiable_run_packed(&model_c, &prompt, max_new);
        assert_ne!(a.transcript.model_plan_digest, c.transcript.model_plan_digest);
        assert_ne!(a.transcript.final_pass_digest, c.transcript.final_pass_digest);
        for (i, (pa, pc)) in a.token_proofs.iter().zip(&c.token_proofs).enumerate() {
            assert_ne!(pa.activation_digest, pc.activation_digest, "pass {i} missed a one-trit weight change");
            assert_ne!(pa.logit_digest, pc.logit_digest, "pass {i} logits missed a one-trit weight change");
            assert_ne!(pa.pass_digest, pc.pass_digest, "pass {i} pass_digest missed a one-trit weight change");
        }
    }

    #[test]
    fn verifiable_sampled_transcript_cross_backend_bit_exact_and_non_rerollable() {
        let prompt = [1u32, 5, 11, 23];
        let max_new = 4;
        let seed_a = [0xA5u8; 32];
        let seed_b = [0x5Au8; 32];
        let temp_q16 = 65_536u32; // T = 1.0 exact
        let model_a = synth_verifiable_model(0xB05A_5A11);
        let model_b = synth_verifiable_model(0xB05A_5A11);

        let cfg_unpacked = verifiable_run_cfg(0, false);
        let local_lm = Some((ScaleQuantMode::ColMaxNorm7, cfg_unpacked.act_bits));
        let run_unpacked = |seed: [u8; 32]| {
            let mut be = InProcessStreamReinsPireBackend::new(cfg_unpacked.clone());
            be.prepare_all_parallel(&model_a.trunk_weights()).unwrap();
            generate_sampled_verifiable(
                &model_a,
                &mut be,
                &prompt,
                max_new,
                &cfg_unpacked,
                local_lm,
                VerifiableTokenMode::ChunkBuf,
                seed,
                temp_q16,
            )
            .unwrap()
        };
        let cfg_packed = verifiable_run_cfg(8, true);
        let run_packed = |seed: [u8; 32]| {
            let mut be = InProcessStreamReinsPireBackend::new(cfg_packed.clone());
            let mut weights = model_b.trunk_weights();
            weights.push(&model_b.lm_head);
            be.prepare_packed_all_parallel(&weights, 8).unwrap();
            generate_sampled_verifiable(
                &model_b,
                &mut be,
                &prompt,
                max_new,
                &cfg_packed,
                None,
                VerifiableTokenMode::ChunkBuf,
                seed,
                temp_q16,
            )
            .unwrap()
        };

        let a = run_unpacked(seed_a);
        let b = run_packed(seed_a);
        assert_eq!(a.generation.generated_tokens, b.generation.generated_tokens);
        assert_eq!(a.transcript, b.transcript);
        assert_eq!(a.transcript.sampling_seed, Some(seed_a));
        assert_eq!(a.transcript.temperature_q16, temp_q16);
        assert_eq!(a.transcript.verify().unwrap(), a.transcript.final_pass_digest);

        // Changing seed preserves pass-0 activation & logit digests and model_plan_digest,
        // while binding any diverged draw into the DRGVTOK2 chain tip.
        let c = run_unpacked(seed_b);
        assert_eq!(a.transcript.model_plan_digest, c.transcript.model_plan_digest);
        assert_eq!(a.token_proofs[0].activation_digest, c.token_proofs[0].activation_digest);
        assert_eq!(a.token_proofs[0].logit_digest, c.token_proofs[0].logit_digest);
        assert_eq!(c.transcript.verify().unwrap(), c.transcript.final_pass_digest);
        assert_eq!(c.transcript.sampling_seed, Some(seed_b));
        for (result, seed) in [(&a, seed_a), (&c, seed_b)] {
            let last = result.generation.generated_tokens.last().unwrap();
            assert_eq!(
                *last,
                sample_verifiable_token(
                    &result.generation.final_logits, &seed, (max_new - 1) as u64, temp_q16,
                ),
            );
        }
    }

    #[test]
    fn verifiable_sampled_same_tokens_still_bind_the_draw_policy() {
        let rows: [&[f32]; 3] = [&[-1000.0, 1000.0], &[1000.0, -1000.0], &[1000.0, -1000.0]];
        let temp = 65_536;
        let a = [0xA5; 32];
        let b = [0x5A; 32];
        let build = |seed, last| {
            let mut tr = VerifiablePassTranscript::new([3; 32], Some(seed), temp);
            for (i, (&row, (input, selected))) in rows.iter().zip([(7, 1), (1, 0), (0, last)]).enumerate() {
                tr.push_pass(i as u64, input, [4; 32], verifiable_logit_digest(row), selected);
            }
            tr
        };
        let left = build(a, 0);
        let right = build(b, 0);
        assert_eq!(left.verify().unwrap(), right.verify().unwrap());
        let bound = left.verify_sampling(Some(a), temp, &rows).unwrap();
        assert_ne!(bound, right.verify_sampling(Some(b), temp, &rows).unwrap());
        assert!(left.verify_sampling(Some(b), temp, &rows).is_err());
        assert!(left.verify_sampling(Some(a), temp + 1, &rows).is_err());
        assert!(left.verify_sampling(Some(a), temp, &rows[..2]).is_err());
        // A self-consistent hash chain cannot authorize a different draw.
        let wrong = build(a, 1);
        assert!(wrong.verify().is_ok());
        assert!(wrong.verify_sampling(Some(a), temp, &rows).is_err());
    }

    #[test]
    fn forward_tokens_speculative_unified_partial_rollback_and_atomic_error_rollback() {
        let mut seed = 0x59EC_0001u64;
        let model = synth_bonsai_model(false, &mut seed);
        let cfg = verifiable_run_cfg(8, false);
        let local_lm = Some((ScaleQuantMode::ColMaxNorm7, cfg.act_bits));
        let prompt = [1u32, 3, 5, 7, 9, 11]; // 6 tokens: batch of 4 crosses W=8 ChunkBuf flush!
        let cand = [2u32, 4, 6, 8];

        // 1. Both ChunkBuf and ExactFp32 speculative rollbacks match sequential forward bit-for-bit
        //    across every k_acc in 0..=cand.len(), including across a W=8 chunk flush boundary.
        for use_exact in [false, true] {
            let mut be = ClearFp32Backend::default();
            let mut base_state = if use_exact {
                BonsaiModelState::new_exact_fp32(&model.config)
            } else {
                BonsaiModelState::new_chunkbuf(&model.config, cfg.chunk_buf_config())
            };
            forward_tokens(&model, &mut be, &mut base_state, &prompt, false, local_lm).unwrap();

            for k_acc in 0..=cand.len() {
                let mut spec_state = base_state.clone();
                let spec_out = forward_tokens_speculative(
                    &model,
                    &mut be,
                    &mut spec_state,
                    &cand,
                    false,
                    local_lm,
                )
                .unwrap();
                spec_state.rollback_speculative(spec_out.checkpoint, k_acc).unwrap();

                let mut seq_state = base_state.clone();
                for &tok in &cand[..k_acc] {
                    forward_tokens(&model, &mut be, &mut seq_state, &[tok], false, local_lm).unwrap();
                }
                assert!(
                    spec_state.state_bit_eq(&seq_state, true),
                    "use_exact={use_exact} k_acc={k_acc}: unified speculative rollback diverged from sequential"
                );
                if k_acc > 0 {
                    let v = model.config.vocab_size;
                    let (_, seq_logits) = forward_tokens(
                        &model,
                        &mut be,
                        &mut base_state.clone(),
                        &cand[..k_acc],
                        false,
                        local_lm,
                    )
                    .unwrap();
                    let spec_logits = &spec_out.all_logits[(k_acc - 1) * v..k_acc * v];
                    let sb: Vec<u32> = spec_logits.iter().map(|x| x.to_bits()).collect();
                    let qb: Vec<u32> = seq_logits.iter().map(|x| x.to_bits()).collect();
                    assert_eq!(sb, qb, "use_exact={use_exact} k_acc={k_acc}: speculative logits mismatch");
                }
            }
        }

        // 2. Atomic error rollback on mid-trunk StreamReject::Direct leaves state bit-identical
        //    with zero secret-key reads.
        let mut be = InProcessStreamReinsPireBackend::new(cfg.clone());
        be.prepare_packed_all_parallel(&model.trunk_weights(), 8).unwrap();
        let mut state = BonsaiModelState::new_chunkbuf(&model.config, cfg.chunk_buf_config());
        forward_tokens(&model, &mut be, &mut state, &prompt, false, local_lm).unwrap();
        let before = state.clone();
        let sk_before = be.stats().sk_reads;
        be.set_detailed_fault_for_test(Some(InProcessFaultInjection {
            target_weight: Some(model.layers[2].ffn_down.name.clone()),
            target_query_1based: None,
            mode: InProcessFaultMode::CorruptBStarPacking { row: 2, col: 3, delta: 1 },
        }));
        let err = forward_tokens_speculative(&model, &mut be, &mut state, &cand, false, local_lm)
            .expect_err("corrupted layer-2 ffn_down must fail");
        assert!(matches!(err, InferenceError::StreamRejected(StreamReject::Direct)), "{err:?}");
        assert_eq!(be.stats().rejected_queries, 1, "faulted projection must be rejected pre-decrypt");
        assert_eq!(be.stats().rejected_sk_reads, 0, "faulted projection must perform 0 sk reads");
        assert_eq!(
            be.stats().sk_reads,
            sk_before + 11,
            "only the 11 honest projections before layer-2 ffn_down may touch sk"
        );
        assert!(state.state_bit_eq(&before, true), "atomic error rollback must restore exact pre-step state");
    }

    #[test]
    fn verifiable_mode_refuses_exact_fp32_state_fp32_lm_head_and_rope_past_exact_reduction() {
        let model = synth_verifiable_model(0xB05A_7E58);
        let cfg = verifiable_run_cfg(0, false);
        let local_lm = Some((ScaleQuantMode::ColMaxNorm7, cfg.act_bits));
        let mut be = ClearFp32Backend::default();
        let mode = VerifiableTokenMode::ChunkBuf;

        let mut exact = BonsaiModelState::new_exact_fp32(&model.config);
        let err = forward_tokens_verifiable(&model, &mut be, &mut exact, &[1], mode, false, local_lm).unwrap_err();
        assert!(err.to_string().contains("ExactFp32"), "{err}");
        assert_eq!(exact.pos, 0, "refused before any layer ran");

        let mut st = BonsaiModelState::new_chunkbuf(&model.config, cfg.chunk_buf_config());
        let err = forward_tokens_verifiable(&model, &mut be, &mut st, &[1], mode, false, None).unwrap_err();
        assert!(err.to_string().contains("f32 FMA LM head"), "{err}");
        let err = generate_greedy_verifiable(&model, &mut be, &[1], 1, &cfg, None, mode).unwrap_err();
        assert!(err.to_string().contains("f32 FMA LM head"), "{err}");

        // The attention layer's RoPE angle at this position needs |k| >= 2^20 quadrants; RoPE is
        // refused before the attention scan reads the (here deliberately unfilled) KV cache.
        let mut far = BonsaiModelState::new_chunkbuf(&model.config, cfg.chunk_buf_config());
        far.pos = 1_700_000;
        let err = forward_tokens_verifiable(&model, &mut be, &mut far, &[1], mode, false, local_lm).unwrap_err();
        assert!(err.to_string().contains("exact sin_cos reduction"), "{err}");
    }

    #[test]
    fn synthetic_bonsai_chunkbuf_stream_reinspire_parity_and_tamper_rejection() {
        let mut seed = 0xB05A_1001;
        let model = synth_bonsai_model(false, &mut seed);
        let run_cfg = BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            stream_params_override: Some(StreamParams::insecure_test(128)),
            chunk_w: 8,
            decayed_ef: true,
            act_bits: 10,
            stream_lm_head: true,
            crs_seed: STREAM_CRS,
            max_session_rows: 64,
            ..BonsaiRunConfig::default()
        };
        let prompt = [1u32, 5, 11, 23, 7, 19, 3, 29, 2]; // 9 tokens -> crosses W=8 flush!

        // 1. Cleartext exact FP32 Bonsai reference (exact FP32 weights + exact FP32 GDN)
        let mut fp32_backend = ClearFp32Backend::default();
        let ref_res = generate_greedy(&model, &mut fp32_backend, &prompt, 4, &run_cfg, true, None).unwrap();

        // 2. Confidential StreamReinsPIRe + ColMaxNorm7 + absmax B_act=10 + ChunkBuf(W=8)
        let mut stream_backend = InProcessStreamReinsPireBackend::new(run_cfg.clone());
        let mut all_w = model.trunk_weights();
        assert_eq!(all_w.len(), 16, "4-layer fused trunk has 16 projections (down from 25)");
        all_w.push(&model.lm_head);
        stream_backend.prepare_all_parallel(&all_w).unwrap();
        let conf_res = generate_greedy(
            &model,
            &mut stream_backend,
            &prompt,
            4,
            &run_cfg,
            false,
            None,
        )
        .unwrap();

        let cos = cosine_f32(&ref_res.final_logits, &conf_res.final_logits);
        assert!(cos > 0.9995, "synthetic Bonsai confidential cosine={cos:.6} too low");
        assert_eq!(
            conf_res.generated_tokens, ref_res.generated_tokens,
            "greedy multi-token generation mismatch: conf={:?} ref={:?}",
            conf_res.generated_tokens, ref_res.generated_tokens
        );
        assert!(conf_res.stats.sk_reads > 0);
        assert_eq!(conf_res.stats.stream_queries, 4 * (16 + 1));
        assert!(conf_res.stats.query_bytes > 0);

        // 3. Tamper rejection MUST abort pre-decrypt with sk_reads == 0!
        let mut tampered_backend = InProcessStreamReinsPireBackend::new(run_cfg.clone());
        tampered_backend.set_fault_injection_for_test(Some(1));
        let err = tampered_backend
            .project_rotated(&model.layers[0].ffn_gate_up.weight, &vec![0.25f32; model.config.hidden_size], 1)
            .expect_err("corrupted b* must be rejected by DirectStreamSketch");
        assert!(
            matches!(err, InferenceError::StreamRejected(StreamReject::Direct)),
            "expected StreamReject::Direct, got {err:?}"
        );
        assert_eq!(tampered_backend.stats().sk_reads, 0, "tampered response must NEVER touch secret key");
    }

    #[test]
    fn synthetic_bonsai_27b_config_64l_and_blk64_mtp_pass() {
        // Verify full 27B architectural geometry (64 layers: 48 GDN + 16 GQA, H_1024, blk.64 MTP).
        let cfg27 = BonsaiConfig::bonsai_27b();
        cfg27.validate().unwrap();
        assert_eq!(cfg27.num_layers, 64);
        assert_eq!(cfg27.num_gdn_layers(), 48);
        assert_eq!(cfg27.num_full_attention_layers(), 16);
        assert_eq!(cfg27.hadamard_block, 1024);
        assert_eq!(cfg27.mtp.as_ref().unwrap().layer_index, 64);

        // Run live blk.64 MTP speculative draft step through StreamReinsPIRe vs FP32!
        let mut seed = 0x27B0_0064;
        let model = synth_bonsai_model(true, &mut seed);
        let run_cfg = BonsaiRunConfig {
            stream_params_override: Some(StreamParams::insecure_test(128)),
            chunk_w: 32,
            act_bits: 10,
            stream_lm_head: true,
            ..BonsaiRunConfig::default()
        };
        let prompt = [2u32, 9, 14];

        let mut fp32 = ClearFp32Backend::default();
        let mut st_ref = BonsaiModelState::new_exact_fp32(&model.config);
        let (h_ref, l_ref) = forward_tokens(&model, &mut fp32, &mut st_ref, &prompt, false, None).unwrap();
        let next_tok = argmax_f32(&l_ref);
        let emb_next = model.embed(&[next_tok]).unwrap();
        let (_mh_ref, ml_ref) =
            forward_mtp(&model, &mut fp32, &mut st_ref, &emb_next, &h_ref, 1, false, None).unwrap();

        let mut sp = InProcessStreamReinsPireBackend::new(run_cfg.clone());
        let mut st_conf = BonsaiModelState::new_chunkbuf(&model.config, run_cfg.chunk_buf_config());
        let (h_conf, l_conf) = forward_tokens(&model, &mut sp, &mut st_conf, &prompt, true, None).unwrap();
        assert_eq!(argmax_f32(&l_conf), next_tok);
        let (_mh_conf, ml_conf) =
            forward_mtp(&model, &mut sp, &mut st_conf, &emb_next, &h_conf, 1, true, None).unwrap();

        let cos = cosine_f32(&ml_ref, &ml_conf);
        assert!(cos > 0.9995, "MTP blk.64 draft logit cosine={cos:.6}");
        assert_eq!(argmax_f32(&ml_conf), argmax_f32(&ml_ref), "MTP draft token parity");
    }

    #[test]
    fn tcp_dark_pouw_worker_protocol_roundtrip_and_receipt_verify() {
        let mut seed = 0xD901_2026;
        let w = synth_ptq1_weight("blk.0.ffn_gate.weight", 256, 128, 0.05, true, &mut seed);
        let iw = w.to_col_max_norm7_int_weight().unwrap();
        let params = StreamParams::insecure_test(128);
        let crs = STREAM_CRS;
        let q_bits = stream_q_bits();
        let worker_seed = [0x5Au8; 57];
        let worker_pk = Ed448SigningKey::from_seed(worker_seed).verifying_key().0;

        // Verify strict 114-hex Ed448 pubkey parsing & rejection of 32-byte or non-canonical keys.
        let pk_hex = hex_encode_bytes(&worker_pk);
        assert_eq!(pk_hex.len(), 114);
        assert_eq!(parse_dpw_worker_pubkey_hex(&pk_hex).unwrap(), worker_pk);
        assert!(parse_dpw_worker_pubkey_hex(&"aa".repeat(32)).is_err());
        assert!(parse_dpw_worker_pubkey_hex(&"11".repeat(57)).is_err());

        // Spawn a local TCP mock implementing exact DPW1 framing + StreamServerLayer + 315 B Ed448 WorkerReceipt.
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let iw_srv = iw.clone();
        let handle = thread::spawn(move || {
            let (mut sock, _) = listener.accept().unwrap();
            let mut srv_layer: Option<(u64, StreamServerLayer, [u8; 32])> = None;
            let mut last_ksks: Vec<KskUpload> = Vec::new();
            let mut seq = 0u64;
            while let Ok((mtype, payload)) = dpw_read_frame(&mut sock) {
                match mtype {
                    DPW_MSG_HELLO => {
                        let mut out = Vec::new();
                        dpw_put_str(&mut out, "mock-dpw1-cpu");
                        out.extend_from_slice(&worker_pk);
                        out.extend_from_slice(&[0u8; 32]); // per-group manifest root
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    DPW_MSG_REGISTER => {
                        let gid = u64::from_le_bytes(payload[1..9].try_into().unwrap());
                        let layer_id = u64::from_le_bytes(payload[66..74].try_into().unwrap());
                        let (sl, _) = StreamServerLayer::setup(&params, &crs, layer_id, &iw_srv, 64).unwrap();
                        let wd = dpw_wire_weight_digest_i8(&iw_srv.w, iw_srv.k, iw_srv.n);
                        let mr = compute_dpw_group_manifest_root(gid, &params, &crs, layer_id, &iw_srv.name, iw_srv.k, iw_srv.n, &wd);
                        srv_layer = Some((layer_id, sl, mr));
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &1.0f64.to_le_bytes()).unwrap();
                    }
                    DPW_MSG_SESSION => {
                        let rows = u32::from_le_bytes(payload[53..57].try_into().unwrap()) as usize;
                        let row_bytes = (params.ell * params.n * q_bits as usize).div_ceil(8);
                        last_ksks.clear();
                        for r in 0..rows {
                            let slice = &payload[57 + r * row_bytes..57 + (r + 1) * row_bytes];
                            let flat = unpack_bits(slice, q_bits, params.ell * params.n).unwrap();
                            let b = flat.chunks_exact(params.n).map(|c| c.to_vec()).collect();
                            last_ksks.push(KskUpload { b });
                        }
                    }
                    DPW_MSG_STREAM_QUERY => {
                        let query_sha256: [u8; 32] = Sha256::digest(&payload).into();
                        let rows = u32::from_le_bytes(payload[16..20].try_into().unwrap()) as usize;
                        let (layer_id, ref sl, mroot) = srv_layer.as_ref().unwrap();
                        let b_mod = unpack_bits(&payload[20..], q_bits, rows * iw_srv.k).unwrap();
                        let b_centered: Vec<i64> = b_mod.into_iter().map(center_q_stream).collect();
                        let q = StreamQuery { layer: *layer_id, rows, k: iw_srv.k, b: b_centered };
                        let (resp, rec, _) = sl.respond(&iw_srv, &q, &last_ksks).unwrap();
                        let padded_cols = sl.public.blocks() * params.n;
                        let mut bs_pad = vec![0u64; rows * padded_cols];
                        for r in 0..rows {
                            bs_pad[r * padded_cols..r * padded_cols + iw_srv.n]
                                .copy_from_slice(&resp.b_star[r * iw_srv.n..(r + 1) * iw_srv.n]);
                        }
                        let bs_packed = pack_bits(&bs_pad, q_bits);
                        let b_star_sha256: [u8; 32] = Sha256::digest(&bs_packed).into();
                        let y_root = y_col_merkle_root(rows, iw_srv.n, rec.y());
                        seq += 1;
                        let mut rc = WorkerReceipt {
                            manifest_root: *mroot,
                            layer_idx: *layer_id,
                            query_sha256,
                            b_star_sha256,
                            y_col_merkle_root: y_root,
                            seq,
                            worker_pubkey: [0u8; 57],
                            signature: [0u8; 114],
                        };
                        rc.sign_with_seed(&worker_seed);
                        let rc_wire = rc.to_bytes();
                        assert_eq!(rc_wire.len(), 315);
                        let mut out = Vec::new();
                        out.extend_from_slice(&0.5f64.to_le_bytes());
                        out.extend_from_slice(&0.1f64.to_le_bytes());
                        out.extend_from_slice(&0.2f64.to_le_bytes());
                        out.extend_from_slice(&bs_packed);
                        out.extend_from_slice(&rc_wire);
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    DPW_MSG_RECEIPT_INFO => {
                        let mut out = Vec::new();
                        out.extend_from_slice(&worker_pk);
                        out.push(0u8);
                        out.extend_from_slice(&[0u8; 32]);
                        out.extend_from_slice(&seq.to_le_bytes());
                        out.extend_from_slice(&64u32.to_le_bytes());
                        out.extend_from_slice(&(seq as u32).to_le_bytes());
                        assert_eq!(out.len(), 106);
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    _ => break,
                }
            }
        });

        let cfg = BonsaiRunConfig {
            stream_params_override: Some(params),
            act_bits: 10,
            ..BonsaiRunConfig::default()
        };
        let mut client = TcpDarkPouwWorkerBackend::connect(&addr, cfg, worker_pk).unwrap();
        assert_eq!(client.worker_info.backend, "mock-dpw1-cpu");
        let x = synth_f32_vec(2 * 256, -1.5, 1.5, &mut seed);
        let y_tcp = client.project_rotated(&w, &x, 2).unwrap();
        let y_ref = w.apply_fp32_rows(&x, 2).unwrap();
        let cos = cosine_f32(&y_ref, &y_tcp);
        assert!(cos > 0.9999, "TCP DPW1 worker cosine={cos:.6}");
        assert_eq!(client.stats().verified_receipts, 1);
        assert!(client.stats().query_bytes > 0);
        assert!(client.last_receipt.unwrap().verify_strict());
        let (pk, last_seq, cap, sz) = client.receipt_info().unwrap();
        assert_eq!((pk, last_seq, cap, sz), (worker_pk, 1, 64, 1));
        drop(client);
        handle.join().unwrap();
    }

    #[test]
    fn node_3pc_stream_reinspire_executor_in_bonsai_model() {
        // Test plugging Node3pcStreamReinsPireExecutor into bonsai-model's 3PC StreamReinsPIReBackend<E>
        // over ZmExt2 across 3 parties on realistic non-power-of-two small Bonsai scales (0.003..0.05)
        // spanning >16x across columns (where coarse scale_shift=8 collapsed 0.003 -> 1 with ~30% error!),
        // verifying active MAC2 and tight per-column ColMaxNorm7 parity against LocalShareMatmul!
        let (k, n, t) = (256usize, 64usize, 2usize);
        let ng = k / GROUP;
        let mut seed = 0x39C0_1234u64;
        let codes: Vec<i8> = (0..n * k).map(|_| (lcg(&mut seed) % 3) as i8 - 1).collect();
        let fq_scale = (1u64 << bonsai_model::layer::FQ) as f64;
        // Realistic small Bonsai group scales in [0.003, 0.05], deliberately NOT multiples of 2^-8.
        let col_bases = [0.0031f64, 0.0057, 0.0113, 0.0197, 0.0319, 0.0483];
        let mut q_scales = Vec::with_capacity(n * ng);
        for row in 0..n {
            let base = col_bases[row % col_bases.len()];
            for g in 0..ng {
                let jitter = if g == 0 { 1.0 } else { 0.72 + 0.25 * ((lcg(&mut seed) % 100) as f64 / 100.0) };
                let d = base * jitter;
                q_scales.push((d * fq_scale).round() as i128);
            }
        }
        let signs = vec![1i8; k];
        let frot = 128usize.trailing_zeros() / 2;
        let desc = ProjDescriptor {
            layer: 0,
            kind: ProjKind::GdnOut,
            in_dim: k,
            out_dim: n,
            hadamard_block: 128,
            in_frac: 16,
            out_frac: 24,
            out_vb: 16 + frot + bonsai_model::layer::FQ + 6,
            out_shift: (16 + frot + bonsai_model::layer::FQ) - 24,
        };
        // Non-trivial fractional activations (NOT multiples of 2^act_shift!).
        let x_vals: Vec<i128> = (0..t * k)
            .map(|_| (lcg(&mut seed) % 131_072) as i128 - 65_536)
            .collect();

        let (meshes, _clients) = Mesh::local_three().expect("local_three");
        let params = StreamParams::insecure_test(128);
        let mut handles = Vec::new();
        for mesh in meshes {
            let codes_c = codes.clone();
            let q_c = q_scales.clone();
            let signs_c = signs.clone();
            let x_c = x_vals.clone();
            handles.push(thread::spawn(move || {
                let id = mesh.id;
                let pair: [[u8; 32]; 3] = std::array::from_fn(|j| {
                    if j == id {
                        [0u8; 32]
                    } else {
                        [(id.min(j) * 13 + id.max(j)) as u8 + 17; 32]
                    }
                });
                let own = [id as u8 + 83; 32];
                let mut p = Party::new(mesh, pair, own);
                let proj = ProjR {
                    n,
                    k,
                    codes: Codes::I8(codes_c),
                    q: q_c,
                    signs: signs_c,
                };
                let x_aw = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &x_c));
                let y_local = LocalShareMatmul.project(&mut p, desc, &proj, &x_aw, t);
                let exec = Node3pcStreamReinsPireExecutor::new(params);
                let mut stream_be = StreamReinsPIReBackend::new(exec);
                let y_stream = stream_be.project(&mut p, desc, &proj, &x_aw, t);
                // A second token through the same projection reuses the prepared layer and sketch.
                let y_stream2 = stream_be.project(&mut p, desc, &proj, &x_aw, t);
                let (zl, mzl) = p.open_any_r::<ZmExt2>(2, &y_local, "local");
                let (zs, mzs) = p.open_any_r::<ZmExt2>(2, &y_stream, "stream");
                let (zs2, mzs2) = p.open_any_r::<ZmExt2>(2, &y_stream2, "stream2");
                if p.id != 2 {
                    p.record_r::<ZmExt2>(2, &zl, &mzl);
                    p.record_r::<ZmExt2>(2, &zs, &mzs);
                    p.record_r::<ZmExt2>(2, &zs2, &mzs2);
                }
                p.flush();
                let ex = &stream_be.executor;
                (p.id, zl, zs, zs2, ex.queries_run, ex.layer_setups, ex.sk_reads)
            }));
        }
        let mut results = Vec::new();
        for h in handles {
            results.push(h.join().unwrap());
        }
        let to_real = |a: u64| -> f32 {
            let s = if a > dreggference_wire::P61 / 2 {
                a as i128 - dreggference_wire::P61 as i128
            } else {
                a as i128
            };
            (s as f64 / (1u64 << 24) as f64) as f32
        };
        for (pid, zl, zs, zs2, q_run, layer_setups, sk_reads) in results {
            assert_eq!(q_run, 2, "ColMaxNorm7 executes in a single IntWeight plane per token");
            assert_eq!(layer_setups, 1, "the second token reuses the prepared layer");
            assert!(sk_reads >= 2);
            if pid != 2 {
                assert_eq!(zl.len(), t * n);
                assert_eq!(zs.len(), t * n);
                let rl: Vec<f32> = zl.iter().map(|&(a, _)| to_real(a)).collect();
                let rs: Vec<f32> = zs.iter().map(|&(a, _)| to_real(a)).collect();
                let rs2: Vec<f32> = zs2.iter().map(|&(a, _)| to_real(a)).collect();
                let cos = cosine_f32(&rl, &rs);
                assert!(
                    cos > 0.9999,
                    "party {pid}: realistic 0.003..0.05 ColMaxNorm7 3PC cosine={cos:.6} too low"
                );
                let cos2 = cosine_f32(&rl, &rs2);
                assert!(cos2 > 0.9999, "party {pid}: cached-layer token cosine={cos2:.6} too low");
                // Specifically verify the tiniest 0.0031 scale columns (row % 6 == 0) stay accurate!
                let mut tiny_l = Vec::new();
                let mut tiny_s = Vec::new();
                for r in 0..t {
                    for col in (0..n).step_by(col_bases.len()) {
                        tiny_l.push(rl[r * n + col]);
                        tiny_s.push(rs[r * n + col]);
                    }
                }
                let tiny_cos = cosine_f32(&tiny_l, &tiny_s);
                assert!(
                    tiny_cos > 0.9995,
                    "party {pid}: tiny-scale (0.0031) columns cosine={tiny_cos:.6} too low"
                );
            }
        }
    }

    #[test]
    fn malformed_gguf_f32_shapes_and_nan_return_err_without_panicking() {
        assert_eq!(argmax_f32(&[f32::NAN, 1.5, 3.0, f32::NAN]), 2);
        assert_eq!(argmax_f32(&[f32::NAN, f32::NAN]), 0);

        let dir = tempfile::tempdir().unwrap();
        let write_minimal = |path: &Path, norm_len: u64, norm_val: f32| {
            let mut h = Vec::new();
            let put_str = |v: &mut Vec<u8>, s: &str| {
                v.extend_from_slice(&(s.len() as u64).to_le_bytes());
                v.extend_from_slice(s.as_bytes());
            };
            h.extend_from_slice(b"GGUF");
            h.extend_from_slice(&3u32.to_le_bytes());
            h.extend_from_slice(&1u64.to_le_bytes()); // 1 tensor: blk.0.attn_norm.weight
            h.extend_from_slice(&12u64.to_le_bytes());
            put_str(&mut h, "general.architecture");
            h.extend_from_slice(&8u32.to_le_bytes());
            put_str(&mut h, "qwen35");
            for (k, v) in [
                ("qwen35.block_count", 1u32),
                ("qwen35.embedding_length", 128),
                ("qwen35.feed_forward_length", 128),
                ("qwen35.attention.head_count", 2),
                ("qwen35.attention.head_count_kv", 1),
                ("qwen35.attention.key_length", 64),
                ("qwen35.rope.dimension_count", 16),
                ("qwen35.ssm.state_size", 64),
                ("qwen35.ssm.group_count", 2),
                ("qwen35.ssm.time_step_rank", 2),
                ("prism.hadamard.block_size", 128),
            ] {
                put_str(&mut h, k);
                h.extend_from_slice(&4u32.to_le_bytes());
                h.extend_from_slice(&v.to_le_bytes());
            }
            // Tensor descriptor: blk.0.attn_norm.weight with wrong length or NaN!
            put_str(&mut h, "blk.0.attn_norm.weight");
            h.extend_from_slice(&1u32.to_le_bytes());
            h.extend_from_slice(&norm_len.to_le_bytes());
            h.extend_from_slice(&0u32.to_le_bytes()); // F32
            h.extend_from_slice(&0u64.to_le_bytes());
            while h.len() % 32 != 0 {
                h.push(0);
            }
            for _ in 0..norm_len {
                h.extend_from_slice(&norm_val.to_le_bytes());
            }
            std::fs::write(path, h).unwrap();
        };

        let bad_len = dir.path().join("bad_norm_len.gguf");
        write_minimal(&bad_len, 7, 1.0);
        let err = BonsaiGgufModel::load(&bad_len, false).expect_err("wrong F32 norm length must return Err");
        assert!(err.to_string().contains("length 7 != expected 128"), "got: {err}");

        let nan_norm = dir.path().join("nan_norm.gguf");
        write_minimal(&nan_norm, 128, f32::NAN);
        let err2 = BonsaiGgufModel::load(&nan_norm, false).expect_err("NaN F32 norm must return Err");
        assert!(err2.to_string().contains("non-finite"), "got: {err2}");
    }

    fn median_ms(mut v: Vec<f64>) -> f64 {
        v.sort_by(f64::total_cmp);
        v[v.len() / 2]
    }

    #[test]
    #[ignore = "benchmark: 2B-shaped 4-layer in-process StreamReinsPIRe (Everyday80) decode"]
    fn bench_2b_shaped_inprocess_decode() {
        let mut cfg = BonsaiConfig::bonsai_2b();
        cfg.num_layers = 4;
        cfg.vocab_size = 4096;
        cfg.mtp = None;
        let mut seed = 0xBE4C_0001u64;
        let model = synth_bonsai_model_with(cfg, &mut seed, synth_ptq1_weight_fast);
        let run_cfg = BonsaiRunConfig::default();
        let mut be = InProcessStreamReinsPireBackend::new(run_cfg.clone());
        let t0 = Instant::now();
        let trunk = model.trunk_weights();
        be.prepare_all_parallel(&trunk).unwrap();
        let setup_ms = t0.elapsed().as_secs_f64() * 1e3;
        let mut st = BonsaiModelState::new_chunkbuf(&model.config, run_cfg.chunk_buf_config());
        let lmq = Some((ScaleQuantMode::ColMaxNorm7, 10));
        let (_, mut logits) = forward_tokens(&model, &mut be, &mut st, &[11, 7, 3, 5], false, lmq).unwrap();
        let s0 = be.stats();
        let steps = 6;
        let mut wall = Vec::new();
        for _ in 0..steps {
            let tok = argmax_f32(&logits);
            let t = Instant::now();
            logits = forward_tokens(&model, &mut be, &mut st, &[tok], false, lmq).unwrap().1;
            wall.push(t.elapsed().as_secs_f64() * 1e3);
        }
        let s1 = be.stats();
        let per = |a: usize, b: usize| (b - a) as f64 / steps as f64;
        println!(
            "BENCH decode2b4l: matrices={} setup_ms={setup_ms:.0} queries/tok={} limbs/tok={} query_bytes/tok={} prestage_ms/tok={:.1} infer_ms/tok={:.1} wall_ms/tok_median={:.1} last_token={}",
            trunk.len(),
            per(s0.stream_queries, s1.stream_queries),
            per(s0.total_limbs, s1.total_limbs),
            per(s0.query_bytes, s1.query_bytes),
            (s1.prestage_ms - s0.prestage_ms) / steps as f64,
            (s1.infer_ms - s0.infer_ms) / steps as f64,
            median_ms(wall),
            argmax_f32(&logits),
        );
    }

    #[test]
    #[ignore = "benchmark: Node3pcStreamReinsPireExecutor::matvec_mod_q per-token cost (Everyday80)"]
    fn bench_3pc_executor_matvec_per_token() {
        for (k, n) in [(2048usize, 2048usize), (2048, 6144)] {
            let ng = k / GROUP;
            let mut seed = 0xBE4C_0003u64;
            let codes: Vec<i8> = (0..n * k).map(|_| (lcg(&mut seed) % 3) as i8 - 1).collect();
            let q: Vec<i128> = (0..n * ng).map(|_| (lcg(&mut seed) % 4000) as i128 + 100).collect();
            let proj = ProjR { n, k, codes: Codes::I8(codes), q, signs: vec![1i8; k] };
            let desc = ProjDescriptor {
                layer: 0,
                kind: ProjKind::GdnOut,
                in_dim: k,
                out_dim: n,
                hadamard_block: 512,
                in_frac: 16,
                out_frac: 24,
                out_vb: 50,
                out_shift: 8,
            };
            let mut ex = Node3pcStreamReinsPireExecutor::new(SecurityTier::Everyday80.stream_profile().params());
            let x: Vec<u64> = (0..k).map(|_| lcg(&mut seed) % ex.modulus).collect();
            let mut ms = Vec::new();
            for _ in 0..4 {
                let t = Instant::now();
                let y = ex.matvec_mod_q(desc, &proj, &x, 1);
                ms.push(t.elapsed().as_secs_f64() * 1e3);
                assert_eq!(y.len(), n);
            }
            println!("BENCH 3pc_matvec k={k} n={n}: per-call ms = {:?}", ms.iter().map(|v| v.round()).collect::<Vec<_>>());
        }
    }

    #[test]
    #[ignore = "benchmark: client-local lm_head (2048 x 248320), FWHT, PTQ1_0 trit decode"]
    fn bench_local_lm_head_fwht_and_decode() {
        let mut seed = 0xBE4C_0004u64;
        let lm = synth_ptq1_weight_fast("output.weight", 2048, 248_320, 0.05, true, &mut seed);
        let x = synth_f32_vec(2048, -3.0, 3.0, &mut seed);
        let mut cq = Vec::new();
        let mut fp = Vec::new();
        let mut sink = 0f32;
        for _ in 0..5 {
            let t = Instant::now();
            sink += lm.apply_col_quant_rows(&x, 1, ScaleQuantMode::ColMaxNorm7, 10).unwrap()[17];
            cq.push(t.elapsed().as_secs_f64() * 1e3);
            let t = Instant::now();
            sink += lm.apply_fp32_rows(&x, 1).unwrap()[17];
            fp.push(t.elapsed().as_secs_f64() * 1e3);
        }
        println!("BENCH lm_head col_quant_ms_median={:.1} fp32_ms_median={:.1} (sink {sink})", median_ms(cq), median_ms(fp));

        for (width, block) in [(2048usize, 512usize), (5120, 1024)] {
            let signs: Vec<i8> = (0..width).map(|i| if (i * 7 + 3) % 5 < 2 { -1 } else { 1 }).collect();
            let mut v = synth_f32_vec(width, -1.0, 1.0, &mut seed);
            let iters = 20_000;
            let t = Instant::now();
            for _ in 0..iters {
                signed_fwht_f32(std::hint::black_box(&mut v), &signs, block);
            }
            let us = t.elapsed().as_secs_f64() * 1e6 / iters as f64;
            println!("BENCH fwht width={width} block={block}: {us:.2} us/row (v0 {})", v[0]);
        }

        let blocks = &lm.raw_blocks[..28 * 1_000_000];
        let mut trits = [0i8; 128];
        let mut acc = 0i64;
        let t = Instant::now();
        for blk in blocks.chunks_exact(28) {
            crate::gguf_import::decode_ptq1_trit_block(std::hint::black_box(&blk[..26]), &mut trits);
            acc += i64::from(std::hint::black_box(&trits)[blk[0] as usize % 128]);
        }
        let ns = t.elapsed().as_secs_f64() * 1e9 / 1e6;
        println!("BENCH trit_decode: {ns:.1} ns/block (acc {acc})");
    }

    /// Three same-input parts with distinct widths and per-column scale ranges, and their fusion.
    fn synth_fused_qkv(seed: &mut u64) -> (Vec<BonsaiPtq1Weight>, BonsaiFusedProj) {
        let parts = vec![
            synth_ptq1_weight("blk.3.attn_q.weight", 256, 96, 0.04, true, seed),
            synth_ptq1_weight("blk.3.attn_k.weight", 256, 32, 0.011, true, seed),
            synth_ptq1_weight("blk.3.attn_v.weight", 256, 40, 0.07, true, seed),
        ];
        let fused = BonsaiFusedProj::fuse(parts.clone()).unwrap();
        (parts, fused)
    }

    fn bits(v: &[f32]) -> Vec<u32> {
        v.iter().map(|x| x.to_bits()).collect()
    }

    #[test]
    fn fused_projection_is_bit_exact_on_every_backend_with_one_query() {
        let mut seed = 0xF05E_0001u64;
        let (parts, fused) = synth_fused_qkv(&mut seed);
        assert_eq!(fused.weight.name, "blk.3.attn_q.weight+blk.3.attn_k.weight+blk.3.attn_v.weight");
        assert_eq!((fused.weight.k, fused.weight.n), (256, 168));
        let rows = 3;
        let x = synth_f32_vec(rows * 256, -2.0, 2.0, &mut seed);

        // Clear FP32 and local ColMaxNorm7 x absmax: fused columns == parts side by side, bit for bit.
        let [q, k, v] = fused.split_rows(&fused.weight.apply_fp32_rows(&x, rows).unwrap(), rows).unwrap();
        for (part, got) in parts.iter().zip([&q, &k, &v]) {
            assert_eq!(bits(got), bits(&part.apply_fp32_rows(&x, rows).unwrap()), "fp32 {}", part.name);
        }
        let mode = ScaleQuantMode::ColMaxNorm7;
        let yq = fused.weight.apply_col_quant_rows(&x, rows, mode, 10).unwrap();
        let [q, k, v] = fused.split_rows(&yq, rows).unwrap();
        for (part, got) in parts.iter().zip([&q, &k, &v]) {
            let want = part.apply_col_quant_rows(&x, rows, mode, 10).unwrap();
            assert_eq!(bits(got), bits(&want), "col-quant {}", part.name);
        }

        // The ColMaxNorm7 IntWeight (what W commitments, digests and Dispute58 column trees are built from)
        // is the parts' columns side by side: same codes, same per-column scales and norms.
        let fiw = fused.weight.to_col_max_norm7_int_weight().unwrap();
        let mut off = 0;
        for part in &parts {
            let piw = part.to_col_max_norm7_int_weight().unwrap();
            for kk in 0..piw.k {
                assert_eq!(&fiw.w[kk * fiw.n + off..kk * fiw.n + off + piw.n], &piw.w[kk * piw.n..(kk + 1) * piw.n]);
            }
            assert_eq!(&fiw.col_scale[off..off + piw.n], &piw.col_scale[..]);
            assert!(piw.col_l1_max <= fiw.col_l1_max && piw.col_l2sq_max <= fiw.col_l2sq_max);
            off += piw.n;
        }

        // Confidential StreamReinsPIRe: one query for the group, decrypting to the exact same outputs.
        let run_cfg = BonsaiRunConfig {
            stream_params_override: Some(StreamParams::insecure_test(128)),
            act_bits: 10,
            max_session_rows: 64,
            ..BonsaiRunConfig::default()
        };
        let mut fused_be = InProcessStreamReinsPireBackend::new(run_cfg.clone());
        let y_fused = fused_be.project_rotated(&fused.weight, &x, rows).unwrap();
        assert_eq!(fused_be.stats().stream_queries, 1);
        let mut parts_be = InProcessStreamReinsPireBackend::new(run_cfg.clone());
        let [q, k, v] = fused.split_rows(&y_fused, rows).unwrap();
        for (part, got) in parts.iter().zip([&q, &k, &v]) {
            let want = parts_be.project_rotated(part, &x, rows).unwrap();
            assert_eq!(bits(got), bits(&want), "StreamReinsPIRe {}", part.name);
        }
        assert_eq!(parts_be.stats().stream_queries, 3);
        assert!(fused_be.stats().query_bytes > 0);
        assert!(fused_be.stats().query_bytes < parts_be.stats().query_bytes);

        // Wavefront path: the fused group is prestaged and served like any other matrix.
        let mut wave_be = InProcessStreamReinsPireBackend::new(run_cfg.clone());
        wave_be.prepare_all_parallel(&[&fused.weight]).unwrap();
        wave_be.begin_step(rows).unwrap();
        let y_wave = wave_be.project_rotated(&fused.weight, &x, rows).unwrap();
        assert_eq!(bits(&y_wave), bits(&y_fused));
        assert_eq!(wave_be.stats().query_bytes, fused_be.stats().query_bytes);

        // DisputeBackedStreamBackend: fused group registers, attests, and matches bit-for-bit in 1 query.
        let dispute_cfg = StreamDisputeConfig {
            channel: [0xD1; 32],
            model_id: 77,
            fee_per_query: 100,
            client_sk: SigningKey::from_bytes(&[0x33; 32]),
            current_slot: 1000,
            max_slot_skew: 16,
            expected_mldsa44_pk_hash: None,
            retain_honest_evidence: false,
        };
        let mut dispute_be = DisputeBackedStreamBackend::new(
            run_cfg.clone(),
            dispute_cfg,
            SigningKey::from_bytes(&[0x44; 32]),
        );
        dispute_be.prepare_all_parallel(&[&fused.weight]).unwrap();
        dispute_be.begin_step(rows).unwrap();
        let y_disp = dispute_be.project_rotated(&fused.weight, &x, rows).unwrap();
        assert_eq!(bits(&y_disp), bits(&y_fused));
        assert_eq!(dispute_be.stats().stream_queries, 1);
        assert_eq!(dispute_be.stats().verified_stream_receipts, 1);
        assert_eq!(dispute_be.stats().query_bytes, fused_be.stats().query_bytes);

        // GrieflessBonsaiBackend: fused group registers, prestages, and matches bit-for-bit in 1 query.
        let worker = InProcessBonsaiStreamWorker::new(SigningKey::from_bytes(&[0x55; 32]), 77);
        let failover_cfg = FailoverConfig {
            params: run_cfg.stream_params(),
            crs: run_cfg.crs_seed,
            rows: 1,
            channel: [0xD2; 32],
            model_id: 77,
            fee: 100,
            max_skew: 16,
            deadline: Duration::from_secs(30),
            suspect_cooldown: Duration::from_secs(30),
            hedge_after: None,
        };
        let mut pool_be = GrieflessBonsaiBackend::new(
            run_cfg,
            failover_cfg,
            SigningKey::from_bytes(&[0x33; 32]),
            vec![worker],
            1000,
        )
        .unwrap();
        pool_be.prepare_all_parallel(&[&fused.weight]).unwrap();
        pool_be.begin_step(rows).unwrap();
        let y_pool = pool_be.project_rotated(&fused.weight, &x, rows).unwrap();
        assert_eq!(bits(&y_pool), bits(&y_fused));
        assert_eq!(pool_be.stats().stream_queries, 1);
        // The pool sends as many rows as its bucket has, so that no worker sees how many there are.
        let (sent, frame) = (pool_be.bucket_rows(rows), 8);
        assert_eq!(sent, 4);
        assert_eq!((pool_be.stats().query_bytes - frame) * rows, (fused_be.stats().query_bytes - frame) * sent);
    }

    #[test]
    fn fused_response_y_columns_open_against_one_receipt_root() {
        // A slashing dispute opens single Y columns of a receipt: on a fused group the opening of fused
        // column `off + j` carries part `i`'s column `j`, under the one root the worker signed.
        let mut seed = 0xF05E_0002u64;
        let (parts, fused) = synth_fused_qkv(&mut seed);
        let params = StreamParams::insecure_test(128);
        let iw = fused.weight.to_col_max_norm7_int_weight().unwrap();
        let (server, mask_public) = StreamServerLayer::setup(&params, &STREAM_CRS, 7, &iw, 8).unwrap();
        let lp = server.public;
        let sketch = DirectStreamSketch::build(&lp, &iw, &SeedSource::OsEntropy).unwrap();
        let rows = 2;
        let amp = lp.x_abs_max().clamp(1, 5);
        let x: Vec<i8> = (0..rows * iw.k).map(|_| ((lcg(&mut seed) % (2 * amp as u64 + 1)) as i64 - amp) as i8).collect();
        let session = StreamSession::new(&params, &STREAM_CRS, rows, &SeedSource::OsEntropy).unwrap();
        let (query, pending) = session.encrypt(&lp, &x).unwrap();
        let (resp, rec, _) = server.respond(&iw, &query, session.upload()).unwrap();
        let root = y_col_merkle_root(rows, iw.n, rec.y());
        let y = session.verify_and_decrypt(pending, &lp, &resp, &mask_public, &sketch).unwrap();

        let mut off = 0;
        for part in &parts {
            let piw = part.to_col_max_norm7_int_weight().unwrap();
            for j in [0, piw.n / 2, piw.n - 1] {
                let col = off + j;
                let op = open_y_col(1, rows, iw.n, rec.y(), col as u32).unwrap();
                assert!(verify_y_col_opening(&root, &op), "{} column {j}", part.name);
                for r in 0..rows {
                    let exact: i64 = (0..piw.k).map(|kk| i64::from(x[r * piw.k + kk]) * i64::from(piw.w[kk * piw.n + j])).sum();
                    assert_eq!(y[r * iw.n + col], exact, "{} row {r} column {j}", part.name);
                }
            }
            off += piw.n;
        }
    }

    #[test]
    fn fusing_mismatched_inputs_is_refused() {
        let mut seed = 0xF05E_0003u64;
        let a = synth_ptq1_weight("blk.0.ffn_gate.weight", 256, 32, 0.04, true, &mut seed);
        let b = synth_ptq1_weight("blk.0.ffn_up.weight", 256, 32, 0.04, false, &mut seed);
        let c = synth_ptq1_weight("blk.0.ffn_down.weight", 128, 32, 0.04, true, &mut seed);
        assert!(BonsaiFusedProj::fuse(vec![a.clone(), b]).is_err());
        assert!(BonsaiFusedProj::fuse(vec![a, c]).is_err());
        assert!(BonsaiFusedProj::fuse(Vec::new()).is_err());
    }

    #[test]
    fn trunk_issues_four_queries_per_layer() {
        let mut seed = 0xF05E_0004u64;
        let model = synth_bonsai_model(true, &mut seed);
        let layers = model.config.num_layers;
        assert_eq!(model.trunk_weights().len(), 4 * (layers + 1) + 1);
        assert_eq!(model.worker_weights(false, false).len(), 4 * layers);
        let with_head = model.worker_weights(false, true);
        assert_eq!(with_head.len(), 4 * layers + 1);
        assert!(core::ptr::eq(*with_head.last().unwrap(), &model.lm_head));
        let run_cfg = BonsaiRunConfig {
            stream_params_override: Some(StreamParams::insecure_test(128)),
            act_bits: 10,
            stream_lm_head: false,
            max_session_rows: 64,
            ..BonsaiRunConfig::default()
        };
        let mut be = InProcessStreamReinsPireBackend::new(run_cfg.clone());
        be.prepare_all_parallel(&model.trunk_weights()).unwrap();
        let mut st = BonsaiModelState::new_chunkbuf(&model.config, run_cfg.chunk_buf_config());
        forward_tokens(&model, &mut be, &mut st, &[3, 1, 4], false, None).unwrap();
        assert_eq!(be.stats().stream_queries, 4 * layers);
        assert!(be.stats().query_bytes > 0);
    }

    /// Independent stock cleartext `llama.cpp` (`llama-dark-pouw`, CPU, Prism `PTQ1_0` + Hadamard)
    /// reference greedy tokens and top-10 logits for `Ternary-Bonsai-2-2B-PTQ1_0.gguf` on prompt
    /// `"The capital of France is"` (`[760, 6511, 314, 9338, 369]`).
    const LLAMA_CPP_BONSAI_2B_PROMPT: [u32; 5] = [760, 6511, 314, 9338, 369];
    const LLAMA_CPP_BONSAI_2B_GREEDY_4: [u32; 4] = [11751, 13, 198, 760]; // " Paris.\nThe"
    const LLAMA_CPP_BONSAI_2B_TOP10: [[(u32, f32); 10]; 4] = [
        // Step 0 (after prefill [760, 6511, 314, 9338, 369]) -> greedy 11751 (" Paris")
        [
            (11751, 13.914125),
            (279, 12.014666),
            (524, 11.332308),
            (248046, 10.771490),
            (2972, 10.761059),
            (1076, 10.699467),
            (264, 10.495731),
            (1048, 10.487679),
            (53347, 10.404306),
            (25, 10.394816),
        ],
        // Step 1 (after token 11751) -> greedy 13 (".")
        [
            (13, 16.347992),
            (11, 15.346367),
            (321, 12.577514),
            (318, 12.410141),
            (198, 12.217016),
            (26, 11.618946),
            (30, 11.598446),
            (248046, 11.426664),
            (271, 11.241409),
            (694, 11.222914),
        ],
        // Step 2 (after token 13) -> greedy 198 ("\n")
        [
            (198, 13.437498),
            (561, 13.269171),
            (271, 12.400406),
            (318, 11.673502),
            (11751, 11.524356),
            (248046, 11.516413),
            (1061, 11.345552),
            (1368, 11.312883),
            (1049, 11.288675),
            (3437, 11.031301),
        ],
        // Step 3 (after token 198) -> greedy 760 ("The")
        [
            (760, 13.153385),
            (16, 11.726540),
            (17, 11.668873),
            (3742, 11.228542),
            (2434, 10.870831),
            (32, 10.843281),
            (3710, 10.582134),
            (1919, 10.581866),
            (2592, 10.558094),
            (623, 10.488777),
        ],
    ];

    fn top10_from_logits(logits: &[f32]) -> Vec<(u32, f32)> {
        let mut pairs: Vec<(u32, f32)> = logits
            .iter()
            .enumerate()
            .map(|(i, &v)| (i as u32, v))
            .collect();
        pairs.select_nth_unstable_by(9, |a, b| b.1.total_cmp(&a.1));
        pairs.truncate(10);
        pairs.sort_by(|a, b| b.1.total_cmp(&a.1));
        pairs
    }

    #[test]
    #[ignore = "runs fast 4-step ClearFp32 vs independent stock llama.cpp parity on Ternary-Bonsai-2-2B-PTQ1_0.gguf"]
    fn live_bonsai_2b_clear_fp32_vs_llama_cpp_4step_parity() {
        let gguf = std::env::var("DREGG_BONSAI_GGUF")
            .expect("set DREGG_BONSAI_GGUF=<path to Ternary-Bonsai-2-2B-PTQ1_0.gguf>");
        let model = BonsaiGgufModel::load(Path::new(&gguf), true).expect("load real Bonsai-2-2B GGUF");
        let prompt = model
            .lookup_exact_tokens(&["The", "Ġcapital", "Ġof", "ĠFrance", "Ġis"])
            .expect("prompt tokens in GGUF vocab");
        assert_eq!(prompt.as_slice(), &LLAMA_CPP_BONSAI_2B_PROMPT);

        let mut fp32 = ClearFp32Backend::default();
        let mut st = BonsaiModelState::new_exact_fp32(&model.config);
        let mut tokens = Vec::with_capacity(4);
        for step in 0..4 {
            let inp: Vec<u32> = if step == 0 { prompt.clone() } else { vec![tokens[step - 1]] };
            let (_, logits) = forward_tokens(&model, &mut fp32, &mut st, &inp, false, None).unwrap();
            let tok = argmax_f32(&logits);
            tokens.push(tok);
            let llama_top10 = &LLAMA_CPP_BONSAI_2B_TOP10[step];
            let max_diff = llama_top10
                .iter()
                .map(|&(id, ref_l)| (logits[id as usize] - ref_l).abs())
                .fold(0f32, f32::max);
            let fp32_top10 = top10_from_logits(&logits);
            let llama_ids: std::collections::HashSet<u32> = llama_top10.iter().map(|&(id, _)| id).collect();
            let overlap = fp32_top10.iter().filter(|&&(id, _)| llama_ids.contains(&id)).count();
            eprintln!(
                "FP32-vs-llama Step {step} | llama={} fp32={} | top10_overlap={overlap}/10 | max_top10_diff={max_diff:.5}",
                LLAMA_CPP_BONSAI_2B_GREEDY_4[step], tok
            );
            assert_eq!(tok, LLAMA_CPP_BONSAI_2B_GREEDY_4[step]);
            assert!(max_diff < 0.12, "step {step}: max_diff={max_diff}");
            assert!(overlap >= 9, "step {step}: overlap={overlap}/10");
        }
    }

    #[test]
    #[ignore = "runs full 24-layer 58-bit Everyday80 StreamReinsPIRe parity vs independent llama.cpp reference on Ternary-Bonsai-2-2B-PTQ1_0.gguf"]
    fn live_bonsai_2b_gguf_24layer_confidential_stream_reinspire_parity() {
        let gguf = std::env::var("DREGG_BONSAI_GGUF")
            .expect("set DREGG_BONSAI_GGUF=<path to Ternary-Bonsai-2-2B-PTQ1_0.gguf>");
        let path = Path::new(&gguf);
        assert!(path.exists(), "missing Bonsai-2-2B GGUF at {}", path.display());
        assert_eq!(stream_q_bits(), 58, "expected 58-bit Q_STREAM");

        let t_load = Instant::now();
        let model = BonsaiGgufModel::load(path, true).expect("load real Bonsai-2-2B GGUF");
        eprintln!(
            "Loaded {} ({}L: {} GDN + {} GQA, D={}, I={}, H={}, vocab={}) in {:.2}s",
            model.config.name,
            model.config.num_layers,
            model.config.num_gdn_layers(),
            model.config.num_full_attention_layers(),
            model.config.hidden_size,
            model.config.intermediate_size,
            model.config.hadamard_block,
            model.config.vocab_size,
            t_load.elapsed().as_secs_f64()
        );
        assert_eq!(model.config.num_layers, 24);
        assert_eq!(model.config.hidden_size, 2048);
        assert_eq!(model.config.hadamard_block, 512);

        // Prompt: "The capital of France is" == [760, 6511, 314, 9338, 369]
        let prompt = model
            .lookup_exact_tokens(&["The", "Ġcapital", "Ġof", "ĠFrance", "Ġis"])
            .expect("prompt tokens in GGUF vocab");
        assert_eq!(prompt.as_slice(), &LLAMA_CPP_BONSAI_2B_PROMPT);
        let max_new: usize = std::env::var("DREGG_BONSAI_MAX_NEW")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(4);
        let test_ring_override = std::env::var("DREGG_BONSAI_TEST_RING_N")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .map(StreamParams::insecure_test);

        let run_cfg = BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            stream_params_override: test_ring_override, // Default None => FULL 58-bit PRODUCTION Everyday80 (n=2048, ell=8, z_bits=8)!
            chunk_w: 32,
            decayed_ef: true,
            act_bits: 10,
            stream_lm_head: false, // tied token_embd on client with ColMaxNorm7 + B_act=10
            crs_seed: STREAM_CRS,
            max_session_rows: 64,
            ..BonsaiRunConfig::default()
        };
        let sp = run_cfg.stream_params();
        if run_cfg.stream_params_override.is_none() {
            assert_eq!((sp.n, sp.q_bits, sp.ell, sp.z_bits), (2048, 58, 8, 8));
        }

        // 1. Cleartext exact FP32 Bonsai-2-2B vs independent llama.cpp reference across every step!
        let mut fp32 = ClearFp32Backend::default();
        let mut st_fp32 = BonsaiModelState::new_exact_fp32(&model.config);
        let mut fp32_tokens = Vec::with_capacity(max_new);
        let mut fp32_step_logits = Vec::with_capacity(max_new);
        for step in 0..max_new {
            let inp: Vec<u32> = if step == 0 { prompt.clone() } else { vec![fp32_tokens[step - 1]] };
            let (_, logits) = forward_tokens(&model, &mut fp32, &mut st_fp32, &inp, false, None).unwrap();
            let tok = argmax_f32(&logits);
            fp32_tokens.push(tok);
            fp32_step_logits.push(logits);
        }
        eprintln!(
            "FP32 ref  | tokens={:?} infer_ms={:.1}",
            fp32_tokens,
            fp32.stats().infer_ms
        );

        // 2. Real 24-layer 58-bit Everyday80 StreamReinsPIRe + ColMaxNorm7 + absmax B_act=10 + ChunkBuf(W=32)
        let mut stream_be = InProcessStreamReinsPireBackend::new(run_cfg.clone());
        let trunk = model.trunk_weights();
        eprintln!(
            "Preparing {} trunk PTQ1_0 matrices under 58-bit StreamReinsPIRe (n={}, ell={}, z_bits={}, prod={})...",
            trunk.len(),
            sp.n,
            sp.ell,
            sp.z_bits,
            sp.is_production()
        );
        stream_be.prepare_all_parallel(&trunk).unwrap();
        eprintln!("Prepared {} matrices in {:.2}s", trunk.len(), stream_be.stats().setup_ms / 1e3);

        let mut st_conf = BonsaiModelState::new_chunkbuf(&model.config, run_cfg.try_chunk_buf_config().unwrap());
        let mut conf_tokens = Vec::with_capacity(max_new);
        let mut conf_step_logits = Vec::with_capacity(max_new);
        let local_lm = Some((ScaleQuantMode::ColMaxNorm7, run_cfg.act_bits));
        for step in 0..max_new {
            let inp: Vec<u32> = if step == 0 { prompt.clone() } else { vec![conf_tokens[step - 1]] };
            let (_, logits) = forward_tokens(&model, &mut stream_be, &mut st_conf, &inp, false, local_lm).unwrap();
            let tok = argmax_f32(&logits);
            conf_tokens.push(tok);
            conf_step_logits.push(logits);
        }
        assert_eq!(st_conf.total_gdn_wraps(), 0, "ChunkBuf GDN must never wrap");

        // 3. Direct non-self-referential comparison against independent stock llama.cpp top-10 reference!
        let checked_steps = max_new.min(LLAMA_CPP_BONSAI_2B_TOP10.len());
        for step in 0..checked_steps {
            let llama_top10 = &LLAMA_CPP_BONSAI_2B_TOP10[step];
            let want_tok = LLAMA_CPP_BONSAI_2B_GREEDY_4[step];
            assert_eq!(
                fp32_tokens[step], want_tok,
                "step {step}: ClearFp32 token {} != llama.cpp token {want_tok}",
                fp32_tokens[step]
            );
            assert_eq!(
                conf_tokens[step], want_tok,
                "step {step}: 58-bit StreamReinsPIRe token {} != llama.cpp token {want_tok}",
                conf_tokens[step]
            );

            let fp32_max_top10_diff = llama_top10
                .iter()
                .map(|&(id, ref_l)| (fp32_step_logits[step][id as usize] - ref_l).abs())
                .fold(0f32, f32::max);
            let conf_max_top10_diff = llama_top10
                .iter()
                .map(|&(id, ref_l)| (conf_step_logits[step][id as usize] - ref_l).abs())
                .fold(0f32, f32::max);
            let conf_top10 = top10_from_logits(&conf_step_logits[step]);
            let llama_ids: std::collections::HashSet<u32> = llama_top10.iter().map(|&(id, _)| id).collect();
            let overlap = conf_top10.iter().filter(|&&(id, _)| llama_ids.contains(&id)).count();
            let cos_vs_fp32 = cosine_f32(&fp32_step_logits[step], &conf_step_logits[step]);
            eprintln!(
                "Step {step} | llama.cpp={want_tok} conf={} | top10_overlap={overlap}/10 | max_top10_diff_vs_llama: fp32={fp32_max_top10_diff:.5} conf={conf_max_top10_diff:.5} | full_vocab_cos={cos_vs_fp32:.6}",
                conf_tokens[step]
            );
            // Stock llama.cpp CPU PTQ1_0 uses Q8_0 activation quantization (`ggml_vec_dot_ptq1_0_q8_0`),
            // producing ~0.04-0.08 logit delta vs exact unquantized FP32 across 24 layers.
            assert!(
                fp32_max_top10_diff < 0.12,
                "step {step}: ClearFp32 diverged from llama.cpp top-10 logits: max_diff={fp32_max_top10_diff}"
            );
            assert!(
                conf_max_top10_diff < 0.15,
                "step {step}: 58-bit StreamReinsPIRe diverged from llama.cpp top-10 logits: max_diff={conf_max_top10_diff}"
            );
            assert!(
                overlap >= 9,
                "step {step}: 58-bit StreamReinsPIRe top-10 overlap vs llama.cpp = {overlap}/10 (< 9)"
            );
            assert!(cos_vs_fp32 > 0.9999, "step {step}: full-vocab cosine={cos_vs_fp32:.6}");
        }

        let stats = stream_be.stats();
        let mut all_ids = prompt.clone();
        all_ids.extend_from_slice(&conf_tokens);
        let text = model.decode_tokens_lossy(&all_ids);
        eprintln!(
            "Stream24L-58b | tokens={:?} text={:?} queries={} limbs={} limbs_per_q={:.2} sk_reads={} setup_ms={:.0} prestage_ms={:.0} infer_ms={:.0}",
            conf_tokens,
            text,
            stats.stream_queries,
            stats.total_limbs,
            stats.total_limbs as f64 / stats.stream_queries.max(1) as f64,
            stats.sk_reads,
            stats.setup_ms,
            stats.prestage_ms,
            stats.infer_ms
        );
        assert_eq!(stats.stream_queries, trunk.len() * max_new);
        assert!(stats.sk_reads > 0);
    }

    #[test]
    fn oblivious_public_limb_count_and_config_bounds_and_tcp_replay_rejection() {
        // 1. Constant public limb count (zero secret-norm leakage across all-zero vs max-norm inputs!)
        let mut seed = 0x5EED_C0DE;
        let w = synth_ptq1_weight("blk.0.ffn_down.weight", 256, 128, 0.05, true, &mut seed);
        let iw = w.to_col_max_norm7_int_weight().unwrap();
        let params = StreamParams::insecure_test(128);
        let (srv, _) = StreamServerLayer::setup(&params, &STREAM_CRS, 1, &iw, 64).unwrap();
        let qa_zero = quantize_activations_absmax(&vec![0.0f32; 256], 1, 256, 10).unwrap();
        let qa_dense = quantize_activations_absmax(&vec![1.0f32; 256], 1, 256, 10).unwrap();
        let (_, n0, b0, l0) = choose_balanced_radix_limbs(&srv.public, &qa_zero, None).unwrap();
        let (_, n1, b1, l1) = choose_balanced_radix_limbs(&srv.public, &qa_dense, None).unwrap();
        assert_eq!((n0, b0, l0), (n1, b1, l1), "limb plan must depend strictly on public params");

        // 2. Invalid chunk_w and exceeded max_session_rows return Err without panicking!
        let bad_w_cfg = BonsaiRunConfig {
            chunk_w: 13,
            ..BonsaiRunConfig::default()
        };
        assert!(bad_w_cfg.validate().is_err());
        let model = synth_bonsai_model(false, &mut seed);
        let mut fp32 = ClearFp32Backend::default();
        assert!(generate_greedy(&model, &mut fp32, &[1, 2], 1, &bad_w_cfg, false, None).is_err());

        let tiny_cap_cfg = BonsaiRunConfig {
            stream_params_override: Some(params),
            max_session_rows: 1, // smaller than 2 * n_limbs
            ..BonsaiRunConfig::default()
        };
        let mut sp = InProcessStreamReinsPireBackend::new(tiny_cap_cfg);
        assert!(sp.project_rotated(&w, &vec![0.5f32; 2 * 256], 2).is_err());

        // 3. TCP worker forging HELLO manifest_root override OR replaying receipt.seq is rejected at sk_reads == 0!
        let worker_seed = [0x6Bu8; 57];
        let worker_pk = Ed448SigningKey::from_seed(worker_seed).verifying_key().0;
        let q_bits = stream_q_bits();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let iw_srv = iw.clone();
        let handle = thread::spawn(move || {
            let (mut sock, _) = listener.accept().unwrap();
            let mut srv_layer: Option<(u64, StreamServerLayer)> = None;
            let mut last_ksks: Vec<KskUpload> = Vec::new();
            let forged_hello_root = [0xAAu8; 32]; // attacker advertises non-zero root in HELLO!
            while let Ok((mtype, payload)) = dpw_read_frame(&mut sock) {
                match mtype {
                    DPW_MSG_HELLO => {
                        let mut out = Vec::new();
                        dpw_put_str(&mut out, "malicious-hello-root");
                        out.extend_from_slice(&worker_pk);
                        out.extend_from_slice(&forged_hello_root);
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    DPW_MSG_REGISTER => {
                        let layer_id = u64::from_le_bytes(payload[66..74].try_into().unwrap());
                        let (sl, _) = StreamServerLayer::setup(&params, &STREAM_CRS, layer_id, &iw_srv, 64).unwrap();
                        srv_layer = Some((layer_id, sl));
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &1.0f64.to_le_bytes()).unwrap();
                    }
                    DPW_MSG_SESSION => {
                        let rows = u32::from_le_bytes(payload[53..57].try_into().unwrap()) as usize;
                        let row_bytes = (params.ell * params.n * q_bits as usize).div_ceil(8);
                        last_ksks.clear();
                        for r in 0..rows {
                            let slice = &payload[57 + r * row_bytes..57 + (r + 1) * row_bytes];
                            let flat = unpack_bits(slice, q_bits, params.ell * params.n).unwrap();
                            let b = flat.chunks_exact(params.n).map(|c| c.to_vec()).collect();
                            last_ksks.push(KskUpload { b });
                        }
                    }
                    DPW_MSG_STREAM_QUERY => {
                        let query_sha256: [u8; 32] = Sha256::digest(&payload).into();
                        let rows = u32::from_le_bytes(payload[16..20].try_into().unwrap()) as usize;
                        let (layer_id, ref sl) = srv_layer.as_ref().unwrap();
                        let b_mod = unpack_bits(&payload[20..], q_bits, rows * iw_srv.k).unwrap();
                        let b_centered: Vec<i64> = b_mod.into_iter().map(center_q_stream).collect();
                        let q = StreamQuery { layer: *layer_id, rows, k: iw_srv.k, b: b_centered };
                        let (resp, rec, _) = sl.respond(&iw_srv, &q, &last_ksks).unwrap();
                        let padded_cols = sl.public.blocks() * params.n;
                        let mut bs_pad = vec![0u64; rows * padded_cols];
                        for r in 0..rows {
                            bs_pad[r * padded_cols..r * padded_cols + iw_srv.n]
                                .copy_from_slice(&resp.b_star[r * iw_srv.n..(r + 1) * iw_srv.n]);
                        }
                        let bs_packed = pack_bits(&bs_pad, q_bits);
                        let b_star_sha256: [u8; 32] = Sha256::digest(&bs_packed).into();
                        let y_root = y_col_merkle_root(rows, iw_srv.n, rec.y());
                        // Sign with attacker's forged_hello_root instead of client's group_manifest_root!
                        let mut rc = WorkerReceipt {
                            manifest_root: forged_hello_root,
                            layer_idx: *layer_id,
                            query_sha256,
                            b_star_sha256,
                            y_col_merkle_root: y_root,
                            seq: 1,
                            worker_pubkey: [0u8; 57],
                            signature: [0u8; 114],
                        };
                        rc.sign_with_seed(&worker_seed);
                        let mut out = Vec::new();
                        out.extend_from_slice(&0.5f64.to_le_bytes());
                        out.extend_from_slice(&0.1f64.to_le_bytes());
                        out.extend_from_slice(&0.2f64.to_le_bytes());
                        out.extend_from_slice(&bs_packed);
                        out.extend_from_slice(&rc.to_bytes());
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    _ => break,
                }
            }
        });
        let cfg = BonsaiRunConfig {
            stream_params_override: Some(params),
            act_bits: 10,
            ..BonsaiRunConfig::default()
        };
        let mut client = TcpDarkPouwWorkerBackend::connect(&addr, cfg, worker_pk).unwrap();
        let err = client
            .project_rotated(&w, &vec![0.25f32; 256], 1)
            .expect_err("worker HELLO must never override client group_manifest_root");
        assert!(matches!(err, InferenceError::StreamRejected(StreamReject::Direct)));
        assert_eq!(client.stats().sk_reads, 0, "forged manifest_root rejected pre-decrypt");
        drop(client);
        handle.join().unwrap();

        // 4. Strictly monotonic receipt.seq: replayed seq=1 on second query must be rejected pre-decrypt!
        let listener2 = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr2 = listener2.local_addr().unwrap().to_string();
        let iw_srv2 = iw.clone();
        let handle2 = thread::spawn(move || {
            let (mut sock, _) = listener2.accept().unwrap();
            let mut srv_layer: Option<(u64, StreamServerLayer, [u8; 32])> = None;
            let mut last_ksks: Vec<KskUpload> = Vec::new();
            while let Ok((mtype, payload)) = dpw_read_frame(&mut sock) {
                match mtype {
                    DPW_MSG_HELLO => {
                        let mut out = Vec::new();
                        dpw_put_str(&mut out, "replay-seq-worker");
                        out.extend_from_slice(&worker_pk);
                        out.extend_from_slice(&[0u8; 32]);
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    DPW_MSG_REGISTER => {
                        let gid = u64::from_le_bytes(payload[1..9].try_into().unwrap());
                        let layer_id = u64::from_le_bytes(payload[66..74].try_into().unwrap());
                        let (sl, _) = StreamServerLayer::setup(&params, &STREAM_CRS, layer_id, &iw_srv2, 64).unwrap();
                        let wd = dpw_wire_weight_digest_i8(&iw_srv2.w, iw_srv2.k, iw_srv2.n);
                        let mr = compute_dpw_group_manifest_root(gid, &params, &STREAM_CRS, layer_id, &iw_srv2.name, iw_srv2.k, iw_srv2.n, &wd);
                        srv_layer = Some((layer_id, sl, mr));
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &1.0f64.to_le_bytes()).unwrap();
                    }
                    DPW_MSG_SESSION => {
                        let rows = u32::from_le_bytes(payload[53..57].try_into().unwrap()) as usize;
                        let row_bytes = (params.ell * params.n * q_bits as usize).div_ceil(8);
                        last_ksks.clear();
                        for r in 0..rows {
                            let slice = &payload[57 + r * row_bytes..57 + (r + 1) * row_bytes];
                            let flat = unpack_bits(slice, q_bits, params.ell * params.n).unwrap();
                            let b = flat.chunks_exact(params.n).map(|c| c.to_vec()).collect();
                            last_ksks.push(KskUpload { b });
                        }
                    }
                    DPW_MSG_STREAM_QUERY => {
                        let query_sha256: [u8; 32] = Sha256::digest(&payload).into();
                        let rows = u32::from_le_bytes(payload[16..20].try_into().unwrap()) as usize;
                        let (layer_id, ref sl, mroot) = srv_layer.as_ref().unwrap();
                        let b_mod = unpack_bits(&payload[20..], q_bits, rows * iw_srv2.k).unwrap();
                        let b_centered: Vec<i64> = b_mod.into_iter().map(center_q_stream).collect();
                        let q = StreamQuery { layer: *layer_id, rows, k: iw_srv2.k, b: b_centered };
                        let (resp, rec, _) = sl.respond(&iw_srv2, &q, &last_ksks).unwrap();
                        let padded_cols = sl.public.blocks() * params.n;
                        let mut bs_pad = vec![0u64; rows * padded_cols];
                        for r in 0..rows {
                            bs_pad[r * padded_cols..r * padded_cols + iw_srv2.n]
                                .copy_from_slice(&resp.b_star[r * iw_srv2.n..(r + 1) * iw_srv2.n]);
                        }
                        let bs_packed = pack_bits(&bs_pad, q_bits);
                        let b_star_sha256: [u8; 32] = Sha256::digest(&bs_packed).into();
                        let y_root = y_col_merkle_root(rows, iw_srv2.n, rec.y());
                        // Always emit seq = 1 (non-monotonic on second query!)
                        let mut rc = WorkerReceipt {
                            manifest_root: *mroot,
                            layer_idx: *layer_id,
                            query_sha256,
                            b_star_sha256,
                            y_col_merkle_root: y_root,
                            seq: 1,
                            worker_pubkey: [0u8; 57],
                            signature: [0u8; 114],
                        };
                        rc.sign_with_seed(&worker_seed);
                        let mut out = Vec::new();
                        out.extend_from_slice(&0.5f64.to_le_bytes());
                        out.extend_from_slice(&0.1f64.to_le_bytes());
                        out.extend_from_slice(&0.2f64.to_le_bytes());
                        out.extend_from_slice(&bs_packed);
                        out.extend_from_slice(&rc.to_bytes());
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    _ => break,
                }
            }
        });
        let cfg2 = BonsaiRunConfig {
            stream_params_override: Some(params),
            act_bits: 10,
            ..BonsaiRunConfig::default()
        };
        let mut client2 = TcpDarkPouwWorkerBackend::connect(&addr2, cfg2, worker_pk).unwrap();
        let _ok1 = client2.project_rotated(&w, &vec![0.25f32; 256], 1).unwrap();
        let reads_after_first = client2.stats().sk_reads;
        let err2 = client2
            .project_rotated(&w, &vec![0.25f32; 256], 1)
            .expect_err("replayed receipt.seq == 1 must be rejected");
        assert!(matches!(err2, InferenceError::StreamRejected(StreamReject::Direct)));
        assert_eq!(client2.stats().sk_reads, reads_after_first, "replayed seq must not read secret key");
        drop(client2);
        handle2.join().unwrap();
    }

    #[test]
    fn bonsai_engine_corrupt_projection_drives_dispute58_onchain_slash_case_a_and_case_b() {
        let mut seed = 0xD58B_05A1;
        let model = synth_bonsai_model(false, &mut seed);
        let run_cfg = BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            stream_params_override: Some(StreamParams::insecure_test(128)),
            chunk_w: 8,
            decayed_ef: true,
            act_bits: 10,
            stream_lm_head: false,
            crs_seed: STREAM_CRS,
            max_session_rows: 64,
            ..BonsaiRunConfig::default()
        };
        let prompt = [1u32, 5, 11]; // 3 tokens -> m_rows = 3 * n_limbs >= 3
        let local_lm = Some((ScaleQuantMode::ColMaxNorm7, run_cfg.act_bits));

        let client_sk = SigningKey::from_bytes(&[0x31; 32]);
        let worker_seed = [0x73u8; 32];
        let worker_sk = SigningKey::from_bytes(&worker_seed);
        let channel = [0xC8; 32];
        let court_id = Address::new_from_array([0xDD; 32]);
        let program_id = Address::new_from_array([0xEE; 32]);
        let challenger_kp = solana_keypair::Keypair::new_from_array([0x22; 32]);
        let worker_kp = solana_keypair::Keypair::new_from_array(worker_seed);
        let challenger = solana_signer::Signer::pubkey(&challenger_kp);
        assert_eq!(
            solana_signer::Signer::pubkey(&worker_kp).to_bytes(),
            worker_sk.verifying_key().to_bytes()
        );
        let sbf_so_path = std::env::var_os("DREGG_COL_DISPUTE_SO").map(std::path::PathBuf::from);
        let boot_sbf_svm = |path: &std::path::Path| -> litesvm::LiteSVM {
            let mut svm = litesvm::LiteSVM::new();
            crate::channel::install_full_ed25519_precompile(&mut svm);
            svm.add_program_from_file(court_id, path)
                .unwrap_or_else(|e| panic!("load {}: {e}", path.display()));
            svm.airdrop(&challenger, 5_000_000_000).unwrap();
            svm.airdrop(&solana_signer::Signer::pubkey(&worker_kp), 5_000_000_000)
                .unwrap();
            svm
        };
        let base_dispute_cfg = |retain_honest: bool| StreamDisputeConfig {
            channel,
            model_id: 25,
            fee_per_query: 2_500,
            client_sk: client_sk.clone(),
            current_slot: 50_000,
            max_slot_skew: 16,
            expected_mldsa44_pk_hash: None,
            retain_honest_evidence: retain_honest,
        };
        let trunk = model.trunk_weights();
        assert_eq!(trunk.len(), 16, "4-layer fused trunk has 16 projections");

        // -----------------------------------------------------------------------------------------
        // 1. Mid-layer Case B (`Y` matmul corruption) on `blk.2.ffn_down.weight` (k=512, n=256)
        // -----------------------------------------------------------------------------------------
        {
            let mut backend =
                DisputeBackedStreamBackend::new(run_cfg.clone(), base_dispute_cfg(false), worker_sk.clone());
            backend.prepare_all_parallel(&trunk).unwrap();
            backend.set_detailed_fault_for_test(Some(InProcessFaultInjection {
                target_weight: Some("blk.2.ffn_down.weight".into()),
                target_query_1based: None,
                mode: InProcessFaultMode::CorruptY {
                    row: 2,
                    col: 141, // column 141 sits in ring block #1 (>= 128)!
                    delta: 1,
                },
            }));

            let mut state = BonsaiModelState::new_chunkbuf(&model.config, run_cfg.chunk_buf_config());
            let err = forward_tokens(&model, &mut backend, &mut state, &prompt, false, local_lm)
                .expect_err("corrupted mid-layer Y must abort pre-decrypt");
            assert!(
                matches!(err, InferenceError::StreamRejected(StreamReject::Direct)),
                "expected StreamReject::Direct, got {err:?}"
            );

            let stats = backend.stats();
            assert_eq!(
                stats.verified_stream_receipts, 11,
                "earlier fused trunk layers (4 + 4 + 3) must verify SignedStreamReceipts before blk.2.ffn_down (got {})",
                stats.verified_stream_receipts
            );
            assert!(stats.query_bytes > 0);
            assert_eq!(stats.rejected_queries, 1);
            assert_eq!(stats.rejected_sk_reads, 0, "rejected projection must perform ZERO secret-key reads");

            assert_eq!(backend.pending_disputes().len(), 1);
            let ev = backend.pending_disputes()[0].clone();
            assert_eq!(ev.weight_name, "blk.2.ffn_down.weight");
            assert_eq!(ev.sk_reads_at_capture, 0, "sk_reads == 0 at pre-decrypt rejection");
            assert_eq!(ev.reject_reason, Some(StreamReject::Direct));
            assert!(ev.auth.verify());
            assert!(ev.receipt.verify_worker_sig());
            assert_eq!(ev.receipt.receipt.worker, worker_sk.verifying_key().to_bytes());
            assert!(ev.query.rows >= 3, "multi-token query must have >= 3 rows");
            let expected = backend.expected_receipt_for(&ev);
            ev.verify_admissibility(&expected, 50_002, 16).unwrap();
            assert!(!ev.to_summary().receipt_digest_hex.is_empty());

            // Verify `(w_mat_root, h_mat_root)` commitment parity against `dark_pouw::h_matrix_root_ntt`!
            let target_w = &model.layers[2].ffn_down;
            let commits = backend.commitments_for(target_w).unwrap();
            let iw = target_w.to_col_max_norm7_int_weight().unwrap();
            let (dpw_h_root, _) = dark_pouw::stream_reinspire::h_matrix_root_ntt(
                &run_cfg.stream_params(),
                &run_cfg.crs_seed,
                ev.layer_id,
                &iw,
            )
            .unwrap();
            assert_eq!(commits.h_mat_root(), dpw_h_root);

            // Drive full 2-round (Coarse, Fine) Dispute58 processor -> Verdict::SlashWorker (Case B)!
            let outcome = backend
                .adjudicate_evidence(
                    target_w,
                    &ev,
                    court_id,
                    program_id,
                    challenger,
                    50_010,
                    WorkerCourtStrategy::BestDefense { lie_step: 19 },
                    None,
                    None,
                )
                .unwrap();
            assert_eq!(outcome.verdict, Verdict::SlashWorker);
            assert_eq!(outcome.status, Dispute58Status::SlashWorker);
            assert_eq!(outcome.case_kind, CaseKind::CaseBMatmul);
            assert_eq!(outcome.fault_kind, FaultKind::CaseBStepFault);
            assert_eq!((outcome.row_t, outcome.col_j), (2, 141));
            assert_eq!(outcome.resolved_step_global, Some(19));
            assert!(outcome.max_tx_bytes <= DISPUTE58_LEGACY_TX_MTU);
            assert_eq!(&outcome.tombstone[..8], &DISPUTE58_CLOSED_MAGIC);
            assert_eq!(outcome.tombstone[8], Dispute58Status::SlashWorker as u8);

            // When compiled SBPFv3 `dreggference_col_dispute.so` is provided via DREGG_COL_DISPUTE_SO,
            // execute the exact same Case B 2-round court live on Solana LiteSVM!
            if let Some(ref so_path) = sbf_so_path {
                let mut svm = boot_sbf_svm(so_path);
                let chal = ev.challenger(&commits).unwrap();
                let sbf_out = chal
                    .drive_dispute58_on_litesvm(
                        &ev,
                        &expected,
                        &mut svm,
                        court_id,
                        &challenger_kp,
                        &worker_kp,
                        50_002,
                        16,
                        WorkerCourtStrategy::BestDefense { lie_step: 19 },
                        None,
                        None,
                    )
                    .unwrap();
                assert_eq!(sbf_out.verdict, Verdict::SlashWorker);
                assert_eq!(sbf_out.case_kind, CaseKind::CaseBMatmul);
                assert_eq!(sbf_out.fault_kind, FaultKind::CaseBStepFault);
                assert_eq!((sbf_out.row_t, sbf_out.col_j), (2, 141));
                assert_eq!(sbf_out.resolved_step_global, Some(19));
                assert_eq!(&sbf_out.tombstone[..8], &DISPUTE58_CLOSED_MAGIC);
            }

            // Also verify data-withholding strategies ALL slash unconditionally!
            for (strat, want_fault) in [
                (WorkerCourtStrategy::WithholdY, FaultKind::WorkerTimeoutY),
                (WorkerCourtStrategy::WithholdCoarse, FaultKind::WorkerTimeoutCoarse),
                (WorkerCourtStrategy::WithholdFine, FaultKind::WorkerTimeoutFine),
            ] {
                let w_out = backend
                    .adjudicate_evidence(
                        target_w,
                        &ev,
                        court_id,
                        program_id,
                        challenger,
                        51_000,
                        strat,
                        None,
                        None,
                    )
                    .unwrap();
                assert_eq!(w_out.verdict, Verdict::SlashWorker);
                assert_eq!(w_out.fault_kind, want_fault);
            }
        }

        // -----------------------------------------------------------------------------------------
        // 2. Mid-layer Case A (`b*` packing corruption) on fused `blk.2.ffn_gate.weight+blk.2.ffn_up.weight` (k=256, n=1024)
        // -----------------------------------------------------------------------------------------
        {
            let mut backend =
                DisputeBackedStreamBackend::new(run_cfg.clone(), base_dispute_cfg(false), worker_sk.clone());
            backend.prepare_all_parallel(&trunk).unwrap();
            backend.set_detailed_fault_for_test(Some(InProcessFaultInjection {
                target_weight: Some("blk.2.ffn_gate.weight+blk.2.ffn_up.weight".into()),
                target_query_1based: None,
                mode: InProcessFaultMode::CorruptBStarPacking {
                    row: 1,
                    col: 389, // column 389 sits in ring block #3 of 8!
                    delta: 7,
                },
            }));

            let mut state = BonsaiModelState::new_chunkbuf(&model.config, run_cfg.chunk_buf_config());
            let err = forward_tokens(&model, &mut backend, &mut state, &prompt, false, local_lm)
                .expect_err("corrupted mid-layer b* packing must abort pre-decrypt");
            assert!(matches!(err, InferenceError::StreamRejected(StreamReject::Direct)));
            assert_eq!(backend.stats().rejected_sk_reads, 0);

            assert_eq!(backend.pending_disputes().len(), 1);
            let ev = backend.pending_disputes()[0].clone();
            assert_eq!(ev.weight_name, "blk.2.ffn_gate.weight+blk.2.ffn_up.weight");
            assert_eq!(ev.sk_reads_at_capture, 0);
            let expected = backend.expected_receipt_for(&ev);
            ev.verify_admissibility(&expected, 50_002, 16).unwrap();

            // Case A has case_a_len = ell * n = 8 * 128 = 1024 -> 64 steps = 2 coarse chunks!
            // Hiding the +7 delta at global step 43 places it in chunk 1, local step 11.
            let target_w = &model.layers[2].ffn_gate_up.weight;
            let outcome = backend
                .adjudicate_evidence(
                    target_w,
                    &ev,
                    court_id,
                    program_id,
                    challenger,
                    60_010,
                    WorkerCourtStrategy::BestDefense { lie_step: 43 },
                    None,
                    None,
                )
                .unwrap();
            assert_eq!(outcome.verdict, Verdict::SlashWorker);
            assert_eq!(outcome.status, Dispute58Status::SlashWorker);
            assert_eq!(outcome.case_kind, CaseKind::CaseAPacking);
            assert_eq!(outcome.fault_kind, FaultKind::CaseAStepFault);
            assert_eq!((outcome.row_t, outcome.col_j), (1, 389));
            assert_eq!(outcome.picked_chunk, Some(1));
            assert_eq!(outcome.resolved_step_local, Some(11));
            assert_eq!(outcome.resolved_step_global, Some(43));
            assert!(outcome.max_tx_bytes <= DISPUTE58_LEGACY_TX_MTU);
            assert_eq!(&outcome.tombstone[..8], &DISPUTE58_CLOSED_MAGIC);

            if let Some(ref so_path) = sbf_so_path {
                let mut svm = boot_sbf_svm(so_path);
                let commits = backend.commitments_for(target_w).unwrap();
                let chal = ev.challenger(&commits).unwrap();
                let sbf_out = chal
                    .drive_dispute58_on_litesvm(
                        &ev,
                        &expected,
                        &mut svm,
                        court_id,
                        &challenger_kp,
                        &worker_kp,
                        50_002,
                        16,
                        WorkerCourtStrategy::BestDefense { lie_step: 43 },
                        None,
                        None,
                    )
                    .unwrap();
                assert_eq!(sbf_out.verdict, Verdict::SlashWorker);
                assert_eq!(sbf_out.case_kind, CaseKind::CaseAPacking);
                assert_eq!(sbf_out.fault_kind, FaultKind::CaseAStepFault);
                assert_eq!((sbf_out.row_t, sbf_out.col_j), (1, 389));
                assert_eq!(sbf_out.picked_chunk, Some(1));
                assert_eq!(sbf_out.resolved_step_local, Some(11));
                assert_eq!(&sbf_out.tombstone[..8], &DISPUTE58_CLOSED_MAGIC);
            }
        }

        // -----------------------------------------------------------------------------------------
        // 3. First-layer corruption proves total `stats.sk_reads == 0` across entire aborted pass
        // -----------------------------------------------------------------------------------------
        {
            let mut backend =
                DisputeBackedStreamBackend::new(run_cfg.clone(), base_dispute_cfg(false), worker_sk.clone());
            backend.prepare_all_parallel(&trunk).unwrap();
            backend.set_detailed_fault_for_test(Some(InProcessFaultInjection {
                target_weight: Some("blk.0.attn_qkv.weight+blk.0.attn_gate.weight".into()),
                target_query_1based: Some(1),
                mode: InProcessFaultMode::CorruptY {
                    row: 0,
                    col: 17,
                    delta: 3,
                },
            }));
            let mut state = BonsaiModelState::new_chunkbuf(&model.config, run_cfg.chunk_buf_config());
            let err = forward_tokens(&model, &mut backend, &mut state, &prompt, false, local_lm)
                .expect_err("first-layer tamper must abort pre-decrypt");
            assert!(matches!(err, InferenceError::StreamRejected(StreamReject::Direct)));
            assert_eq!(backend.stats().sk_reads, 0, "zero total sk_reads when projection #1 is corrupt");
            assert_eq!(backend.stats().rejected_sk_reads, 0);
            let ev = backend.pending_disputes()[0].clone();
            assert_eq!(ev.sk_reads_at_capture, 0);
            let BonsaiMixerWeights::Gdn(ref gdn0) = model.layers[0].mixer else {
                unreachable!();
            };
            let outcome = backend
                .adjudicate_evidence(
                    &gdn0.in_proj.weight,
                    &ev,
                    court_id,
                    program_id,
                    challenger,
                    65_000,
                    WorkerCourtStrategy::BestDefense { lie_step: 5 },
                    None,
                    None,
                )
                .unwrap();
            assert_eq!(outcome.verdict, Verdict::SlashWorker);
            assert_eq!(outcome.case_kind, CaseKind::CaseBMatmul);
            assert_eq!(ev.response.y_root, ev.receipt.receipt.y_root);
        }

        // -----------------------------------------------------------------------------------------
        // 3b. One-shot (non-wavefront) `project_rotated` corruption -> sk_reads == 0 + SlashWorker
        // -----------------------------------------------------------------------------------------
        {
            let mut backend =
                DisputeBackedStreamBackend::new(run_cfg.clone(), base_dispute_cfg(false), worker_sk.clone());
            backend.set_detailed_fault_for_test(Some(InProcessFaultInjection {
                target_weight: Some("blk.2.ffn_down.weight".into()),
                target_query_1based: Some(1),
                mode: InProcessFaultMode::CorruptBStarPacking {
                    row: 0,
                    col: 155,
                    delta: 5,
                },
            }));
            let target_w = &model.layers[2].ffn_down;
            let err = backend
                .project_rotated(target_w, &vec![0.3f32; 2 * target_w.k], 2)
                .expect_err("one-shot corrupted packing must reject pre-decrypt");
            assert!(matches!(err, InferenceError::StreamRejected(StreamReject::Direct)));
            assert_eq!(backend.stats().sk_reads, 0);
            assert_eq!(backend.stats().rejected_sk_reads, 0);
            let ev = backend.pending_disputes()[0].clone();
            assert_eq!(ev.sk_reads_at_capture, 0);
            assert_eq!(ev.response.y_root, ev.receipt.receipt.y_root);
            let outcome = backend
                .adjudicate_evidence(
                    target_w,
                    &ev,
                    court_id,
                    program_id,
                    challenger,
                    66_000,
                    WorkerCourtStrategy::BestDefense { lie_step: 37 },
                    None,
                    None,
                )
                .unwrap();
            assert_eq!(outcome.verdict, Verdict::SlashWorker);
            assert_eq!(outcome.case_kind, CaseKind::CaseAPacking);
            assert_eq!(outcome.fault_kind, FaultKind::CaseAStepFault);
            assert_eq!((outcome.row_t, outcome.col_j), (0, 155));
            assert_eq!(outcome.resolved_step_global, Some(37));
        }

        // -----------------------------------------------------------------------------------------
        // 4. Honest multi-layer forward pass -> parity + `Verdict::ExonerateWorker` (Case B & A!)
        // -----------------------------------------------------------------------------------------
        {
            let mut fp32 = ClearFp32Backend::default();
            let mut st_ref = BonsaiModelState::new_exact_fp32(&model.config);
            let (_, ref_logits) = forward_tokens(&model, &mut fp32, &mut st_ref, &prompt, false, None).unwrap();

            let mut backend =
                DisputeBackedStreamBackend::new(run_cfg.clone(), base_dispute_cfg(true), worker_sk.clone());
            backend.prepare_all_parallel(&trunk).unwrap();
            let mut state = BonsaiModelState::new_chunkbuf(&model.config, run_cfg.chunk_buf_config());
            let (_, conf_logits) =
                forward_tokens(&model, &mut backend, &mut state, &prompt, false, local_lm).unwrap();

            let cos = cosine_f32(&ref_logits, &conf_logits);
            assert!(cos > 0.9995, "honest DisputeBackedStreamBackend cosine={cos:.6}");
            assert_eq!(backend.stats().verified_stream_receipts, trunk.len());
            assert!(backend.stats().query_bytes > 0);
            assert_eq!(backend.stats().rejected_queries, 0);
            assert!(backend.pending_disputes().is_empty());

            let honest_ev = backend
                .honest_evidence()
                .iter()
                .find(|e| e.weight_name == "blk.2.ffn_down.weight")
                .expect("honest blk.2.ffn_down.weight evidence retained")
                .clone();
            let target_w = &model.layers[2].ffn_down;
            let commits = backend.commitments_for(target_w).unwrap();
            assert_eq!(
                honest_ev.challenger(&commits).unwrap().locate_bad_cell(),
                None,
                "honest projection must have zero disagreeing cells"
            );

            for forced_case in [CaseKind::CaseBMatmul, CaseKind::CaseAPacking] {
                let outcome = backend
                    .adjudicate_evidence(
                        target_w,
                        &honest_ev,
                        court_id,
                        program_id,
                        challenger,
                        70_010,
                        WorkerCourtStrategy::BestDefense { lie_step: 0 },
                        Some((1, 77)),
                        Some(forced_case),
                    )
                    .unwrap();
                assert_eq!(outcome.verdict, Verdict::ExonerateWorker);
                assert_eq!(outcome.status, Dispute58Status::ExonerateWorker);
                assert_eq!(outcome.case_kind, forced_case);
                assert_eq!(outcome.fault_kind, FaultKind::ChallengerTimeoutStep);
                assert!(outcome.max_tx_bytes <= DISPUTE58_LEGACY_TX_MTU);
                assert_eq!(&outcome.tombstone[..8], &DISPUTE58_CLOSED_MAGIC);
                assert_eq!(outcome.tombstone[8], Dispute58Status::ExonerateWorker as u8);

                if let Some(ref so_path) = sbf_so_path {
                    let mut svm = boot_sbf_svm(so_path);
                    let chal = honest_ev.challenger(&commits).unwrap();
                    let sbf_out = chal
                        .drive_dispute58_on_litesvm(
                            &honest_ev,
                            &backend.expected_receipt_for(&honest_ev),
                            &mut svm,
                            court_id,
                            &challenger_kp,
                            &worker_kp,
                            50_002,
                            16,
                            WorkerCourtStrategy::BestDefense { lie_step: 0 },
                            Some((1, 77)),
                            Some(forced_case),
                        )
                        .unwrap();
                    assert_eq!(sbf_out.verdict, Verdict::ExonerateWorker);
                    assert_eq!(sbf_out.case_kind, forced_case);
                    assert_eq!(sbf_out.fault_kind, FaultKind::ChallengerTimeoutStep);
                    assert_eq!(&sbf_out.tombstone[..8], &DISPUTE58_CLOSED_MAGIC);
                }
            }
        }
    }

    #[test]
    fn tcp_dark_pouw_worker_dispute58_qauth_receipt_and_slash_on_corrupt_projection() {
        use crate::stream_dispute::produce_worker_ed448_stream_receipt;
        use crate::worker_ed448::verify_stream_column_envelope;

        let mut seed = 0x7C9D_5801;
        let w = synth_ptq1_weight("blk.2.ffn_down.weight", 256, 128, 0.05, true, &mut seed);
        let iw = w.to_col_max_norm7_int_weight().unwrap();
        let params = StreamParams::insecure_test(128);
        let crs = STREAM_CRS;
        let q_bits = stream_q_bits();
        let client_sk = Ed448SigningKey::from_seed([0x44u8; 57]);
        let worker_seed = [0x88u8; 57];
        let worker_sk = Ed448SigningKey::from_seed(worker_seed);
        let worker_pk = worker_sk.verifying_key().0;
        let pq_root = [0x73u8; 32];

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let iw_srv = iw.clone();
        let worker_sk_srv = Ed448SigningKey::from_seed(worker_seed);
        let handle = thread::spawn(move || {
            let (mut sock, _) = listener.accept().unwrap();
            let mut srv_layer: Option<(u64, StreamServerLayer, [u8; 32])> = None;
            let mut last_ksks: Vec<KskUpload> = Vec::new();
            let mut last_qauth: Option<WorkerQueryAuth> = None;
            let mut seq = 0u64;
            let mut captured_defense = None;
            while let Ok((mtype, payload)) = dpw_read_frame(&mut sock) {
                match mtype {
                    DPW_MSG_HELLO => {
                        let mut out = Vec::new();
                        dpw_put_str(&mut out, "mock-dpw1-ed448");
                        out.extend_from_slice(&worker_pk);
                        out.extend_from_slice(&[0u8; 32]);
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    DPW_MSG_REGISTER => {
                        let gid = u64::from_le_bytes(payload[1..9].try_into().unwrap());
                        let layer_id = u64::from_le_bytes(payload[66..74].try_into().unwrap());
                        let (sl, _) = StreamServerLayer::setup(&params, &crs, layer_id, &iw_srv, 64).unwrap();
                        let wd = dpw_wire_weight_digest_i8(&iw_srv.w, iw_srv.k, iw_srv.n);
                        let mr = compute_dpw_group_manifest_root(
                            gid, &params, &crs, layer_id, &iw_srv.name, iw_srv.k, iw_srv.n, &wd,
                        );
                        srv_layer = Some((layer_id, sl, mr));
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &1.0f64.to_le_bytes()).unwrap();
                    }
                    DPW_MSG_SESSION => {
                        let rows = u32::from_le_bytes(payload[53..57].try_into().unwrap()) as usize;
                        let row_bytes = (params.ell * params.n * q_bits as usize).div_ceil(8);
                        last_ksks.clear();
                        for r in 0..rows {
                            let slice = &payload[57 + r * row_bytes..57 + (r + 1) * row_bytes];
                            let flat = unpack_bits(slice, q_bits, params.ell * params.n).unwrap();
                            let b = flat.chunks_exact(params.n).map(|c| c.to_vec()).collect();
                            last_ksks.push(KskUpload { b });
                        }
                    }
                    DPW_MSG_STREAM_QUERY_AUTH => {
                        assert_eq!(payload.len(), WORKER_QAUTH_WIRE_BYTES);
                        let qa = WorkerQueryAuth::from_bytes(&payload).expect("valid 291 B Ed448 QAUTH wire");
                        assert!(qa.verify(), "worker verifies client Ed448 QAUTH signature");
                        last_qauth = Some(qa);
                    }
                    DPW_MSG_STREAM_QUERY => {
                        let query_sha256: [u8; 32] = Sha256::digest(&payload).into();
                        let rows = u32::from_le_bytes(payload[16..20].try_into().unwrap()) as usize;
                        let (layer_id, ref sl, mroot) = srv_layer.as_ref().unwrap();
                        let b_mod = unpack_bits(&payload[20..], q_bits, rows * iw_srv.k).unwrap();
                        let b_centered: Vec<i64> = b_mod.into_iter().map(center_q_stream).collect();
                        let q = StreamQuery { layer: *layer_id, rows, k: iw_srv.k, b: b_centered };
                        let (mut resp, rec, _) = sl.respond(&iw_srv, &q, &last_ksks).unwrap();
                        let mut y_vals = rec.y().to_vec();
                        seq += 1;
                        // Query #1 is honest; Query #2 corrupts (row=1, col=19) by +1 (Case B)!
                        if seq == 2 {
                            let idx = iw_srv.n + 19;
                            y_vals[idx] = addq58(y_vals[idx], 1);
                            resp.b_star[idx] = addq58(resp.b_star[idx], 1);
                        }
                        let padded_cols = sl.public.blocks() * params.n;
                        let mut bs_pad = vec![0u64; rows * padded_cols];
                        for r in 0..rows {
                            bs_pad[r * padded_cols..r * padded_cols + iw_srv.n]
                                .copy_from_slice(&resp.b_star[r * iw_srv.n..(r + 1) * iw_srv.n]);
                        }
                        let bs_packed = pack_bits(&bs_pad, q_bits);
                        let b_star_sha256: [u8; 32] = Sha256::digest(&bs_packed).into();
                        let y_root_legacy = y_col_merkle_root(rows, iw_srv.n, &y_vals);
                        let mut rc = WorkerReceipt {
                            manifest_root: *mroot,
                            layer_idx: *layer_id,
                            query_sha256,
                            b_star_sha256,
                            y_col_merkle_root: y_root_legacy,
                            seq,
                            worker_pubkey: [0u8; 57],
                            signature: [0u8; 114],
                        };
                        rc.sign_with_seed(&worker_seed);

                        let qa = last_qauth.take().expect("QAUTH preceding STREAM_QUERY");
                        let (signed_ed448, defense) = produce_worker_ed448_stream_receipt(
                            qa.channel,
                            42,
                            *layer_id as u32,
                            qa.seq,
                            qa.min_slot,
                            qa.fee,
                            &q,
                            &last_ksks,
                            &resp,
                            &y_vals,
                            &worker_sk_srv,
                        )
                        .unwrap();
                        if seq == 2 {
                            captured_defense = Some(defense);
                        }
                        let sr_wire = signed_ed448.to_bytes();
                        assert_eq!(sr_wire.len(), WORKER_STREAM_RECEIPT_WIRE_BYTES);
                        let mut out = Vec::new();
                        out.extend_from_slice(&0.5f64.to_le_bytes());
                        out.extend_from_slice(&0.1f64.to_le_bytes());
                        out.extend_from_slice(&0.2f64.to_le_bytes());
                        out.extend_from_slice(&bs_packed);
                        out.extend_from_slice(&rc.to_bytes());
                        out.extend_from_slice(&sr_wire);
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    _ => break,
                }
            }
            captured_defense
        });

        let cfg = BonsaiRunConfig {
            stream_params_override: Some(params),
            act_bits: 10,
            ..BonsaiRunConfig::default()
        };
        let mut client = TcpDarkPouwWorkerBackend::connect(&addr, cfg, worker_pk).unwrap();
        client.enable_worker_ed448_receipts(WorkerEd448AuthConfig {
            channel: [0xA9; 32],
            model_id: 42,
            fee_per_query: 1_000,
            client_sk,
            current_slot: 80_000,
            max_slot_skew: 10,
            expected_mldsa44_pk_hash: Some(crate::receipt_pq::ReceiptPqKey::from_ed448(&worker_sk).pk_hash()),
            retain_honest_evidence: false,
        });

        // Query #1: honest TCP projection with verified 291 B Ed448 QAUTH + 371 B WorkerStreamReceipt!
        let x1 = synth_f32_vec(2 * 256, -1.5, 1.5, &mut seed);
        let y_tcp = client.project_rotated(&w, &x1, 2).unwrap();
        let y_ref = w.apply_fp32_rows(&x1, 2).unwrap();
        assert!(cosine_f32(&y_ref, &y_tcp) > 0.9999);
        assert_eq!(client.stats().verified_stream_receipts, 1);
        assert!(client.stats().query_bytes > 0);
        let reads_after_q1 = client.stats().sk_reads;

        // Query #2: worker lies in Y + b* -> rejected at sk_reads delta == 0, Ed448 evidence captured!
        let x2 = synth_f32_vec(2 * 256, -1.5, 1.5, &mut seed);
        let err = client
            .project_rotated(&w, &x2, 2)
            .expect_err("corrupted TCP projection must be rejected pre-decrypt");
        assert!(matches!(err, InferenceError::StreamRejected(StreamReject::Direct)));
        assert_eq!(client.stats().sk_reads, reads_after_q1, "zero sk_reads on rejected TCP query");
        assert_eq!(client.stats().rejected_sk_reads, 0);

        let ev = client
            .worker_auth_recorder()
            .unwrap()
            .last_pending_dispute()
            .expect("PendingWorkerEd448Evidence captured on TCP reject")
            .clone();
        assert_eq!(ev.sk_reads_at_capture, 0);
        ev.verify_admissibility(80_002, 10).unwrap();

        // Also verify CorruptStreamColumn Ed448 FraudProofEnvelope attribution on the captured receipt
        // via the guarded `WorkerEd448Signer` (never bypassing the equivocation guard)!
        let mut ed448_signer = crate::worker_ed448::WorkerEd448Signer::new(worker_sk.clone(), 7, pq_root);
        let commit_sig = ed448_signer.sign_commitment(&ev.receipt).unwrap();
        let fraud_env = ev.receipt.to_fraud_envelope(7, pq_root, commit_sig, b"col-dispute");
        let (opened_rcpt, rest) = verify_stream_column_envelope(&fraud_env).unwrap();
        assert_eq!(opened_rcpt, ev.receipt);
        assert_eq!(rest, b"col-dispute");

        let commits = client.commitments_for(&w).unwrap();
        drop(client);
        let worker_def = handle.join().unwrap().expect("worker defense from server");

        let chal = ev.challenger(&commits).unwrap();
        assert_eq!(chal.locate_bad_cell(), Some((1, 19)));
        // (a) Without worker cooperation (remote worker withholds Y): slashed via WorkerTimeoutY!
        let out_withhold = chal
            .drive_worker_ed448_dispute58_court(
                &ev.receipt,
                &ev.auth,
                pq_root,
                None,
                Address::new_from_array([0xDD; 32]),
                Address::new_from_array([0x22; 32]),
                80_010,
                80_002,
                10,
                WorkerCourtStrategy::BestDefense { lie_step: 7 },
                None,
                None,
            )
            .unwrap();
        assert_eq!(out_withhold.verdict, Verdict::SlashWorker);
        assert_eq!(out_withhold.fault_kind, FaultKind::WorkerTimeoutY);

        // (b) With worker answering in court: convicted in 2-round (Coarse, Fine) Case B!
        let out_case_b = chal
            .drive_worker_ed448_dispute58_court(
                &ev.receipt,
                &ev.auth,
                pq_root,
                Some(&worker_def),
                Address::new_from_array([0xDD; 32]),
                Address::new_from_array([0x22; 32]),
                80_500,
                80_002,
                10,
                WorkerCourtStrategy::BestDefense { lie_step: 7 },
                None,
                None,
            )
            .unwrap();
        assert_eq!(out_case_b.verdict, Verdict::SlashWorker);
        assert_eq!(out_case_b.case_kind, CaseKind::CaseBMatmul);
        assert_eq!(out_case_b.fault_kind, FaultKind::CaseBStepFault);
        assert_eq!(out_case_b.resolved_step_global, Some(7));
    }

    #[test]
    fn bonsai_engine_griefless_failover_completes_4layer_generation_and_convicts_primary_case_a_and_b() {
        use crate::stream_failover::{
            QuarantineReason, Verdict as PoolVerdict, WorkerStatus,
        };
        use dreggference_wire::col_dispute::dispute58::host::sha256v;
        use dreggference_wire::col_dispute::dispute58::verify_b_star_opening;

        let mut seed = 0xFA11_B05A;
        let model = synth_bonsai_model(false, &mut seed);
        assert_eq!(model.config.num_layers, 4, "4-layer synthetic Bonsai model");
        let run_cfg = BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            stream_params_override: Some(StreamParams::insecure_test(128)),
            chunk_w: 8,
            decayed_ef: true,
            act_bits: 10,
            stream_lm_head: false,
            crs_seed: STREAM_CRS,
            max_session_rows: 64,
            ..BonsaiRunConfig::default()
        };
        let prompt = [1u32, 5, 11];
        let local_lm = Some((ScaleQuantMode::ColMaxNorm7, run_cfg.act_bits));
        let trunk = model.trunk_weights();
        assert_eq!(trunk.len(), 16, "4-layer fused trunk has 16 projections");

        // Exact honest reference via batched `InProcessStreamReinsPireBackend` (`setup_layers` + `prestage_masks`).
        let mut honest_backend = InProcessStreamReinsPireBackend::new(run_cfg.clone());
        honest_backend.prepare_all_parallel(&trunk).unwrap();
        let ref_gen =
            generate_greedy(&model, &mut honest_backend, &prompt, 3, &run_cfg, false, local_lm)
                .expect("honest 4-layer generation");
        assert_eq!(ref_gen.generated_tokens.len(), 3);

        let client_sk = SigningKey::from_bytes(&[0x51; 32]);
        let channel = [0xF1; 32];
        let model_id = 33u64;
        let slot = 90_000u64;
        let court_id = Address::new_from_array([0xDD; 32]);
        let program_id = Address::new_from_array([0xEE; 32]);
        let challenger = Address::new_from_array([0x22; 32]);

        let mk_failover_cfg = || FailoverConfig {
            params: run_cfg.stream_params(),
            crs: run_cfg.crs_seed,
            rows: 1,
            channel,
            model_id,
            fee: 1_500,
            max_skew: 16,
            deadline: Duration::from_secs(30),
            suspect_cooldown: Duration::from_secs(30),
            hedge_after: None,
        };

        // -----------------------------------------------------------------------------------------
        // 1. Primary #0 injects Case B (`CorruptY`) mid-generation on `blk.2.ffn_down.weight`
        //    -> seamless warm-spare failover to Standby #1 under a fresh StreamSession + QAUTH,
        //    0 user-visible aborts, exact 3-token parity, and Dispute58Bundle convicts Primary #0!
        // -----------------------------------------------------------------------------------------
        {
            let primary =
                InProcessBonsaiStreamWorker::new(SigningKey::from_bytes(&[0xA1; 32]), model_id);
            let standby =
                InProcessBonsaiStreamWorker::new(SigningKey::from_bytes(&[0xB2; 32]), model_id);
            primary.set_fault_for_test(Some(InProcessPoolFault {
                target_weight: Some("blk.2.ffn_down.weight".into()),
                target_query_1based: None,
                mode: InProcessPoolFaultMode::CorruptY {
                    row: 2,
                    col: 141, // column 141 sits in ring block #1 (>= 128)!
                    delta: 1,
                },
            }));

            let mut backend = GrieflessBonsaiBackend::new(
                run_cfg.clone(),
                mk_failover_cfg(),
                client_sk.clone(),
                vec![Arc::clone(&primary), Arc::clone(&standby)],
                slot,
            )
            .unwrap();
            backend.prepare_all_parallel(&trunk).unwrap();

            let gen = generate_greedy(&model, &mut backend, &prompt, 3, &run_cfg, false, local_lm)
                .expect("griefless failover must complete generation with 0 user-visible aborts");
            // Run final judge() pass (between-token begin_step already judged prefill's fault!).
            let _ = backend.judge().unwrap();

            assert_eq!(gen.generated_tokens, ref_gen.generated_tokens);
            assert!(gen.stats.query_bytes > 0);
            let cos = cosine_f32(&ref_gen.final_logits, &gen.final_logits);
            assert!(cos > 0.999999, "failover final logits must match honest reference (cos={cos:.8})");

            let fstats = backend.failover_stats();
            assert_eq!(fstats.user_visible_aborts, 0, "0 user-visible aborts on Case B failover");
            assert_eq!(fstats.failovers, 1, "exactly 1 failover from poisoned primary #0 to standby #1");
            assert_eq!(fstats.sketches_retired, 1, "retired sketch replaced seamlessly");
            assert_eq!(fstats.rejected_sk_reads, 0, "zero secret-key reads on rejected primary reply");
            assert_eq!(fstats.sessions_cold, 0, "warm spare sessions used across prefill + decode");
            assert!(fstats.sessions_warm >= 2);
            assert_eq!(
                backend.pool().roster(),
                vec![
                    (standby.worker_key(), WorkerStatus::Live),
                    (
                        primary.worker_key(),
                        WorkerStatus::Quarantined(QuarantineReason::SketchReject)
                    ),
                ]
            );

            assert_eq!(backend.outbox().len(), 1);
            let slash_ev = backend.outbox_mut().drain().pop().unwrap();
            assert_eq!(slash_ev.worker, primary.worker_key());
            assert_eq!((slash_ev.row, slash_ev.col), (2, 141));
            assert_eq!(
                backend.weight_name_for_layer(slash_ev.layer),
                Some("blk.2.ffn_down.weight")
            );

            let target_w = &model.layers[2].ffn_down;
            let commits = backend.commitments_for(target_w).unwrap();
            let bundle = slash_ev.package(&commits).expect("package Dispute58Bundle");
            assert_eq!((bundle.row, bundle.col), (2, 141));
            assert_eq!(bundle.open.receipt, slash_ev.receipt.receipt);
            let (_, _, b_val, b_path) = bundle.open.b_star_opening.clone().unwrap();
            verify_b_star_opening(
                sha256v,
                &slash_ev.receipt.receipt.b_star_root,
                slash_ev.query.rows as u32,
                target_w.n as u32,
                2,
                141,
                b_val,
                &b_path,
            )
            .expect("Dispute58Bundle b* opening must verify");

            let defense = primary
                .take_defense(slash_ev.receipt.digest())
                .expect("primary worker defense captured for disputed seq");
            let pending_ev = backend.slash_evidence_to_pending(&slash_ev, Some(defense));
            let expected = StreamReceiptExpectation {
                worker: primary.worker_key(),
                model_id,
                matrix_idx: slash_ev.layer as u32,
                m_rows: slash_ev.query.rows as u32,
            };
            let chal = slash_ev.challenger(&commits).unwrap();
            let outcome = chal
                .drive_dispute58_court(
                    &pending_ev,
                    &expected,
                    court_id,
                    program_id,
                    challenger,
                    slot + 10,
                    slot + 2,
                    16,
                    WorkerCourtStrategy::BestDefense { lie_step: 19 },
                    None,
                    None,
                )
                .unwrap();
            assert_eq!(outcome.verdict, Verdict::SlashWorker);
            assert_eq!(outcome.case_kind, CaseKind::CaseBMatmul);
            assert_eq!(outcome.fault_kind, FaultKind::CaseBStepFault);
            assert_eq!((outcome.row_t, outcome.col_j), (2, 141));
            assert_eq!(outcome.resolved_step_global, Some(19));
        }

        // -----------------------------------------------------------------------------------------
        // 2. Primary #0 injects Case A (`CorruptBStarPacking`) mid-generation on fused
        //    `blk.2.ffn_gate.weight+blk.2.ffn_up.weight` (k=256, n=1024, col 645 inside ffn_up half)
        //    -> 0 user-visible aborts, exact token generation, Dispute58Bundle -> CaseAStepFault!
        // -----------------------------------------------------------------------------------------
        {
            let primary =
                InProcessBonsaiStreamWorker::new(SigningKey::from_bytes(&[0xC3; 32]), model_id);
            let standby =
                InProcessBonsaiStreamWorker::new(SigningKey::from_bytes(&[0xD4; 32]), model_id);
            primary.set_fault_for_test(Some(InProcessPoolFault {
                target_weight: Some("blk.2.ffn_gate.weight+blk.2.ffn_up.weight".into()),
                target_query_1based: None,
                mode: InProcessPoolFaultMode::CorruptBStarPacking {
                    row: 1,
                    col: 645, // column 645 sits in ring block #5 of 8 (inside fused ffn_up half)!
                    delta: 7,
                },
            }));

            let mut backend = GrieflessBonsaiBackend::new(
                run_cfg.clone(),
                mk_failover_cfg(),
                client_sk.clone(),
                vec![Arc::clone(&primary), Arc::clone(&standby)],
                slot,
            )
            .unwrap();
            backend.prepare_all_parallel(&trunk).unwrap();

            // `max_new = 1`: single prefill step, then explicit `judge()` convicts the primary!
            let gen = generate_greedy(&model, &mut backend, &prompt, 1, &run_cfg, false, local_lm)
                .expect("Case A failover must complete generation with 0 user-visible aborts");
            assert_eq!(gen.generated_tokens[0], ref_gen.generated_tokens[0]);
            assert!(gen.stats.query_bytes > 0);
            let verdicts = backend.judge().unwrap();
            assert_eq!(verdicts.len(), 1);
            assert_eq!(
                verdicts[0].verdict,
                PoolVerdict::Convicted { row: 1, col: 645 }
            );

            let fstats = backend.failover_stats();
            assert_eq!(fstats.user_visible_aborts, 0);
            assert_eq!(fstats.failovers, 1);
            assert_eq!(fstats.rejected_sk_reads, 0);

            let slash_ev = backend.outbox_mut().drain().pop().expect("Case A slash evidence");
            assert_eq!(slash_ev.worker, primary.worker_key());
            assert_eq!((slash_ev.row, slash_ev.col), (1, 645));
            let target_w = &model.layers[2].ffn_gate_up.weight;
            let commits = backend.commitments_for(target_w).unwrap();
            let bundle = slash_ev.package(&commits).expect("package Case A Dispute58Bundle");
            assert_eq!((bundle.row, bundle.col), (1, 645));
            let defense = primary.take_defense(slash_ev.receipt.digest()).expect("primary Case A defense");
            let pending_ev = backend.slash_evidence_to_pending(&slash_ev, Some(defense));
            let expected = StreamReceiptExpectation {
                worker: primary.worker_key(),
                model_id,
                matrix_idx: slash_ev.layer as u32,
                m_rows: slash_ev.query.rows as u32,
            };
            let chal = slash_ev.challenger(&commits).unwrap();
            let outcome = chal
                .drive_dispute58_court(
                    &pending_ev,
                    &expected,
                    court_id,
                    program_id,
                    challenger,
                    slot + 20,
                    slot + 2,
                    16,
                    WorkerCourtStrategy::BestDefense { lie_step: 43 },
                    None,
                    None,
                )
                .unwrap();
            assert_eq!(outcome.verdict, Verdict::SlashWorker);
            assert_eq!(outcome.case_kind, CaseKind::CaseAPacking);
            assert_eq!(outcome.fault_kind, FaultKind::CaseAStepFault);
            assert_eq!((outcome.row_t, outcome.col_j), (1, 645));
            assert_eq!(outcome.resolved_step_global, Some(43));
        }

        // -----------------------------------------------------------------------------------------
        // 3. Live TCP `DPW1` Ed448 failover: `TcpDarkPouwStreamWorker` primary poisons Y+b*,
        //    standby TCP worker completes projection with 0 aborts and convicts primary!
        // -----------------------------------------------------------------------------------------
        {
            use crate::stream_dispute::produce_worker_ed448_stream_receipt;

            let w = synth_ptq1_weight("blk.2.ffn_down.weight", 256, 128, 0.05, true, &mut seed);
            let iw = w.to_col_max_norm7_int_weight().unwrap();
            let params = run_cfg.stream_params();
            let crs = run_cfg.crs_seed;
            let q_bits = stream_q_bits();
            let tcp_client_sk = Ed448SigningKey::from_seed([0x99u8; 57]);

            let spawn_mock_dpw1 = |worker_seed: [u8; 57], poison: bool| {
                let worker_sk = Ed448SigningKey::from_seed(worker_seed);
                let worker_pk = worker_sk.verifying_key().0;
                let listener = TcpListener::bind("127.0.0.1:0").unwrap();
                let addr = listener.local_addr().unwrap().to_string();
                let iw_srv = iw.clone();
                let handle = thread::spawn(move || {
                    let (mut sock, _) = listener.accept().unwrap();
                    let mut srv_layer: Option<(u64, StreamServerLayer, [u8; 32])> = None;
                    let mut sessions: HashMap<u64, Vec<KskUpload>> = HashMap::new();
                    let mut last_qauth: Option<WorkerQueryAuth> = None;
                    let mut seq = 0u64;
                    while let Ok((mtype, payload)) = dpw_read_frame(&mut sock) {
                        match mtype {
                            DPW_MSG_HELLO => {
                                let mut out = Vec::new();
                                dpw_put_str(&mut out, "mock-dpw1-failover");
                                out.extend_from_slice(&worker_pk);
                                out.extend_from_slice(&[0u8; 32]);
                                dpw_write_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                            }
                            DPW_MSG_REGISTER => {
                                let gid = u64::from_le_bytes(payload[1..9].try_into().unwrap());
                                let layer_id = u64::from_le_bytes(payload[66..74].try_into().unwrap());
                                let (sl, _) =
                                    StreamServerLayer::setup(&params, &crs, layer_id, &iw_srv, 64)
                                        .unwrap();
                                let wd = dpw_wire_weight_digest_i8(&iw_srv.w, iw_srv.k, iw_srv.n);
                                let mr = compute_dpw_group_manifest_root(
                                    gid,
                                    &params,
                                    &crs,
                                    layer_id,
                                    &iw_srv.name,
                                    iw_srv.k,
                                    iw_srv.n,
                                    &wd,
                                );
                                srv_layer = Some((layer_id, sl, mr));
                                dpw_write_frame(&mut sock, DPW_MSG_OK, &1.0f64.to_le_bytes())
                                    .unwrap();
                            }
                            DPW_MSG_SESSION => {
                                let sid = u64::from_le_bytes(payload[0..8].try_into().unwrap());
                                let rows =
                                    u32::from_le_bytes(payload[53..57].try_into().unwrap()) as usize;
                                let row_bytes = (params.ell * params.n * q_bits as usize).div_ceil(8);
                                let mut ksks = Vec::with_capacity(rows);
                                for r in 0..rows {
                                    let slice = &payload[57 + r * row_bytes..57 + (r + 1) * row_bytes];
                                    let flat =
                                        unpack_bits(slice, q_bits, params.ell * params.n).unwrap();
                                    let b = flat.chunks_exact(params.n).map(|c| c.to_vec()).collect();
                                    ksks.push(KskUpload { b });
                                }
                                sessions.insert(sid, ksks);
                            }
                            DPW_MSG_STREAM_QUERY_AUTH => {
                                let qa = WorkerQueryAuth::from_bytes(&payload).unwrap();
                                assert!(qa.verify());
                                last_qauth = Some(qa);
                            }
                            DPW_MSG_STREAM_QUERY => {
                                let query_sha256: [u8; 32] = Sha256::digest(&payload).into();
                                let sid = u64::from_le_bytes(payload[0..8].try_into().unwrap());
                                let rows =
                                    u32::from_le_bytes(payload[16..20].try_into().unwrap()) as usize;
                                let (layer_id, ref sl, mroot) = srv_layer.as_ref().unwrap();
                                let ksks = sessions.get(&sid).expect("staged session");
                                let b_mod =
                                    unpack_bits(&payload[20..], q_bits, rows * iw_srv.k).unwrap();
                                let b_centered: Vec<i64> =
                                    b_mod.into_iter().map(center_q_stream).collect();
                                let q = StreamQuery {
                                    layer: *layer_id,
                                    rows,
                                    k: iw_srv.k,
                                    b: b_centered,
                                };
                                let (mut resp, rec, _) = sl.respond(&iw_srv, &q, ksks).unwrap();
                                let mut y_vals = rec.y().to_vec();
                                if poison {
                                    let idx = iw_srv.n + 13;
                                    y_vals[idx] = addq58(y_vals[idx], 1);
                                    resp.b_star[idx] = addq58(resp.b_star[idx], 1);
                                }
                                seq += 1;
                                let padded_cols = sl.public.blocks() * params.n;
                                let mut bs_pad = vec![0u64; rows * padded_cols];
                                for r in 0..rows {
                                    bs_pad[r * padded_cols..r * padded_cols + iw_srv.n]
                                        .copy_from_slice(
                                            &resp.b_star[r * iw_srv.n..(r + 1) * iw_srv.n],
                                        );
                                }
                                let bs_packed = pack_bits(&bs_pad, q_bits);
                                let b_star_sha256: [u8; 32] = Sha256::digest(&bs_packed).into();
                                let y_root_legacy = y_col_merkle_root(rows, iw_srv.n, &y_vals);
                                let mut rc = WorkerReceipt {
                                    manifest_root: *mroot,
                                    layer_idx: *layer_id,
                                    query_sha256,
                                    b_star_sha256,
                                    y_col_merkle_root: y_root_legacy,
                                    seq,
                                    worker_pubkey: [0u8; 57],
                                    signature: [0u8; 114],
                                };
                                rc.sign_with_seed(&worker_seed);

                                let qa = last_qauth.take().expect("QAUTH");
                                let (signed_ed448, _) = produce_worker_ed448_stream_receipt(
                                    qa.channel,
                                    model_id,
                                    *layer_id as u32,
                                    qa.seq,
                                    qa.min_slot,
                                    qa.fee,
                                    &q,
                                    ksks,
                                    &resp,
                                    &y_vals,
                                    &worker_sk,
                                )
                                .unwrap();
                                let mut out = Vec::new();
                                out.extend_from_slice(&0.5f64.to_le_bytes());
                                out.extend_from_slice(&0.1f64.to_le_bytes());
                                out.extend_from_slice(&0.2f64.to_le_bytes());
                                out.extend_from_slice(&bs_packed);
                                out.extend_from_slice(&rc.to_bytes());
                                out.extend_from_slice(&signed_ed448.to_bytes());
                                dpw_write_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                            }
                            _ => break,
                        }
                    }
                });
                (addr, worker_pk, handle)
            };

            let (addr0, pk0, h0) = spawn_mock_dpw1([0xE1; 57], true);
            let (addr1, pk1, h1) = spawn_mock_dpw1([0xE2; 57], false);

            let w0 = TcpDarkPouwStreamWorker::connect_pinned(
                &addr0,
                run_cfg.clone(),
                pk0,
                crate::receipt_pq::ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed([0xE1; 57])).pk_hash(),
                None,
                Some(Duration::from_secs(10)),
            )
            .unwrap();
            let w1 = TcpDarkPouwStreamWorker::connect_pinned(
                &addr1,
                run_cfg.clone(),
                pk1,
                crate::receipt_pq::ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed([0xE2; 57])).pk_hash(),
                None,
                Some(Duration::from_secs(10)),
            )
            .unwrap();

            let mut backend = GrieflessBonsaiBackend::new(
                run_cfg.clone(),
                mk_failover_cfg(),
                tcp_client_sk,
                vec![w0, w1],
                slot,
            )
            .unwrap();
            backend.prepare_all_parallel(&[&w]).unwrap();
            backend.begin_step(2).unwrap();

            let x = synth_f32_vec(2 * 256, -1.5, 1.5, &mut seed);
            let y_pool = backend.project_rotated(&w, &x, 2).expect("TCP failover succeeds");
            let y_ref = w.apply_fp32_rows(&x, 2).unwrap();
            assert!(cosine_f32(&y_ref, &y_pool) > 0.9999);
            assert!(backend.stats().query_bytes > 0);

            let verdicts = backend.judge().unwrap();
            assert_eq!(verdicts.len(), 1);
            assert_eq!(verdicts[0].verdict, PoolVerdict::Convicted { row: 1, col: 13 });
            assert_eq!(backend.failover_stats().user_visible_aborts, 0);
            assert_eq!(backend.failover_stats().failovers, 1);
            assert_eq!(backend.outbox().len(), 1);
            let slash_ev = backend.outbox_mut().drain().pop().unwrap();
            assert_eq!(slash_ev.worker, pk0);
            slash_ev.verify_admissibility(slot + 2, 16).unwrap();
            let commits = backend.commitments_for(&w).unwrap();
            let chal = slash_ev.challenger(&commits).unwrap();
            assert_eq!(chal.locate_bad_cell(), Some((1, 13)));
            let outcome = chal
                .drive_worker_ed448_dispute58_court(
                    &slash_ev.receipt,
                    &slash_ev.auth,
                    [0x77; 32],
                    None,
                    court_id,
                    challenger,
                    slot + 20,
                    slot + 2,
                    16,
                    WorkerCourtStrategy::WithholdY,
                    None,
                    None,
                )
                .unwrap();
            assert_eq!(outcome.verdict, Verdict::SlashWorker);

            drop(backend);
            h0.join().unwrap();
            h1.join().unwrap();
        }

        // -----------------------------------------------------------------------------------------
        // 4. ForgedReceipt & Straggle hedging on `GrieflessBonsaiBackend`: 0 aborts, 0 sketch cost!
        // -----------------------------------------------------------------------------------------
        {
            let w = &model.layers[2].ffn_down;
            let x = synth_f32_vec(w.k, -1.0, 1.0, &mut seed);
            let y_ref = w.apply_fp32_rows(&x, 1).unwrap();

            // 4a. ForgedReceipt quarantined pre-sketch (0 sketches retired, 0 slash evidence).
            let forger =
                InProcessBonsaiStreamWorker::new(SigningKey::from_bytes(&[0xF3; 32]), model_id);
            let honest =
                InProcessBonsaiStreamWorker::new(SigningKey::from_bytes(&[0xF4; 32]), model_id);
            forger.set_fault_for_test(Some(InProcessPoolFault {
                target_weight: None,
                target_query_1based: Some(1),
                mode: InProcessPoolFaultMode::ForgedReceipt,
            }));
            let mut backend = GrieflessBonsaiBackend::new(
                run_cfg.clone(),
                mk_failover_cfg(),
                client_sk.clone(),
                vec![Arc::clone(&forger), Arc::clone(&honest)],
                slot,
            )
            .unwrap();
            backend.prepare_all_parallel(&[w]).unwrap();
            backend.begin_step(1).unwrap();
            let y_out = backend.project_rotated(w, &x, 1).expect("forged receipt fails over cleanly");
            assert!(cosine_f32(&y_ref, &y_out) > 0.9999);
            assert_eq!(backend.failover_stats().sketches_retired, 0);
            assert_eq!(backend.failover_stats().user_visible_aborts, 0);
            assert!(backend.outbox().is_empty());

            // 4b. Straggling primary hedged to warm standby -> 0 aborts, 0 sketch cost.
            let slow =
                InProcessBonsaiStreamWorker::new(SigningKey::from_bytes(&[0xF5; 32]), model_id);
            let fast =
                InProcessBonsaiStreamWorker::new(SigningKey::from_bytes(&[0xF6; 32]), model_id);
            slow.set_fault_for_test(Some(InProcessPoolFault {
                target_weight: None,
                target_query_1based: Some(1),
                mode: InProcessPoolFaultMode::Straggle(Duration::from_millis(400)),
            }));
            let mut hedge_cfg = mk_failover_cfg();
            hedge_cfg.hedge_after = Some(Duration::from_millis(25));
            let mut backend = GrieflessBonsaiBackend::new(
                run_cfg.clone(),
                hedge_cfg,
                client_sk,
                vec![Arc::clone(&slow), Arc::clone(&fast)],
                slot,
            )
            .unwrap();
            backend.prepare_all_parallel(&[w]).unwrap();
            backend.begin_step(1).unwrap();
            let y_out = backend.project_rotated(w, &x, 1).expect("straggler hedges cleanly");
            assert!(cosine_f32(&y_ref, &y_out) > 0.9999);
            assert_eq!(backend.failover_stats().sketches_retired, 0);
            assert_eq!(backend.failover_stats().user_visible_aborts, 0);
        }
    }

    #[test]
    fn f16_to_f32_fast_exhaustive_and_ptq1_simd_parity() {
        // Exhaustively check all 65,536 IEEE-754 half-precision encodings against independent
        // `bonsai_model::hadamard::f16_to_f32` reference implementation.
        for h in 0..=u16::MAX {
            let fast = f16_to_f32_fast(h);
            let slow = bonsai_model::hadamard::f16_to_f32(h);
            if slow.is_nan() {
                assert!(fast.is_nan(), "h=0x{h:04x} expected NaN, got {fast}");
            } else {
                assert_eq!(
                    fast.to_bits(),
                    slow.to_bits(),
                    "h=0x{h:04x}: fast={fast} (0x{:08x}) != slow={slow} (0x{:08x})",
                    fast.to_bits(),
                    slow.to_bits()
                );
            }
        }

        // Verify fast res_q_stream_i64 across boundary values.
        let q = Q_STREAM as i64;
        for v in [0i64, 1, -1, q - 1, -q, -q - 1, q, q + 7, i64::MIN / 4, i64::MAX / 4] {
            let got = res_q_stream_i64(v);
            let want = i128::from(v).rem_euclid(Q_STREAM as i128) as u64;
            assert_eq!(got, want, "res_q_stream_i64({v}) mismatch");
        }

        // Verify SIMD apply_col_quant_rows (bit-exact) and apply_fp32_rows (< 1e-4) vs scalar reference
        // for both rows == 1 and rows == 3 across non-trivial shapes.
        let mut seed = 0x51A0_7711u64;
        let w = synth_ptq1_weight("parity.w", 512, 137, 0.08, false, &mut seed);
        for rows in [1usize, 3usize] {
            let x = synth_f32_vec(rows * w.k, -2.5, 2.5, &mut seed);
            let mode = ScaleQuantMode::ColMaxNorm7;
            let b_act = 10u8;

            let got_cq = w.apply_col_quant_rows(&x, rows, mode, b_act).unwrap();
            let qa = quantize_activations_absmax(&x, rows, w.k, b_act).unwrap();
            let kb = w.k / 128;
            let row_stride = kb * 28;
            let mut want_cq = vec![0f32; rows * w.n];
            let mut want_fp = vec![0f32; rows * w.n];
            let mut trits = [0i8; 128];
            for col in 0..w.n {
                let col_raw = &w.raw_blocks[col * row_stride..(col + 1) * row_stride];
                let s_max = col_raw
                    .chunks_exact(28)
                    .map(|b| crate::gguf_import::f16_to_f32(u16::from_le_bytes([b[26], b[27]])))
                    .fold(0f32, f32::max);
                let (step, q_max) = mode.column_step(s_max).unwrap();
                let mut acc_i = vec![0i64; rows];
                let mut acc_f = vec![0f32; rows];
                for (bl, blk) in col_raw.chunks_exact(28).enumerate() {
                    let d = crate::gguf_import::f16_to_f32(u16::from_le_bytes([blk[26], blk[27]]));
                    if d == 0.0 {
                        continue;
                    }
                    crate::gguf_import::decode_ptq1_trit_block(&blk[..26], &mut trits);
                    let m = i64::from(mode.quantize_group(d, s_max, step, q_max));
                    let k0 = bl * 128;
                    for r in 0..rows {
                        let mut gsum_i = 0i32;
                        let mut gsum_f = 0f32;
                        for j in 0..128 {
                            gsum_i += i32::from(trits[j]) * i32::from(qa.data[r * w.k + k0 + j]);
                            gsum_f += f32::from(trits[j]) * x[r * w.k + k0 + j];
                        }
                        acc_i[r] += m * i64::from(gsum_i);
                        acc_f[r] += d * gsum_f;
                    }
                }
                for r in 0..rows {
                    want_cq[r * w.n + col] =
                        (acc_i[r] as f64 * f64::from(qa.act_scales[r]) * f64::from(step)) as f32;
                    want_fp[r * w.n + col] = acc_f[r];
                }
            }

            let got_bits: Vec<u32> = got_cq.iter().map(|v| v.to_bits()).collect();
            let want_bits: Vec<u32> = want_cq.iter().map(|v| v.to_bits()).collect();
            assert_eq!(got_bits, want_bits, "apply_col_quant_rows must be bit-exact (rows={rows})");

            let got_fp = w.apply_fp32_rows(&x, rows).unwrap();
            let max_err = got_fp
                .iter()
                .zip(want_fp.iter())
                .map(|(a, b)| (a - b).abs())
                .fold(0f32, f32::max);
            assert!(
                max_err < 1e-4,
                "apply_fp32_rows max_err={max_err} too large (rows={rows})"
            );
        }
    }

    #[test]
    fn dpw_read_frame_bounded_rejects_oversized_and_truncated_headers() {
        use std::io::Cursor;
        let mut hdr = Vec::with_capacity(16);
        hdr.extend_from_slice(&DPW_WIRE_MAGIC.to_le_bytes());
        hdr.extend_from_slice(&DPW_MSG_OK.to_le_bytes());
        hdr.extend_from_slice(&(1u64 << 30).to_le_bytes()); // 1 GiB claim, 0 payload bytes!

        // Must reject before allocating when len > max_len.
        let mut cur = Cursor::new(&hdr);
        let err = dpw_read_frame_bounded(&mut cur, DPW_MAX_CTRL_FRAME_BYTES).unwrap_err();
        assert!(err.to_string().contains("oversized frame"), "unexpected err: {err}");

        // Even with a large max_len, truncated stream hits UnexpectedEof after <= 1 MiB chunk instead of OOM.
        let mut cur2 = Cursor::new(&hdr);
        let err2 = dpw_read_frame_bounded(&mut cur2, 1 << 30).unwrap_err();
        assert!(
            matches!(err2, InferenceError::Io(_)),
            "expected Io UnexpectedEof on truncated frame, got {err2:?}"
        );
    }

    #[test]
    fn worker_defenses_survive_same_sequence_across_channels() {
        let cfg = verifiable_run_cfg(0, false);
        let params = cfg.stream_params();
        let w = synth_ptq1_weight("defense.weight", 256, 128, 0.05, false, &mut 0xD15A_0202);
        let iw = w.to_col_max_norm7_int_weight().unwrap();
        let (server, _) = StreamServerLayer::setup(&params, &cfg.crs_seed, 1, &iw, 4).unwrap();
        let worker = InProcessBonsaiStreamWorker::new(SigningKey::from_bytes(&[41; 32]), 7);
        worker.register_layers(&params, &cfg.crs_seed, 4, &[(1, &server.public, &iw)]).unwrap();
        let mut receipts = Vec::new();
        for channel in [1u8, 2] {
            let session = StreamSession::new_single(&params, &cfg.crs_seed, &SeedSource::OsEntropy).unwrap();
            let (query, _) = session.encrypt(&server.public, &vec![channel as i8; iw.k]).unwrap();
            let auth = SignedStreamQueryAuth::sign(
                [channel; 32], 1, &query, session.upload(), 500, 10,
                &SigningKey::from_bytes(&[channel; 32]),
            ).unwrap();
            let id = u64::from(channel);
            worker.stage(id, session.upload()).unwrap();
            let reply = worker.query(id, &query, &auth).unwrap();
            worker.drop_session(id);
            receipts.push((reply.receipt.digest(), reply.receipt.receipt.y_root));
        }
        assert!(worker.staged.lock().unwrap().is_empty());
        assert_ne!(receipts[0].0, receipts[1].0);
        for (digest, root) in receipts {
            let defense = worker.take_defense(digest).expect("retained independently");
            assert_eq!(defense.y_tree.root(), root);
            assert!(worker.take_defense(digest).is_none());
        }
    }

    #[test]
    fn receipt_recorders_reject_wrong_identities_and_forward_mtp_rejects_zero_rows() {
        let mut seed = 0xD15A_9901u64;
        let w = synth_ptq1_weight("blk.0.attn_output.weight", 256, 128, 0.05, false, &mut seed);
        let run_cfg = BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            crs_seed: STREAM_CRS,
            act_bits: 10,
            max_session_rows: 16,
            chunk_w: 32,
            ..BonsaiRunConfig::default()
        };
        let params = run_cfg.stream_params();
        let iw = w.to_col_max_norm7_int_weight().unwrap();
        let (server, _mask) =
            StreamServerLayer::setup(&params, &run_cfg.crs_seed, 1, &iw, 16).unwrap();
        let sess = StreamSession::new(&params, &run_cfg.crs_seed, 4, &SeedSource::OsEntropy).unwrap();
        let x = vec![1i8; 4 * iw.k];
        let (query, _pending) = sess.encrypt(&server.public, &x).unwrap();
        let (resp, rec, _) = server.respond(&iw, &query, sess.upload()).unwrap();

        let client_sk = SigningKey::from_bytes(&[0x41; 32]);
        let worker_sk = SigningKey::from_bytes(&[0x42; 32]);
        let mut recorder = StreamDisputeRecorder::new(StreamDisputeConfig {
            client_sk,
            channel: [0x99; 32],
            model_id: 7,
            fee_per_query: 10,
            current_slot: 500,
            max_slot_skew: 16,
            expected_mldsa44_pk_hash: None,
            retain_honest_evidence: false,
        });
        let auth = recorder.sign_query_auth(&query, sess.upload()).unwrap();
        let (signed, _) = produce_signed_stream_receipt(
            [0x99; 32],
            7,
            0,
            auth.seq,
            500,
            10,
            &query,
            sess.upload(),
            &resp,
            rec.y(),
            &worker_sk,
            &crate::receipt_pq::ReceiptPqKey::from_ed25519(&worker_sk),
        )
        .unwrap();
        let expected = StreamReceiptExpectation {
            worker: worker_sk.verifying_key().to_bytes(),
            model_id: 7,
            matrix_idx: 0,
            m_rows: 4,
        };
        recorder
            .verify_receipt_pre_decrypt(&auth, &signed, &resp, &expected)
            .expect("honest receipt");

        let stranger = SigningKey::from_bytes(&[0x43; 32]);
        for field in 0..4 {
            let mut wrong = signed;
            match field {
                0 => wrong.receipt.model_id += 1,
                1 => wrong.receipt.matrix_idx += 1,
                2 => wrong.receipt.m_rows = 1,
                _ => wrong.receipt.worker = stranger.verifying_key().to_bytes(),
            }
            wrong = SignedStreamReceipt::sign(
                wrong.receipt,
                if field == 3 { &stranger } else { &worker_sk },
            );
            let err = recorder
                .verify_receipt_pre_decrypt(&auth, &wrong, &resp, &expected)
                .expect_err("wrong worker/model/matrix/rows must be rejected pre-decrypt");
            assert!(matches!(err, InferenceError::StreamRejected(StreamReject::Direct)));
        }
        assert_eq!(sess.sk_reads(), 0, "wrong receipt identities rejected with sk_reads == 0");

        let worker_ed448 = Ed448SigningKey::from_seed([0x61; 57]);
        let client_ed448 = Ed448SigningKey::from_seed([0x62; 57]);
        let stranger_ed448 = Ed448SigningKey::from_seed([0x63; 57]);
        let mut recorder_ed448 = WorkerEd448ReceiptRecorder::new(WorkerEd448AuthConfig {
            channel: [0x99; 32],
            model_id: 7,
            fee_per_query: 10,
            client_sk: client_ed448,
            current_slot: 500,
            max_slot_skew: 16,
            expected_mldsa44_pk_hash: None,
            retain_honest_evidence: false,
        });
        let auth_ed448 = recorder_ed448.sign_query_auth(&query, sess.upload()).unwrap();
        let (signed_ed448, _) = crate::stream_dispute::produce_worker_ed448_stream_receipt(
            [0x99; 32],
            7,
            0,
            auth_ed448.seq,
            500,
            10,
            &query,
            sess.upload(),
            &resp,
            rec.y(),
            &worker_ed448,
        )
        .unwrap();
        let expected_ed448 = Ed448StreamReceiptExpectation {
            worker: worker_ed448.verifying_key(),
            model_id: 7,
            matrix_idx: 0,
            m_rows: 4,
        };
        recorder_ed448
            .verify_receipt_pre_decrypt(&auth_ed448, &signed_ed448, &resp, &expected_ed448)
            .expect("honest Ed448 receipt");
        for field in 0..4 {
            let mut wrong = signed_ed448;
            match field {
                0 => wrong.model_id += 1,
                1 => wrong.matrix_idx += 1,
                2 => wrong.m_rows = 1,
                _ => {}
            }
            wrong = wrong.sign(if field == 3 { &stranger_ed448 } else { &worker_ed448 });
            let err = recorder_ed448
                .verify_receipt_pre_decrypt(&auth_ed448, &wrong, &resp, &expected_ed448)
                .expect_err("wrong Ed448 worker/model/matrix/rows must be rejected pre-decrypt");
            assert!(matches!(err, InferenceError::StreamRejected(StreamReject::Direct)));
        }
        assert_eq!(sess.sk_reads(), 0, "wrong Ed448 identities rejected with sk_reads == 0");

        // The same remote recorder must advance well past the original
        // skew window and reject a formerly valid receipt after re-anchoring.
        let slot = Arc::new(std::sync::atomic::AtomicU64::new(700));
        let rpc = Arc::clone(&slot);
        recorder_ed448.set_slot_clock(SlotClock::sourced(500, Duration::ZERO, move || {
            Some(rpc.load(std::sync::atomic::Ordering::Relaxed))
        }));
        recorder_ed448.cfg.expected_mldsa44_pk_hash =
            Some(crate::receipt_pq::ReceiptPqKey::from_ed448(&worker_ed448).pk_hash());
        let fresh = recorder_ed448.sign_query_auth(&query, sess.upload()).unwrap();
        assert_eq!(fresh.min_slot, 700);
        let (reply, _) = crate::stream_dispute::produce_worker_ed448_stream_receipt(
            fresh.channel, 7, 0, fresh.seq, 700, fresh.fee, &query, sess.upload(), &resp,
            rec.y(), &worker_ed448,
        ).unwrap();
        // The raw scan commitment is a different tree. Reconstruct the
        // signed-stream root independently before testing the clock.
        let mut stream_resp = resp.clone();
        stream_resp.y_root = dreggference_wire::col_dispute::dispute58::host::build_y58_tree(rec.y())
            .unwrap()
            .root();
        assert_eq!(stream_resp.y_root, reply.y_root);
        assert_ne!(resp.y_root, stream_resp.y_root);
        assert!(recorder_ed448.verify_receipt_pre_decrypt(&fresh, &reply, &resp, &expected_ed448).is_err());
        let verified = recorder_ed448
            .verify_receipt_pre_decrypt(&fresh, &reply, &stream_resp, &expected_ed448)
            .expect("fresh receipt under the independently pinned worker")
            .expect("a pinned receipt must yield a verified response");
        assert_eq!(verified.digest(), reply.digest());
        slot.store(900, std::sync::atomic::Ordering::Relaxed);
        assert!(recorder_ed448.verify_receipt_pre_decrypt(&fresh, &reply, &stream_resp, &expected_ed448).is_err());
        assert_eq!(recorder_ed448.sign_query_auth(&query, sess.upload()).unwrap().min_slot, 900);

        // forward_mtp with rows == 0 must return Err rather than underflowing `rows - 1`.
        let model = synth_bonsai_model(true, &mut seed);
        let mut state = BonsaiModelState::new_exact_fp32(&model.config);
        let mut be = ClearFp32Backend::default();
        let err = forward_mtp(&model, &mut be, &mut state, &[], &[], 0, false, None)
            .expect_err("rows == 0 must return Err");
        assert!(err.to_string().contains("at least 1 row"), "err={err}");
    }

    #[test]
    fn tcp_wavefront_begin_step_reuses_session_and_clears_on_fault() {
        use std::net::TcpListener;
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::thread;

        let mut seed = 0x7C91_2026u64;
        let w1 = synth_ptq1_weight("blk.0.ffn_gate.weight", 256, 128, 0.05, false, &mut seed);
        let w2 = synth_ptq1_weight("blk.0.ffn_down.weight", 256, 128, 0.05, false, &mut seed);
        let iw1 = w1.to_col_max_norm7_int_weight().unwrap();
        let iw2 = w2.to_col_max_norm7_int_weight().unwrap();
        let cfg = BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            crs_seed: STREAM_CRS,
            act_bits: 10,
            max_session_rows: 16,
            chunk_w: 32,
            ..BonsaiRunConfig::default()
        };
        let params = cfg.stream_params();
        let q_bits = stream_q_bits();
        let worker_seed = [0x61u8; 57];
        let worker_pk = Ed448SigningKey::from_seed(worker_seed).verifying_key().0;

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let session_count = Arc::new(AtomicUsize::new(0));
        let session_count_srv = Arc::clone(&session_count);

        let srv = thread::spawn(move || {
            let (mut sock, _) = listener.accept().unwrap();
            let mut layers: HashMap<u64, (u64, StreamServerLayer, IntWeight, [u8; 32])> = HashMap::new();
            let mut sessions: HashMap<u64, Vec<KskUpload>> = HashMap::new();
            let mut seq = 0u64;
            while let Ok((mtype, payload)) = dpw_read_frame(&mut sock) {
                match mtype {
                    DPW_MSG_HELLO => {
                        let mut out = Vec::new();
                        dpw_put_str(&mut out, "mock-wf");
                        out.extend_from_slice(&worker_pk);
                        out.extend_from_slice(&[0u8; 32]);
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    DPW_MSG_REGISTER => {
                        let gid = u64::from_le_bytes(payload[1..9].try_into().unwrap());
                        let layer_id = u64::from_le_bytes(payload[66..74].try_into().unwrap());
                        let mut off = 78usize;
                        let name = dpw_read_str(&payload, &mut off).unwrap();
                        let iw = if name == iw1.name { iw1.clone() } else { iw2.clone() };
                        let (sl, _) = StreamServerLayer::setup(&params, &STREAM_CRS, layer_id, &iw, 16).unwrap();
                        let wd = dpw_wire_weight_digest_i8(&iw.w, iw.k, iw.n);
                        let mroot = compute_dpw_group_manifest_root(
                            gid, &params, &STREAM_CRS, layer_id, &iw.name, iw.k, iw.n, &wd,
                        );
                        layers.insert(gid, (layer_id, sl, iw, mroot));
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &0.5f64.to_le_bytes()).unwrap();
                    }
                    DPW_MSG_SESSION => {
                        session_count_srv.fetch_add(1, Ordering::Relaxed);
                        let sid = u64::from_le_bytes(payload[0..8].try_into().unwrap());
                        let rows = u32::from_le_bytes(payload[53..57].try_into().unwrap()) as usize;
                        let row_bytes = (params.ell * params.n * q_bits as usize).div_ceil(8);
                        let mut ksks = Vec::with_capacity(rows);
                        for r in 0..rows {
                            let sl = &payload[57 + r * row_bytes..57 + (r + 1) * row_bytes];
                            let flat = unpack_bits(sl, q_bits, params.ell * params.n).unwrap();
                            let b = flat.chunks_exact(params.n).map(|c| c.to_vec()).collect();
                            ksks.push(KskUpload { b });
                        }
                        sessions.insert(sid, ksks);
                    }
                    DPW_MSG_STREAM_QUERY => {
                        let query_sha256: [u8; 32] = Sha256::digest(&payload).into();
                        let sid = u64::from_le_bytes(payload[0..8].try_into().unwrap());
                        let gid = u64::from_le_bytes(payload[8..16].try_into().unwrap());
                        let rows = u32::from_le_bytes(payload[16..20].try_into().unwrap()) as usize;
                        let (layer_id, sl, iw, mroot) = layers.get(&gid).unwrap();
                        let ksks = sessions.get(&sid).expect("staged session");
                        let b_mod = unpack_bits(&payload[20..], q_bits, rows * iw.k).unwrap();
                        let b_centered: Vec<i64> = b_mod.into_iter().map(center_q_stream).collect();
                        let q = StreamQuery {
                            layer: *layer_id,
                            rows,
                            k: iw.k,
                            b: b_centered,
                        };
                        let (mut resp, rec, _) = sl.respond(iw, &q, ksks).unwrap();
                        seq += 1;
                        // Poison query #3 (tamper b*[0]) to test wavefront session teardown + sk_reads == 0.
                        if seq == 3 {
                            resp.b_star[0] = (resp.b_star[0] + 1) % Q_STREAM;
                        }
                        let padded_cols = sl.public.blocks() * params.n;
                        let mut bs_pad = vec![0u64; rows * padded_cols];
                        for r in 0..rows {
                            bs_pad[r * padded_cols..r * padded_cols + iw.n]
                                .copy_from_slice(&resp.b_star[r * iw.n..(r + 1) * iw.n]);
                        }
                        let bs_packed = pack_bits(&bs_pad, q_bits);
                        let b_star_sha256: [u8; 32] = Sha256::digest(&bs_packed).into();
                        let mut rc = WorkerReceipt {
                            manifest_root: *mroot,
                            layer_idx: *layer_id,
                            query_sha256,
                            b_star_sha256,
                            y_col_merkle_root: y_col_merkle_root(rows, iw.n, rec.y()),
                            seq,
                            worker_pubkey: worker_pk,
                            signature: [0u8; 114],
                        };
                        rc.sign_with_seed(&worker_seed);
                        let mut out = Vec::new();
                        out.extend_from_slice(&0.1f64.to_le_bytes());
                        out.extend_from_slice(&0.1f64.to_le_bytes());
                        out.extend_from_slice(&0.1f64.to_le_bytes());
                        out.extend_from_slice(&bs_packed);
                        out.extend_from_slice(&rc.to_bytes());
                        dpw_write_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                        if seq == 3 {
                            // Drop connection right after query #3 to also test broken-socket lockout.
                            break;
                        }
                    }
                    _ => break,
                }
            }
        });

        let mut client = TcpDarkPouwWorkerBackend::connect(&addr, cfg, worker_pk).unwrap();
        client.set_io_timeout(Some(Duration::from_secs(30))).unwrap();
        client.prepare_all_parallel(&[&w1, &w2]).unwrap();

        // Step 1: ONE `begin_step(2)` -> BOTH `w1` and `w2` share ONE `DPW_MSG_SESSION`!
        client.begin_step(2).unwrap();
        let x1 = synth_f32_vec(2 * 256, -1.5, 1.5, &mut seed);
        let x2 = synth_f32_vec(2 * 256, -1.5, 1.5, &mut seed);
        let y1 = client.project_rotated(&w1, &x1, 2).unwrap();
        let y2 = client.project_rotated(&w2, &x2, 2).unwrap();
        assert!(cosine_f32(&w1.apply_fp32_rows(&x1, 2).unwrap(), &y1) > 0.9999);
        assert!(cosine_f32(&w2.apply_fp32_rows(&x2, 2).unwrap(), &y2) > 0.9999);
        assert_eq!(
            session_count.load(Ordering::Relaxed),
            1,
            "wavefront begin_step must send exactly ONE DPW_MSG_SESSION across all layers"
        );

        // Step 2: poisoned query #3 must fail pre-decrypt (sk_reads == 0) AND clear active_step!
        client.begin_step(2).unwrap();
        let err = client.project_rotated(&w1, &x1, 2).unwrap_err();
        assert!(matches!(err, InferenceError::StreamRejected(_)));
        assert_eq!(session_count.load(Ordering::Relaxed), 2);
        assert_eq!(client.stats().rejected_sk_reads, 0);
        assert!(
            client.active_step.is_none(),
            "tainted wavefront session must be cleared on rejection"
        );

        // Server closed socket after query #3 -> next call fails and marks socket broken.
        let _ = client.project_rotated(&w2, &x2, 2).unwrap_err();
        assert!(client.broken, "transport error must mark TCP backend broken");
        let err_broken = client.receipt_info().unwrap_err();
        assert!(
            err_broken.to_string().contains("closed after prior transport"),
            "broken socket must refuse reuse: {err_broken}"
        );
        srv.join().unwrap();
    }

    #[test]
    fn griefless_backend_quarantines_failing_standby_on_register_layers() {
        struct FailingRegisterWorker {
            pk: [u8; 32],
        }
        impl StreamWorker for FailingRegisterWorker {
            fn worker_key(&self) -> [u8; 32] {
                self.pk
            }
            fn mldsa44_pin(&self) -> [u8; 32] {
                [0x3C; 32]
            }
            fn stage(&self, _session_id: u64, _upload: &[KskUpload]) -> Result<(), String> {
                Err("dead standby".into())
            }
            fn query(
                &self,
                _session_id: u64,
                _query: &StreamQuery,
                _auth: &SignedStreamQueryAuth,
            ) -> Result<WorkerReply, String> {
                Err("dead standby".into())
            }
            fn drop_session(&self, _session_id: u64) {}
        }
        impl BonsaiStreamWorker for FailingRegisterWorker {
            fn register_layers(
                &self,
                _params: &StreamParams,
                _crs: &Digest,
                _max_rows: usize,
                _layers: &[(u64, &StreamLayerParams, &IntWeight)],
            ) -> Result<(), InferenceError> {
                Err(engine_err("standby failed to load tensor"))
            }
        }

        let mut seed = 0xFA11_0042u64;
        let w = synth_ptq1_weight("blk.0.ffn_down.weight", 256, 128, 0.05, false, &mut seed);
        let run_cfg = BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            crs_seed: STREAM_CRS,
            act_bits: 10,
            max_session_rows: 16,
            chunk_w: 32,
            ..BonsaiRunConfig::default()
        };
        let failover_cfg = FailoverConfig {
            params: run_cfg.stream_params(),
            crs: run_cfg.crs_seed,
            rows: 1,
            channel: [0x33; 32],
            model_id: 11,
            fee: 10,
            max_skew: 16,
            deadline: Duration::from_secs(10),
            suspect_cooldown: Duration::from_secs(30),
            hedge_after: None,
        };
        let dead_primary: Arc<dyn BonsaiStreamWorker> = Arc::new(FailingRegisterWorker { pk: [0x11; 32] });
        let healthy_standby: Arc<dyn BonsaiStreamWorker> =
            InProcessBonsaiStreamWorker::new(SigningKey::from_bytes(&[0x22; 32]), 11);

        let mut be = GrieflessBonsaiBackend::new(
            run_cfg,
            failover_cfg,
            SigningKey::from_bytes(&[0x33; 32]),
            vec![dead_primary, healthy_standby],
            1000,
        )
        .unwrap();

        // Startup must survive worker 0 failing register_layers. A staging failure is transient:
        // the worker is suspect (re-admitted only after its cooldown and a fresh stage), and only
        // repeated failures make it a permanent `Flapping` quarantine.
        be.prepare_all_parallel(&[&w]).expect("startup survives single worker register failure");
        assert!(
            matches!(
                be.pool().worker_status(0),
                Some(WorkerStatus::Suspect(QuarantineReason::StageFailed(_)))
            ),
            "worker slot 0 must be out of rotation on register failure, got {:?}",
            be.pool().worker_status(0)
        );
        assert_eq!(be.pool().worker_status(1), Some(WorkerStatus::Live));
        // Preference-ordered roster must promote healthy standby (slot 1) ahead of suspect slot 0.
        let roster = be.pool().roster();
        assert_eq!(roster[0].1, WorkerStatus::Live);
        assert!(matches!(roster[1].1, WorkerStatus::Suspect(QuarantineReason::StageFailed(_))));

        be.begin_step(2).unwrap();
        let x = synth_f32_vec(2 * 256, -1.5, 1.5, &mut seed);
        let y = be.project_rotated(&w, &x, 2).expect("projection succeeds on surviving standby");
        assert!(cosine_f32(&w.apply_fp32_rows(&x, 2).unwrap(), &y) > 0.9999);
    }


    #[test]
    #[ignore = "live E2E against external llama-dark-pouw-worker binary (set DPW_WORKER_BIN)"]
    fn live_cpp_worker_qauth_receipt_and_griefless_failover_slash() {
        use std::process::{Child, Command, Stdio};

        let bin = std::env::var("DPW_WORKER_BIN")
            .expect("set DPW_WORKER_BIN to path of compiled llama-dark-pouw-worker");

        struct ChildGuard(Child);
        impl Drop for ChildGuard {
            fn drop(&mut self) {
                let _ = self.0.kill();
                let _ = self.0.wait();
            }
        }

        // Write a minimal valid GGUF v3 file with two PTQ1_0 (ggml_type = 143) weights.
        let mut seed = 0xC0DE_5877u64;
        let w1 = synth_ptq1_weight("blk.0.ffn_gate.weight", 256, 128, 0.05, false, &mut seed);
        let w2 = synth_ptq1_weight("blk.0.ffn_down.weight", 256, 128, 0.05, false, &mut seed);
        assert_eq!(w1.raw_blocks.len() % 32, 0);
        assert_eq!(w2.raw_blocks.len() % 32, 0);

        let tmp_dir = std::env::temp_dir().join(format!(
            "dpw_live_e2e_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&tmp_dir).unwrap();

        let mut gguf = Vec::new();
        gguf.extend_from_slice(b"GGUF");
        gguf.extend_from_slice(&3u32.to_le_bytes()); // version 3
        gguf.extend_from_slice(&2u64.to_le_bytes()); // tensor_count = 2
        gguf.extend_from_slice(&0u64.to_le_bytes()); // kv_count = 0
        let mut offset = 0u64;
        for w in [&w1, &w2] {
            gguf.extend_from_slice(&(w.name.len() as u64).to_le_bytes());
            gguf.extend_from_slice(w.name.as_bytes());
            gguf.extend_from_slice(&2u32.to_le_bytes()); // n_dims = 2
            gguf.extend_from_slice(&(w.k as u64).to_le_bytes());
            gguf.extend_from_slice(&(w.n as u64).to_le_bytes());
            gguf.extend_from_slice(&143u32.to_le_bytes()); // GGML_TYPE_PTQ1_0
            gguf.extend_from_slice(&offset.to_le_bytes());
            offset += w.raw_blocks.len() as u64;
        }
        while gguf.len() % 32 != 0 {
            gguf.push(0);
        }
        gguf.extend_from_slice(&w1.raw_blocks);
        gguf.extend_from_slice(&w2.raw_blocks);
        let gguf_path = tmp_dir.join("synth_ptq1.gguf");
        std::fs::write(&gguf_path, &gguf).unwrap();

        let seed1 = [0xA1u8; 57];
        let seed2 = [0xB2u8; 57];
        let pk1 = Ed448SigningKey::from_seed(seed1).verifying_key().0;
        let pk2 = Ed448SigningKey::from_seed(seed2).verifying_key().0;
        let kf1 = tmp_dir.join("w1.key");
        let kf2 = tmp_dir.join("w2.key");
        let pf1 = tmp_dir.join("w1.port");
        let pf2 = tmp_dir.join("w2.port");
        std::fs::write(&kf1, &seed1).unwrap();
        std::fs::write(&kf2, &seed2).unwrap();

        let spawn_worker = |kf: &Path, pf: &Path, inject_fault: Option<u32>| -> (ChildGuard, String) {
            let mut cmd = Command::new(&bin);
            cmd.arg("--model")
                .arg(&gguf_path)
                .arg("--host")
                .arg("127.0.0.1")
                .arg("--port")
                .arg("0")
                .arg("--port-file")
                .arg(pf)
                .arg("--key-file")
                .arg(kf)
                .arg("--model-id")
                .arg("77")
                .arg("--no-gpu")
                .arg("--threads")
                .arg("4");
            if let Some(call) = inject_fault {
                cmd.arg("--inject-fault-call").arg(call.to_string());
            }
            let child = cmd
                .stdout(Stdio::null())
                .stderr(Stdio::piped())
                .spawn()
                .expect("spawn llama-dark-pouw-worker");
            let guard = ChildGuard(child);
            let mut addr = None;
            for _ in 0..200 {
                if let Ok(s) = std::fs::read_to_string(pf) {
                    let trimmed = s.trim();
                    if !trimmed.is_empty() {
                        addr = Some(format!("127.0.0.1:{trimmed}"));
                        break;
                    }
                }
                std::thread::sleep(Duration::from_millis(25));
            }
            (guard, addr.expect("worker wrote port-file"))
        };

        let (_g1, addr1) = spawn_worker(&kf1, &pf1, Some(1));
        let (_g2, addr2) = spawn_worker(&kf2, &pf2, None);

        let run_cfg = BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            crs_seed: STREAM_CRS,
            act_bits: 10,
            max_session_rows: 16,
            chunk_w: 32,
            ..BonsaiRunConfig::default()
        };
        let x1 = synth_f32_vec(2 * 256, -1.5, 1.5, &mut seed);
        let x2 = synth_f32_vec(2 * 256, -1.5, 1.5, &mut seed);

        // Part 1: Direct TcpDarkPouwWorkerBackend with wavefront begin_step(2) + Ed448 QAUTH (291 B)
        // + WorkerReceipt (315 B) + WorkerStreamReceipt (371 B) + MSG_RECEIPT_INFO (106 B)
        // speaking live to honest C++ worker #2.
        {
            let mut client =
                TcpDarkPouwWorkerBackend::connect(&addr2, run_cfg.clone(), pk2).unwrap();
            client.set_io_timeout(Some(Duration::from_secs(30))).unwrap();
            client.enable_worker_ed448_receipts(WorkerEd448AuthConfig {
                client_sk: Ed448SigningKey::from_seed([0xC3; 57]),
                channel: [0x58; 32],
                model_id: 77,
                fee_per_query: 25,
                current_slot: 10_000,
                max_slot_skew: 32,
                // `dark-pouw-worker` derives its ML-DSA-44 receipt key from its Ed448 seed.
                expected_mldsa44_pk_hash: Some(
                    crate::receipt_pq::ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(seed2)).pk_hash(),
                ),
                retain_honest_evidence: true,
            });
            client.prepare_all_parallel(&[&w1, &w2]).unwrap();
            client.begin_step(2).unwrap();
            let y1 = client.project_rotated(&w1, &x1, 2).unwrap();
            let y2 = client.project_rotated(&w2, &x2, 2).unwrap();
            assert!(cosine_f32(&w1.apply_fp32_rows(&x1, 2).unwrap(), &y1) > 0.9999);
            assert!(cosine_f32(&w2.apply_fp32_rows(&x2, 2).unwrap(), &y2) > 0.9999);
            assert_eq!(client.stats().verified_receipts, 2);
            assert_eq!(client.stats().verified_stream_receipts, 2);
            assert_eq!(client.stats().rejected_sk_reads, 0);
            assert!(client.last_receipt.unwrap().verify_strict());
            let (r_pk, last_seq, cap, sz) = client.receipt_info().unwrap();
            assert_eq!((r_pk, last_seq, cap, sz), (pk2, 2, 64, 2));
        }

        // Part 2: GrieflessBonsaiBackend<TcpDarkPouwStreamWorker, WorkerEd448Auth> across poisoned
        // C++ worker #1 (--inject-fault-call 1) + honest C++ worker #2: transparent failover + slash!
        {
            let tw1 = TcpDarkPouwStreamWorker::connect_pinned(
                &addr1,
                run_cfg.clone(),
                pk1,
                crate::receipt_pq::ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(seed1)).pk_hash(),
                None,
                Some(Duration::from_secs(30)),
            )
            .unwrap();
            let tw2 = TcpDarkPouwStreamWorker::connect_pinned(
                &addr2,
                run_cfg.clone(),
                pk2,
                crate::receipt_pq::ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(seed2)).pk_hash(),
                None,
                Some(Duration::from_secs(30)),
            )
            .unwrap();
            let failover_cfg = FailoverConfig {
                params: run_cfg.stream_params(),
                crs: run_cfg.crs_seed,
                rows: 1,
                channel: [0x59; 32],
                model_id: 77,
                fee: 50,
                max_skew: 32,
                deadline: Duration::from_secs(30),
                suspect_cooldown: Duration::from_secs(30),
                hedge_after: None,
            };
            let mut backend = GrieflessBonsaiBackend::new(
                run_cfg.clone(),
                failover_cfg,
                Ed448SigningKey::from_seed([0xC4; 57]),
                vec![tw1, tw2],
                20_000,
            )
            .unwrap();
            backend.prepare_all_parallel(&[&w1]).unwrap();
            backend.begin_step(2).unwrap();

            let y_pool = backend
                .project_rotated(&w1, &x1, 2)
                .expect("live C++ failover must succeed with 0 aborts");
            assert!(cosine_f32(&w1.apply_fp32_rows(&x1, 2).unwrap(), &y_pool) > 0.9999);
            assert_eq!(
                backend.stats().rejected_sk_reads,
                0,
                "poisoned C++ primary must be caught pre-decrypt (sk_reads == 0)"
            );

            let verdicts = backend.judge().unwrap();
            assert_eq!(verdicts.len(), 1);
            assert_eq!(backend.outbox().len(), 1, "poisoned C++ worker #1 must be convicted");
            let ev = backend.outbox_mut().drain().pop().unwrap();
            assert_eq!(ev.worker, pk1);
            ev.verify_admissibility(20_002, 32)
                .expect("live C++ Ed448WorkerStreamReceipt admissibility");

            let commits = backend.commitments_for(&w1).unwrap();
            let pending = backend.slash_evidence_to_worker_ed448_pending(&ev, None);
            pending.verify_admissibility(20_002, 32).unwrap();
            let chal = ev.challenger(&commits).expect("build Dispute58 challenger");
            let outcome = chal
                .drive_worker_ed448_dispute58_court(
                    &pending.receipt,
                    &pending.auth,
                    [0x77; 32],
                    None,
                    Address::new_from_array([0x77; 32]),
                    Address::new_from_array([0xC4; 32]),
                    20_020,
                    20_002,
                    32,
                    WorkerCourtStrategy::WithholdY,
                    None,
                    None,
                )
                .expect("adjudicate live C++ Ed448 fault on Dispute58 court");
            assert_eq!(
                outcome.verdict,
                crate::stream_dispute::Verdict::SlashWorker,
                "expected SlashWorker verdict, got {outcome:?}"
            );
            println!(
                "LIVE C++ ED448 E2E PASS: wavefront QAUTH(291B)+WorkerReceipt(315B)+WorkerStreamReceipt(371B)+RECEIPT_INFO(106B) verified, failover=0 aborts, sk_reads_on_tamper=0, Dispute58 verdict={:?} ({:?})",
                outcome.verdict, outcome.fault_kind
            );
        }

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn packed_multi_row_bonsai_ptq1_parity_and_tamper_sk_reads_zero() {
        let mut seed = 0x547A_B05A;
        let model = synth_bonsai_model(false, &mut seed);
        let trunk = model.trunk_weights();
        assert_eq!(trunk.len(), 16, "4-layer Bonsai trunk has 16 fused PTQ1_0 projections");

        let prompt = [1u32, 5, 11, 23, 7, 19, 3, 29]; // T = 8 MTP/prefill batch
        let local_lm = Some((ScaleQuantMode::ColMaxNorm7, 10u8));

        // 1. Unpacked reference confidential run (B_act = 10 -> n_limbs = 2, 16 KSKs)
        let unpacked_cfg = BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            stream_params_override: Some(StreamParams::insecure_test(128)),
            chunk_w: 8,
            decayed_ef: true,
            act_bits: 10,
            stream_lm_head: false,
            crs_seed: STREAM_CRS,
            max_session_rows: 64,
            packed_batch_rows: 0,
        };
        let mut unpacked_backend = InProcessStreamReinsPireBackend::new(unpacked_cfg.clone());
        unpacked_backend.prepare_all_parallel(&trunk).unwrap();
        let mut st_unpacked =
            BonsaiModelState::new_chunkbuf(&model.config, unpacked_cfg.chunk_buf_config());
        let (h_unpacked, logits_unpacked) = forward_tokens(
            &model,
            &mut unpacked_backend,
            &mut st_unpacked,
            &prompt,
            false,
            local_lm,
        )
        .unwrap();

        // 2. Packed multi-row ring-slot run (R = 8, 1 shared KSK, direct i16 limb fusion -> n_limbs = 1!)
        let packed_cfg = BonsaiRunConfig {
            packed_batch_rows: 8,
            ..unpacked_cfg.clone()
        };
        let mut packed_backend = InProcessStreamReinsPireBackend::new(packed_cfg.clone());
        packed_backend.prepare_packed_all_parallel(&trunk, 8).unwrap();
        let mut st_packed =
            BonsaiModelState::new_chunkbuf(&model.config, packed_cfg.chunk_buf_config());
        let (h_packed, logits_packed) = forward_tokens(
            &model,
            &mut packed_backend,
            &mut st_packed,
            &prompt,
            false,
            local_lm,
        )
        .unwrap();

        // Exact bit-for-bit numerical parity between packed multi-row and unpacked StreamReinsPIRe!
        assert_eq!(h_packed, h_unpacked, "packed hidden state must match unpacked bit-for-bit");
        assert_eq!(logits_packed, logits_unpacked, "packed logits must match unpacked bit-for-bit");

        let us = unpacked_backend.stats();
        let ps = packed_backend.stats();
        assert_eq!(ps.projections, 16);
        assert_eq!(ps.packed_queries, 16);
        assert_eq!(ps.total_limbs, 16, "direct i16 limb fusion runs 1 limb per projection");
        assert!(us.total_limbs >= 32, "unpacked i8 splits act_bits=10 into >= 2 limbs");
        // Payload bytes (excluding fixed 8B vs 24B framing headers) drop by exact 2.0x;
        // total uplink (query + KSK) drops > 2.3x on this 16-projection trunk!
        let packed_payload = ps.query_bytes - 16 * 24;
        let unpacked_payload = us.query_bytes - 16 * 8;
        assert_eq!(
            packed_payload * 2,
            unpacked_payload,
            "packed i16 payload ({packed_payload}) must be exact half of unpacked ({unpacked_payload})"
        );
        assert!(
            (ps.query_bytes + ps.ksk_upload_bytes) * 2 < (us.query_bytes + us.ksk_upload_bytes),
            "packed total uplink ({}) must be < half unpacked ({})",
            ps.query_bytes + ps.ksk_upload_bytes,
            us.query_bytes + us.ksk_upload_bytes
        );
        assert!(
            ps.response_bytes * 2 <= us.response_bytes + 16 * 40,
            "packed response_bytes ({}) must be ~half unpacked ({})",
            ps.response_bytes,
            us.response_bytes
        );
        assert_eq!(
            us.ksk_upload_bytes / ps.ksk_upload_bytes,
            16,
            "single-KSK packed step cuts KSK upload by 16x for T=8, limbs=2"
        );

        // 3. Tampered worker reply on packed path: MUST reject pre-decrypt (sk_reads == 0).
        let w0 = trunk[0];
        let x0 = synth_f32_vec(8 * w0.k, -1.0, 1.0, &mut seed);
        let sk_before = packed_backend.stats().sk_reads;
        packed_backend.set_detailed_fault_for_test(Some(InProcessFaultInjection {
            target_weight: Some(w0.name.clone()),
            target_query_1based: None,
            mode: InProcessFaultMode::CorruptBStarPacking {
                row: 5,
                col: 13,
                delta: 1,
            },
        }));
        let err = packed_backend.project_rotated(w0, &x0, 8).unwrap_err();
        assert!(
            matches!(err, InferenceError::StreamRejected(StreamReject::Direct)),
            "expected StreamReject::Direct on tampered packed reply, got {err:?}"
        );
        assert_eq!(
            packed_backend.stats().sk_reads,
            sk_before,
            "sk_reads MUST NOT increase on tampered packed reply"
        );
        assert_eq!(packed_backend.stats().rejected_sk_reads, 0, "rejected_sk_reads MUST be 0");

        // 4. Subsequent honest packed query succeeds with freshly refreshed sketch.
        packed_backend.set_detailed_fault_for_test(None);
        let y_ok = packed_backend.project_rotated(w0, &x0, 8).unwrap();
        let y_ref = w0
            .apply_col_quant_rows(&x0, 8, ScaleQuantMode::ColMaxNorm7, 10)
            .unwrap();
        assert_eq!(y_ok, y_ref, "honest packed recovery after sketch refresh is exact");
    }

    #[test]
    fn packed_fallback_charges_one_fresh_key_per_limb_and_chunk() {
        let mut seed = 0x75A4_9201;
        let weight = synth_ptq1_weight("fallback.weight", 256, 128, 0.05, false, &mut seed);
        let width = 4;
        let rows = 2 * width + 1;
        let cfg = verifiable_run_cfg(width, false);
        let params = cfg.stream_params();
        let mut backend = InProcessStreamReinsPireBackend::new(cfg.clone());
        backend.prepare_packed_weight(&weight, width).unwrap();
        let key = (weight.name.clone(), width);
        let prepared = Arc::get_mut(backend.packed_prepared.get_mut(&key).unwrap()).unwrap();
        // Tighten the public bound to exercise two limbs even on this small
        // fixture. Keep the encryption scale and actual weight unchanged.
        let lp = &mut prepared.server.public.base;
        lp.msg_abs_max = lp.msg_abs_max.min(31 * lp.col_l1_max as i64);
        let (_, limbs, _) = public_balanced_radix_plan_i16(lp, 511).unwrap();
        assert_eq!(limbs, 2);

        let input = synth_f32_vec(rows * weight.k, -1.0, 1.0, &mut seed);
        let output = backend.project_rotated(&weight, &input, rows).unwrap();
        let expected = weight.apply_col_quant_rows(
            &input, rows, ScaleQuantMode::ColMaxNorm7, cfg.act_bits,
        ).unwrap();
        assert_eq!(output, expected);
        let stats = backend.stats();
        assert_eq!(stats.total_limbs, limbs);
        assert_eq!(stats.packed_queries, limbs * rows.div_ceil(width));
        assert_eq!(stats.ksk_upload_bytes, stats.packed_queries * params.upload_bytes_per_row());

        // A partial final chunk still consumes padded slots. A second
        // encryption in the same layer under that session is disallowed.
        let session = StreamSession::new_single(&params, &cfg.crs_seed, &SeedSource::OsEntropy).unwrap();
        let plp = &backend.packed_prepared[&key].server.public;
        let one = vec![1i16; weight.k];
        session.query_packed_rows_i16(plp, &one, 1).unwrap();
        assert!(matches!(
            session.query_packed_rows_i16(plp, &one, 1),
            Err(dark_pouw::stream_reinspire::StreamError::SecretReuse)
        ));
    }

    #[test]
    fn packed_vs_unpacked_wan_bandwidth_measurement_t_4_8_16() {
        // 1. Live Everyday80 (n = 2048, 58-bit Q_STREAM) real PTQ1_0 ColMaxNorm7 tile parity at T = 8
        //    (8 rows x 256 cols packed into ONE single n = 2048 ring ciphertext + ONE n = 2048 output block!)
        let mut seed = 0xE80_5427;
        let tile = synth_ptq1_weight("bonsai.tile.256x256", 256, 256, 0.05, true, &mut seed);
        let x8 = synth_f32_vec(8 * 256, -1.5, 1.5, &mut seed);

        let unpacked_cfg = BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            stream_params_override: None, // PRODUCTION Everyday80 (n = 2048, q = 58b, ell = 8)
            act_bits: 10,
            max_session_rows: 32,
            packed_batch_rows: 0,
            ..BonsaiRunConfig::default()
        };
        let packed_cfg = BonsaiRunConfig {
            packed_batch_rows: 8,
            ..unpacked_cfg.clone()
        };

        let mut u_be = InProcessStreamReinsPireBackend::new(unpacked_cfg);
        let y_u = u_be.project_rotated(&tile, &x8, 8).unwrap();

        let mut p_be = InProcessStreamReinsPireBackend::new(packed_cfg);
        let y_p = p_be.project_rotated(&tile, &x8, 8).unwrap();
        let y_clear = tile
            .apply_col_quant_rows(&x8, 8, ScaleQuantMode::ColMaxNorm7, 10)
            .unwrap();
        assert_eq!(y_p, y_u, "Production Everyday80 (n=2048) packed == unpacked bit-for-bit!");
        assert_eq!(y_p, y_clear, "Production Everyday80 (n=2048) packed == clear ColMaxNorm7 exact!");

        let u_total_up = u_be.stats().query_bytes + u_be.stats().ksk_upload_bytes;
        let p_total_up = p_be.stats().query_bytes + p_be.stats().ksk_upload_bytes;
        let ratio_live = u_total_up as f64 / p_total_up as f64;
        assert!(
            ratio_live > 10.0,
            "Everyday80 T=8 tile uplink reduction should exceed 10x, got {ratio_live:.2}x ({u_total_up} -> {p_total_up})"
        );

        // Model compact StreamReinsPIRe payloads at full T-row occupancy.
        // Excludes transport, receipts, setup hints and retries. A streamed
        // head here scores every row, as in a speculative window. Last-row
        // prefill and a partly filled final chunk have different costs.
        let payload = |k: usize, n: usize, projections: usize, rows: usize, limbs: usize, packed: bool| {
            let header = if packed { 24 } else { 8 };
            let messages = projections * if packed { limbs } else { 1 };
            let query = header * messages + (rows * limbs * k * 58).div_ceil(8);
            let response = 40 * messages + (rows * limbs * n * 58).div_ceil(8);
            (query, response)
        };
        let cfg_2b = BonsaiConfig::bonsai_2b();
        let cfg_27b = BonsaiConfig::bonsai_27b();
        let model_dims = |c: &BonsaiConfig| -> (usize, usize, usize) {
            let d = c.hidden_size;
            let inter = c.intermediate_size;
            let qkv_d = c.qkv_dim();
            let v_d = c.val_dim();
            let nh = c.num_attention_heads;
            let nkv = c.num_key_value_heads;
            let ahd = c.head_dim;
            let mut k_sum = 0usize;
            let mut n_sum = 0usize;
            let mut n_proj = 0usize;
            for l in 0..c.num_layers {
                if c.is_full_attention(l) {
                    k_sum += d + nh * ahd + d + inter;
                    n_sum += (2 * nh * ahd + 2 * nkv * ahd) + d + 2 * inter + d;
                } else {
                    k_sum += d + v_d + d + inter;
                    n_sum += (qkv_d + v_d) + d + 2 * inter + d;
                }
                n_proj += 4;
            }
            (k_sum, n_sum, n_proj)
        };

        let p_ev80 = SecurityTier::Everyday80.stream_profile().params();
        let ksk_bytes = p_ev80.upload_bytes_per_row();
        for (label, c) in [("Bonsai-2-2B", &cfg_2b), ("Bonsai-2.5-27B", &cfg_27b)] {
            let (trunk_k, trunk_n, trunk_count) = model_dims(c);
            assert_eq!(trunk_count, 4 * c.num_layers);
            for (head, k_sum, n_sum, count) in [
                ("local", trunk_k, trunk_n, trunk_count),
                ("streamed", trunk_k + c.hidden_size, trunk_n + c.vocab_size, trunk_count + 1),
            ] {
                for t in [4usize, 8, 16] {
                    // One wavefront over distinct layers. Unpacked uses two
                    // limbs per row, packed uses one direct i16 limb.
                    let (uq, ud) = payload(k_sum, n_sum, count, t, 2, false);
                    let (pq, pd) = payload(k_sum, n_sum, count, t, 1, true);
                    let per_token = |bytes: usize| bytes as f64 / t as f64;
                    println!(
                        "WAN_TABLE model={label} head={head} projections={count} T={t} estimated B/token (query,KSK,reply): unpacked=({:.1},{:.1},{:.1}) packed=({:.1},{:.1},{:.1})",
                        per_token(uq), per_token(2 * t * ksk_bytes), per_token(ud),
                        per_token(pq), per_token(ksk_bytes), per_token(pd),
                    );
                }
            }
        }
        println!(
            "LIVE_TILE Everyday80(n=2048) 256x256 T=8: unpacked_up={} B ({:.1} B/tok) -> packed_up={} B ({:.1} B/tok) ({:.2}x cut) | unpacked_dn={} B -> packed_dn={} B ({:.2}x cut)",
            u_total_up,
            u_total_up as f64 / 8.0,
            p_total_up,
            p_total_up as f64 / 8.0,
            ratio_live,
            u_be.stats().response_bytes,
            p_be.stats().response_bytes,
            u_be.stats().response_bytes as f64 / p_be.stats().response_bytes as f64,
        );

        // 1b. Live Everyday80 (n = 2048) PTQ1_0 ColMaxNorm7 tile measurements across T = 4, 8, 16
        for t_rows in [4usize, 8, 16] {
            let k_t = 128usize;
            let n_t = 128usize;
            let w_t = synth_ptq1_weight(
                &format!("bonsai.tile.ev80.t{t_rows}"),
                k_t,
                n_t,
                0.05,
                true,
                &mut seed,
            );
            let x_t = synth_f32_vec(t_rows * k_t, -1.5, 1.5, &mut seed);
            let u_cfg_t = BonsaiRunConfig {
                security: SecurityTier::Everyday80,
                stream_params_override: None,
                act_bits: 10,
                max_session_rows: 64,
                packed_batch_rows: 0,
                ..BonsaiRunConfig::default()
            };
            let p_cfg_t = BonsaiRunConfig {
                packed_batch_rows: t_rows,
                ..u_cfg_t.clone()
            };
            let mut ub = InProcessStreamReinsPireBackend::new(u_cfg_t);
            let yu = ub.project_rotated(&w_t, &x_t, t_rows).unwrap();
            let mut pb = InProcessStreamReinsPireBackend::new(p_cfg_t);
            let yp = pb.project_rotated(&w_t, &x_t, t_rows).unwrap();
            assert_eq!(yp, yu, "Everyday80 128x128 T={t_rows} packed == unpacked bit-for-bit");
            for (stats, packed) in [(ub.stats(), false), (pb.stats(), true)] {
                let (q, d) = payload(k_t, n_t, 1, t_rows, stats.total_limbs, packed);
                assert_eq!((stats.query_bytes, stats.response_bytes), (q, d));
                let keys = if packed { stats.total_limbs } else { stats.total_limbs * t_rows };
                assert_eq!(stats.ksk_upload_bytes, keys * ksk_bytes);
            }
            let u_up = ub.stats().query_bytes + ub.stats().ksk_upload_bytes;
            let p_up = pb.stats().query_bytes + pb.stats().ksk_upload_bytes;
            let u_dn = ub.stats().response_bytes;
            let p_dn = pb.stats().response_bytes;
            println!(
                "LIVE_TILE_SWEEP Everyday80(n=2048) 128x128 T={t_rows:2}: unpacked_up={} B ({:.1} B/tok) -> packed_up={} B ({:.1} B/tok) ({:.2}x cut) | unpacked_dn={} B ({:.1} B/tok) -> packed_dn={} B ({:.1} B/tok) ({:.2}x cut)",
                u_up,
                u_up as f64 / t_rows as f64,
                p_up,
                p_up as f64 / t_rows as f64,
                u_up as f64 / p_up as f64,
                u_dn,
                u_dn as f64 / t_rows as f64,
                p_dn,
                p_dn as f64 / t_rows as f64,
                u_dn as f64 / p_dn as f64,
            );
        }

    }

    #[test]
    fn payword_tick_checks_progress_and_refuses_replay() {
        let tab = TabTickSession::ephemeral_os_seeded(256, 1).unwrap();
        let PayWordBackend::Tab { mut payer, mut verifier } = tab.backend else {
            unreachable!("ephemeral_os_seeded always creates PayWordBackend::Tab");
        };
        for tick in 1..=256 {
            let frame = payer.next_tick().unwrap().to_wire_bytes();
            assert_eq!(verifier.verify_wire_tick(&frame).unwrap(), 1);
            assert!(verifier.verify_wire_tick(&frame).is_err());
            assert_eq!(verifier.highest_tick(), tick);
        }
        assert!(payer.next_tick().is_err());
    }

    #[test]
    #[ignore = "performance measurement only; use a controlled benchmark host"]
    fn payword_tick_batch_latency() {
        let tab = TabTickSession::ephemeral_os_seeded(10_000, 1).unwrap();
        let PayWordBackend::Tab { mut payer, mut verifier } = tab.backend else {
            unreachable!("ephemeral_os_seeded always creates PayWordBackend::Tab");
        };
        let frames: Vec<_> = (0..10_000)
            .map(|_| payer.next_tick().unwrap().to_wire_bytes())
            .collect();
        // Warm one batch and measure 99 more, without timing key setup.
        let mut samples = Vec::new();
        for (i, batch) in frames.chunks_exact(100).enumerate() {
            let start = Instant::now();
            for frame in batch {
                assert_eq!(verifier.verify_wire_tick(frame).unwrap(), 1);
            }
            if i > 0 {
                samples.push(start.elapsed().as_nanos());
            }
        }
        samples.sort_unstable();
        println!(
            "TAB_PAYWORD_VERIFY 99 batches of 100, median {:.1}, p95 {:.1} ns/tick",
            samples[49] as f64 / 100.0, samples[94] as f64 / 100.0,
        );
    }

    #[test]
    fn drgbin_tcp_packed_r4_r8_bonsai_ptq1_and_tab_ticks_e2e() {
        use crate::http_node::{
            WorkerEd448PersistentConfig, WorkerHttpServer, WorkerServerConfig,
        };
        use crate::stream_dispute::{Verdict, DISPUTE58_STANDALONE_PROOF_MAX_BYTES};
        use dreggference_wire::col_dispute::dispute58::DISPUTE58_CLOSED_MAGIC;
        use solana_keypair::Keypair;
        use solana_signer::Signer as SolSigner;

        let mut seed = 0xD86B_1A48;
        let model = synth_bonsai_model(false, &mut seed);
        let trunk = model.trunk_weights();
        assert_eq!(trunk.len(), 16, "4-layer Bonsai trunk has 16 fused PTQ1_0 projections");

        let mut workers = ptq1_workers_from_bonsai_weights(&trunk).unwrap();
        let w0 = workers.remove(0);
        let program_id = Address::new_unique();
        let court_id = Address::new_unique();
        let worker_kp = Keypair::new();
        let worker_ed25519_pk = worker_kp.pubkey().to_bytes();
        let worker_ed448_sk = Ed448SigningKey::from_seed([0x71; 57]);
        let worker_ed448_pk = worker_ed448_sk.verifying_key().0;
        let client_ed448_sk = Ed448SigningKey::from_seed([0x72; 57]);
        let dir = tempfile::tempdir().unwrap();
        let journal_path = dir.path().join("drgbin_honest_ed448.log");

        let stream_params = StreamParams::insecure_test(128);
        let server = WorkerHttpServer::start(
            "127.0.0.1:0",
            WorkerServerConfig {
                program_id,
                model_id: 42,
                worker_keypair: worker_kp,
                weights: w0,
                extra_matrices: workers,
                security: SecurityTier::Everyday80,
                stream_params_override: Some(stream_params),
                cluster_genesis: [0u8; 32],
                crs_epoch: 0,
                fee_per_prompt: 100,
                rpc_url: None,
                defense_cache_capacity: 4096,
                ed448_signer: Some(WorkerEd448PersistentConfig {
                    signing_key: worker_ed448_sk.clone(),
                    epoch: 3,
                    pq_root: [0x9A; 32],
                    journal_path,
                    max_entries: 1024,
                }),
            },
        )
        .unwrap();

        let local_lm = Some((ScaleQuantMode::ColMaxNorm7, 10u8));
        let unit_price = 1_000u64;

        // Exercise BOTH R = 4 (with multi-token greedy generation!) and R = 8 (full 8-token batch!)
        for packed_rows in [4usize, 8usize] {
            server.prepare_packed_layers(packed_rows).unwrap();
            let prompt: Vec<u32> = (0..packed_rows).map(|i| ((i * 7 + 3) % 60) as u32).collect();

            let run_cfg = BonsaiRunConfig {
                security: SecurityTier::Everyday80,
                stream_params_override: Some(stream_params),
                chunk_w: 8,
                decayed_ef: true,
                act_bits: 10,
                stream_lm_head: false,
                crs_seed: STREAM_CRS,
                max_session_rows: 64,
                packed_batch_rows: packed_rows,
            };

            // 1. In-process packed reference
            let mut ref_be = InProcessStreamReinsPireBackend::new(run_cfg.clone());
            ref_be.prepare_packed_all_parallel(&trunk, packed_rows).unwrap();
            let mut st_ref =
                BonsaiModelState::new_chunkbuf(&model.config, run_cfg.chunk_buf_config());
            let (h_ref, logits_ref) = forward_tokens(
                &model,
                &mut ref_be,
                &mut st_ref,
                &prompt,
                false,
                local_lm,
            )
            .unwrap();
            let gen_ref =
                generate_greedy(&model, &mut ref_be, &prompt, 2, &run_cfg, false, local_lm)
                    .unwrap();

            // 2. Live multi-thread DRGBIN01 TCP worker backend + PQ TabTickFrame streaming!
            let (tab_payer, tab_verifier) =
                DrgBinTabPayer::ephemeral_os_seeded(1_024, unit_price).unwrap();
            let tab_id = tab_payer.tab_id();
            let allowance_id = tab_payer.allowance_id();
            let chain_id = tab_payer.chain_id();
            let pay_root = tab_payer.pay_root();
            let max_ticks = tab_payer.max_ticks();
            server
                .register_tab_verifier(tab_verifier, tab_payer.session_payer())
                .unwrap();

            let connected = Instant::now();
            let mut tcp_be = TcpDarkPouwWorkerBackend::connect_drgbin(
                &server.base_url(),
                run_cfg.clone(),
                worker_ed448_pk,
                worker_ed25519_pk,
                Some(server.manifest_root()),
                DrgBinPackedConfig {
                    channel: [0xA0 + packed_rows as u8; 32],
                    user_pk: [0xB1; 32],
                    deposit_cap: 10_000_000,
                    fee_per_query: 100 * packed_rows as u64, // the worker bills fee_per_prompt per packed row
                    court_id,
                    client_ed448_sk: client_ed448_sk.clone(),
                    current_slot: 50_000,
                    max_slot_skew: 32,
                    expected_mldsa44_pk_hash: Some(crate::receipt_pq::ReceiptPqKey::from_ed448(&worker_ed448_sk).pk_hash()),
                    retain_honest_evidence: packed_rows == 4,
                },
            )
            .unwrap();
            tcp_be.enable_drgbin_tab_payer(tab_payer).unwrap();
            tcp_be.register_drgbin_weights(&trunk).unwrap();
            tcp_be.prepare_all_parallel(&trunk).unwrap();

            let mut st_tcp =
                BonsaiModelState::new_chunkbuf(&model.config, run_cfg.chunk_buf_config());
            let (h_tcp, logits_tcp) = forward_tokens(
                &model,
                &mut tcp_be,
                &mut st_tcp,
                &prompt,
                false,
                local_lm,
            )
            .unwrap();
            assert_eq!(
                h_tcp, h_ref,
                "DRGBIN01 TCP packed R={packed_rows} hidden state must match in-process bit-for-bit"
            );
            assert_eq!(
                logits_tcp, logits_ref,
                "DRGBIN01 TCP packed R={packed_rows} logits must match in-process bit-for-bit"
            );

            let gen_tcp =
                generate_greedy(&model, &mut tcp_be, &prompt, 2, &run_cfg, false, local_lm)
                    .unwrap();
            assert_eq!(
                gen_tcp.generated_tokens, gen_ref.generated_tokens,
                "DRGBIN01 TCP packed R={packed_rows} generated tokens must match in-process exactly"
            );
            assert_eq!(
                gen_tcp.final_logits, gen_ref.final_logits,
                "DRGBIN01 TCP packed R={packed_rows} final logits must match in-process bit-for-bit"
            );

            // One pooled socket carries every frame. The worker closes one that is silent for
            // `KEEPALIVE_NEXT_REQ_TIMEOUT`, which this client is only while it computes between frames.
            let silences = connected.elapsed().as_secs() / crate::http_node::KEEPALIVE_NEXT_REQ_TIMEOUT.as_secs();
            let opened = tcp_be.drgbin_tcp_connections_opened().unwrap();
            assert!(
                (1..=1 + silences).contains(&opened),
                "{opened} DRGBIN01 connections, with time for {silences} silences"
            );
            // 16 projections (forward_tokens) + 16 (prefill) + 16 (decode 1) + 16 (decode 2) = 64
            //Wait: generate_greedy runs prefill (16) + 1 decode step for 2 generated tokens (32 total)!
            let expected_ticks = tcp_be.stats().packed_queries as u32;
            assert!(expected_ticks >= 48, "expected >= 48 packed TCP projections, got {expected_ticks}");
            assert_eq!(tcp_be.stats().tab_ticks_released, expected_ticks);
            assert_eq!(tcp_be.stats().tab_ticks_blocked, 0);
            assert_eq!(tcp_be.stats().rejected_queries, 0);
            assert_eq!(tcp_be.stats().rejected_sk_reads, 0);
            assert_eq!(tcp_be.stats().verified_stream_receipts, expected_ticks as usize);

            let payer_ref = tcp_be.drgbin_tab_payer().unwrap();
            assert_eq!(payer_ref.sent_ticks(), expected_ticks);
            assert_eq!(payer_ref.server_confirmed_ticks(), expected_ticks);
            assert_eq!(payer_ref.blocked_on_tamper(), 0);
            assert_eq!(
                server.tab_verifier_stats(&tab_id, &allowance_id),
                Some((expected_ticks, u64::from(expected_ticks) * unit_price))
            );
            let voucher = server.tab_verifier_voucher(&tab_id, &allowance_id).unwrap();
            assert_eq!(voucher.tick, expected_ticks);
            voucher
                .verify_against_root(&chain_id, &pay_root, max_ticks)
                .expect("server PayWord settlement voucher must verify against root");

            // Honest exoneration spot-check on captured live TCP packed receipt (zero framing risk!)
            if packed_rows == 4 {
                let mut honest_ev = tcp_be.honest_packed_evidence()[0].clone();
                assert_eq!(honest_ev.attested_fraud_proof(&[]).verify(), Ok(()));
                let mut bad_pq = honest_ev.clone();
                bad_pq.ed448_commitment_pq.signature[29] ^= 1;
                assert!(bad_pq.attested_fraud_proof(&[]).verify().is_err());
                honest_ev.per_row_worker_defense =
                    server.packed_defenses(&honest_ev.qauth.channel, honest_ev.qauth.seq);
                assert!(honest_ev.per_row_worker_defense.is_some());
                let commits = tcp_be.packed_commitments_for(trunk[0], packed_rows).unwrap();
                let chal = honest_ev.challenger(&commits).unwrap();
                assert_eq!(chal.locate_bad_cell(), None);
                let expected = Ed448StreamReceiptExpectation {
                    worker: Ed448VerifyingKey::from_bytes(worker_ed448_pk).unwrap(),
                    model_id: honest_ev.model_id,
                    matrix_idx: honest_ev.matrix_idx,
                    m_rows: packed_rows as u32,
                };
                let out = chal
                    .drive_standalone_dispute58(
                        &honest_ev,
                        &expected,
                        &worker_ed25519_pk,
                        Address::new_from_array([0xEE; 32]),
                        50_020,
                        50_005,
                        32,
                        WorkerCourtStrategy::BestDefense { lie_step: 0 },
                        Some((2, 13)),
                        Some(CaseKind::CaseAPacking),
                    )
                    .unwrap();
                assert!(out.standalone_proof.legacy_tx_bytes <= DISPUTE58_STANDALONE_PROOF_MAX_BYTES);
                assert_eq!(out.court_outcome.verdict, Verdict::ExonerateWorker);
                assert_eq!(&out.court_outcome.tombstone[..8], &DISPUTE58_CLOSED_MAGIC);
            }

            println!(
                "DRGBIN01_TCP_PACKED_PASS R={packed_rows}: queries={expected_ticks} ticks={} prestaged_hits={} up={}B dn={}B conns=1",
                expected_ticks,
                server.prestaged_hits(),
                tcp_be.drgbin_bin_uplink_bytes().unwrap(),
                tcp_be.drgbin_bin_downlink_bytes().unwrap(),
            );
        }
    }

    #[test]
    fn drgbin_tcp_packed_adversarial_cheat_rejects_zero_sk_zero_ticks_and_convicts_dispute58() {
        use crate::http_node::{
            PackedCheatMode, WorkerEd448PersistentConfig, WorkerHttpServer, WorkerServerConfig,
        };
        use crate::stream_dispute::{Verdict, DISPUTE58_STANDALONE_PROOF_MAX_BYTES};
        use dreggference_wire::col_dispute::dispute58::{FaultKind, DISPUTE58_CLOSED_MAGIC};
        use solana_keypair::Keypair;
        use solana_signer::Signer as SolSigner;

        let mut seed = 0xC8EA_7581;
        let model = synth_bonsai_model(false, &mut seed);
        let trunk = model.trunk_weights();
        let w0 = trunk[0];
        let w1 = trunk[1];
        let mut workers = ptq1_workers_from_bonsai_weights(&[w0, w1]).unwrap();
        let m0 = workers.remove(0);

        let program_id = Address::new_unique();
        let court_id = Address::new_unique();
        let challenger = Address::new_from_array([0xDD; 32]);
        let worker_kp = Keypair::new();
        let worker_ed25519_pk = worker_kp.pubkey().to_bytes();
        let worker_ed448_sk = Ed448SigningKey::from_seed([0x81; 57]);
        let worker_ed448_pk = worker_ed448_sk.verifying_key().0;
        let client_ed448_sk = Ed448SigningKey::from_seed([0x82; 57]);
        let dir = tempfile::tempdir().unwrap();
        let journal_path = dir.path().join("drgbin_cheat_ed448.log");

        let stream_params = StreamParams::insecure_test(128);
        let packed_rows = 8usize;
        // Start adversarial TCP worker with `--cheat` on packed (row=3, col=139) -> Case A packing fault!
        let server = WorkerHttpServer::start(
            "127.0.0.1:0",
            WorkerServerConfig {
                program_id,
                model_id: 99,
                worker_keypair: worker_kp,
                weights: m0,
                extra_matrices: workers,
                security: SecurityTier::Everyday80,
                stream_params_override: Some(stream_params),
                cluster_genesis: [0u8; 32],
                crs_epoch: 0,
                fee_per_prompt: 125, // 8 rows x 125 = one 1,000-unit tick per answer
                rpc_url: None,
                defense_cache_capacity: 4096,
                ed448_signer: Some(WorkerEd448PersistentConfig {
                    signing_key: worker_ed448_sk.clone(),
                    epoch: 11,
                    pq_root: [0xAB; 32],
                    journal_path,
                    max_entries: 256,
                }),
            },
        )
        .unwrap();
        server.set_cheat_cell(Some((3, 139)));
        server.prepare_packed_layers(packed_rows).unwrap();

        let (tab_payer, tab_verifier) = DrgBinTabPayer::ephemeral_os_seeded(256, 1_000).unwrap();
        server
            .register_tab_verifier(tab_verifier, tab_payer.session_payer())
            .unwrap();

        let run_cfg = BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            stream_params_override: Some(stream_params),
            chunk_w: 8,
            decayed_ef: true,
            act_bits: 10,
            stream_lm_head: false,
            crs_seed: STREAM_CRS,
            max_session_rows: 64,
            packed_batch_rows: packed_rows,
        };
        let mut client = TcpDarkPouwWorkerBackend::connect_drgbin(
            &server.base_url(),
            run_cfg,
            worker_ed448_pk,
            worker_ed25519_pk,
            Some(server.manifest_root()),
            DrgBinPackedConfig {
                channel: [0xC9; 32],
                user_pk: [0xD1; 32],
                deposit_cap: 1_000_000,
                fee_per_query: 125 * packed_rows as u64, // the worker bills fee_per_prompt per packed row
                court_id,
                client_ed448_sk,
                current_slot: 70_000,
                max_slot_skew: 32,
                expected_mldsa44_pk_hash: Some(crate::receipt_pq::ReceiptPqKey::from_ed448(&worker_ed448_sk).pk_hash()),
                retain_honest_evidence: false,
            },
        )
        .unwrap();
        client.enable_drgbin_tab_payer(tab_payer).unwrap();
        client.register_drgbin_weights(&[w0, w1]).unwrap();
        client.prepare_all_parallel(&[w0, w1]).unwrap();
        client.begin_step(packed_rows).unwrap();

        // 1. Adversarial `--cheat` (Case A: b*[3, 139] += 1 with honest Y) over live DRGBIN01 TCP!
        let x0 = synth_f32_vec(packed_rows * w0.k, -1.2, 1.2, &mut seed);
        let err_a = client.project_rotated(w0, &x0, packed_rows).unwrap_err();
        assert!(
            matches!(err_a, InferenceError::StreamRejected(StreamReject::Direct)),
            "expected pre-decrypt StreamReject::Direct on --cheat, got {err_a:?}"
        );
        assert_eq!(client.stats().sk_reads, 0, "sk_reads MUST remain 0 on forged TCP call");
        assert_eq!(client.stats().rejected_sk_reads, 0, "rejected_sk_reads MUST be 0");
        assert_eq!(client.stats().tab_ticks_released, 0, "0 TabTickFrames sent on forged call");
        assert_eq!(client.stats().tab_ticks_blocked, 1);
        assert_eq!(client.drgbin_tab_payer().unwrap().sent_ticks(), 0);
        assert_eq!(
            server.total_tab_ticks_verified(),
            0,
            "server MUST receive 0 PayWord ticks for forged call"
        );
        assert_eq!(client.pending_packed_disputes().len(), 1);

        // Pinpoint exact (3, 139), build standalone DRGD58OP1 (<= 1,198 B), verify ed448_slash,
        // and convict worker in BOTH interactive 2-round Case A AND uncooperative WithholdY modes!
        let mut ev_a = client.take_pending_packed_disputes().pop().unwrap();
        assert_eq!(ev_a.sk_reads_at_capture, 0);
        let commits0 = client.packed_commitments_for(w0, packed_rows).unwrap();
        let chal_a = ev_a.challenger(&commits0).unwrap();
        assert_eq!(chal_a.locate_bad_cell(), Some((3, 139)));
        let expected_a = Ed448StreamReceiptExpectation {
            worker: Ed448VerifyingKey::from_bytes(worker_ed448_pk).unwrap(),
            model_id: ev_a.model_id,
            matrix_idx: ev_a.matrix_idx,
            m_rows: packed_rows as u32,
        };

        // Uncooperative remote TCP worker (WithholdY -> WorkerTimeoutY -> SlashWorker)
        let out_timeout = chal_a
            .drive_standalone_dispute58(
                &ev_a,
                &expected_a,
                &worker_ed25519_pk,
                challenger,
                70_010,
                70_002,
                32,
                WorkerCourtStrategy::WithholdY,
                None,
                None,
            )
            .unwrap();
        assert_eq!((out_timeout.row_slot, out_timeout.col_j), (3, 139));
        assert!(
            out_timeout.standalone_proof.legacy_tx_bytes <= DISPUTE58_STANDALONE_PROOF_MAX_BYTES
        );
        assert_eq!(out_timeout.court_outcome.verdict, Verdict::SlashWorker);
        assert_eq!(out_timeout.court_outcome.fault_kind, FaultKind::WorkerTimeoutY);

        // Interactive 2-round (Coarse, Fine) conviction against worker's retained defense (Case A!)
        ev_a.per_row_worker_defense = server.packed_defenses(&ev_a.qauth.channel, ev_a.qauth.seq);
        let out_a = chal_a
            .drive_standalone_dispute58(
                &ev_a,
                &expected_a,
                &worker_ed25519_pk,
                challenger,
                70_020,
                70_002,
                32,
                WorkerCourtStrategy::BestDefense { lie_step: 19 },
                None,
                None,
            )
            .unwrap();
        assert_eq!((out_a.row_slot, out_a.col_j), (3, 139));
        assert!(
            out_a.standalone_proof.legacy_tx_bytes <= DISPUTE58_STANDALONE_PROOF_MAX_BYTES,
            "standalone DRGD58OP1 proof {} B exceeds {} B",
            out_a.standalone_proof.legacy_tx_bytes,
            DISPUTE58_STANDALONE_PROOF_MAX_BYTES
        );
        assert!(out_a.ed448_verification.cursor_steps > 0);
        assert_eq!(out_a.court_outcome.verdict, Verdict::SlashWorker);
        assert_eq!(out_a.court_outcome.case_kind, CaseKind::CaseAPacking);
        assert_eq!(out_a.court_outcome.fault_kind, FaultKind::CaseAStepFault);
        assert_eq!(&out_a.court_outcome.tombstone[..8], &DISPUTE58_CLOSED_MAGIC);

        // 2. Adversarial Case B matmul cheat on matrix 1, packed row slot 5, col 77 (Y + b* += 23)!
        server.set_packed_cheat_mode(PackedCheatMode::CorruptYAndBStar {
            matrix_idx: Some(1),
            row: 5,
            col: 77,
            delta: 23,
        });
        // The worker extends no credit: the rejected Case A answer stays unpaid on its escrow (the
        // court settles it), so further work is paid from a fresh escrow.
        let fresh_tab = |client: &mut TcpDarkPouwWorkerBackend| {
            let (payer, verifier) = DrgBinTabPayer::ephemeral_os_seeded(256, 1_000).unwrap();
            let ids = (payer.tab_id(), payer.allowance_id(), payer.chain_id(), payer.pay_root(), payer.max_ticks());
            server.register_tab_verifier(verifier, payer.session_payer()).unwrap();
            client.enable_drgbin_tab_payer(payer).unwrap();
            ids
        };
        let (tab_id, allowance_id, chain_id, pay_root, max_ticks) = fresh_tab(&mut client);
        // Matrix 0 is now honest (CorruptYAndBStar targets matrix_idx == Some(1) only!):
        // verify honest projection succeeds & streams 1 TabTickFrame!
        let y0_ok = client.project_rotated(w0, &x0, packed_rows).unwrap();
        let y0_ref = w0
            .apply_col_quant_rows(&x0, packed_rows, ScaleQuantMode::ColMaxNorm7, 10)
            .unwrap();
        assert_eq!(y0_ok, y0_ref);
        assert_eq!(server.total_tab_ticks_verified(), 1);
        assert_eq!(client.drgbin_tab_payer().unwrap().sent_ticks(), 1);

        // Now matrix 1 cheats on (5, 77) -> MUST reject pre-decrypt, sk_reads unchanged, 0 ticks sent!
        let sk_before_b = client.stats().sk_reads;
        let x1 = synth_f32_vec(packed_rows * w1.k, -1.2, 1.2, &mut seed);
        let err_b = client.project_rotated(w1, &x1, packed_rows).unwrap_err();
        assert!(matches!(
            err_b,
            InferenceError::StreamRejected(StreamReject::Direct)
        ));
        assert_eq!(client.stats().sk_reads, sk_before_b);
        assert_eq!(client.stats().rejected_sk_reads, 0);
        assert_eq!(
            server.total_tab_ticks_verified(),
            1,
            "0 additional PayWord ticks sent on Case B cheat!"
        );
        // Counted per escrow: the first blocked answer of the escrow opened after Case A.
        assert_eq!(client.drgbin_tab_payer().unwrap().blocked_on_tamper(), 1);

        let mut ev_b = client.take_pending_packed_disputes().pop().unwrap();
        ev_b.per_row_worker_defense = server.packed_defenses(&ev_b.qauth.channel, ev_b.qauth.seq);
        let commits1 = client.packed_commitments_for(w1, packed_rows).unwrap();
        let chal_b = ev_b.challenger(&commits1).unwrap();
        assert_eq!(chal_b.locate_bad_cell(), Some((5, 77)));
        let expected_b = Ed448StreamReceiptExpectation {
            worker: Ed448VerifyingKey::from_bytes(worker_ed448_pk).unwrap(),
            model_id: ev_b.model_id,
            matrix_idx: ev_b.matrix_idx,
            m_rows: packed_rows as u32,
        };
        let out_b = chal_b
            .drive_standalone_dispute58(
                &ev_b,
                &expected_b,
                &worker_ed25519_pk,
                challenger,
                70_040,
                70_002,
                32,
                WorkerCourtStrategy::BestDefense { lie_step: 7 },
                None,
                None,
            )
            .unwrap();
        assert_eq!((out_b.row_slot, out_b.col_j), (5, 77));
        assert!(out_b.standalone_proof.legacy_tx_bytes <= DISPUTE58_STANDALONE_PROOF_MAX_BYTES);
        assert_eq!(out_b.court_outcome.verdict, Verdict::SlashWorker);
        assert_eq!(out_b.court_outcome.case_kind, CaseKind::CaseBMatmul);
        assert_eq!(out_b.court_outcome.fault_kind, FaultKind::CaseBStepFault);

        // Verify live wire negative checks on OP_PAY_TAB_TICK: replay & forged preimage MUST fail!
        let probe_client = HttpWorkerClient::new(server.base_url());
        let last_valid_tick = client.drgbin_tab_payer().unwrap().last_tick().unwrap();
        assert!(
            probe_client.pay_tab_tick_bin(&last_valid_tick).is_err(),
            "replayed TabTickFrame must be rejected over DRGBIN01"
        );
        let mut forged_tick = last_valid_tick;
        forged_tick.tick += 1;
        forged_tick.preimage[0] ^= 0xFF;
        assert!(
            probe_client.pay_tab_tick_bin(&forged_tick).is_err(),
            "forged PayWord preimage must be rejected over DRGBIN01"
        );
        assert_eq!(server.total_tab_ticks_verified(), 1);

        // Verify settlement voucher on server accounts ONLY for the 1 honest call (never the 2 forged calls!)
        let voucher1 = server.tab_verifier_voucher(&tab_id, &allowance_id).unwrap();
        assert_eq!(voucher1.tick, 1);
        voucher1
            .verify_against_root(&chain_id, &pay_root, max_ticks)
            .expect("PayWord settlement voucher must verify with exact honest tick count = 1");

        // 3. Recovery after clearing cheat: fresh PackedDirectStreamSketch succeeds & streams tick #2
        // (the first tick of the escrow opened after the Case B dispute).
        server.set_packed_cheat_mode(PackedCheatMode::Honest);
        let (tab_id, allowance_id, chain_id, pay_root, max_ticks) = fresh_tab(&mut client);
        let y1_ok = client.project_rotated(w1, &x1, packed_rows).unwrap();
        let y1_ref = w1
            .apply_col_quant_rows(&x1, packed_rows, ScaleQuantMode::ColMaxNorm7, 10)
            .unwrap();
        assert_eq!(y1_ok, y1_ref, "honest packed recovery after cheat must be bit-exact");
        assert_eq!(server.total_tab_ticks_verified(), 2);
        let voucher2 = server.tab_verifier_voucher(&tab_id, &allowance_id).unwrap();
        assert_eq!(voucher2.tick, 1);
        voucher2
            .verify_against_root(&chain_id, &pay_root, max_ticks)
            .expect("PayWord settlement voucher after recovery must verify at its first tick");

        println!(
            "DRGBIN01_TCP_PACKED_DISPUTE_PASS: CaseA(3,139)={}B CaseB(5,77)={}B (<= {}B), ed448_cursor_steps={}, sk_reads_on_tamper=0, forged_ticks_sent=0, recovered_ticks=2",
            out_a.standalone_proof.legacy_tx_bytes,
            out_b.standalone_proof.legacy_tx_bytes,
            DISPUTE58_STANDALONE_PROOF_MAX_BYTES,
            out_a.ed448_verification.cursor_steps,
        );
    }

    #[test]
    fn q4_0_mtp_blk64_reference_and_inprocess_stream_speculative_parity() {
        let mut seed = 0x64_0400u64;
        let mut model = synth_bonsai_model(true, &mut seed);
        let synth_q4 = |name: &str, k: usize, n: usize, scale: f32, rotated: bool, s: &mut u64| -> BonsaiPtq1Weight {
            let kb = k / Q4_0_BLOCK_ELEMS;
            let mut raw = Vec::with_capacity(n * kb * Q4_0_BLOCK_BYTES);
            for col in 0..n {
                for bl in 0..kb {
                    let jitter = 0.7 + 0.5 * ((lcg(s) % 100) as f32 / 100.0);
                    let mut d_bits = f32_to_f16_pos(scale * jitter);
                    if (col + bl) % 2 == 0 {
                        d_bits |= 0x8000; // negative f16 scale, matching ggml Q4_0
                    }
                    raw.extend_from_slice(&d_bits.to_le_bytes());
                    for _ in 0..16 {
                        raw.push((lcg(s) & 0xFF) as u8);
                    }
                }
            }
            BonsaiPtq1Weight {
                name: name.to_string(),
                k,
                n,
                rotated,
                quant: BonsaiWeightQuant::Q4_0,
                raw_blocks: raw,
            }
        };
        // Replace all MTP linear projections with unrotated Q4_0 tensors (mirroring real 27B-mtp blk.64).
        let cfg = model.config.clone();
        let d = cfg.hidden_size;
        let inter = cfg.intermediate_size;
        let nh = cfg.num_attention_heads;
        let nkv = cfg.num_key_value_heads;
        let ahd = cfg.head_dim;
        let mtp = model.mtp.as_mut().expect("mtp present");
        let b = mtp.layer_index;
        mtp.eh_proj = synth_q4(&format!("blk.{b}.nextn.eh_proj.weight"), 2 * d, d, 0.04, false, &mut seed);
        if let BonsaiMixerWeights::FullAttn(ref mut attn) = mtp.block.mixer {
            attn.in_proj = BonsaiFusedProj::fuse(vec![
                synth_q4(&format!("blk.{b}.attn_q.weight"), d, 2 * nh * ahd, 0.04, false, &mut seed),
                synth_q4(&format!("blk.{b}.attn_k.weight"), d, nkv * ahd, 0.04, false, &mut seed),
                synth_q4(&format!("blk.{b}.attn_v.weight"), d, nkv * ahd, 0.04, false, &mut seed),
            ])
            .unwrap();
            attn.attn_output = synth_q4(&format!("blk.{b}.attn_output.weight"), nh * ahd, d, 0.04, false, &mut seed);
        }
        mtp.block.ffn_gate_up = BonsaiFusedProj::fuse(vec![
            synth_q4(&format!("blk.{b}.ffn_gate.weight"), d, inter, 0.04, false, &mut seed),
            synth_q4(&format!("blk.{b}.ffn_up.weight"), d, inter, 0.04, false, &mut seed),
        ])
        .unwrap();
        mtp.block.ffn_down = synth_q4(&format!("blk.{b}.ffn_down.weight"), inter, d, 0.04, false, &mut seed);

        let prompt = [1u32, 5, 9, 13];
        let run_cfg = BonsaiRunConfig {
            stream_params_override: Some(StreamParams::insecure_test(128)),
            packed_batch_rows: 4,
            act_bits: 10,
            ..BonsaiRunConfig::default()
        };

        // 1. Reference FP32 sequential vs Q4_0 MTP speculative conveyor must emit identical greedy tokens.
        let mut ref_seq_be = ClearFp32Backend::default();
        let ref_seq = generate_greedy(&model, &mut ref_seq_be, &prompt, 4, &run_cfg, true, None).unwrap();
        let mut ref_mtp_be = ClearFp32Backend::default();
        let ref_mtp = crate::mtp_conveyor::generate_speculative_blk64(
            &model,
            &mut ref_mtp_be,
            &prompt,
            4,
            crate::mtp_conveyor::MtpConveyorConfig {
                spec_tokens: 3,
                verify_mode: crate::mtp_conveyor::VerifyMode::Greedy,
                run_cfg: run_cfg.clone(),
                use_exact_fp32_gdn: true,
                local_lm_quant: None,
            },
        )
        .unwrap();
        assert_eq!(ref_mtp.generated_tokens, ref_seq.generated_tokens);

        // 2. Encrypted InProcessStreamReinsPireBackend executes Q4_0 MTP projections cleanly with exact greedy parity.
        let mut enc_seq_be = InProcessStreamReinsPireBackend::new(run_cfg.clone());
        let enc_seq = generate_greedy(
            &model,
            &mut enc_seq_be,
            &prompt,
            4,
            &run_cfg,
            false,
            Some((ScaleQuantMode::ColMaxNorm7, 10)),
        )
        .unwrap();
        let mut enc_mtp_be = InProcessStreamReinsPireBackend::new(run_cfg.clone());
        let enc_mtp = crate::mtp_conveyor::generate_speculative_blk64(
            &model,
            &mut enc_mtp_be,
            &prompt,
            4,
            crate::mtp_conveyor::MtpConveyorConfig {
                spec_tokens: 3,
                verify_mode: crate::mtp_conveyor::VerifyMode::Greedy,
                run_cfg,
                use_exact_fp32_gdn: false,
                local_lm_quant: Some((ScaleQuantMode::ColMaxNorm7, 10)),
            },
        )
        .unwrap();
        assert_eq!(enc_mtp.generated_tokens, enc_seq.generated_tokens);
        assert!(enc_mtp.conveyor_stats.rounds >= 1);
    }

    /// O-1: a case opened against an honest worker is answered by the court watcher from the
    /// defenses its journal persisted across a restart, and the challenger who then goes silent
    /// loses the case. The control shows the same case against a worker with no retained defense
    /// ends in `WorkerTimeoutY`.
    #[test]
    fn court_watcher_defends_dispute58_from_restarted_defense_journal() {
        use crate::court_watcher::{defend_case, step_case, CaseDefenseSource, WorkerCase};
        use crate::stream_dispute::DefenseStepOutcome;
        use crate::http_node::{WorkerEd448PersistentConfig, WorkerHttpServer, WorkerServerConfig};
        use crate::stream_dispute::{
            Dispute58CourtProcessor, DisputeTxError, DisputeTxExecutor, StreamModelCommitments,
            StreamWorkerDefense, Verdict,
        };
        use dreggference_sdk::ix_d58_claim_timeout;
        use dreggference_wire::col_dispute::dispute58::{
            Dispute58Status, FaultKind, DISPUTE58_CLOSED_MAGIC, WORKER_ROUND_TIMEOUT_SLOTS,
        };
        use solana_instruction::Instruction;
        use solana_keypair::Keypair;
        use solana_signer::Signer as SolSigner;

        /// The court program as an in-process state machine: one case, a slot clock that moves
        /// only when a party waits.
        struct CourtVm {
            proc: Dispute58CourtProcessor,
            pda: Address,
            slot: u64,
        }
        impl DisputeTxExecutor for CourtVm {
            fn submit(&mut self, ixs: &[Instruction], signer: &dyn SolSigner) -> Result<(), DisputeTxError> {
                for ix in ixs {
                    self.proc
                        .execute(ix, &signer.pubkey())
                        .map_err(|e| DisputeTxError::Rejected(format!("{e:?}")))?;
                }
                Ok(())
            }
            fn account_data(&self, a: &Address) -> Result<Option<Vec<u8>>, String> {
                if *a != self.pda {
                    return Ok(None);
                }
                Ok(Some(match self.proc.closed_tombstone() {
                    Some(t) => t.to_vec(),
                    None => self.proc.state().to_vec(),
                }))
            }
            fn current_slot(&self) -> Result<u64, String> {
                Ok(self.slot)
            }
            fn wait_until_slot(&mut self, slot: u64) -> Result<(), String> {
                if slot > self.slot {
                    self.proc.advance_slot(slot - self.slot);
                    self.slot = slot;
                }
                Ok(())
            }
        }
        struct NoDefense;
        impl CaseDefenseSource for NoDefense {
            fn defense_for_case(
                &self,
                _: &[u8],
            ) -> Result<Option<(StreamWorkerDefense, StreamModelCommitments)>, String> {
                Ok(None)
            }
        }

        let mut seed = 0xD3F3_7A11;
        let model = synth_bonsai_model(false, &mut seed);
        let trunk = model.trunk_weights();
        let (w0, w1) = (trunk[0], trunk[1]);
        let program_id = Address::new_unique();
        let court_id = Address::new_unique();
        let challenger = Address::new_from_array([0xDD; 32]);
        let worker_kp = Keypair::new();
        let worker_ed25519_pk = worker_kp.pubkey().to_bytes();
        let worker_ed448_seed = [0x91; 57];
        let worker_ed448_pk = Ed448SigningKey::from_seed(worker_ed448_seed).verifying_key().0;
        let dir = tempfile::tempdir().unwrap();
        let journal_path = dir.path().join("watcher_ed448.log");
        let stream_params = StreamParams::insecure_test(128);
        let packed_rows = 4usize;
        let start_worker = |kp: &Keypair| {
            let mut workers = ptq1_workers_from_bonsai_weights(&[w0, w1]).unwrap();
            let m0 = workers.remove(0);
            WorkerHttpServer::start(
                "127.0.0.1:0",
                WorkerServerConfig {
                    program_id,
                    model_id: 99,
                    worker_keypair: kp.insecure_clone(),
                    weights: m0,
                    extra_matrices: workers,
                    security: SecurityTier::Everyday80,
                    stream_params_override: Some(stream_params),
                cluster_genesis: [0u8; 32],
                crs_epoch: 0,
                    fee_per_prompt: 250,
                    rpc_url: None,
                    defense_cache_capacity: 4096,
                    ed448_signer: Some(WorkerEd448PersistentConfig {
                        signing_key: Ed448SigningKey::from_seed(worker_ed448_seed),
                        epoch: 11,
                        pq_root: [0xAB; 32],
                        journal_path: journal_path.clone(),
                        max_entries: 256,
                    }),
                },
            )
        };

        let server = start_worker(&worker_kp).unwrap();
        server.prepare_packed_layers(packed_rows).unwrap();
        let (tab_payer, tab_verifier) = DrgBinTabPayer::ephemeral_os_seeded(256, 1_000).unwrap();
        server
            .register_tab_verifier(tab_verifier, tab_payer.session_payer())
            .unwrap();
        let run_cfg = BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            stream_params_override: Some(stream_params),
            chunk_w: 8,
            decayed_ef: true,
            act_bits: 10,
            stream_lm_head: false,
            crs_seed: STREAM_CRS,
            max_session_rows: 64,
            packed_batch_rows: packed_rows,
        };
        let mut client = TcpDarkPouwWorkerBackend::connect_drgbin(
            &server.base_url(),
            run_cfg,
            worker_ed448_pk,
            worker_ed25519_pk,
            Some(server.manifest_root()),
            DrgBinPackedConfig {
                channel: [0xCA; 32],
                user_pk: [0xD2; 32],
                deposit_cap: 1_000_000,
                fee_per_query: 1_000,
                court_id,
                client_ed448_sk: Ed448SigningKey::from_seed([0x92; 57]),
                current_slot: 70_000,
                max_slot_skew: 32,
                expected_mldsa44_pk_hash: Some(crate::receipt_pq::ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(worker_ed448_seed)).pk_hash()),
                retain_honest_evidence: true,
            },
        )
        .unwrap();
        client.enable_drgbin_tab_payer(tab_payer).unwrap();
        client.register_drgbin_weights(&[w0, w1]).unwrap();
        client.prepare_all_parallel(&[w0, w1]).unwrap();
        client.begin_step(packed_rows).unwrap();
        let x0 = synth_f32_vec(packed_rows * w0.k, -1.2, 1.2, &mut seed);
        client.project_rotated(w0, &x0, packed_rows).unwrap();
        let ev = client.honest_packed_evidence()[0].clone();
        let commits = client.packed_commitments_for(w0, packed_rows).unwrap();
        let chal = ev.challenger(&commits).unwrap();
        assert_eq!(chal.locate_bad_cell(), None, "the worker answered honestly");
        let open_case = |start_slot: u64| {
            let proof = chal
                .build_standalone_dispute58_proof(&ev, challenger, start_slot, Some((2, 13)))
                .unwrap();
            let mut proc = Dispute58CourtProcessor::new(court_id, start_slot);
            proc.execute_standalone_open(&proof.ed25519_ix, &proof.open_ix, &challenger)
                .unwrap();
            CourtVm { proc, pda: proof.pda, slot: start_slot }
        };

        // Restart: the new process holds only what the defense journal persisted. The old one
        // releases its journal lock once its connection threads drain.
        drop(client);
        drop(server);
        let server = (0..200)
            .find_map(|_| {
                start_worker(&worker_kp)
                    .map_err(|_| std::thread::sleep(Duration::from_millis(50)))
                    .ok()
            })
            .expect("worker restarts on its journal");

        // Control: no defense, so OPEN_Y is never sent and the challenger claims the timeout.
        let mut vm = open_case(70_010);
        let case = WorkerCase::from_account(vm.pda, vm.proc.state()).unwrap();
        assert_eq!(case.status, Dispute58Status::WaitingWorkerY);
        let err = defend_case(&mut vm, &program_id, &court_id, &case, &worker_kp, &NoDefense)
            .unwrap_err();
        assert!(err.contains("no retained defense"), "{err}");
        let late = vm.slot + WORKER_ROUND_TIMEOUT_SLOTS + 1;
        vm.wait_until_slot(late).unwrap();
        vm.proc
            .execute(&ix_d58_claim_timeout(&court_id, &vm.pda, &challenger), &challenger)
            .unwrap();
        assert_eq!(vm.proc.status(), Some(Dispute58Status::SlashWorker));
        assert_eq!(vm.proc.fault_kind(), Some(FaultKind::WorkerTimeoutY));

        // Watcher: the restarted worker answers from its journal; the silent challenger's round
        // expires, the worker claims it, and the exonerated case is closed to the worker.
        let mut vm = open_case(70_020);
        let case = WorkerCase::from_account(vm.pda, vm.proc.state()).unwrap();
        let source = server.case_defense_source();
        assert!(source.defense_for_case(vm.proc.state()).unwrap().is_some());
        // Check OPEN_Y when it lands. The final verdict comes a full
        // challenger round later, after the worker's original deadline.
        let step = step_case(&mut vm, &program_id, &court_id, &case, &worker_kp, source.as_ref()).unwrap();
        assert_eq!(step, DefenseStepOutcome::Progressed);
        assert_eq!(vm.slot, 70_020);
        assert!(vm.slot < case.deadline_slot);
        let case = WorkerCase::from_account(vm.pda, vm.proc.state()).unwrap();
        assert_eq!(case.status, Dispute58Status::WaitingSelectCase);
        let verdict =
            defend_case(&mut vm, &program_id, &court_id, &case, &worker_kp, source.as_ref()).unwrap();
        assert_eq!(verdict, Verdict::ExonerateWorker);
        let tomb = vm.proc.closed_tombstone().expect("the exonerated case is collected");
        assert_eq!(&tomb[..8], &DISPUTE58_CLOSED_MAGIC);
        assert_eq!(tomb[8], Dispute58Status::ExonerateWorker as u8);
        assert!(vm.slot > case.deadline_slot, "the silent challenger's round expired");

        // Fable #2: the batch receipt itself (`m_rows = packed_rows`, `Y` root over every packed
        // row) is what a bond-direct case names. The restarted worker answers it from the batch
        // defense its journal retained; per-row defenses alone left it "no retained defense".
        let rc = ev.worker_receipt;
        assert_eq!(rc.m_rows as usize, packed_rows);
        let row_model = commits.row_model_commitments(0).unwrap();
        let b_tree = ev.response.dispute58_b_star_tree().unwrap();
        assert_eq!(b_tree.root(), rc.b_star_root);
        let (row_t, col_j) = (packed_rows - 1, 13usize);
        let cell = row_t * ev.response.n_cols + col_j;
        let worker_addr = worker_kp.pubkey();
        let (pda, _) = dreggference_sdk::dispute58_program_pda(
            &court_id,
            &program_id,
            &worker_addr,
            &rc.digest(),
            &challenger,
        );
        let source_rec = dreggference_sdk::bond_dispute::bond_dispute_record_pda(&program_id, &pda);
        let mut data = vec![dreggference_wire::col_dispute::dispute58::op::OPEN_FROM_PROGRAM, 1];
        data.push(row_model.scale_mode as u8);
        data.push(row_model.scale_shift_s as u8);
        data.extend_from_slice(&rc.digest());
        data.extend_from_slice(worker_addr.as_ref());
        data.extend_from_slice(&row_model.w_mat_root());
        data.extend_from_slice(&row_model.h_mat_root());
        for root in [rc.query_root, rc.ksk_root, rc.y_root, rc.b_star_root] {
            data.extend_from_slice(&root);
        }
        for word in [
            rc.m_rows,
            row_model.dim_k as u32,
            row_model.dim_n as u32,
            row_model.case_a_len as u32,
            row_t as u32,
            col_j as u32,
        ] {
            data.extend_from_slice(&word.to_le_bytes());
        }
        data.extend_from_slice(&ev.response.b_star[cell].to_le_bytes());
        data.extend_from_slice(&b_tree.prove_bytes(cell));
        let open_ix = Instruction {
            program_id: court_id,
            accounts: vec![
                solana_instruction::AccountMeta::new(challenger, true),
                solana_instruction::AccountMeta::new(pda, false),
                solana_instruction::AccountMeta::new_readonly(source_rec, true),
                solana_instruction::AccountMeta::new_readonly(
                    solana_system_interface::program::ID,
                    false,
                ),
            ],
            data,
        };
        let start = 70_030;
        let mut proc = Dispute58CourtProcessor::new(court_id, start);
        proc.execute_open_from_program(&program_id, &open_ix, &challenger)
            .unwrap();
        let mut vm = CourtVm { proc, pda, slot: start };
        let case = WorkerCase::from_account(vm.pda, vm.proc.state()).unwrap();
        assert_eq!(case.status, Dispute58Status::WaitingWorkerY);
        let (defense, _) = source.defense_for_case(vm.proc.state()).unwrap().expect("batch defense");
        assert_eq!((defense.m_rows, defense.y_tree.root()), (packed_rows, rc.y_root));
        let verdict =
            defend_case(&mut vm, &program_id, &court_id, &case, &worker_kp, source.as_ref()).unwrap();
        assert_eq!(verdict, Verdict::ExonerateWorker);
    }

    #[test]
    fn bsgs_in_process_backend_subring_guard_epoch_slots_tamper_zero_sk_reads_and_payword_gate() {
        let mut seed = 0xB565_0001u64;
        let model = synth_bonsai_model(false, &mut seed);
        let cfg = BonsaiRunConfig::default();
        // Compact 8x4 BSGS ring (`n = 256, d_feat = 32, T = 8`) for fast unit execution while
        // checking real shipping speedup math for Everyday80 (`T=64`) and Standard128 (`T=128`).
        assert!(BsgsSubringConfig::everyday80().digit_ntt_speedup_vs_s4_r8(2048) > 50.0);
        assert!(BsgsSubringConfig::standard128().digit_ntt_speedup_vs_s4_r8(5120) > 100.0);

        let bsgs_cfg = BsgsSubringConfig::insecure_test(256, 32, 8, 4).unwrap();
        assert_eq!(bsgs_cfg.t_slots(), 8);

        let worker_sk = SigningKey::from_bytes(&[0x31u8; 32]);
        let client_sk = SigningKey::from_bytes(&[0x32u8; 32]);
        let dispute_cfg = StreamDisputeConfig {
            channel: [0x33u8; 32],
            model_id: 42,
            fee_per_query: 10,
            client_sk,
            current_slot: 500,
            max_slot_skew: 16,
            expected_mldsa44_pk_hash: None,
            retain_honest_evidence: false,
        };
        let tab = TabTickSession::ephemeral_os_seeded(256, 10).unwrap();
        let mut backend = InProcessBsgsStreamReinsPireBackend::with_bsgs_config(cfg.clone(), bsgs_cfg)
            .unwrap()
            .with_dispute_recording(dispute_cfg.clone(), worker_sk.clone())
            .with_tab_tick_session(tab);

        // 1. Strict full-ring secret guardrail: subring secret in L = F_q[U]/(U^T + 1) MUST fail!
        let mut subring_s = vec![0i8; bsgs_cfg.n];
        for t in 0..bsgs_cfg.t_slots() {
            subring_s[t * bsgs_cfg.d_feat] = if t % 2 == 0 { 1 } else { -1 };
        }
        let full_u: Vec<i8> = (0..bsgs_cfg.n).map(|i| ((i % 5) as i8) - 2).collect();
        let full_v: Vec<i8> = (0..bsgs_cfg.n).map(|i| (((i * 3) % 5) as i8) - 2).collect();
        assert!(matches!(
            backend.start_epoch_from_secrets([0x77u8; 32], subring_s, full_u, full_v),
            Err(InferenceError::Stream(dark_pouw::stream_reinspire::StreamError::SecretReuse))
        ));

        // 2. Honest multi-turn autoregressive execution packing multiple turns under ONE BSGS epoch!
        let weights = model.trunk_only_weights();
        for &w in &weights {
            backend.prepare_weight(w).unwrap();
        }
        let mut state_bsgs = BonsaiModelState::new_chunkbuf(&model.config, cfg.chunk_buf_config());
        let mut state_ref = BonsaiModelState::new_chunkbuf(&model.config, cfg.chunk_buf_config());
        let mut clear = ClearFp32Backend::default();

        // 2-token prefill + 2 decode steps (total 4 time-slots <= T=8 -> ONE single BSGS epoch upload!).
        let (h_bsgs_0, _) = forward_tokens(&model, &mut backend, &mut state_bsgs, &[1, 2], false, None).unwrap();
        let (h_ref_0, _) = forward_tokens(&model, &mut clear, &mut state_ref, &[1, 2], false, None).unwrap();
        assert_eq!(h_bsgs_0.len(), h_ref_0.len());
        let _ = forward_tokens(&model, &mut backend, &mut state_bsgs, &[3], false, None).unwrap();
        let _ = forward_tokens(&model, &mut backend, &mut state_bsgs, &[4], false, None).unwrap();

        let st = backend.stats();
        assert_eq!(backend.epoch_rollovers(), 1, "all 4 slots must share ONE BSGS KSK upload");
        assert!(st.projections > 0 && st.sk_reads > 0);
        assert_eq!(st.rejected_queries, 0);
        assert_eq!(st.tab_ticks_blocked, 0);
        assert_eq!(st.tab_ticks_released, st.stream_queries as u32);

        // Reject a different worker pin before touching the sketch or
        // decrypting. Restoring the agreed pin must start a new epoch.
        let mut mismatched = dispute_cfg.clone();
        mismatched.expected_mldsa44_pk_hash = Some([0x77; 32]);
        let mut retry = InProcessBsgsStreamReinsPireBackend::with_bsgs_config(cfg.clone(), bsgs_cfg)
            .unwrap()
            .with_dispute_recording(mismatched, worker_sk.clone())
            .with_tab_tick_session(TabTickSession::ephemeral_os_seeded(64, 10).unwrap());
        let probe = weights[0];
        let input = vec![0.1f32; probe.k];
        let error = retry.project_rotated(probe, &input, 1).unwrap_err();
        assert!(error.to_string().contains("ML-DSA-44"), "{error}");
        let rejected = retry.stats();
        assert_eq!(rejected.rejected_queries, 1);
        assert_eq!((rejected.sk_reads, rejected.rejected_sk_reads), (0, 0));
        assert_eq!((rejected.tab_ticks_released, rejected.tab_ticks_blocked), (0, 1));
        assert_eq!(retry.tab_tick_session().unwrap().blocked_on_tamper(), 1);
        assert!(retry.active_epoch.is_none());
        let (name, _, _, response, _) = retry.last_bsgs_exchange().unwrap();
        assert_eq!(name, &probe.name);
        assert_eq!(rejected.response_bytes, response.wire_bytes());
        let hook = retry.dispute.as_mut().unwrap();
        hook.recorder.cfg.expected_mldsa44_pk_hash = Some(hook.receipt_pq.pk_hash());
        retry.project_rotated(probe, &input, 1).unwrap();
        assert!(retry.epoch_rollovers() > 1);
        assert!(retry.stats().tab_ticks_released > 0);
        assert_eq!(retry.stats().tab_ticks_blocked, 1);

        // 3. Cross-row cancelling tamper (`+delta` on row 0, `-delta` on row 1) MUST be caught by
        //    constant-time bitwise-OR 3-probe sketch with `sk_reads == 0` AND `0` PayWord ticks released!
        let tab_t = TabTickSession::ephemeral_os_seeded(64, 10).unwrap();
        let mut tamper_backend =
            InProcessBsgsStreamReinsPireBackend::with_bsgs_config(cfg.clone(), bsgs_cfg)
                .unwrap()
                .with_dispute_recording(dispute_cfg, worker_sk)
                .with_tab_tick_session(tab_t);
        let w0 = weights[0];
        tamper_backend.prepare_weight(w0).unwrap();
        tamper_backend.set_bsgs_fault_for_test(
            1,
            BsgsFaultMode::CrossRowCancel { dr1: 0, dr2: 1, col: 5, delta: 12345 },
        );
        let x_two: Vec<f32> = (0..2 * w0.k).map(|i| ((i % 13) as f32 - 6.0) * 0.1).collect();
        let err = tamper_backend
            .project_rotated(w0, &x_two, 2)
            .expect_err("cross-row cancelling tamper must be rejected pre-decrypt");
        assert!(matches!(err, InferenceError::StreamRejected(StreamReject::Direct)));
        let tst = tamper_backend.stats();
        assert_eq!(tst.sk_reads, 0, "tampered BSGS slice must have 0 secret reads");
        assert_eq!(tst.rejected_sk_reads, 0, "tampered BSGS slice must never read v");
        assert_eq!(tst.rejected_queries, 1);
        assert_eq!(tst.tab_ticks_released, 0, "0 PayWord ticks released on BSGS tamper");
        assert_eq!(tst.tab_ticks_blocked, 1, "PayWord tick blocked on BSGS tamper");
        assert!(tamper_backend.active_epoch.is_none());
        assert!(tamper_backend.last_bsgs_exchange().is_some());
    }

    /// Wraps the stapled prover and negates the last row of one projection's input before it is
    /// quantised and proved: a worker choosing an activation instead of computing it. Every
    /// matmul proof stays honest for the chosen input.
    struct ForgeProjectionInput<'s, B: BonsaiProjectionBackend> {
        inner: &'s mut StapledBonsaiBackend<B>,
        target: String,
    }

    impl<B: BonsaiProjectionBackend> BonsaiProjectionBackend for ForgeProjectionInput<'_, B> {
        fn prepare_weight(&mut self, weight: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
            self.inner.prepare_weight(weight)
        }

        fn project_rotated(
            &mut self,
            weight: &BonsaiPtq1Weight,
            x_rot: &[f32],
            rows: usize,
        ) -> Result<Vec<f32>, InferenceError> {
            if weight.name != self.target {
                return self.inner.project_rotated(weight, x_rot, rows);
            }
            let mut forged = x_rot.to_vec();
            let k = weight.k;
            for v in &mut forged[(rows - 1) * k..rows * k] {
                *v = -*v;
            }
            self.inner.project_rotated(weight, &forged, rows)
        }

        fn stats(&self) -> BonsaiProjStats {
            self.inner.stats()
        }
    }

    #[test]
    fn stapled_plan_refuses_wrong_order_and_incomplete_header() {
        use bonsai_model::four_russians_sumcheck::VrfServerCommitment;
        let mut seed = 0x5151;
        let first = synth_ptq1_weight("first", 256, 32, 0.05, false, &mut seed);
        let second = synth_ptq1_weight("second", 256, 32, 0.05, false, &mut seed);
        let mut be = StapledBonsaiBackend::new(ClearFp32Backend::default(), "Bonsai", 10, Some(1));
        let root = be.precommit_weights(&[&first, &second]).unwrap();
        let chain = StapledStepChain::new([4; 32]);
        let x = vec![0.25; first.k];
        be.begin_stapled_step(root, &chain, 0, 65536, 1, None);
        let err = be.project_rotated(&second, &x, 1).unwrap_err();
        assert!(err.to_string().contains("unexpected stapled projection"));
        assert_eq!(be.stats().projections, 0);
        assert!(be.pending_records.is_empty());

        // The lone projection matches the pinned commitment exactly.
        // Reject the incorrect header count independently of that check.
        be.begin_stapled_step(root, &chain, 0, 65536, 2, None);
        be.project_rotated(&first, &x, 1).unwrap();
        assert_eq!(be.pending_records.len(), 1);
        let err = be.finalize_stapled_bundle(
            65536, [5; 32], VrfServerCommitment::commit(&[6; 32]), [6; 32], None,
        ).err().expect("must reject the missing projection");
        assert!(err.to_string().contains("count differs"));
    }

    #[test]
    fn meter_fp32_guard_is_conservative_and_only_for_proved_outputs() {
        let mut seed = 0x0BAD_8301;
        let mut weight = synth_ptq1_weight("guard", 256, 32, 0.05, false, &mut seed);
        let mut input = synth_f32_vec(512, -2.0, 2.0, &mut seed);
        input[0] = (1u64 << 40) as f32;
        assert!(meter_fp32_finite(&weight, &input, 2));
        let reference = weight.apply_fp32_rows(&input, 2).unwrap();
        assert_eq!(reference.len(), 64);
        assert!(reference.iter().all(|v| v.is_finite()));
        let mut backend = StapledBonsaiBackend::new(
            ClearFp32Backend::default(), "Bonsai", 10, None,
        ).for_meter();
        // Without an active transcript the caller actually uses FP32.
        assert_eq!(backend.project_rotated(&weight, &input, 2).unwrap(), reference);
        assert_eq!(backend.stats().projections, 1);
        assert!(!meter_fp32_finite(&weight, &input, 1));
        for v in [1.0e20, f32::INFINITY, f32::NEG_INFINITY, f32::NAN] {
            input[0] = v;
            assert!(!meter_fp32_finite(&weight, &input, 2));
        }
        input[0] = 1.0;
        let last = weight.raw_blocks.len() - 1;
        let good = weight.raw_blocks[last];
        for malformed in [0x7c, 0x7e, 0xfc, 0xff] {
            weight.raw_blocks[last] = malformed;
            assert!(!meter_fp32_finite(&weight, &input, 2));
        }
        weight.raw_blocks[last] = good;
        assert!(meter_fp32_finite(&weight, &input, 2));
        weight.raw_blocks.pop();
        assert!(!meter_fp32_finite(&weight, &input, 2));
    }

    #[test]
    fn stapled_four_russians_and_vrf_bonsai_tiny_test_end_to_end_and_payword_gate() {
        use bonsai_model::four_russians_sumcheck::{
            prove_vrf_inverse_cdf, ProbMerkleSumTree, StapledProjWitness, VrfServerCommitment,
        };

        let mut seed = 0x57A9_1ED1u64;
        let model = synth_bonsai_model(false, &mut seed);
        let cfg = BonsaiRunConfig::default();

        // The confidential BSGS backend runs INSIDE the stapled prover; the forward pass continues
        // from the proved outputs.
        let bsgs_cfg = BsgsSubringConfig::insecure_test(256, 32, 8, 4).unwrap();
        let bsgs = InProcessBsgsStreamReinsPireBackend::with_bsgs_config(cfg.clone(), bsgs_cfg).unwrap();
        let mut stapled_backend = StapledBonsaiBackend::new(bsgs, "Ternary-Bonsai-2-2B", cfg.act_bits, None);
        let mut state = BonsaiModelState::new_chunkbuf(&model.config, cfg.chunk_buf_config());

        let prompt = [1u32, 2];
        let prompt_digest = stapled_prompt_digest_for_tokens(&prompt);
        let client_nonce = [0xA5u8; 32];
        let server_nonces = [[0x5Au8; 32], [0x5Bu8; 32]];
        let server_commits = server_nonces.map(|n| VrfServerCommitment::commit(&n));
        let temp = 65_536u32;

        // Prover: two autoregressive steps on one chain.
        let mut chain = StapledStepChain::new(prompt_digest);
        let mut passes = Vec::new();
        let mut input = prompt.to_vec();
        for step in 0..2u64 {
            let pass = run_stapled_bonsai_pass(
                &model,
                &mut stapled_backend,
                &mut state,
                &input,
                &chain,
                temp,
                client_nonce,
                server_commits[step as usize],
                server_nonces[step as usize],
                step,
                None,
            )
            .unwrap();
            chain.advance(step, pass.bundle.selected_token);
            input = vec![pass.bundle.selected_token];
            passes.push(pass);
        }
        let n_proj = model.worker_weights(false, true).len();
        assert_eq!(passes[0].bundle.projections.len(), n_proj);
        assert!(passes[0].bundle.projections.iter().all(|r| !r.proof.ships_scale_table()));
        assert!(passes[0].records.iter().all(|r| r.proof.ships_scale_table()));
        assert!(passes[0]
            .bundle
            .layer_links
            .iter()
            .any(|l| matches!(l, StapledLayerLink::UnprovedTransition { .. })));
        let wire0 = passes[0].bundle.to_bytes();
        // Compare against the old clone-then-elide path. Every full audit
        // record keeps its scale table while the wire copy retains no storage.
        let mut reference = passes[0].bundle.clone();
        for (wire, audit) in reference.projections.iter_mut().zip(&passes[0].records) {
            assert_eq!(wire.proof.weight_opening.scale_opening.as_ref().unwrap().scales_fp.capacity(), 0);
            wire.proof = audit.proof.clone();
            wire.proof.elide_scale_table();
        }
        assert_eq!(reference.to_bytes(), wire0);
        drop(reference);
        assert_eq!(&wire0[..8], STAPLED_BUNDLE_MAGIC);
        let b0 = StapledInferenceBundle::from_bytes(&wire0).unwrap();
        let b1 = StapledInferenceBundle::from_bytes(&passes[1].bundle.to_bytes()).unwrap();

        // 1. The verifier commits the model itself, then replays both steps: whole-pass verdicts.
        let committed = StapledReplayModel::commit(&model).unwrap();
        assert_eq!(committed.model_commitment(), b0.model_commitment);
        let mut invalid = b0.clone();
        invalid.expected_projection_count += 1;
        let mut reject = StapledReplayVerifier::new(&committed, &cfg, &prompt, prompt_digest).unwrap();
        assert!(reject.verify_next_replay_bytes(
            invalid.into_replay_bytes(), client_nonce, server_commits[0], 0, temp,
        ).is_err());
        let mut replay = StapledReplayVerifier::new(&committed, &cfg, &prompt, prompt_digest).unwrap();
        let v0 = replay.verify_next_step(&b0, client_nonce, server_commits[0], 0, temp).unwrap();
        assert_eq!(v0.regime(), TransitionRegime::VerifiedReplay);
        let v1 = replay.verify_next_step(&b1, client_nonce, server_commits[1], 1, temp).unwrap();
        assert!(v1.proves_whole_pass());
        assert_eq!(replay.chain(), &chain);

        // Compact replay must reconstruct both prefill and the next token from its KV/GDN state.
        let mut compact = StapledReplayVerifier::new(&committed, &cfg, &prompt, prompt_digest).unwrap();
        for (step, (bundle, verdict)) in [(&b0, v0), (&b1, v1)].into_iter().enumerate() {
            let bytes = bundle.clone().into_replay_bytes();
            eprintln!("step {step} DRGSTPL1={} DRGRPLY2={}", bundle.to_bytes().len(), bytes.len());
            let got = compact
                .verify_next_replay_bytes(bytes, client_nonce, server_commits[step], step as u64, temp)
                .unwrap();
            assert_eq!(got, verdict);
        }
        assert_eq!(compact.chain(), &chain);

        // The bundle alone, and the full-witness audit, are projections-only.
        let exp0 = StapledExpectations {
            model_commitment: committed.model_commitment(),
            client_nonce,
            server_commit: server_commits[0],
            step_index: 0,
            temperature_q16: temp,
            chain: StapledStepChain::new(prompt_digest),
            projection_count: Some(n_proj),
        };
        let spot = verify_stapled_spot_check(&b0, &exp0, Some(committed.scale_tables())).unwrap();
        assert_eq!(spot.regime(), TransitionRegime::AuditableSpotCheckProjections);
        let wits: Vec<StapledProjWitness<'_>> = passes[0]
            .records
            .iter()
            .map(|r| StapledProjWitness {
                weight: r.weight.as_ref(),
                weight_commit: r.weight_commit,
                x: &r.x_fp,
                y: &r.y_fp,
                t_tok: r.t_tok,
            })
            .collect();
        let audited =
            audit_stapled_bundle_with_weights(&b0, &exp0, passes[0].prob_root, passes[0].total_mass, &wits)
                .unwrap();
        assert!(!audited.proves_whole_pass());

        // 2. PayWord ticks follow whole-pass verdicts only.
        let mut tab = TabTickSession::ephemeral_os_seeded(16, 100).unwrap();
        tab.release_stapled_verified_tick(&v0).unwrap();
        assert_eq!(tab.released_ticks(), 1);
        assert!(tab.release_stapled_verified_tick(&spot).is_err());
        assert_eq!(tab.released_ticks(), 1, "a projections-only verdict releases 0 ticks");
        assert_eq!(tab.blocked_on_tamper(), 1);

        // 3. Free activations: a worker negates the lm_head input and proves every matmul
        //    honestly for it. The bundle passes the spot-check; replay refuses it.
        let lm_name = model.lm_head.name.clone();
        let mut forge_prover = StapledBonsaiBackend::new(ClearFp32Backend::default(), "Ternary-Bonsai-2-2B", cfg.act_bits, None);
        let forged_commit = forge_prover.precommit_weights(&model.worker_weights(false, true)).unwrap();
        let mut forge_state = BonsaiModelState::new_chunkbuf(&model.config, cfg.chunk_buf_config());
        let chain0 = StapledStepChain::new(prompt_digest);
        forge_prover.begin_stapled_step(forged_commit, &chain0, 0, temp, n_proj as u32, None);
        {
            let mut forger = ForgeProjectionInput {
                inner: &mut forge_prover,
                target: lm_name,
            };
            forward_tokens_verifiable(
                &model,
                &mut forger,
                &mut forge_state,
                &prompt,
                VerifiableTokenMode::ChunkBuf,
                true,
                None,
            )
            .unwrap();
        }
        let (forged, ..) = forge_prover
            .finalize_stapled_bundle(temp, client_nonce, server_commits[0], server_nonces[0], None)
            .unwrap();
        assert_ne!(forged.projections.last().unwrap().proof.x_vec, b0.projections.last().unwrap().proof.x_vec);
        assert!(verify_stapled_spot_check(&forged, &exp0, Some(committed.scale_tables())).is_ok());
        let mut replay = StapledReplayVerifier::new(&committed, &cfg, &prompt, prompt_digest).unwrap();
        let err = replay
            .verify_next_step(&forged, client_nonce, server_commits[0], 0, temp)
            .unwrap_err();
        assert!(
            matches!(&err, StapledBundleError::ReplayMismatch(m) if m.contains("proved input is not the activation")),
            "{err}"
        );
        assert!(replay.verify_next_step(&b0, client_nonce, server_commits[0], 0, temp).is_err());

        // 4. Scale inflation: the worker multiplies logit_scale by 1000 (concentrating mass on the
        //    argmax) and re-draws the VRF sample for the inflated distribution. The spot-check
        //    cannot tell; replay recomputes the scale and refuses.
        let mut inflated = b0.clone();
        let inflated_bits = (f32::from_bits(b0.logit_scale_f32_bits) * 1000.0).to_bits();
        inflated.logit_scale_f32_bits = inflated_bits;
        let logits =
            derive_logits_from_final_projection(&inflated.projections.last().unwrap().proof, inflated_bits).unwrap();
        let tree = ProbMerkleSumTree::build(&quantize_logits_to_vrf_probs(&logits, temp).unwrap()).unwrap();
        inflated.vrf_sample = prove_vrf_inverse_cdf(
            &tree,
            client_nonce,
            server_commits[0],
            server_nonces[0],
            stapled_vrf_binding_digest(&b0.model_commitment, &b0.step_chain_digest, temp),
            0,
        )
        .unwrap();
        inflated.selected_token = inflated.vrf_sample.token_id as u32;
        assert!(!verify_stapled_spot_check(&inflated, &exp0, Some(committed.scale_tables()))
            .unwrap()
            .proves_whole_pass());
        let mut replay = StapledReplayVerifier::new(&committed, &cfg, &prompt, prompt_digest).unwrap();
        assert!(matches!(
            replay.verify_next_step(&inflated, client_nonce, server_commits[0], 0, temp),
            Err(StapledBundleError::LogitScaleMismatch { declared, .. }) if declared == inflated_bits
        ));

        // 5. Prompt binding: the same bundle replayed from a different prompt (same digest) fails
        //    at the first projection; a different digest fails the pinned expectation; step 1
        //    without step 0 fails the step chain.
        let mut replay = StapledReplayVerifier::new(&committed, &cfg, &[2, 1], prompt_digest).unwrap();
        assert!(matches!(
            replay.verify_next_step(&b0, client_nonce, server_commits[0], 0, temp),
            Err(StapledBundleError::ReplayMismatch(_))
        ));
        let other_digest = stapled_prompt_digest_for_tokens(&[2, 1]);
        let mut replay = StapledReplayVerifier::new(&committed, &cfg, &prompt, other_digest).unwrap();
        assert!(matches!(
            replay.verify_next_step(&b0, client_nonce, server_commits[0], 0, temp),
            Err(StapledBundleError::ExpectationMismatch(m)) if m.contains("prompt_digest")
        ));
        let mut replay = StapledReplayVerifier::new(&committed, &cfg, &prompt, prompt_digest).unwrap();
        assert!(matches!(
            replay.verify_next_step(&b1, client_nonce, server_commits[1], 1, temp),
            Err(StapledBundleError::ExpectationMismatch(m)) if m.contains("step_chain")
        ));

        // 6. A rerolled server nonce is refused.
        let mut rerolled = b0.clone();
        rerolled.vrf_sample.server_nonce[0] ^= 1;
        let mut replay = StapledReplayVerifier::new(&committed, &cfg, &prompt, prompt_digest).unwrap();
        assert!(replay.verify_next_step(&rerolled, client_nonce, server_commits[0], 0, temp).is_err());
    }

    #[test]
    fn stapled_replay_checks_swiglu_at_down_input() {
        use bonsai_model::four_russians_sumcheck::VrfServerCommitment;

        let mut shape = BonsaiConfig::tiny_test();
        shape.num_layers = 1;
        shape.full_attention_interval = 1;
        shape.mtp = None;
        let stock = synth_bonsai_model_with(shape, &mut 0x57A9_1ED1, synth_ptq1_weight);
        let cfg = BonsaiRunConfig::default();
        let prompt = [1, 2];
        let digest = stapled_prompt_digest_for_tokens(&prompt);
        let client = [0xA5; 32];
        let server = [0x5A; 32];
        let server_commit = VrfServerCommitment::commit(&server);
        let temp = 65_536;
        let committed = StapledReplayModel::commit(&stock).unwrap();
        let exp = StapledExpectations {
            model_commitment: committed.model_commitment(),
            client_nonce: client,
            server_commit,
            step_index: 0,
            temperature_q16: temp,
            chain: StapledStepChain::new(digest),
            projection_count: Some(committed.projection_count()),
        };

        // Every matrix and the sample are freshly proved, including the wrong program's.
        let prove = |model: &BonsaiGgufModel| {
            let mut prover = StapledBonsaiBackend::new(
                ClearFp32Backend::default(),
                &model.config.name,
                cfg.act_bits,
                None,
            );
            let mut state = BonsaiModelState::new_for_model(model, cfg.chunk_buf_config());
            let pass = run_stapled_bonsai_pass(
                model,
                &mut prover,
                &mut state,
                &prompt,
                &exp.chain,
                temp,
                client,
                server_commit,
                server,
                0,
                None,
            )
            .unwrap();
            let wire = pass.bundle.to_bytes();
            let bundle = StapledInferenceBundle::from_bytes(&wire).unwrap();
            let spot = verify_stapled_spot_check(&bundle, &exp, Some(committed.scale_tables())).unwrap();
            assert!(!spot.proves_whole_pass());
            bundle
        };

        let honest = prove(&stock);
        let mut twin = stock.clone();
        twin.layers[0].ffn_mode = FfnMode::BilinearGlu;
        let skipped = prove(&twin);
        let layer = &stock.layers[0];
        let down = honest
            .projections
            .iter()
            .position(|p| p.layer_name == layer.ffn_down.name)
            .unwrap();
        assert_eq!(
            honest.projections[down - 1].layer_name,
            layer.ffn_gate_up.weight.name
        );
        for (a, b) in honest.projections[..down].iter().zip(&skipped.projections) {
            assert_eq!(a.proof.x_vec, b.proof.x_vec);
            assert_eq!(a.proof.y_vec, b.proof.y_vec);
        }
        let x = &honest.projections[down].proof.x_vec;
        let wrong = &skipped.projections[down].proof.x_vec;
        assert_eq!(x.len(), prompt.len() * stock.config.intermediate_size);
        assert_eq!(x.len(), wrong.len());
        let changed = x.iter().zip(wrong).filter(|(a, b)| a != b).count();
        assert!(changed > 0);
        eprintln!(
            "SiLU omission changed {changed}/{} down inputs at projection {down}",
            x.len()
        );

        let fresh = || StapledReplayVerifier::new(&committed, &cfg, &prompt, digest).unwrap();
        assert!(fresh()
            .verify_next_step(&honest, client, server_commit, 0, temp)
            .unwrap()
            .proves_whole_pass());
        let mut verifier = fresh();
        let err = verifier
            .verify_next_step(&skipped, client, server_commit, 0, temp)
            .unwrap_err();
        let location = format!(
            "projection {down} ('{}'): proved input is not the activation",
            layer.ffn_down.name
        );
        assert!(
            matches!(&err, StapledBundleError::ReplayMismatch(m) if m.contains(&location)),
            "{err}"
        );
        assert_eq!(verifier.chain(), &exp.chain);

        let full = honest.to_bytes();
        let wire = honest.clone().into_replay_bytes();
        let omitted = honest.projections.iter().map(|p| p.proof.x_vec.len() * 8).sum::<usize>();
        let census = meter::census::ReplayCensus::measure(&honest);
        assert_eq!(full.len() - omitted, census.raw_wire_bytes());
        assert_eq!(wire.len(), census.wire_bytes());
        assert_eq!(meter::census::ReplayCensus::from_wire(wire.clone()).unwrap(), census);
        assert!(census.saved_bytes() > 0);
        eprintln!("one layer DRGSTPL1={} omitted_x={omitted} {}", full.len(), census.report());
        let mut old = wire.clone();
        old[..8].copy_from_slice(b"DRGRPLY1");
        assert!(StapledInferenceBundle::decode_replay_bytes(old).is_err());
        assert!(StapledInferenceBundle::from_bytes(&wire).is_err());
        let mut mislabeled = full.clone();
        mislabeled[..8].copy_from_slice(STAPLED_REPLAY_MAGIC);
        assert!(StapledInferenceBundle::decode_replay_bytes(mislabeled).is_err());

        // Check reconstruction byte for byte, including unchanged sumcheck messages and draw.
        let mut decoded = StapledInferenceBundle::decode_replay_bytes(wire.clone()).unwrap();
        fresh()
            .verify_replaying(ReplayBundle::Reconstruct(&mut decoded), client, server_commit, 0, temp)
            .unwrap();
        assert_eq!(decoded.to_bytes(), full);

        let mut bad = fresh();
        let err = bad.verify_next_replay_bytes(skipped.into_replay_bytes(), client, server_commit, 0, temp);
        assert!(matches!(
            err,
            Err(StapledBundleError::Proof(
                bonsai_model::four_russians_sumcheck::SumcheckVerifyError::ActivationCommitmentMismatch
            ))
        ));
        assert_eq!(bad.chain(), &exp.chain);
        assert!(bad.verify_next_replay_bytes(wire, client, server_commit, 0, temp).is_err());

        // Even a failure at the draw, after all projection checks, cannot advance the chain.
        let mut wrong_draw = honest.clone();
        wrong_draw.vrf_sample.server_nonce[0] ^= 1;
        let mut bad = fresh();
        assert!(matches!(
            bad.verify_next_replay_bytes(wrong_draw.into_replay_bytes(), client, server_commit, 0, temp),
            Err(StapledBundleError::Proof(_))
        ));
        assert_eq!(bad.chain(), &exp.chain);
        assert!(bad.verify_next_step(&honest, client, server_commit, 0, temp).is_err());

        let mut short = honest;
        short.projections[down].proof.y_vec.pop();
        let mut bad = fresh();
        assert!(matches!(
            bad.verify_next_replay_bytes(short.into_replay_bytes(), client, server_commit, 0, temp),
            Err(StapledBundleError::ReplayMismatch(m)) if m.contains("wrong output length")
        ));
        assert_eq!(bad.chain(), &exp.chain);
    }

    /// Convert a synthetic `BonsaiGgufModel` into a canonical `bonsai_model::algebraic::AlgebraicBonsaiModel`
    /// and export it to a real GGUF v3 file (`prism.algebraic.*` + `PTQ1_0` tensors) via `export_to_gguf`.
    pub(crate) fn export_model_as_algebraic_gguf(
        model: &BonsaiGgufModel,
        out_path: &Path,
    ) -> bonsai_model::algebraic::AlgebraicBonsaiModel {
        use bonsai_model::algebraic::{
            AlgebraicAttnWeights, AlgebraicBonsaiModel, AlgebraicGdnWeights, AlgebraicHadamardMeta,
            AlgebraicLayer, AlgebraicLayerMixer, AlgebraicPtq1Proj, EmbeddingStorage,
        };
        let hb = model.config.hadamard_block;
        let had = AlgebraicHadamardMeta {
            version: model.hadamard.version,
            block_size: model.hadamard.block_size as usize,
            transform: model.hadamard.transform.clone(),
            axis: model.hadamard.axis.clone(),
            sign_mode: model.hadamard.sign_mode.clone(),
            tied_output: model.hadamard.tied_output,
            gdn_v_grouped: model.hadamard.gdn_v_grouped,
            weight_names: model.hadamard.weight_names.clone(),
            inverse_weight_names: model.hadamard.inverse_weight_names.clone(),
            sign_widths: model.hadamard.sign_widths.clone(),
            sign_values: model.hadamard.sign_values.clone(),
        };
        let mk_proj = |name: &str, k: usize, n: usize, raw: Vec<u8>, rotated: bool| -> AlgebraicPtq1Proj {
            AlgebraicPtq1Proj::from_raw_ptq1(
                name,
                n,
                k,
                Arc::new(raw),
                had.signs_for_width(k),
                hb,
                rotated,
            )
            .unwrap()
        };
        let split_fused = |fused: &BonsaiFusedProj, names: &[String]| -> Vec<AlgebraicPtq1Proj> {
            let k = fused.weight.k;
            let row_bytes = (k / 128) * 28;
            let mut off = 0usize;
            fused
                .widths
                .iter()
                .zip(names.iter())
                .map(|(&n, name)| {
                    let len = n * row_bytes;
                    let raw = fused.weight.raw_blocks[off..off + len].to_vec();
                    off += len;
                    mk_proj(name, k, n, raw, fused.weight.rotated)
                })
                .collect()
        };
        let layers = model
            .layers
            .iter()
            .map(|lw| {
                let l = lw.layer_idx;
                let mixer = match &lw.mixer {
                    BonsaiMixerWeights::Gdn(g) => {
                        let mut parts = split_fused(
                            &g.in_proj,
                            &[
                                format!("blk.{l}.attn_qkv.weight"),
                                format!("blk.{l}.attn_gate.weight"),
                            ],
                        );
                        let gate = parts.pop().unwrap();
                        let qkv = parts.pop().unwrap();
                        AlgebraicLayerMixer::Gdn(AlgebraicGdnWeights {
                            qkv,
                            gate,
                            ssm_out: mk_proj(
                                &g.ssm_out.name,
                                g.ssm_out.k,
                                g.ssm_out.n,
                                g.ssm_out.raw_blocks.clone(),
                                g.ssm_out.rotated,
                            ),
                            ssm_conv1d: g.ssm_conv1d.clone(),
                            ssm_a: g.ssm_a.clone(),
                            ssm_dt_bias: g.ssm_dt_bias.clone(),
                            ssm_alpha: g.ssm_alpha.clone(),
                            ssm_beta: g.ssm_beta.clone(),
                            ssm_norm: g.ssm_norm.clone(),
                        })
                    }
                    BonsaiMixerWeights::FullAttn(a) => {
                        let mut parts = split_fused(
                            &a.in_proj,
                            &[
                                format!("blk.{l}.attn_q.weight"),
                                format!("blk.{l}.attn_k.weight"),
                                format!("blk.{l}.attn_v.weight"),
                            ],
                        );
                        let v = parts.pop().unwrap();
                        let k = parts.pop().unwrap();
                        let q = parts.pop().unwrap();
                        AlgebraicLayerMixer::Attn(AlgebraicAttnWeights {
                            q,
                            k,
                            v,
                            o: mk_proj(
                                &a.attn_output.name,
                                a.attn_output.k,
                                a.attn_output.n,
                                a.attn_output.raw_blocks.clone(),
                                a.attn_output.rotated,
                            ),
                            q_norm: a.attn_q_norm.clone(),
                            k_norm: a.attn_k_norm.clone(),
                            bpmax_rd: a.bpmax_rd.clone(),
                        })
                    }
                };
                let mut ffn_parts = split_fused(
                    &lw.ffn_gate_up,
                    &[
                        format!("blk.{l}.ffn_gate.weight"),
                        format!("blk.{l}.ffn_up.weight"),
                    ],
                );
                let ffn_up = ffn_parts.pop().unwrap();
                let ffn_gate = ffn_parts.pop().unwrap();
                AlgebraicLayer {
                    layer_idx: l,
                    attn_norm: lw.attn_norm.clone(),
                    attn_norm_mode: lw.attn_norm_mode,
                    mixer_mode: lw.mixer_mode,
                    mixer,
                    post_attention_norm: lw.post_attention_norm.clone(),
                    post_norm_mode: lw.post_norm_mode,
                    ffn_mode: lw.ffn_mode,
                    ffn_gate,
                    ffn_up,
                    ffn_down: mk_proj(
                        &lw.ffn_down.name,
                        lw.ffn_down.k,
                        lw.ffn_down.n,
                        lw.ffn_down.raw_blocks.clone(),
                        lw.ffn_down.rotated,
                    ),
                }
            })
            .collect();
        let emb_proj = mk_proj(
            "token_embd.weight",
            model.config.hidden_size,
            model.config.vocab_size,
            model.token_embd_raw().to_vec(),
            model.lm_head.rotated,
        );
        let alg_model = AlgebraicBonsaiModel {
            config: model.config.clone(),
            hadamard: had,
            algebraic: model.algebraic.clone(),
            token_embd: EmbeddingStorage::Ptq1(emb_proj.clone()),
            token_embd_inverse_rotated: model.token_embd_inverse_rotated,
            layers,
            output_norm: model.output_norm.clone(),
            lm_head: emb_proj,
            mtp: None,
            raw_tokenizer_kvs: Vec::new(),
        };
        alg_model.export_to_gguf(out_path).unwrap();
        alg_model
    }

    #[test]
    fn algebraic3_gguf_roundtrip_parity_speculative_rollback_and_stapled_shielded_payword() {
        use bonsai_model::four_russians_sumcheck::VrfServerCommitment;

        let dir = tempfile::tempdir().unwrap();
        let gguf_path = dir.path().join("bonsai_algebraic3_tiny.gguf");
        let mut seed = 0xA16E_B301u64;
        let synth = synth_algebraic3_model(false, &mut seed);
        let ref_alg = export_model_as_algebraic_gguf(&synth, &gguf_path);

        // 1. Real GGUF v3 load parses `prism.algebraic.*` identically to `AlgebraicBonsaiModel`.
        let loaded = BonsaiGgufModel::load(&gguf_path, false).unwrap();
        assert!(loaded.is_algebraic());
        assert!(loaded.uses_power_retention());
        assert_eq!(loaded.algebraic, ref_alg.algebraic);
        assert_eq!(loaded.layers[0].mixer_mode, MixerMode::ChunkedPowerRetentionP2 { chunk_size: 4 });
        assert_eq!(loaded.layers[3].mixer_mode, MixerMode::BpMaxP4 { shift_c: 4.0 });
        assert_eq!(loaded.layers[0].ffn_mode, FfnMode::BilinearGlu);
        assert_eq!(loaded.layers[0].attn_norm_mode, NormMode::IdentityScale);
        assert_eq!(loaded.layers[3].post_norm_mode, NormMode::RmsNorm);

        // 2. Parity against canonical `bonsai_model::algebraic::AlgebraicBonsaiModel` across a
        //    multi-token prefill + W=4 chunk rollover boundary + autoregressive decode!
        let cfg = BonsaiRunConfig::default();
        let mut clear = ClearFp32Backend::default();
        let mut node_st = BonsaiModelState::new_for_model(&loaded, cfg.chunk_buf_config());
        let mut ref_st = ref_alg.new_state();

        let prefill = [1u32, 2, 3, 4, 5]; // crosses W=4 PowerRetention boundary!
        let (h0, l0) = forward_tokens(&loaded, &mut clear, &mut node_st, &prefill, false, None).unwrap();
        let r0 = ref_alg.forward_tokens(&mut ref_st, &prefill).unwrap();
        let d = loaded.config.hidden_size;
        let ref_h0 = &r0.hidden[(prefill.len() - 1) * d..];
        let v = loaded.config.vocab_size;
        let ref_l0 = &r0.logits[(prefill.len() - 1) * v..];
        let max_h_diff = h0.iter().zip(ref_h0).map(|(a, b)| (a - b).abs()).fold(0.0f32, f32::max);
        let max_l_diff = l0.iter().zip(ref_l0).map(|(a, b)| (a - b).abs()).fold(0.0f32, f32::max);
        assert!(max_h_diff < 1e-5, "Algebraic3 prefill hidden parity drift: {max_h_diff}");
        assert!(max_l_diff < 1e-5, "Algebraic3 prefill logit parity drift: {max_l_diff}");

        let (_, l1) = forward_tokens(&loaded, &mut clear, &mut node_st, &[6], false, None).unwrap();
        let r1 = ref_alg.forward_tokens(&mut ref_st, &[6]).unwrap();
        let max_l1_diff = l1.iter().zip(&r1.logits).map(|(a, b)| (a - b).abs()).fold(0.0f32, f32::max);
        assert!(max_l1_diff < 1e-5, "Algebraic3 decode logit parity drift: {max_l1_diff}");

        // 2b. Speculative rollback across a PowerRetention W=4 chunk flush matches sequential bit-for-bit!
        let base_st = node_st.clone();
        let cand = [7u32, 8, 9, 10];
        for k_acc in 0..=cand.len() {
            let mut spec_st = base_st.clone();
            let spec_out = forward_tokens_speculative(&loaded, &mut clear, &mut spec_st, &cand, false, None).unwrap();
            spec_st.rollback_speculative(spec_out.checkpoint, k_acc).unwrap();
            let mut seq_st = base_st.clone();
            for &tok in &cand[..k_acc] {
                forward_tokens(&loaded, &mut clear, &mut seq_st, &[tok], false, None).unwrap();
            }
            assert!(
                spec_st.state_bit_eq(&seq_st, false),
                "Algebraic3 PowerRetention speculative rollback diverged at k_acc={k_acc}"
            );
        }

        // 2c. Fail-closed: wrong (stock ChunkBuf) state against Algebraic3 model MUST error!
        let mut wrong_st = BonsaiModelState::new_chunkbuf(&loaded.config, cfg.chunk_buf_config());
        let err = forward_tokens_verifiable(
            &loaded,
            &mut clear,
            &mut wrong_st,
            &[1, 2],
            VerifiableTokenMode::ChunkBuf,
            true,
            None,
        )
        .unwrap_err();
        assert!(err.to_string().contains("ChunkedPowerRetentionP2"), "{err}");

        // 3. End-to-end `--prove=stapled` on Algebraic3 with whole-pass `VerifiedReplay`,
        //    `ScaleTableSource` elision, and `ShieldedPayWord` (`DRGPOOL5` `DRGPAYW/v1`) metering!
        let mut stapled = StapledBonsaiBackend::new(
            ClearFp32Backend::default(),
            "Bonsai-2B-Algebraic3",
            cfg.act_bits,
            None,
        );
        let mut prove_st = BonsaiModelState::new_for_model(&loaded, cfg.chunk_buf_config());
        let prompt = [1u32, 2, 3, 4]; // triggers W=4 flush on step 0!
        let prompt_digest = stapled_prompt_digest_for_tokens(&prompt);
        let client_nonce = SeedSource::OsEntropy.draw(b"test/alg3-stapled-client");
        let server_nonces = [
            SeedSource::OsEntropy.draw(b"test/alg3-stapled-s0"),
            SeedSource::OsEntropy.draw(b"test/alg3-stapled-s1"),
        ];
        let server_commits = server_nonces.map(|n| VrfServerCommitment::commit(&n));
        let temp = 65_536u32;

        let mut chain = StapledStepChain::new(prompt_digest);
        let mut bundles = Vec::new();
        let mut input = prompt.to_vec();
        for step in 0..2u64 {
            let pass = run_stapled_bonsai_pass(
                &loaded,
                &mut stapled,
                &mut prove_st,
                &input,
                &chain,
                temp,
                client_nonce,
                server_commits[step as usize],
                server_nonces[step as usize],
                step,
                None,
            )
            .unwrap();
            assert!(pass.bundle.projections.iter().all(|r| !r.proof.ships_scale_table()));
            chain.advance(step, pass.bundle.selected_token);
            input = vec![pass.bundle.selected_token];
            bundles.push(StapledInferenceBundle::from_bytes(&pass.bundle.to_bytes()).unwrap());
        }

        let committed = StapledReplayModel::commit(&loaded).unwrap();
        let mut replay = StapledReplayVerifier::new(&committed, &cfg, &prompt, prompt_digest).unwrap();
        let mut shielded_tab = TabTickSession::ephemeral_shielded_pool5_os_seeded(16, 100, 10_000).unwrap();
        assert!(shielded_tab.is_shielded_pool5());

        let v0 = replay.verify_next_step(&bundles[0], client_nonce, server_commits[0], 0, temp).unwrap();
        assert!(v0.proves_whole_pass());
        let tick0 = shielded_tab.release_stapled_verified_tick(&v0).unwrap();
        assert_eq!(tick0.tick, 1);

        let v1 = replay.verify_next_step(&bundles[1], client_nonce, server_commits[1], 1, temp).unwrap();
        assert!(v1.proves_whole_pass());
        let tick1 = shielded_tab.release_stapled_verified_tick(&v1).unwrap();
        assert_eq!(tick1.tick, 2);
        assert_eq!(shielded_tab.released_ticks(), 2);
        assert_eq!(shielded_tab.verified_ticks(), 2);
        assert_eq!(shielded_tab.accrued_payout().unwrap(), 200);
        let voucher = shielded_tab.current_voucher();
        assert_eq!(voucher.tick, 2);
        assert_eq!(voucher.tab_id, shielded_tab.shielded_terms().unwrap().app_tag());

        // 4. Cross-regime refuter: a stock Bonsai model with the EXACT SAME PTQ1_0 weights (so
        //    identical `model_commitment`!) MUST reject the Algebraic3 bundle during whole-pass replay!
        let mut stock_twin = loaded.clone();
        stock_twin.algebraic = AlgebraicProfile::stock(&stock_twin.config);
        for lw in &mut stock_twin.layers {
            lw.attn_norm_mode = NormMode::RmsNorm;
            lw.post_norm_mode = NormMode::RmsNorm;
            lw.ffn_mode = FfnMode::SwiGlu;
            lw.mixer_mode = match lw.mixer {
                BonsaiMixerWeights::Gdn(_) => MixerMode::Gdn,
                BonsaiMixerWeights::FullAttn(_) => MixerMode::SoftmaxGqa,
            };
        }
        let stock_committed = StapledReplayModel::commit(&stock_twin).unwrap();
        assert_eq!(stock_committed.model_commitment(), committed.model_commitment());
        let mut stock_replay =
            StapledReplayVerifier::new(&stock_committed, &cfg, &prompt, prompt_digest).unwrap();
        let cross_err = stock_replay
            .verify_next_step(&bundles[0], client_nonce, server_commits[0], 0, temp)
            .expect_err("stock replay verifier MUST reject an Algebraic3 stapled bundle");
        assert!(matches!(cross_err, StapledBundleError::ReplayMismatch(_)), "{cross_err}");
        // Also distinct model_plan_digest between Algebraic3 and stock twin!
        assert_ne!(
            loaded.verifiable_model_plan_digest(
                VerifiableTokenMode::ChunkBuf,
                cfg.chunk_buf_config(),
                cfg.act_bits,
                (ScaleQuantMode::ColMaxNorm7, cfg.act_bits),
            ),
            stock_twin.verifiable_model_plan_digest(
                VerifiableTokenMode::ChunkBuf,
                cfg.chunk_buf_config(),
                cfg.act_bits,
                (ScaleQuantMode::ColMaxNorm7, cfg.act_bits),
            )
        );
    }
}
