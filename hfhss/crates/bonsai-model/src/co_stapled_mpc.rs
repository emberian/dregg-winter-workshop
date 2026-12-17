// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `0-of-N` Public `Standard128` ZK Integrity + `t-of-N` Privacy Confidential Inference Weld
//! (`algebraic_mpc` -> `dsig_lattice_pcs::co_outerlab71`).
//!
//! Welds the secret-shared output of confidential `Algebraic3` MPC passes
//! ([`crate::algebraic_mpc::run_algebraic3_3pc_rss_unopened`] for `(1, 3)` / `(2, 3)` 3-custodian
//! clusters and [`crate::algebraic_mpc::run_algebraic3_2seat_mpc_unopened`] for `(1, 2)` isolated
//! 2-seat clusters) directly into the malicious general-`(t, N)` homomorphic `Ring71`
//! collaborative prover [`dsig_lattice_pcs::co_outerlab71::prove_co_outerlab71_audited`]:
//!
//! 1. **Zero Custodian Cleartext Exposure (`t-of-N` Privacy):**
//!    Final `hidden` and `logits` remain secret-shared across the custodians
//!    (`evaluators_opened_cleartext_output == false`). Custodians apply the public ternary
//!    projection matrix (`public_projection_matrix_seed`) locally on their shares (`0` wire bytes),
//!    optionally extract ternary signs in MPC via a 30-bit authenticated ripple-borrow comparator,
//!    lift shares from `F_p61` to 40-bit-smudged exact integers over `Z` (`0` mod-`p61` wraparound),
//!    blind public linear claims with per-seat client-only one-time pads (`>= 416` bits / `>= 160`
//!    bits of 1-honest-seat min-entropy via the Leftover Hash Lemma), and emit a standalone
//!    `< 64 KiB` `Standard128` [`ConfidentialStapledReceipt`].
//! 2. **`0-of-N` Public Knowledge Soundness (`SecurityTier::Standard128`, `beta_BKZ >= 499`):**
//!    Even if **all `N` custodians collude** to substitute out-of-range witnesses, garbage
//!    activations, or a tampered model/prompt/projection/output digest, standalone
//!    [`verify_confidential_stapled_receipt`] rejects unconditionally.
//! 3. **Grief-Repellent `IdentifiableAbort { culprit }` (`0` Leaked Sumcheck Rounds):**
//!    Active tampering during the `Algebraic3` MPC pass, at the MPC-to-`coOuterLab71` share-lift seam,
//!    or inside any phase of `coOuterLab71` pinpoints the deviating seat and aborts with `0` leaked
//!    activations (and `0` sumcheck rounds opened on pre-sumcheck faults).

use std::sync::Arc;

use dark_3pc_core::mpc::ring::{Arith, ZmExt2};
use dark_3pc_core::mpc::MpcError;
use dark_nonlin::field61::{fp61_add, fp61_sub};
use dark_nonlin::rns_trunc::{crt_centered, p61_inv_mod_m61};
use dark_nonlin::turboshake::turboshake256;
use dsig_field::ext5::{EXT_BYTES, Ext5};
use dsig_field::fp::Fp;
use dsig_field::rng::XofRng;
use dsig_lattice_pcs::co_outerlab71::{
    CoOuterLabError, CoOuterLabFault, CoOuterLabLinearClaim, CoOuterLabParams, CoOuterLabReceipt, CoOuterLabRelation,
    CoOuterLabShape, CoOuterLabStatement, CoOuterLabTelemetry, CoOuterLabVerifyError, CoOuterLabWitnessShare,
    CO_OUTERLAB_MAX_SEATS, CO_OUTERLAB_MAX_WITNESS_ABS, CO_OUTERLAB_SHARE_MAX, CO_OUTERLAB_SMUDGE_BOUND,
    co_outerlab_os_rng, prove_co_outerlab71_audited, verify_co_outerlab71,
};
use dsig_lattice_pcs::ring71::{SecurityTier, centered_fp, fp_from_signed};

use crate::algebraic::{
    AlgebraicBonsaiModel, AlgebraicLayer, AlgebraicLayerMixer, AlgebraicPtq1Proj, EmbeddingStorage,
};
use crate::algebraic_mpc::{
    Algebraic2SeatError, AlgebraicMpcMetrics, AlgebraicTamper, CompiledAlgebraicModel,
    Unopened2SeatSessionOutput, Unopened3pcSessionOutput, ALG_FRAC,
    run_algebraic3_2seat_mpc_unopened_with_fixed_seed_for_testing,
    run_algebraic3_2seat_mpc_unopened,
    run_algebraic3_3pc_rss_unopened,
    run_algebraic3_3pc_rss_unopened_with_fixed_seed_for_testing,
};

/// Wire format version for [`ConfidentialStapledReceipt`].
pub const CO_STAPLED_WIRE_VERSION: u8 = 1;
/// Strict `< 64 KiB` (`65_536 B`) wire size ceiling for every `Standard128` stapled receipt.
pub const CO_STAPLED_MAX_RECEIPT_BYTES: usize = 65_536;
/// Number of LHL-blinded public linear projection claims bound into [`ConfidentialStapledReceipt`].
pub const CO_STAPLED_NUM_CLAIMS: usize = 4;
/// Bounded-quantized projection bound (`2^28 <= CO_OUTERLAB_MAX_WITNESS_ABS = 2^30`).
pub const CO_STAPLED_BOUNDED_MAX_ABS: u64 = 1u64 << 28;
/// Half-width per seat on bounded client-pad wires (`3 * 2^25 < 2^28`, `16` wires -> `> 416` bits/seat).
const CLIENT_BOUNDED_PAD_SEAT_HALF: u64 = 1u64 << 25;

const DOM_WEIGHTS: u8 = 0x61;
const DOM_CRS: u8 = 0x62;
const DOM_ENC_OUT: u8 = 0x63;
const DOM_SEAM_KEY: u8 = 0x64;
const DOM_SEAM_OPEN: u8 = 0x65;

/// Secret-shared witness relation mode proven by [`ConfidentialStapledReceipt`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoStapledWitnessMode {
    /// `64` wires (`num_vars = 6`): `48` public-ternary-projected quantized hidden activations
    /// (`|w[k]| <= 2^28`) + `16` client-only 26-bit pad wires (`>= 416` bits 1-honest-seat
    /// min-entropy drowning `4` `Ext5` claims to `< 2^-56` statistical distance).
    BoundedQuantizedProjection,
    /// `256` wires (`num_vars = 8`): `96` MPC 30-bit ripple-borrow sign-extracted ternary
    /// projections `{-1, +1}` + `160` MPC-multiplied `{-1, +1}` client-only pad trits (`160` bits
    /// 1-honest-seat min-entropy drowning `4` `Fp`-embedded claims to `< 2^-50` SD).
    TernarySignProjection,
}

impl CoStapledWitnessMode {
    pub const fn tag(self) -> u8 {
        match self {
            Self::BoundedQuantizedProjection => 1,
            Self::TernarySignProjection => 2,
        }
    }

    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::BoundedQuantizedProjection),
            2 => Some(Self::TernarySignProjection),
            _ => None,
        }
    }

    pub const fn num_vars(self) -> usize {
        match self {
            Self::BoundedQuantizedProjection => 6,
            Self::TernarySignProjection => 8,
        }
    }

    pub const fn total_wires(self) -> usize {
        1usize << self.num_vars()
    }

    pub const fn activation_wires(self) -> usize {
        match self {
            Self::BoundedQuantizedProjection => 48,
            Self::TernarySignProjection => 96,
        }
    }

    pub const fn client_pad_wires(self) -> usize {
        self.total_wires() - self.activation_wires()
    }

    pub const fn relation(self) -> CoOuterLabRelation {
        match self {
            Self::BoundedQuantizedProjection => CoOuterLabRelation::BoundedLinearActivation {
                max_abs: CO_STAPLED_BOUNDED_MAX_ABS,
            },
            Self::TernarySignProjection => CoOuterLabRelation::TernaryActivation,
        }
    }
}

/// Standalone `< 64 KiB` (`SecurityTier::Standard128`) confidential inference receipt binding
/// model weights, client prompt commitment, public projection matrix seed, encrypted client output
/// commitment, and the collaborative `Ring71` [`CoOuterLabReceipt`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConfidentialStapledReceipt {
    pub witness_mode: CoStapledWitnessMode,
    pub threshold_t: usize,
    pub num_seats: usize,
    pub model_weights_digest: [u8; 32],
    pub prompt_commitment: [u8; 32],
    pub public_projection_matrix_seed: [u8; 32],
    pub encrypted_client_output_commitment: [u8; 32],
    pub client_ciphertext_digest: [u8; 32],
    pub claim_targets: Vec<Ext5>,
    pub co_outerlab_receipt: CoOuterLabReceipt,
}

impl ConfidentialStapledReceipt {
    /// Exact serialized wire length in bytes (enforced `< 65_536 B`).
    pub fn wire_bytes(&self) -> usize {
        8 + 5 * 32 + self.claim_targets.len() * EXT_BYTES + self.co_outerlab_receipt.wire_bytes()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes());
        out.push(CO_STAPLED_WIRE_VERSION);
        out.push(self.witness_mode.tag());
        out.extend_from_slice(&(self.threshold_t as u16).to_le_bytes());
        out.extend_from_slice(&(self.num_seats as u16).to_le_bytes());
        out.extend_from_slice(&(self.claim_targets.len() as u16).to_le_bytes());
        out.extend_from_slice(&self.model_weights_digest);
        out.extend_from_slice(&self.prompt_commitment);
        out.extend_from_slice(&self.public_projection_matrix_seed);
        out.extend_from_slice(&self.encrypted_client_output_commitment);
        out.extend_from_slice(&self.client_ciphertext_digest);
        for t in &self.claim_targets {
            out.extend_from_slice(&t.to_bytes());
        }
        out.extend_from_slice(&self.co_outerlab_receipt.to_bytes());
        debug_assert_eq!(out.len(), self.wire_bytes());
        out
    }

    pub fn from_bytes(mut bytes: &[u8]) -> Option<Self> {
        fn take<'a>(b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (h, t) = b.split_at_checked(n)?;
            *b = t;
            Some(h)
        }
        fn take32(b: &mut &[u8]) -> Option<[u8; 32]> {
            take(b, 32)?.try_into().ok()
        }
        if bytes.len() >= CO_STAPLED_MAX_RECEIPT_BYTES {
            return None;
        }
        let hdr = take(&mut bytes, 8)?;
        if hdr[0] != CO_STAPLED_WIRE_VERSION {
            return None;
        }
        let witness_mode = CoStapledWitnessMode::from_tag(hdr[1])?;
        let threshold_t = u16::from_le_bytes([hdr[2], hdr[3]]) as usize;
        let num_seats = u16::from_le_bytes([hdr[4], hdr[5]]) as usize;
        let num_claims = u16::from_le_bytes([hdr[6], hdr[7]]) as usize;
        if threshold_t == 0
            || threshold_t >= num_seats
            || !(2..=CO_OUTERLAB_MAX_SEATS).contains(&num_seats)
            || num_claims != CO_STAPLED_NUM_CLAIMS
        {
            return None;
        }
        let model_weights_digest = take32(&mut bytes)?;
        let prompt_commitment = take32(&mut bytes)?;
        let public_projection_matrix_seed = take32(&mut bytes)?;
        let encrypted_client_output_commitment = take32(&mut bytes)?;
        let client_ciphertext_digest = take32(&mut bytes)?;
        let mut claim_targets = Vec::with_capacity(num_claims);
        for _ in 0..num_claims {
            let raw = take(&mut bytes, EXT_BYTES)?;
            let mut limbs = [0u64; 5];
            for i in 0..5 {
                limbs[i] = u64::from_le_bytes(raw[8 * i..8 * (i + 1)].try_into().ok()?);
            }
            claim_targets.push(Ext5::from_raw_u64s(limbs)?);
        }
        let shape = CoOuterLabShape::standard128(witness_mode.num_vars(), num_seats)?;
        let co_outerlab_receipt = CoOuterLabReceipt::from_bytes(&shape, bytes)?;
        Some(Self {
            witness_mode,
            threshold_t,
            num_seats,
            model_weights_digest,
            prompt_commitment,
            public_projection_matrix_seed,
            encrypted_client_output_commitment,
            client_ciphertext_digest,
            claim_targets,
            co_outerlab_receipt,
        })
    }
}

/// Standalone `0-of-N` public verification errors for [`ConfidentialStapledReceipt`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoStapledVerifyError {
    Shape,
    OversizedReceipt,
    NonStandard128Tier,
    ModelWeightsDigestMismatch,
    PromptCommitmentMismatch,
    EncryptedOutputCommitmentMismatch,
    CoOuterLab(CoOuterLabVerifyError),
}

/// End-to-end confidential MPC + `coOuterLab71` stapled proving and client decryption errors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoStapledError {
    Shape(&'static str),
    Entropy,
    /// Active tampering pinpointed to exact custodian `culprit in 0..num_seats` with `0` leaked
    /// activations and `0` leaked sumcheck rounds on pre-sumcheck aborts.
    IdentifiableAbort { culprit: usize, stage: &'static str },
    /// Combined witness violated the pre-opening relation gate (`0` commitments/rounds opened).
    InvalidWitness,
    Mpc3pc(MpcError),
    Mpc2Seat(Algebraic2SeatError),
    CoOuterLab(CoOuterLabError),
    Verify(CoStapledVerifyError),
    ClientCiphertextIntegrity,
}

impl From<CoStapledVerifyError> for CoStapledError {
    fn from(e: CoStapledVerifyError) -> Self {
        Self::Verify(e)
    }
}

/// Per-seat client pad seeds revealed ONLY to custodian `seat_id` (and held in full by the client).
#[derive(Clone, Copy, Debug)]
pub struct CustodianClientPadView {
    pub seat_id: usize,
    pub pad_wire_seed: [u8; 32],
    pub output_stream_seed: [u8; 32],
}

/// Client-only secret key material used to decrypt [`ClientEncryptedInferencePayload`] and unmask
/// the ZK-certified linear claims after [`verify_confidential_stapled_receipt`] succeeds.
#[derive(Clone, Debug)]
pub struct ClientStapledSecret {
    pub num_seats: usize,
    pad_wire_seeds: Vec<[u8; 32]>,
    output_stream_seeds: Vec<[u8; 32]>,
}

impl ClientStapledSecret {
    /// Generate fresh client-only pad seeds from OS `/dev/urandom` CSPRNG.
    pub fn fresh(num_seats: usize) -> Result<Self, CoStapledError> {
        let mut rng = co_outerlab_os_rng().map_err(|_| CoStapledError::Entropy)?;
        Self::with_rng(num_seats, &mut rng)
    }

    pub fn with_rng(num_seats: usize, rng: &mut XofRng) -> Result<Self, CoStapledError> {
        if !(2..=CO_OUTERLAB_MAX_SEATS).contains(&num_seats) {
            return Err(CoStapledError::Shape("invalid num_seats"));
        }
        let mut pad_wire_seeds = vec![[0u8; 32]; num_seats];
        let mut output_stream_seeds = vec![[0u8; 32]; num_seats];
        for i in 0..num_seats {
            rng.fill(&mut pad_wire_seeds[i]);
            rng.fill(&mut output_stream_seeds[i]);
        }
        Ok(Self { num_seats, pad_wire_seeds, output_stream_seeds })
    }

    /// Extract the narrow view given to custodian `seat_id` (`0` knowledge of any other seat's seed).
    pub fn view_for_seat(&self, seat_id: usize) -> CustodianClientPadView {
        CustodianClientPadView {
            seat_id,
            pad_wire_seed: self.pad_wire_seeds[seat_id],
            output_stream_seed: self.output_stream_seeds[seat_id],
        }
    }
}

/// Encrypted client output ciphertext (`hidden` and `logits` masked in `ZmExt2 = F_p61 x F_m61`
/// under `sum_i PRG(output_stream_seeds[i])`), bound to [`ConfidentialStapledReceipt`] via
/// `client_ciphertext_digest` and `encrypted_client_output_commitment`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClientEncryptedInferencePayload {
    pub masked_hidden_zm: Vec<(u64, u64)>,
    pub masked_logits_zm: Vec<(u64, u64)>,
}

/// Verified and client-decrypted inference output returned strictly after
/// [`verify_confidential_stapled_receipt`] succeeds (`Verify-Before-Decrypt`).
#[derive(Clone, Debug)]
pub struct ClientVerifiedInferenceOutput {
    pub hidden: Vec<f32>,
    pub logits: Vec<f32>,
    pub unmasked_claim_projections: Vec<Ext5>,
    pub projected_activation_witness: Vec<i64>,
}

/// Observable security and zero-leakage telemetry for auditing `ConfidentialStapledReceipt` runs.
#[derive(Clone, Debug)]
pub struct CoStapledBundle {
    pub receipt: ConfidentialStapledReceipt,
    pub encrypted_output: ClientEncryptedInferencePayload,
    pub mpc_metrics: AlgebraicMpcMetrics,
    pub telemetry: CoStapledTelemetry,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CoStapledTelemetry {
    pub evaluators_opened_cleartext_output: bool,
    pub custodians_saw_cleartext_activations: bool,
    pub seam_mac_verified: bool,
    pub co_outerlab: CoOuterLabTelemetry,
}

/// Adversarial fault-injection hooks across all three layers (MPC pass, handoff/lift seam, and `coOuterLab71`)
/// plus `N`-of-`N` full-custodian collusion vectors for testing `0`-of-`N` public soundness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoStapledFault {
    /// Active fault during the `Algebraic3` 3PC or 2-Seat forward pass.
    MpcPass(AlgebraicTamper),
    /// Custodian `seat` mutates its unopened `[h_final]_seat` share entering the weld seam.
    TamperHandoffHiddenShare { seat: usize },
    /// Custodian `seat` corrupts its smudged-`Z` lift message `m_seat` (`F_p61 -> Z`).
    TamperModToZLift { seat: usize },
    /// Custodian `seat` corrupts a boolean bit-decomposition share during MPC ternary sign extraction.
    TamperTernarySignBit { seat: usize },
    /// Custodian `seat` corrupts its share when opening the client-masked linear claim `c_out`.
    TamperClientClaimOpen { seat: usize },
    /// Active fault or griefing false accusation inside `co_outerlab71`.
    CoOuterLab(CoOuterLabFault),
}

// -------------------------------------------------------------------------------------------------
// Canonical Model Weights Digest, CRS Derivation, & Public Projection / LHL Claim Expansion
// -------------------------------------------------------------------------------------------------

fn hash32(domain: u8, parts: &[&[u8]]) -> [u8; 32] {
    let total: usize = parts.iter().map(|p| p.len()).sum();
    let mut buf = Vec::with_capacity(total);
    for p in parts {
        buf.extend_from_slice(p);
    }
    let mut out = [0u8; 32];
    turboshake256(&buf, domain, &mut out);
    out
}

fn absorb_ptq1(buf: &mut Vec<u8>, proj: &AlgebraicPtq1Proj) {
    buf.extend_from_slice(&(proj.name.len() as u64).to_le_bytes());
    buf.extend_from_slice(proj.name.as_bytes());
    buf.extend_from_slice(&(proj.rows as u64).to_le_bytes());
    buf.extend_from_slice(&(proj.cols as u64).to_le_bytes());
    buf.extend_from_slice(&(proj.hadamard_block as u64).to_le_bytes());
    buf.push(u8::from(proj.rotated));
    let raw_digest = hash32(DOM_WEIGHTS, &[proj.raw_blocks.as_slice()]);
    buf.extend_from_slice(&raw_digest);
    for &s in &proj.signs {
        buf.push(s as u8);
    }
}

fn absorb_f32_slice(buf: &mut Vec<u8>, vals: &[f32]) {
    buf.extend_from_slice(&(vals.len() as u64).to_le_bytes());
    for &v in vals {
        buf.extend_from_slice(&v.to_bits().to_le_bytes());
    }
}

fn absorb_layer(buf: &mut Vec<u8>, layer: &AlgebraicLayer) {
    buf.extend_from_slice(&(layer.layer_idx as u64).to_le_bytes());
    absorb_f32_slice(buf, &layer.attn_norm);
    absorb_f32_slice(buf, &layer.post_attention_norm);
    match &layer.mixer {
        AlgebraicLayerMixer::Gdn(gw) => {
            buf.push(1);
            absorb_ptq1(buf, &gw.qkv);
            absorb_ptq1(buf, &gw.gate);
            absorb_ptq1(buf, &gw.ssm_out);
            absorb_f32_slice(buf, &gw.ssm_a);
            absorb_f32_slice(buf, &gw.ssm_dt_bias);
            absorb_f32_slice(buf, &gw.ssm_norm);
        }
        AlgebraicLayerMixer::Attn(aw) => {
            buf.push(2);
            absorb_ptq1(buf, &aw.q);
            absorb_ptq1(buf, &aw.k);
            absorb_ptq1(buf, &aw.v);
            absorb_ptq1(buf, &aw.o);
            absorb_f32_slice(buf, &aw.q_norm);
            absorb_f32_slice(buf, &aw.k_norm);
            absorb_f32_slice(buf, &aw.bpmax_rd);
        }
    }
    absorb_ptq1(buf, &layer.ffn_gate);
    absorb_ptq1(buf, &layer.ffn_up);
    absorb_ptq1(buf, &layer.ffn_down);
}

/// Compute a collision-resistant 256-bit `TurboSHAKE256` digest over all `AlgebraicBonsaiModel`
/// ternary `PTQ1_0` blocks, Hadamard sign vectors, norms, and architecture dimensions.
pub fn compute_model_weights_digest(model: &AlgebraicBonsaiModel) -> [u8; 32] {
    let mut buf = Vec::with_capacity(4096);
    buf.extend_from_slice(b"bonsai-model/co-stapled-weights/v1");
    let cfg = &model.config;
    for v in [
        cfg.hidden_size as u64,
        cfg.intermediate_size as u64,
        cfg.num_layers as u64,
        cfg.vocab_size as u64,
        cfg.hadamard_block as u64,
    ] {
        buf.extend_from_slice(&v.to_le_bytes());
    }
    match &model.token_embd {
        EmbeddingStorage::Ptq1(p) => {
            buf.push(1);
            absorb_ptq1(&mut buf, p);
        }
        EmbeddingStorage::DenseF32(v) => {
            buf.push(2);
            absorb_f32_slice(&mut buf, v);
        }
    }
    for layer in &model.layers {
        absorb_layer(&mut buf, layer);
    }
    absorb_f32_slice(&mut buf, &model.output_norm);
    absorb_ptq1(&mut buf, &model.lm_head);
    if let Some(ref mtp) = model.mtp {
        buf.push(1);
        absorb_f32_slice(&mut buf, &mtp.enorm);
        absorb_f32_slice(&mut buf, &mtp.hnorm);
        absorb_ptq1(&mut buf, &mtp.eh_proj);
        absorb_layer(&mut buf, &mtp.block);
        absorb_f32_slice(&mut buf, &mtp.shared_head_norm);
    } else {
        buf.push(0);
    }
    hash32(DOM_WEIGHTS, &[&buf])
}

/// Deterministically derive the `co_outerlab71` `crs_seed` from all four public header commitments.
pub fn derive_stapled_crs_seed(
    witness_mode: CoStapledWitnessMode,
    threshold_t: usize,
    num_seats: usize,
    model_weights_digest: &[u8; 32],
    prompt_commitment: &[u8; 32],
    public_projection_matrix_seed: &[u8; 32],
    encrypted_client_output_commitment: &[u8; 32],
) -> [u8; 32] {
    hash32(
        DOM_CRS,
        &[
            b"bonsai-model/co-stapled-mpc/crs/v1",
            &[witness_mode.tag()],
            &(threshold_t as u64).to_le_bytes(),
            &(num_seats as u64).to_le_bytes(),
            model_weights_digest,
            prompt_commitment,
            public_projection_matrix_seed,
            encrypted_client_output_commitment,
        ],
    )
}

/// Digest the client-encrypted `(masked_hidden_zm, masked_logits_zm)` output payload.
pub fn compute_client_ciphertext_digest(payload: &ClientEncryptedInferencePayload) -> [u8; 32] {
    let mut buf = Vec::with_capacity(16 + (payload.masked_hidden_zm.len() + payload.masked_logits_zm.len()) * 16);
    buf.extend_from_slice(b"bonsai-model/co-stapled-mpc/client-ct/v1");
    buf.extend_from_slice(&(payload.masked_hidden_zm.len() as u64).to_le_bytes());
    for &(vp, vq) in &payload.masked_hidden_zm {
        buf.extend_from_slice(&vp.to_le_bytes());
        buf.extend_from_slice(&vq.to_le_bytes());
    }
    buf.extend_from_slice(&(payload.masked_logits_zm.len() as u64).to_le_bytes());
    for &(vp, vq) in &payload.masked_logits_zm {
        buf.extend_from_slice(&vp.to_le_bytes());
        buf.extend_from_slice(&vq.to_le_bytes());
    }
    hash32(DOM_ENC_OUT, &[&buf])
}

/// Bind the ZK-certified LHL-masked `claim_targets` and `client_ciphertext_digest` into
/// `encrypted_client_output_commitment`.
pub fn compute_encrypted_output_commitment(
    claim_targets: &[Ext5],
    client_ciphertext_digest: &[u8; 32],
) -> [u8; 32] {
    let mut buf = Vec::with_capacity(48 + claim_targets.len() * EXT_BYTES);
    buf.extend_from_slice(b"bonsai-model/co-stapled-mpc/enc-out-com/v1");
    buf.extend_from_slice(client_ciphertext_digest);
    buf.extend_from_slice(&(claim_targets.len() as u64).to_le_bytes());
    for t in claim_targets {
        buf.extend_from_slice(&t.to_bytes());
    }
    hash32(DOM_ENC_OUT, &[&buf])
}

/// Deterministically expand the public ternary feature projection matrix
/// `P_pub in {-1, 0, +1}^{act_wires x hidden_dim}` from `public_projection_matrix_seed`.
pub fn expand_public_ternary_projection(
    seed: &[u8; 32],
    act_wires: usize,
    hidden_dim: usize,
) -> Vec<i8> {
    let derive_seed = hash32(
        DOM_CRS,
        &[
            b"bonsai-model/co-stapled-mpc/ternary-proj/v1",
            seed,
            &(act_wires as u64).to_le_bytes(),
            &(hidden_dim as u64).to_le_bytes(),
        ],
    );
    let mut rng = XofRng::from_seed(derive_seed);
    let mut mat = Vec::with_capacity(act_wires * hidden_dim);
    for _ in 0..(act_wires * hidden_dim) {
        let r = rng.next_u64() & 3;
        mat.push(match r {
            0 => 1,
            1 => -1,
            _ => 0,
        });
    }
    mat
}

/// Deterministically expand the `CO_STAPLED_NUM_CLAIMS` public linear-claim weight vectors
/// `weights_q` of length `mode.total_wires()` from `public_projection_matrix_seed`.
pub fn expand_stapled_claim_weights(
    seed: &[u8; 32],
    mode: CoStapledWitnessMode,
) -> Vec<Vec<Ext5>> {
    let derive_seed = hash32(
        DOM_CRS,
        &[b"bonsai-model/co-stapled-mpc/claim-weights/v1", &[mode.tag()], seed],
    );
    let mut rng = XofRng::from_seed(derive_seed);
    let m = mode.total_wires();
    (0..CO_STAPLED_NUM_CLAIMS)
        .map(|_| match mode {
            CoStapledWitnessMode::BoundedQuantizedProjection => {
                (0..m).map(|_| Ext5([(); 5].map(|_| rng.fp()))).collect()
            }
            CoStapledWitnessMode::TernarySignProjection => {
                (0..m).map(|_| Ext5::from_base(rng.fp())).collect()
            }
        })
        .collect()
}

fn uniform_u64_below(rng: &mut XofRng, n: u64) -> u64 {
    let lim = (u64::MAX / n) * n;
    loop {
        let x = rng.next_u64();
        if x < lim {
            return x % n;
        }
    }
}

fn uniform_i64_sym(rng: &mut XofRng, bound: u64) -> i64 {
    let span = 2u128 * (bound as u128) + 1;
    (uniform_u64_below(rng, span as u64) as i128 - bound as i128) as i64
}

fn expand_seat_bounded_pads(pad_wire_seed: &[u8; 32], count: usize, num_seats: usize) -> Vec<i64> {
    let bound = (CLIENT_BOUNDED_PAD_SEAT_HALF * 3) / (num_seats.max(2) as u64);
    let bound = bound.clamp(1, CLIENT_BOUNDED_PAD_SEAT_HALF);
    let s = hash32(DOM_ENC_OUT, &[b"co-stapled/pad-bounded/v1", pad_wire_seed]);
    let mut rng = XofRng::from_seed(s);
    (0..count).map(|_| uniform_i64_sym(&mut rng, bound)).collect()
}

fn expand_seat_sign_bits(pad_wire_seed: &[u8; 32], count: usize) -> Vec<i64> {
    let s = hash32(DOM_ENC_OUT, &[b"co-stapled/pad-signs/v1", pad_wire_seed]);
    let mut rng = XofRng::from_seed(s);
    (0..count).map(|_| if (rng.next_u64() & 1) == 0 { 1i64 } else { -1i64 }).collect()
}

fn expand_seat_output_masks(output_stream_seed: &[u8; 32], hidden_len: usize, logits_len: usize) -> (Vec<(u64, u64)>, Vec<(u64, u64)>) {
    let s = hash32(DOM_ENC_OUT, &[b"co-stapled/out-mask/v1", output_stream_seed]);
    let mut rng = XofRng::from_seed(s);
    let sample_zm = |r: &mut XofRng| -> (u64, u64) {
        let vp = r.fp().value();
        let vq = uniform_u64_below(r, (1u64 << 61) - 1);
        (vp, vq)
    };
    let mh = (0..hidden_len).map(|_| sample_zm(&mut rng)).collect();
    let ml = (0..logits_len).map(|_| sample_zm(&mut rng)).collect();
    (mh, ml)
}

// -------------------------------------------------------------------------------------------------
// Grief-Repellent Pairwise BDOZ Seam Engine (Zero-Cleartext Sign Extraction & Mod-p61 -> Z Lift)
// -------------------------------------------------------------------------------------------------

#[derive(Clone)]
struct SeamAuthBatch {
    n: usize,
    len: usize,
    shares: Vec<Vec<Ext5>>,
    macs: Vec<Vec<Vec<Ext5>>>,
    keys: Vec<Vec<Vec<Ext5>>>,
}

struct SeamBdoz {
    sid: [u8; 32],
    n: usize,
    alpha: Vec<Vec<Ext5>>,
    k_seed: Vec<Vec<[u8; 32]>>,
    com_key: Vec<Vec<[u8; 32]>>,
    ctr: u64,
}

impl SeamBdoz {
    fn setup(n: usize, rng: &mut XofRng) -> Self {
        let mut sid = [0u8; 32];
        rng.fill(&mut sid);
        let mut alpha = vec![vec![Ext5::ZERO; n]; n];
        let mut k_seed = vec![vec![[0u8; 32]; n]; n];
        let mut com_key = vec![vec![[0u8; 32]; n]; n];
        for v in 0..n {
            for p in 0..n {
                if v == p {
                    continue;
                }
                loop {
                    let e = Ext5([(); 5].map(|_| rng.fp()));
                    if e != Ext5::ZERO {
                        alpha[v][p] = e;
                        break;
                    }
                }
                rng.fill(&mut k_seed[v][p]);
                com_key[v][p] = hash32(
                    DOM_SEAM_KEY,
                    &[&sid, &(v as u64).to_le_bytes(), &(p as u64).to_le_bytes(), &alpha[v][p].to_bytes(), &k_seed[v][p]],
                );
            }
        }
        Self { sid, n, alpha, k_seed, com_key, ctr: 0 }
    }

    fn auth(&mut self, shares: Vec<Vec<Ext5>>) -> SeamAuthBatch {
        let n = self.n;
        let len = shares[0].len();
        let id = self.ctr;
        self.ctr += len as u64 + 1;
        let mut macs = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        let mut keys = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        for v in 0..n {
            for p in 0..n {
                if v == p {
                    continue;
                }
                let ks = hash32(DOM_SEAM_KEY, &[b"seam-k", &self.k_seed[v][p], &id.to_le_bytes()]);
                let mut kr = XofRng::from_seed(ks);
                let kv: Vec<Ext5> = (0..len).map(|_| Ext5([(); 5].map(|_| kr.fp()))).collect();
                let avp = self.alpha[v][p];
                for k in 0..len {
                    macs[p][v][k] = kv[k] + avp * shares[p][k];
                }
                keys[v][p] = kv;
            }
        }
        SeamAuthBatch { n, len, shares, macs, keys }
    }

    fn open(
        &mut self,
        batch: &SeamAuthBatch,
        rng: &mut XofRng,
        tamper_seat: Option<usize>,
        stage: &'static str,
    ) -> Result<Vec<Ext5>, CoStapledError> {
        let n = self.n;
        let len = batch.len;
        let mut z = vec![vec![Ext5::ZERO; len]; n];
        for i in 0..n {
            for j in (i + 1)..n {
                for k in 0..len {
                    let pad = Ext5([(); 5].map(|_| rng.fp()));
                    z[i][k] += pad;
                    z[j][k] -= pad;
                }
            }
        }
        let z_auth = self.auth(z);
        let masked = batch.add(&z_auth);
        let mut sent_sh = masked.shares;
        if let Some(bad) = tamper_seat {
            if bad < n {
                sent_sh[bad][0] += Ext5::ONE;
            }
        }
        // Anti-rushing Commit-then-MAC-Open verified against pre-committed `com_key`.
        let oid = self.ctr;
        self.ctr += 1;
        let coms: Vec<[u8; 32]> = (0..n)
            .map(|i| {
                let mut b = Vec::with_capacity(len * EXT_BYTES + 24);
                b.extend_from_slice(&self.sid);
                b.extend_from_slice(&oid.to_le_bytes());
                b.extend_from_slice(&(i as u64).to_le_bytes());
                for e in &sent_sh[i] {
                    b.extend_from_slice(&e.to_bytes());
                }
                hash32(DOM_SEAM_OPEN, &[&b])
            })
            .collect();
        for i in 0..n {
            let mut b = Vec::with_capacity(len * EXT_BYTES + 24);
            b.extend_from_slice(&self.sid);
            b.extend_from_slice(&oid.to_le_bytes());
            b.extend_from_slice(&(i as u64).to_le_bytes());
            for e in &sent_sh[i] {
                b.extend_from_slice(&e.to_bytes());
            }
            if hash32(DOM_SEAM_OPEN, &[&b]) != coms[i] {
                return Err(CoStapledError::IdentifiableAbort { culprit: i, stage });
            }
        }
        for v in 0..n {
            for p in 0..n {
                if v == p {
                    continue;
                }
                let avp = self.alpha[v][p];
                for k in 0..len {
                    if masked.macs[p][v][k] != masked.keys[v][p][k] + avp * sent_sh[p][k] {
                        let kchk = hash32(
                            DOM_SEAM_KEY,
                            &[&self.sid, &(v as u64).to_le_bytes(), &(p as u64).to_le_bytes(), &avp.to_bytes(), &self.k_seed[v][p]],
                        );
                        let culprit = if kchk == self.com_key[v][p] { p } else { v };
                        return Err(CoStapledError::IdentifiableAbort { culprit, stage });
                    }
                }
            }
        }
        let mut out = vec![Ext5::ZERO; len];
        for sh in &sent_sh {
            for (d, &s) in out.iter_mut().zip(sh) {
                *d += s;
            }
        }
        Ok(out)
    }
}

impl SeamAuthBatch {
    fn add(&self, rhs: &Self) -> Self {
        let (n, len) = (self.n, self.len);
        let mut shares = vec![vec![Ext5::ZERO; len]; n];
        let mut macs = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        let mut keys = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        for i in 0..n {
            for k in 0..len {
                shares[i][k] = self.shares[i][k] + rhs.shares[i][k];
            }
            for j in 0..n {
                if i == j {
                    continue;
                }
                for k in 0..len {
                    macs[i][j][k] = self.macs[i][j][k] + rhs.macs[i][j][k];
                    keys[i][j][k] = self.keys[i][j][k] + rhs.keys[i][j][k];
                }
            }
        }
        Self { n, len, shares, macs, keys }
    }

    fn sub(&self, rhs: &Self) -> Self {
        let (n, len) = (self.n, self.len);
        let mut shares = vec![vec![Ext5::ZERO; len]; n];
        let mut macs = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        let mut keys = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        for i in 0..n {
            for k in 0..len {
                shares[i][k] = self.shares[i][k] - rhs.shares[i][k];
            }
            for j in 0..n {
                if i == j {
                    continue;
                }
                for k in 0..len {
                    macs[i][j][k] = self.macs[i][j][k] - rhs.macs[i][j][k];
                    keys[i][j][k] = self.keys[i][j][k] - rhs.keys[i][j][k];
                }
            }
        }
        Self { n, len, shares, macs, keys }
    }

    fn scale_scalar(&self, c: Ext5) -> Self {
        let (n, len) = (self.n, self.len);
        let mut shares = vec![vec![Ext5::ZERO; len]; n];
        let mut macs = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        let mut keys = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        for i in 0..n {
            for k in 0..len {
                shares[i][k] = self.shares[i][k] * c;
            }
            for j in 0..n {
                if i == j {
                    continue;
                }
                for k in 0..len {
                    macs[i][j][k] = self.macs[i][j][k] * c;
                    keys[i][j][k] = self.keys[i][j][k] * c;
                }
            }
        }
        Self { n, len, shares, macs, keys }
    }

    fn scale_pw(&self, coeffs: &[Ext5]) -> Self {
        let (n, len) = (self.n, self.len);
        let mut shares = vec![vec![Ext5::ZERO; len]; n];
        let mut macs = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        let mut keys = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        for i in 0..n {
            for k in 0..len {
                shares[i][k] = self.shares[i][k] * coeffs[k];
            }
            for j in 0..n {
                if i == j {
                    continue;
                }
                for k in 0..len {
                    macs[i][j][k] = self.macs[i][j][k] * coeffs[k];
                    keys[i][j][k] = self.keys[i][j][k] * coeffs[k];
                }
            }
        }
        Self { n, len, shares, macs, keys }
    }

    fn add_public(&self, pub_vals: &[Ext5], alpha: &[Vec<Ext5>]) -> Self {
        let mut out = self.clone();
        for (k, &c) in pub_vals.iter().enumerate() {
            out.shares[0][k] += c;
            for v in 1..self.n {
                out.keys[v][0][k] -= alpha[v][0] * c;
            }
        }
        out
    }

    fn concat(&self, rhs: &Self) -> Self {
        let n = self.n;
        let len = self.len + rhs.len;
        let mut shares = Vec::with_capacity(n);
        let mut macs = vec![vec![Vec::new(); n]; n];
        let mut keys = vec![vec![Vec::new(); n]; n];
        for i in 0..n {
            let mut s = Vec::with_capacity(len);
            s.extend_from_slice(&self.shares[i]);
            s.extend_from_slice(&rhs.shares[i]);
            shares.push(s);
            for j in 0..n {
                if i == j {
                    continue;
                }
                let mut m = Vec::with_capacity(len);
                m.extend_from_slice(&self.macs[i][j]);
                m.extend_from_slice(&rhs.macs[i][j]);
                macs[i][j] = m;
                let mut k = Vec::with_capacity(len);
                k.extend_from_slice(&self.keys[i][j]);
                k.extend_from_slice(&rhs.keys[i][j]);
                keys[i][j] = k;
            }
        }
        Self { n, len, shares, macs, keys }
    }

    fn dot_public(&self, weights: &[Ext5]) -> Self {
        let n = self.n;
        let mut shares = vec![vec![Ext5::ZERO; 1]; n];
        let mut macs = vec![vec![vec![Ext5::ZERO; 1]; n]; n];
        let mut keys = vec![vec![vec![Ext5::ZERO; 1]; n]; n];
        for i in 0..n {
            shares[i][0] = self.shares[i].iter().zip(weights).map(|(&s, &w)| s * w).sum();
            for j in 0..n {
                if i == j {
                    continue;
                }
                macs[i][j][0] = self.macs[i][j].iter().zip(weights).map(|(&m, &w)| m * w).sum();
                keys[i][j][0] = self.keys[i][j].iter().zip(weights).map(|(&k, &w)| k * w).sum();
            }
        }
        Self { n, len: 1, shares, macs, keys }
    }
}

impl SeamBdoz {
    fn beaver_mul(
        &mut self,
        x: &SeamAuthBatch,
        y: &SeamAuthBatch,
        rng: &mut XofRng,
        tamper_seat: Option<usize>,
        stage: &'static str,
    ) -> Result<SeamAuthBatch, CoStapledError> {
        let (n, len) = (self.n, x.len);
        let mut a_sh = vec![vec![Ext5::ZERO; len]; n];
        let mut b_sh = vec![vec![Ext5::ZERO; len]; n];
        let mut c_sh = vec![vec![Ext5::ZERO; len]; n];
        for k in 0..len {
            let (mut asum, mut bsum) = (Ext5::ZERO, Ext5::ZERO);
            for i in 0..n {
                let ai = Ext5([(); 5].map(|_| rng.fp()));
                let bi = Ext5([(); 5].map(|_| rng.fp()));
                a_sh[i][k] = ai;
                b_sh[i][k] = bi;
                asum += ai;
                bsum += bi;
            }
            let cv = asum * bsum;
            let mut cacc = Ext5::ZERO;
            for i in 1..n {
                let ci = Ext5([(); 5].map(|_| rng.fp()));
                c_sh[i][k] = ci;
                cacc += ci;
            }
            c_sh[0][k] = cv - cacc;
        }
        let (a, b, c) = (self.auth(a_sh), self.auth(b_sh), self.auth(c_sh));
        let opened = self.open(&x.sub(&a).concat(&y.sub(&b)), rng, tamper_seat, stage)?;
        let (eps, del) = opened.split_at(len);
        let prod_pub: Vec<Ext5> = eps.iter().zip(del).map(|(&e, &d)| e * d).collect();
        Ok(c.add(&a.scale_pw(del)).add(&b.scale_pw(eps)).add_public(&prod_pub, &self.alpha))
    }

    fn assert_zero_batch(
        &mut self,
        residuals: &SeamAuthBatch,
        rng: &mut XofRng,
        stage: &'static str,
    ) -> Result<(), CoStapledError> {
        let rhos: Vec<Ext5> = (0..residuals.len).map(|_| Ext5([(); 5].map(|_| rng.fp()))).collect();
        let r_agg = residuals.dot_public(&rhos);
        let lam = loop {
            let e = Ext5([(); 5].map(|_| rng.fp()));
            if e != Ext5::ZERO {
                break e;
            }
        };
        let mut l_sh = vec![vec![Ext5::ZERO; 1]; self.n];
        let mut acc = Ext5::ZERO;
        for s in l_sh.iter_mut().skip(1) {
            let v = Ext5([(); 5].map(|_| rng.fp()));
            s[0] = v;
            acc += v;
        }
        l_sh[0][0] = lam - acc;
        let lam_auth = self.auth(l_sh);
        let chk_auth = self.beaver_mul(&lam_auth, &r_agg, rng, None, stage)?;
        let chk = self.open(&chk_auth, rng, None, stage)?[0];
        if chk != Ext5::ZERO {
            return Err(CoStapledError::InvalidWitness);
        }
        Ok(())
    }
}

/// Oblivious 30-bit ripple-borrow ternary sign extraction (`2 * msb(u_k + 2^29) - 1 in {-1, +1}`)
/// on secret-shared projections `u_auth` (`|u_k| < 2^29`), paired with `N`-party `{-1, +1}` Beaver
/// multiplication of per-seat client-only pad signs. Zero cleartext activations or signs open!
fn mpc_extract_ternary_signs_and_client_pads(
    bdoz: &mut SeamBdoz,
    u_auth: &SeamAuthBatch,
    seat_pad_views: &[CustodianClientPadView],
    pad_count: usize,
    rng: &mut XofRng,
    sign_tamper_seat: Option<usize>,
) -> Result<SeamAuthBatch, CoStapledError> {
    const BITS: usize = 30;
    let n = bdoz.n;
    let m_act = u_auth.len;

    // 1. Sample authenticated secret random bits `[r_{k, j}]` (`j in 0..30`) + 28-bit carry pad `[r_hi]`.
    let mut bit_batches: Vec<SeamAuthBatch> = Vec::with_capacity(BITS);
    for _ in 0..BITS {
        let mut b_sh = vec![vec![Ext5::ZERO; m_act]; n];
        for k in 0..m_act {
            let bit = (rng.next_u64() & 1) as u64;
            let mut acc = Ext5::ZERO;
            for i in 1..n {
                let v = Ext5::from_base(rng.fp());
                b_sh[i][k] = v;
                acc += v;
            }
            b_sh[0][k] = Ext5::from_u64(bit) - acc;
        }
        bit_batches.push(bdoz.auth(b_sh));
    }
    // Verify booleanity `r_{k, j}^2 - r_{k, j} == 0` before opening masked `c_open`!
    let mut all_bits = bit_batches[0].clone();
    for b in bit_batches.iter().skip(1) {
        all_bits = all_bits.concat(b);
    }
    let all_sq = bdoz.beaver_mul(&all_bits, &all_bits, rng, sign_tamper_seat, "ternary_sign_ripple_borrow")?;
    bdoz.assert_zero_batch(&all_sq.sub(&all_bits), rng, "ternary_sign_bit_booleanity")?;

    let mut r_lo = bit_batches[0].clone();
    for (j, b) in bit_batches.iter().enumerate().skip(1) {
        r_lo = r_lo.add(&b.scale_scalar(Ext5::from_u64(1u64 << j)));
    }
    let mut hi_sh = vec![vec![Ext5::ZERO; m_act]; n];
    for k in 0..m_act {
        let r_hi = rng.next_u64() & ((1u64 << 28) - 1);
        let mut acc = Ext5::ZERO;
        for i in 1..n {
            let v = Ext5::from_base(rng.fp());
            hi_sh[i][k] = v;
            acc += v;
        }
        hi_sh[0][k] = Ext5::from_u64(r_hi << BITS) - acc;
    }
    let r_hi_auth = bdoz.auth(hi_sh);
    let shift_pub = vec![Ext5::from_u64(1u64 << (BITS - 1)); m_act];
    let z_shifted = u_auth.add_public(&shift_pub, &bdoz.alpha);
    let c_opened = bdoz.open(
        &z_shifted.add(&r_lo).add(&r_hi_auth),
        rng,
        sign_tamper_seat,
        "ternary_sign_ripple_borrow",
    )?;
    let c_lo: Vec<u64> = c_opened
        .iter()
        .map(|e| e.as_base().map(|f| f.value() & ((1u64 << BITS) - 1)).unwrap_or(0))
        .collect();

    // 2. 30-stage vectorized ripple-borrow MSB extraction (`z = (c_lo - R_lo) mod 2^30`).
    let mut borrow = bdoz.auth(vec![vec![Ext5::ZERO; m_act]; n]);
    for (j, rb) in bit_batches.iter().enumerate().take(BITS - 1) {
        let prod = bdoz.beaver_mul(rb, &borrow, rng, None, "ternary_sign_ripple_borrow")?;
        let mut w_add = vec![Ext5::ZERO; m_act];
        let mut w_prod = vec![Ext5::ZERO; m_act];
        for k in 0..m_act {
            if ((c_lo[k] >> j) & 1) == 0 {
                w_add[k] = Ext5::ONE;
                w_prod[k] = Ext5::ZERO - Ext5::ONE;
            } else {
                w_add[k] = Ext5::ZERO;
                w_prod[k] = Ext5::ONE;
            }
        }
        borrow = rb.add(&borrow).scale_pw(&w_add).add(&prod.scale_pw(&w_prod));
    }
    let rb29 = &bit_batches[BITS - 1];
    let prod29 = bdoz.beaver_mul(rb29, &borrow, rng, None, "ternary_sign_ripple_borrow")?;
    let two = Ext5::from_u64(2);
    let xor_rb_b = rb29.add(&borrow).sub(&prod29.scale_scalar(two));
    let mut sign_flip = vec![Ext5::ONE; m_act];
    let mut add_one = vec![Ext5::ZERO; m_act];
    for k in 0..m_act {
        if ((c_lo[k] >> (BITS - 1)) & 1) == 1 {
            sign_flip[k] = Ext5::ZERO - Ext5::ONE;
            add_one[k] = Ext5::ONE;
        }
    }
    let msb = xor_rb_b.scale_pw(&sign_flip).add_public(&add_one, &bdoz.alpha);
    let neg_ones = vec![Ext5::ZERO - Ext5::ONE; m_act];
    let act_trits = msb.scale_scalar(two).add_public(&neg_ones, &bdoz.alpha);

    // 3. `N`-party `{-1, +1}` Beaver product of per-seat client-only pad signs (`1` full bit/wire).
    let seat_pad_batches: Vec<SeamAuthBatch> = (0..n)
        .map(|seat_i| {
            let signs = expand_seat_sign_bits(&seat_pad_views[seat_i].pad_wire_seed, pad_count);
            let mut sh = vec![vec![Ext5::ZERO; pad_count]; n];
            for (k, &sv) in signs.iter().enumerate() {
                sh[seat_i][k] = Ext5::from_base(fp_from_signed(sv));
            }
            bdoz.auth(sh)
        })
        .collect();
    let mut pad_trits = seat_pad_batches[0].clone();
    for sb in seat_pad_batches.iter().skip(1) {
        pad_trits = bdoz.beaver_mul(&pad_trits, sb, rng, None, "client_pad_trit_mul")?;
    }
    Ok(act_trits.concat(&pad_trits))
}

/// Zero-cleartext `F_p61 -> Z` 40-bit-smudged integer share lift producing `CoOuterLabWitnessShare`s
/// with exact sum over `Z` (`0` mod-`p61` wraparound) and BDOZ consistency verification.
fn lift_authenticated_shares_to_smudged_z(
    bdoz: &mut SeamBdoz,
    w_auth: &SeamAuthBatch,
    threshold_t: usize,
    rng: &mut XofRng,
    lift_tamper_seat: Option<usize>,
) -> Result<Vec<CoOuterLabWitnessShare>, CoStapledError> {
    let n = bdoz.n;
    let m = w_auth.len;
    let smudge_bound = if n <= 8 {
        CO_OUTERLAB_SMUDGE_BOUND as u64
    } else {
        ((CO_OUTERLAB_SHARE_MAX - CO_OUTERLAB_MAX_WITNESS_ABS as i64) / ((n - 1) as i64)) as u64
    };

    let mut z_vals = vec![vec![0i64; m]; n];
    let mut eta_shares = vec![vec![Ext5::ZERO; m]; n];
    for seat in 1..n {
        for k in 0..m {
            let eta = uniform_i64_sym(rng, smudge_bound);
            z_vals[seat][k] = -eta;
            eta_shares[seat][k] = Ext5::from_base(fp_from_signed(eta));
        }
    }
    let eta_auth = bdoz.auth(eta_shares);
    let masked_to_s0 = bdoz.open(
        &w_auth.add(&eta_auth),
        rng,
        lift_tamper_seat,
        "mod_to_z_smudged_lift",
    )?;
    for k in 0..m {
        let fp = masked_to_s0[k].as_base().ok_or(CoStapledError::InvalidWitness)?;
        z_vals[0][k] = centered_fp(fp);
    }

    // Verify BDOZ consistency `[w_auth] - sum_i [z_vals_i] == 0` before entering `co_outerlab71`.
    let z_fp_shares: Vec<Vec<Ext5>> = (0..n)
        .map(|i| z_vals[i].iter().map(|&v| Ext5::from_base(fp_from_signed(v))).collect())
        .collect();
    let z_auth = bdoz.auth(z_fp_shares);
    bdoz.assert_zero_batch(&w_auth.sub(&z_auth), rng, "mod_to_z_consistency")?;

    Ok(z_vals
        .into_iter()
        .enumerate()
        .map(|(seat, values)| CoOuterLabWitnessShare { seat, threshold_t, num_seats: n, values })
        .collect())
}

// -------------------------------------------------------------------------------------------------
// Shared Zero-Cleartext Weld Core (3PC `(1, 3)` / `(2, 3)` & 2-Seat `(1, 2)`)
// -------------------------------------------------------------------------------------------------

struct UnopenedSeatInput {
    hidden_zm: Vec<(u64, u64)>,
    hidden_mac_p: Vec<(u64, u64)>,
    logits_zm: Vec<(u64, u64)>,
    delta_p_share: (u64, u64),
    pad_view: CustodianClientPadView,
}

#[allow(clippy::too_many_arguments)]
fn prove_stapled_from_unopened_seats(
    model_weights_digest: [u8; 32],
    prompt_commitment: [u8; 32],
    public_projection_matrix_seed: [u8; 32],
    witness_mode: CoStapledWitnessMode,
    threshold_t: usize,
    mut seats: Vec<UnopenedSeatInput>,
    metrics: AlgebraicMpcMetrics,
    fault: Option<CoStapledFault>,
    rng: &mut XofRng,
    telemetry: &mut CoStapledTelemetry,
) -> Result<CoStapledBundle, CoStapledError> {
    let n = seats.len();
    if threshold_t == 0 || threshold_t >= n || !(2..=CO_OUTERLAB_MAX_SEATS).contains(&n) {
        return Err(CoStapledError::Shape("invalid (t, N) threshold"));
    }
    let dim = seats[0].hidden_zm.len();
    let vocab = seats[0].logits_zm.len();

    // Record each seat's MPC-transcript-bound share commitment before handoff so post-MPC
    // seam tampering pinpoints the deviating custodian with `0` sumcheck rounds opened.
    let pre_handoff_coms: Vec<[u8; 32]> = (0..n)
        .map(|i| {
            let mut b = Vec::with_capacity(dim * 16 + 16);
            b.extend_from_slice(&(i as u64).to_le_bytes());
            for &(vp, vq) in &seats[i].hidden_zm {
                b.extend_from_slice(&vp.to_le_bytes());
                b.extend_from_slice(&vq.to_le_bytes());
            }
            hash32(DOM_SEAM_KEY, &[&b])
        })
        .collect();

    if let Some(CoStapledFault::TamperHandoffHiddenShare { seat }) = fault {
        if seat < n && dim > 0 {
            seats[seat].hidden_zm[0].0 = fp61_add(seats[seat].hidden_zm[0].0, 1);
        }
    }

    // Verify handoff share commitments + `Ext2(p61)` MPC MAC equation inside `SeamBdoz` (`0` openings of `hidden`!).
    for (i, seat_in) in seats.iter().enumerate() {
        let mut b = Vec::with_capacity(dim * 16 + 16);
        b.extend_from_slice(&(i as u64).to_le_bytes());
        for &(vp, vq) in &seat_in.hidden_zm {
            b.extend_from_slice(&vp.to_le_bytes());
            b.extend_from_slice(&vq.to_le_bytes());
        }
        if hash32(DOM_SEAM_KEY, &[&b]) != pre_handoff_coms[i] {
            return Err(CoStapledError::IdentifiableAbort {
                culprit: i,
                stage: "handoff_share_binding",
            });
        }
    }

    let mut bdoz = SeamBdoz::setup(n, rng);
    let dp_sh: Vec<Vec<Ext5>> = (0..n)
        .map(|i| {
            let mut v = vec![Ext5::from_base(Fp::new(seats[i].delta_p_share.0)); dim];
            v.extend(std::iter::repeat_n(Ext5::from_base(Fp::new(seats[i].delta_p_share.1)), dim));
            v
        })
        .collect();
    let vp_sh: Vec<Vec<Ext5>> = (0..n)
        .map(|i| seats[i].hidden_zm.iter().map(|&(vp, _)| Ext5::from_base(Fp::new(vp))).collect())
        .collect();
    let mp_sh: Vec<Vec<Ext5>> = (0..n)
        .map(|i| {
            let mut v: Vec<Ext5> =
                seats[i].hidden_mac_p.iter().map(|&(m0, _)| Ext5::from_base(Fp::new(m0))).collect();
            v.extend(seats[i].hidden_mac_p.iter().map(|&(_, m1)| Ext5::from_base(Fp::new(m1))));
            v
        })
        .collect();
    let vp_auth = bdoz.auth(vp_sh);
    let vp2_auth = vp_auth.concat(&vp_auth);
    let dp_auth = bdoz.auth(dp_sh);
    let mp_auth = bdoz.auth(mp_sh);
    let expected_mp = bdoz.beaver_mul(&dp_auth, &vp2_auth, rng, None, "handoff_mac_verify")?;
    bdoz.assert_zero_batch(&mp_auth.sub(&expected_mp), rng, "handoff_mac_verify")?;
    telemetry.seam_mac_verified = true;

    // Build client-encrypted `(masked_hidden_zm, masked_logits_zm)` by masking each seat's share
    // locally with its client-only `output_stream_seed` (`0` cleartext output seen by custodians!).
    let mut masked_hidden_zm = vec![(0u64, 0u64); dim];
    let mut masked_logits_zm = vec![(0u64, 0u64); vocab];
    for s_in in &seats {
        let (mh, ml) = expand_seat_output_masks(&s_in.pad_view.output_stream_seed, dim, vocab);
        for c in 0..dim {
            masked_hidden_zm[c] = ZmExt2::add(masked_hidden_zm[c], ZmExt2::add(s_in.hidden_zm[c], mh[c]));
        }
        for c in 0..vocab {
            masked_logits_zm[c] = ZmExt2::add(masked_logits_zm[c], ZmExt2::add(s_in.logits_zm[c], ml[c]));
        }
    }
    let encrypted_output = ClientEncryptedInferencePayload { masked_hidden_zm, masked_logits_zm };
    let client_ciphertext_digest = compute_client_ciphertext_digest(&encrypted_output);

    // Local `0`-wire-byte public ternary projection `u = P_pub * [h_final]` on `F_p61` shares.
    let m_act = witness_mode.activation_wires();
    let m_pad = witness_mode.client_pad_wires();
    let proj_mat = expand_public_ternary_projection(&public_projection_matrix_seed, m_act, dim);
    let u_sh: Vec<Vec<Ext5>> = (0..n)
        .map(|i| {
            (0..m_act)
                .map(|r| {
                    let row = &proj_mat[r * dim..(r + 1) * dim];
                    let mut acc = 0u64;
                    for (c, &trit) in row.iter().enumerate() {
                        let hv = seats[i].hidden_zm[c].0;
                        if trit == 1 {
                            acc = fp61_add(acc, hv);
                        } else if trit == -1 {
                            acc = fp61_sub(acc, hv);
                        }
                    }
                    Ext5::from_base(Fp::new(acc))
                })
                .collect()
        })
        .collect();
    let u_auth = bdoz.auth(u_sh);

    let pad_views: Vec<CustodianClientPadView> = seats.iter().map(|s| s.pad_view).collect();
    let sign_tamper = match fault {
        Some(CoStapledFault::TamperTernarySignBit { seat }) => Some(seat),
        _ => None,
    };
    let w_auth = match witness_mode {
        CoStapledWitnessMode::BoundedQuantizedProjection => {
            let pad_sh: Vec<Vec<Ext5>> = (0..n)
                .map(|i| {
                    expand_seat_bounded_pads(&pad_views[i].pad_wire_seed, m_pad, n)
                        .into_iter()
                        .map(|v| Ext5::from_base(fp_from_signed(v)))
                        .collect()
                })
                .collect();
            u_auth.concat(&bdoz.auth(pad_sh))
        }
        CoStapledWitnessMode::TernarySignProjection => {
            mpc_extract_ternary_signs_and_client_pads(&mut bdoz, &u_auth, &pad_views, m_pad, rng, sign_tamper)?
        }
    };

    // Open ONLY the `4` LHL-blinded client output claims `c_out[q] = <P_q, w_act> + <B_q, m_client>`.
    let claim_weight_vecs = expand_stapled_claim_weights(&public_projection_matrix_seed, witness_mode);
    let mut claim_batch_opt: Option<SeamAuthBatch> = None;
    for wv in &claim_weight_vecs {
        let d = w_auth.dot_public(wv);
        claim_batch_opt = Some(match claim_batch_opt {
            None => d,
            Some(prev) => prev.concat(&d),
        });
    }
    let claim_tamper = match fault {
        Some(CoStapledFault::TamperClientClaimOpen { seat }) => Some(seat),
        _ => None,
    };
    let claim_targets = bdoz.open(&claim_batch_opt.unwrap(), rng, claim_tamper, "client_claim_open")?;
    let encrypted_client_output_commitment =
        compute_encrypted_output_commitment(&claim_targets, &client_ciphertext_digest);

    // Lift `w_auth` to 40-bit-smudged integer `CoOuterLabWitnessShare`s (`0` cleartext openings!).
    let lift_tamper = match fault {
        Some(CoStapledFault::TamperModToZLift { seat }) => Some(seat),
        _ => None,
    };
    let z_shares =
        lift_authenticated_shares_to_smudged_z(&mut bdoz, &w_auth, threshold_t, rng, lift_tamper)?;

    let crs_seed = derive_stapled_crs_seed(
        witness_mode,
        threshold_t,
        n,
        &model_weights_digest,
        &prompt_commitment,
        &public_projection_matrix_seed,
        &encrypted_client_output_commitment,
    );
    let params = CoOuterLabParams::setup_standard128(witness_mode.num_vars(), n, crs_seed)
        .ok_or(CoStapledError::Shape("failed to build Standard128 CoOuterLabParams"))?;
    let linear_claims: Vec<CoOuterLabLinearClaim> = claim_weight_vecs
        .into_iter()
        .zip(&claim_targets)
        .map(|(weights, &target)| CoOuterLabLinearClaim { weights, target })
        .collect();
    let stmt = CoOuterLabStatement { relation: witness_mode.relation(), linear_claims };
    let co_fault = match fault {
        Some(CoStapledFault::CoOuterLab(cf)) => Some(cf),
        _ => None,
    };

    let co_outerlab_receipt =
        prove_co_outerlab71_audited(&params, &stmt, &z_shares, rng, co_fault, &mut telemetry.co_outerlab)
            .map_err(|e| match e {
                CoOuterLabError::IdentifiableAbort { culprit } => {
                    CoStapledError::IdentifiableAbort { culprit, stage: "co_outerlab71" }
                }
                CoOuterLabError::InvalidWitness => CoStapledError::InvalidWitness,
                other => CoStapledError::CoOuterLab(other),
            })?;

    let receipt = ConfidentialStapledReceipt {
        witness_mode,
        threshold_t,
        num_seats: n,
        model_weights_digest,
        prompt_commitment,
        public_projection_matrix_seed,
        encrypted_client_output_commitment,
        client_ciphertext_digest,
        claim_targets,
        co_outerlab_receipt,
    };
    if receipt.wire_bytes() >= CO_STAPLED_MAX_RECEIPT_BYTES {
        return Err(CoStapledError::Shape("ConfidentialStapledReceipt exceeded 64 KiB budget"));
    }
    telemetry.evaluators_opened_cleartext_output = false;
    telemetry.custodians_saw_cleartext_activations = false;

    Ok(CoStapledBundle {
        receipt,
        encrypted_output,
        mpc_metrics: metrics,
        telemetry: *telemetry,
    })
}

/// Run confidential 3PC `Algebraic3` (`(1, 3)` or `(2, 3)`) welded directly to `Standard128`
/// `coOuterLab71` using fresh OS `/dev/urandom` CSPRNG entropy.
pub fn run_algebraic3_3pc_co_stapled(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    threshold_t: usize,
    witness_mode: CoStapledWitnessMode,
    public_projection_matrix_seed: [u8; 32],
    client_pad_views: [CustodianClientPadView; 3],
) -> Result<CoStapledBundle, CoStapledError> {
    let mut rng = co_outerlab_os_rng().map_err(|_| CoStapledError::Entropy)?;
    let mut tel = CoStapledTelemetry::default();
    let unopened = run_algebraic3_3pc_rss_unopened(
        Arc::clone(&compiled),
        token_ids,
        include_output_norm,
        AlgebraicTamper::None,
    )
    .map_err(map_3pc_err)?;
    finish_3pc_co_stapled(&compiled, unopened, threshold_t, witness_mode, public_projection_matrix_seed, client_pad_views, None, &mut rng, &mut tel)
}

/// Audited / deterministic-seed variant of [`run_algebraic3_3pc_co_stapled`].
#[allow(clippy::too_many_arguments)]
pub fn run_algebraic3_3pc_co_stapled_audited(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    threshold_t: usize,
    witness_mode: CoStapledWitnessMode,
    public_projection_matrix_seed: [u8; 32],
    client_pad_views: [CustodianClientPadView; 3],
    mpc_seed: [u8; 32],
    fault: Option<CoStapledFault>,
    rng: &mut XofRng,
    telemetry: &mut CoStapledTelemetry,
) -> Result<CoStapledBundle, CoStapledError> {
    *telemetry = CoStapledTelemetry::default();
    let mpc_tamper = match fault {
        Some(CoStapledFault::MpcPass(t)) => t,
        _ => AlgebraicTamper::None,
    };
    let unopened = run_algebraic3_3pc_rss_unopened_with_fixed_seed_for_testing(
        Arc::clone(&compiled),
        token_ids,
        include_output_norm,
        mpc_tamper,
        mpc_seed,
    )
    .map_err(map_3pc_err)?;
    finish_3pc_co_stapled(&compiled, unopened, threshold_t, witness_mode, public_projection_matrix_seed, client_pad_views, fault, rng, telemetry)
}

fn map_3pc_err(e: MpcError) -> CoStapledError {
    match e {
        MpcError::IdentifiableAbort { culprit, .. } => {
            CoStapledError::IdentifiableAbort { culprit, stage: "algebraic_3pc_fliop" }
        }
        MpcError::MacCheckFailed { peer, .. } => {
            CoStapledError::IdentifiableAbort { culprit: peer, stage: "algebraic_3pc_mac" }
        }
        other => CoStapledError::Mpc3pc(other),
    }
}

#[allow(clippy::too_many_arguments)]
fn finish_3pc_co_stapled(
    compiled: &CompiledAlgebraicModel,
    unopened: Unopened3pcSessionOutput,
    threshold_t: usize,
    witness_mode: CoStapledWitnessMode,
    public_projection_matrix_seed: [u8; 32],
    client_pad_views: [CustodianClientPadView; 3],
    fault: Option<CoStapledFault>,
    rng: &mut XofRng,
    telemetry: &mut CoStapledTelemetry,
) -> Result<CoStapledBundle, CoStapledError> {
    let model_weights_digest = compute_model_weights_digest(&compiled.model);
    let [s0, s1, s2] = unopened.seats;
    let seats = [s0, s1, s2]
        .into_iter()
        .enumerate()
        .map(|(i, s)| UnopenedSeatInput {
            hidden_zm: s.hidden_aw.v,
            hidden_mac_p: s.hidden_aw.m.into_iter().map(|((p0, _), (p1, _))| (p0, p1)).collect(),
            logits_zm: s.logits_aw.v,
            delta_p_share: (s.kappa_share.0 .0, s.kappa_share.1 .0),
            pad_view: client_pad_views[i],
        })
        .collect();
    prove_stapled_from_unopened_seats(
        model_weights_digest,
        unopened.prompt_commitment,
        public_projection_matrix_seed,
        witness_mode,
        threshold_t,
        seats,
        unopened.metrics,
        fault,
        rng,
        telemetry,
    )
}

/// Run confidential 2-Seat `(1, 2)` Dishonest-Majority `Algebraic3` MPC welded directly to
/// `Standard128` `coOuterLab71` using fresh OS `/dev/urandom` CSPRNG entropy.
pub fn run_algebraic3_2seat_co_stapled(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    witness_mode: CoStapledWitnessMode,
    public_projection_matrix_seed: [u8; 32],
    client_pad_views: [CustodianClientPadView; 2],
) -> Result<CoStapledBundle, CoStapledError> {
    let mut rng = co_outerlab_os_rng().map_err(|_| CoStapledError::Entropy)?;
    let mut tel = CoStapledTelemetry::default();
    let unopened = run_algebraic3_2seat_mpc_unopened(
        Arc::clone(&compiled),
        token_ids,
        include_output_norm,
        AlgebraicTamper::None,
    )
    .map_err(map_2seat_err)?;
    finish_2seat_co_stapled(&compiled, unopened, witness_mode, public_projection_matrix_seed, client_pad_views, None, &mut rng, &mut tel)
}

/// Audited / deterministic-seed variant of [`run_algebraic3_2seat_co_stapled`].
#[allow(clippy::too_many_arguments)]
pub fn run_algebraic3_2seat_co_stapled_audited(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    witness_mode: CoStapledWitnessMode,
    public_projection_matrix_seed: [u8; 32],
    client_pad_views: [CustodianClientPadView; 2],
    mpc_seed: [u8; 32],
    fault: Option<CoStapledFault>,
    rng: &mut XofRng,
    telemetry: &mut CoStapledTelemetry,
) -> Result<CoStapledBundle, CoStapledError> {
    *telemetry = CoStapledTelemetry::default();
    let mpc_tamper = match fault {
        Some(CoStapledFault::MpcPass(t)) => t,
        _ => AlgebraicTamper::None,
    };
    let unopened = run_algebraic3_2seat_mpc_unopened_with_fixed_seed_for_testing(
        Arc::clone(&compiled),
        token_ids,
        include_output_norm,
        mpc_tamper,
        mpc_seed,
    )
    .map_err(map_2seat_err)?;
    finish_2seat_co_stapled(&compiled, unopened, witness_mode, public_projection_matrix_seed, client_pad_views, fault, rng, telemetry)
}

fn map_2seat_err(e: Algebraic2SeatError) -> CoStapledError {
    match e {
        Algebraic2SeatError::SacrificeFailed { accused_peer, .. } => {
            CoStapledError::IdentifiableAbort { culprit: accused_peer, stage: "algebraic_2seat_sacrifice" }
        }
        Algebraic2SeatError::MacCheckFailed { accused_peer, .. } => {
            CoStapledError::IdentifiableAbort { culprit: accused_peer, stage: "algebraic_2seat_mac" }
        }
        Algebraic2SeatError::IdentifiableAbort { accused_peer, .. } => {
            CoStapledError::IdentifiableAbort { culprit: accused_peer, stage: "algebraic_2seat_commit" }
        }
        Algebraic2SeatError::KosCheckFailed { seat } => {
            CoStapledError::IdentifiableAbort { culprit: 1 - seat, stage: "algebraic_2seat_kos" }
        }
        other => CoStapledError::Mpc2Seat(other),
    }
}

#[allow(clippy::too_many_arguments)]
fn finish_2seat_co_stapled(
    compiled: &CompiledAlgebraicModel,
    unopened: Unopened2SeatSessionOutput,
    witness_mode: CoStapledWitnessMode,
    public_projection_matrix_seed: [u8; 32],
    client_pad_views: [CustodianClientPadView; 2],
    fault: Option<CoStapledFault>,
    rng: &mut XofRng,
    telemetry: &mut CoStapledTelemetry,
) -> Result<CoStapledBundle, CoStapledError> {
    let model_weights_digest = compute_model_weights_digest(&compiled.model);
    let [s0, s1] = unopened.seats;
    let seats = [s0, s1]
        .into_iter()
        .enumerate()
        .map(|(i, s)| UnopenedSeatInput {
            hidden_zm: s.hidden_sh.iter().map(|e| (e.vp, e.vq)).collect(),
            hidden_mac_p: s.hidden_sh.iter().map(|e| e.mp).collect(),
            logits_zm: s.logits_sh.iter().map(|e| (e.vp, e.vq)).collect(),
            delta_p_share: s.delta_p,
            pad_view: client_pad_views[i],
        })
        .collect();
    prove_stapled_from_unopened_seats(
        model_weights_digest,
        unopened.prompt_commitment,
        public_projection_matrix_seed,
        witness_mode,
        1,
        seats,
        unopened.metrics,
        fault,
        rng,
        telemetry,
    )
}

/// Standalone `0`-of-`N` public verifier for `< 64 KiB` `Standard128` [`ConfidentialStapledReceipt`].
///
/// Rejects unconditionally—even if **all `N` custodians collude**—whenever:
/// 1. `wire_bytes() >= 65_536` or `tier != SecurityTier::Standard128`,
/// 2. `model_weights_digest` or `prompt_commitment` mismatches the public statement,
/// 3. `encrypted_client_output_commitment` mismatches `(claim_targets, client_ciphertext_digest)`, or
/// 4. [`verify_co_outerlab71`] rejects under the transcript-derived `crs_seed` and `claim_weights`.
pub fn verify_confidential_stapled_receipt(
    receipt: &ConfidentialStapledReceipt,
    expected_model_weights_digest: &[u8; 32],
    expected_prompt_commitment: &[u8; 32],
) -> Result<(), CoStapledVerifyError> {
    if receipt.wire_bytes() >= CO_STAPLED_MAX_RECEIPT_BYTES {
        return Err(CoStapledVerifyError::OversizedReceipt);
    }
    if receipt.co_outerlab_receipt.tier != SecurityTier::Standard128 {
        return Err(CoStapledVerifyError::NonStandard128Tier);
    }
    if receipt.threshold_t == 0
        || receipt.threshold_t >= receipt.num_seats
        || !(2..=CO_OUTERLAB_MAX_SEATS).contains(&receipt.num_seats)
        || receipt.claim_targets.len() != CO_STAPLED_NUM_CLAIMS
    {
        return Err(CoStapledVerifyError::Shape);
    }
    if &receipt.model_weights_digest != expected_model_weights_digest {
        return Err(CoStapledVerifyError::ModelWeightsDigestMismatch);
    }
    if &receipt.prompt_commitment != expected_prompt_commitment {
        return Err(CoStapledVerifyError::PromptCommitmentMismatch);
    }
    let expected_enc_com =
        compute_encrypted_output_commitment(&receipt.claim_targets, &receipt.client_ciphertext_digest);
    if receipt.encrypted_client_output_commitment != expected_enc_com {
        return Err(CoStapledVerifyError::EncryptedOutputCommitmentMismatch);
    }
    let crs_seed = derive_stapled_crs_seed(
        receipt.witness_mode,
        receipt.threshold_t,
        receipt.num_seats,
        &receipt.model_weights_digest,
        &receipt.prompt_commitment,
        &receipt.public_projection_matrix_seed,
        &receipt.encrypted_client_output_commitment,
    );
    let params = CoOuterLabParams::setup_standard128(
        receipt.witness_mode.num_vars(),
        receipt.num_seats,
        crs_seed,
    )
    .ok_or(CoStapledVerifyError::Shape)?;
    let claim_weight_vecs =
        expand_stapled_claim_weights(&receipt.public_projection_matrix_seed, receipt.witness_mode);
    let linear_claims: Vec<CoOuterLabLinearClaim> = claim_weight_vecs
        .into_iter()
        .zip(&receipt.claim_targets)
        .map(|(weights, &target)| CoOuterLabLinearClaim { weights, target })
        .collect();
    let stmt = CoOuterLabStatement { relation: receipt.witness_mode.relation(), linear_claims };
    verify_co_outerlab71(&params, &stmt, &receipt.co_outerlab_receipt).map_err(CoStapledVerifyError::CoOuterLab)
}

/// Client-side `Verify-Before-Decrypt` opening: strictly runs [`verify_confidential_stapled_receipt`]
/// first, verifies `client_ciphertext_digest`, unmasks `hidden` & `logits` using [`ClientStapledSecret`],
/// and cross-checks that the decrypted activation projections match the ZK-proven `claim_targets`.
pub fn decrypt_verified_client_output(
    receipt: &ConfidentialStapledReceipt,
    encrypted_output: &ClientEncryptedInferencePayload,
    expected_model_weights_digest: &[u8; 32],
    expected_prompt_commitment: &[u8; 32],
    client_secret: &ClientStapledSecret,
) -> Result<ClientVerifiedInferenceOutput, CoStapledError> {
    verify_confidential_stapled_receipt(
        receipt,
        expected_model_weights_digest,
        expected_prompt_commitment,
    )?;
    if client_secret.num_seats != receipt.num_seats {
        return Err(CoStapledError::Shape("client_secret seat count mismatch"));
    }
    if compute_client_ciphertext_digest(encrypted_output) != receipt.client_ciphertext_digest {
        return Err(CoStapledError::ClientCiphertextIntegrity);
    }

    let dim = encrypted_output.masked_hidden_zm.len();
    let vocab = encrypted_output.masked_logits_zm.len();
    let mut sum_mh = vec![(0u64, 0u64); dim];
    let mut sum_ml = vec![(0u64, 0u64); vocab];
    for seed in &client_secret.output_stream_seeds {
        let (mh, ml) = expand_seat_output_masks(seed, dim, vocab);
        for c in 0..dim {
            sum_mh[c] = ZmExt2::add(sum_mh[c], mh[c]);
        }
        for c in 0..vocab {
            sum_ml[c] = ZmExt2::add(sum_ml[c], ml[c]);
        }
    }
    let pinv = p61_inv_mod_m61();
    let mut hidden_q = Vec::with_capacity(dim);
    let mut hidden = Vec::with_capacity(dim);
    for c in 0..dim {
        let raw = ZmExt2::sub(encrypted_output.masked_hidden_zm[c], sum_mh[c]);
        let qv = crt_centered(raw.0, raw.1, pinv);
        hidden_q.push(qv);
        hidden.push((qv as f64 / (1u128 << ALG_FRAC) as f64) as f32);
    }
    let mut logits = Vec::with_capacity(vocab);
    for c in 0..vocab {
        let raw = ZmExt2::sub(encrypted_output.masked_logits_zm[c], sum_ml[c]);
        let qv = crt_centered(raw.0, raw.1, pinv);
        logits.push((qv as f64 / (1u128 << (3 * ALG_FRAC)) as f64) as f32);
    }

    // Recompute the exact activation witness & client pad witness and verify exact match with `claim_targets`!
    let mode = receipt.witness_mode;
    let m_act = mode.activation_wires();
    let m_pad = mode.client_pad_wires();
    let proj_mat =
        expand_public_ternary_projection(&receipt.public_projection_matrix_seed, m_act, dim);
    let mut act_witness = Vec::with_capacity(m_act);
    for r in 0..m_act {
        let row = &proj_mat[r * dim..(r + 1) * dim];
        let mut acc: i128 = 0;
        for (c, &trit) in row.iter().enumerate() {
            acc += (trit as i128) * hidden_q[c];
        }
        let w = match mode {
            CoStapledWitnessMode::BoundedQuantizedProjection => acc as i64,
            CoStapledWitnessMode::TernarySignProjection => {
                if acc >= 0 { 1i64 } else { -1i64 }
            }
        };
        act_witness.push(w);
    }
    let pad_witness: Vec<i64> = match mode {
        CoStapledWitnessMode::BoundedQuantizedProjection => {
            let mut sum_p = vec![0i64; m_pad];
            for seed in &client_secret.pad_wire_seeds {
                for (dst, v) in sum_p.iter_mut().zip(expand_seat_bounded_pads(seed, m_pad, receipt.num_seats)) {
                    *dst += v;
                }
            }
            sum_p
        }
        CoStapledWitnessMode::TernarySignProjection => {
            let mut prod_p = vec![1i64; m_pad];
            for seed in &client_secret.pad_wire_seeds {
                for (dst, v) in prod_p.iter_mut().zip(expand_seat_sign_bits(seed, m_pad)) {
                    *dst *= v;
                }
            }
            prod_p
        }
    };

    let claim_weights = expand_stapled_claim_weights(&receipt.public_projection_matrix_seed, mode);
    let mut unmasked_claim_projections = Vec::with_capacity(CO_STAPLED_NUM_CLAIMS);
    for (q, wv) in claim_weights.iter().enumerate() {
        let mut pad_contrib = Ext5::ZERO;
        for (j, &pw) in pad_witness.iter().enumerate() {
            pad_contrib += wv[m_act + j] * Ext5::from_base(fp_from_signed(pw));
        }
        let unmasked = receipt.claim_targets[q] - pad_contrib;
        let mut expected_act = Ext5::ZERO;
        for (k, &aw) in act_witness.iter().enumerate() {
            expected_act += wv[k] * Ext5::from_base(fp_from_signed(aw));
        }
        if unmasked != expected_act {
            return Err(CoStapledError::ClientCiphertextIntegrity);
        }
        unmasked_claim_projections.push(unmasked);
    }

    Ok(ClientVerifiedInferenceOutput {
        hidden,
        logits,
        unmasked_claim_projections,
        projected_activation_witness: act_witness,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algebraic_mpc::build_synthetic_bonsai_2b_algebraic3_24l;
    use dsig_lattice_pcs::ring71::Ring71Coeff;

    fn build_compact_algebraic3_2l() -> Arc<AlgebraicBonsaiModel> {
        let mut m = build_synthetic_bonsai_2b_algebraic3_24l(128, 256, 32, 0xC057_A91E);
        // Keep 1 GDN (`ChunkedPowerRetentionP2`) + 1 full Attention (`BpMaxP4` + `TaperNorm` layer 7)
        let gdn = m.layers[0].clone();
        let mut attn = m.layers[7].clone();
        attn.layer_idx = 1;
        m.layers = vec![gdn, attn];
        m.config.num_layers = 2;
        m.mtp = None;
        Arc::new(m)
    }

    fn max_abs_diff(a: &[f32], b: &[f32]) -> f32 {
        a.iter().zip(b).map(|(&x, &y)| (x - y).abs()).fold(0.0f32, f32::max)
    }

    #[test]
    fn weld_3pc_1of3_2of3_and_2seat_1of2_under_64kib_with_zero_custodian_cleartext() {
        let model = build_compact_algebraic3_2l();
        let compiled = Arc::new(CompiledAlgebraicModel::compile(Arc::clone(&model)).unwrap());
        let expected_weights_digest = compute_model_weights_digest(&model);
        let tokens = [5u32];
        let mut clear_st = model.new_state();
        let clear_out = model.forward_tokens(&mut clear_st, &tokens).unwrap();
        let proj_seed = [0x42u8; 32];

        // 1. OS `/dev/urandom` CSPRNG default 3PC `(2, 3)` `BoundedQuantizedProjection` path:
        let sec3_os = ClientStapledSecret::fresh(3).unwrap();
        let views3_os = [sec3_os.view_for_seat(0), sec3_os.view_for_seat(1), sec3_os.view_for_seat(2)];
        let b_os = run_algebraic3_3pc_co_stapled(
            Arc::clone(&compiled),
            &tokens,
            true,
            2,
            CoStapledWitnessMode::BoundedQuantizedProjection,
            proj_seed,
            views3_os,
        )
        .expect("OS-entropy 3PC (2, 3) stapled weld must succeed");
        assert!(!b_os.telemetry.evaluators_opened_cleartext_output);
        assert!(!b_os.telemetry.custodians_saw_cleartext_activations);
        assert!(b_os.telemetry.seam_mac_verified);
        assert!(b_os.receipt.wire_bytes() < CO_STAPLED_MAX_RECEIPT_BYTES);
        let wire_os = b_os.receipt.to_bytes();
        let dec_wire = ConfidentialStapledReceipt::from_bytes(&wire_os).expect("wire decode");
        assert_eq!(dec_wire, b_os.receipt);
        verify_confidential_stapled_receipt(
            &dec_wire,
            &expected_weights_digest,
            &b_os.receipt.prompt_commitment,
        )
        .expect("standalone 0-of-N Standard128 verification");
        let client_out_os = decrypt_verified_client_output(
            &dec_wire,
            &b_os.encrypted_output,
            &expected_weights_digest,
            &b_os.receipt.prompt_commitment,
            &sec3_os,
        )
        .expect("Verify-Before-Decrypt client opening");
        assert!(max_abs_diff(&clear_out.hidden, &client_out_os.hidden) < 2e-2);
        assert!(max_abs_diff(&clear_out.logits, &client_out_os.logits) < 2e-2);

        // 2. 3PC `(1, 3)` AND `(2, 3)` in `TernarySignProjection` (`nv = 8`, 256 ternary wires < 64 KiB):
        for threshold_t in [1usize, 2] {
            let mut rng = XofRng::from_seed([0x30 + threshold_t as u8; 32]);
            let sec3 = ClientStapledSecret::with_rng(3, &mut rng).unwrap();
            let views3 = [sec3.view_for_seat(0), sec3.view_for_seat(1), sec3.view_for_seat(2)];
            let mut tel = CoStapledTelemetry::default();
            let bundle = run_algebraic3_3pc_co_stapled_audited(
                Arc::clone(&compiled),
                &tokens,
                true,
                threshold_t,
                CoStapledWitnessMode::TernarySignProjection,
                proj_seed,
                views3,
                [0x77; 32],
                None,
                &mut rng,
                &mut tel,
            )
            .unwrap();
            eprintln!(
                "ConfidentialStapledReceipt 3PC ({threshold_t}, 3) TernarySignProjection: {} B ({:.2} KiB)",
                bundle.receipt.wire_bytes(),
                bundle.receipt.wire_bytes() as f64 / 1024.0
            );
            assert!(bundle.receipt.wire_bytes() < CO_STAPLED_MAX_RECEIPT_BYTES);
            let roundtrip = ConfidentialStapledReceipt::from_bytes(&bundle.receipt.to_bytes()).unwrap();
            let verified = decrypt_verified_client_output(
                &roundtrip,
                &bundle.encrypted_output,
                &expected_weights_digest,
                &roundtrip.prompt_commitment,
                &sec3,
            )
            .unwrap();
            assert!(
                verified.projected_activation_witness.iter().all(|&w| w == -1 || w == 1),
                "MPC ripple-borrow extracted signs must lie in {{-1, +1}}"
            );
            assert!(max_abs_diff(&clear_out.hidden, &verified.hidden) < 2e-2);
        }

        // 3. 2-Seat `(1, 2)` Dishonest-Majority weld (`BoundedQuantizedProjection` & `TernarySignProjection`):
        for mode in [
            CoStapledWitnessMode::BoundedQuantizedProjection,
            CoStapledWitnessMode::TernarySignProjection,
        ] {
            let mut rng = XofRng::from_seed([0x50 + mode.tag(); 32]);
            let sec2 = ClientStapledSecret::with_rng(2, &mut rng).unwrap();
            let views2 = [sec2.view_for_seat(0), sec2.view_for_seat(1)];
            let mut tel = CoStapledTelemetry::default();
            let b2 = run_algebraic3_2seat_co_stapled_audited(
                Arc::clone(&compiled),
                &tokens,
                true,
                mode,
                proj_seed,
                views2,
                [0x88; 32],
                None,
                &mut rng,
                &mut tel,
            )
            .unwrap();
            eprintln!(
                "ConfidentialStapledReceipt 2-Seat (1, 2) {mode:?}: {} B ({:.2} KiB)",
                b2.receipt.wire_bytes(),
                b2.receipt.wire_bytes() as f64 / 1024.0
            );
            assert!(b2.receipt.wire_bytes() < CO_STAPLED_MAX_RECEIPT_BYTES);
            let verified2 = decrypt_verified_client_output(
                &b2.receipt,
                &b2.encrypted_output,
                &expected_weights_digest,
                &b2.receipt.prompt_commitment,
                &sec2,
            )
            .unwrap();
            assert!(max_abs_diff(&clear_out.hidden, &verified2.hidden) < 2e-2);
            assert!(max_abs_diff(&clear_out.logits, &verified2.logits) < 2e-2);
        }
    }

    #[test]
    fn zero_of_n_public_soundness_rejects_full_custodian_collusion_and_binding_mutations() {
        let model = build_compact_algebraic3_2l();
        let compiled = Arc::new(CompiledAlgebraicModel::compile(Arc::clone(&model)).unwrap());
        let weights_digest = compute_model_weights_digest(&model);
        let mut rng = XofRng::from_seed([0x99; 32]);
        let sec = ClientStapledSecret::with_rng(3, &mut rng).unwrap();
        let views = [sec.view_for_seat(0), sec.view_for_seat(1), sec.view_for_seat(2)];
        let mut tel = CoStapledTelemetry::default();
        let bundle = run_algebraic3_3pc_co_stapled_audited(
            compiled,
            &[3u32],
            true,
            2,
            CoStapledWitnessMode::TernarySignProjection,
            [0xAB; 32],
            views,
            [0xCD; 32],
            None,
            &mut rng,
            &mut tel,
        )
        .unwrap();
        let rec = &bundle.receipt;
        let prompt_com = rec.prompt_commitment;

        // 1. Mutating any of the 4 bound commitments or tier MUST fail standalone verification:
        let mut bad_tier = rec.clone();
        bad_tier.co_outerlab_receipt.tier = SecurityTier::Everyday80;
        assert_eq!(
            verify_confidential_stapled_receipt(&bad_tier, &weights_digest, &prompt_com),
            Err(CoStapledVerifyError::NonStandard128Tier)
        );

        let mut wrong_weights = weights_digest;
        wrong_weights[0] ^= 1;
        assert_eq!(
            verify_confidential_stapled_receipt(rec, &wrong_weights, &prompt_com),
            Err(CoStapledVerifyError::ModelWeightsDigestMismatch)
        );

        let mut wrong_prompt = prompt_com;
        wrong_prompt[0] ^= 1;
        assert_eq!(
            verify_confidential_stapled_receipt(rec, &weights_digest, &wrong_prompt),
            Err(CoStapledVerifyError::PromptCommitmentMismatch)
        );

        let mut bad_proj_seed = rec.clone();
        bad_proj_seed.public_projection_matrix_seed[0] ^= 1;
        assert!(verify_confidential_stapled_receipt(&bad_proj_seed, &weights_digest, &prompt_com).is_err());

        // 2. Full `3-of-3` custodian collusion attempting to substitute garbage `claim_targets`
        //    AND recompute `encrypted_client_output_commitment`: rejected because `crs_seed` + `co_outerlab71` fail!
        let mut colluded_claim = rec.clone();
        colluded_claim.claim_targets[0] += Ext5::ONE;
        assert_eq!(
            verify_confidential_stapled_receipt(&colluded_claim, &weights_digest, &prompt_com),
            Err(CoStapledVerifyError::EncryptedOutputCommitmentMismatch)
        );
        colluded_claim.encrypted_client_output_commitment = compute_encrypted_output_commitment(
            &colluded_claim.claim_targets,
            &colluded_claim.client_ciphertext_digest,
        );
        assert!(
            matches!(
                verify_confidential_stapled_receipt(&colluded_claim, &weights_digest, &prompt_com),
                Err(CoStapledVerifyError::CoOuterLab(_))
            ),
            "3-of-3 colluding custodians recomputing output commitment must fail verify_co_outerlab71"
        );

        // 3. Full `3-of-3` custodian collusion mutating Tier-0 commitment `u_x` or masked eval `omega_hat`:
        let mut bad_ux = rec.clone();
        bad_ux.co_outerlab_receipt.u_x[0] = bad_ux.co_outerlab_receipt.u_x[0].add(&Ring71Coeff::one());
        assert!(verify_confidential_stapled_receipt(&bad_ux, &weights_digest, &prompt_com).is_err());

        let mut bad_om = rec.clone();
        bad_om.co_outerlab_receipt.omega_hat[0] += Ext5::ONE;
        assert!(verify_confidential_stapled_receipt(&bad_om, &weights_digest, &prompt_com).is_err());

        // 4. Full `3-of-3` custodian collusion attempting to prove an out-of-range ternary witness (`w[0] = 2`):
        //    even if custodians collude on shares, `prove_co_outerlab71` rejects in Phase 0 with `0` openings!
        let crs_seed = derive_stapled_crs_seed(
            rec.witness_mode,
            2,
            3,
            &weights_digest,
            &prompt_com,
            &rec.public_projection_matrix_seed,
            &rec.encrypted_client_output_commitment,
        );
        let params = CoOuterLabParams::setup_standard128(8, 3, crs_seed).unwrap();
        let mut illegal_w = vec![1i64; 256];
        illegal_w[0] = 2; // out of {-1, 0, +1}!
        let colluded_shares = vec![
            CoOuterLabWitnessShare { seat: 0, threshold_t: 2, num_seats: 3, values: illegal_w },
            CoOuterLabWitnessShare { seat: 1, threshold_t: 2, num_seats: 3, values: vec![0; 256] },
            CoOuterLabWitnessShare { seat: 2, threshold_t: 2, num_seats: 3, values: vec![0; 256] },
        ];
        let mut c_tel = CoOuterLabTelemetry::default();
        let stmt = CoOuterLabStatement { relation: CoOuterLabRelation::TernaryActivation, linear_claims: Vec::new() };
        assert_eq!(
            prove_co_outerlab71_audited(&params, &stmt, &colluded_shares, &mut rng, None, &mut c_tel),
            Err(CoOuterLabError::InvalidWitness)
        );
        assert_eq!(c_tel.commitments_opened, 0);
        assert_eq!(c_tel.sumcheck_rounds_opened, 0);
    }

    #[test]
    fn active_tampering_pinpoints_culprit_with_zero_leaked_sumcheck_rounds() {
        let model = build_compact_algebraic3_2l();
        let compiled = Arc::new(CompiledAlgebraicModel::compile(Arc::clone(&model)).unwrap());
        let mut rng = XofRng::from_seed([0xE1; 32]);
        let sec = ClientStapledSecret::with_rng(3, &mut rng).unwrap();
        let views = [sec.view_for_seat(0), sec.view_for_seat(1), sec.view_for_seat(2)];

        let pre_sumcheck_cases = [
            (CoStapledFault::MpcPass(AlgebraicTamper::CorruptDealerTriple), 0usize),
            (CoStapledFault::TamperHandoffHiddenShare { seat: 2 }, 2),
            (CoStapledFault::TamperTernarySignBit { seat: 1 }, 1),
            (CoStapledFault::TamperClientClaimOpen { seat: 0 }, 0),
            (CoStapledFault::TamperModToZLift { seat: 2 }, 2),
            (CoStapledFault::CoOuterLab(CoOuterLabFault::TamperPreOpenGateShare { seat: 1 }), 1),
            (CoStapledFault::CoOuterLab(CoOuterLabFault::TamperTier1CommitReveal { seat: 0 }), 0),
            (CoStapledFault::CoOuterLab(CoOuterLabFault::SubstituteTier1Polynomial { seat: 2 }), 2),
        ];

        for (idx, (fault, expected_culprit)) in pre_sumcheck_cases.into_iter().enumerate() {
            let mut r_case = XofRng::from_seed([0x10 + idx as u8; 32]);
            let mut tel = CoStapledTelemetry::default();
            let err = run_algebraic3_3pc_co_stapled_audited(
                Arc::clone(&compiled),
                &[4u32],
                true,
                2,
                CoStapledWitnessMode::TernarySignProjection,
                [0x33; 32],
                views,
                [0x44; 32],
                Some(fault),
                &mut r_case,
                &mut tel,
            )
            .expect_err("active tampering must abort");
            assert!(
                matches!(err, CoStapledError::IdentifiableAbort { culprit, .. } if culprit == expected_culprit),
                "fault {fault:?}: expected culprit {expected_culprit}, got {err:?}"
            );
            assert_eq!(
                tel.co_outerlab.sumcheck_rounds_opened, 0,
                "pre-sumcheck fault {fault:?} must leak 0 sumcheck rounds"
            );
        }

        // Grief-repellent false MAC accusation inside sumcheck blames the false accuser (`seat 2`),
        // never framing honest `seat 0`!
        let mut tel_grief = CoStapledTelemetry::default();
        let err_grief = run_algebraic3_3pc_co_stapled_audited(
            Arc::clone(&compiled),
            &[4u32],
            true,
            2,
            CoStapledWitnessMode::BoundedQuantizedProjection,
            [0x33; 32],
            views,
            [0x44; 32],
            Some(CoStapledFault::CoOuterLab(CoOuterLabFault::FalseMacAccusation {
                accuser: 2,
                target: 0,
                round: 1,
            })),
            &mut rng,
            &mut tel_grief,
        )
        .unwrap_err();
        assert_eq!(
            err_grief,
            CoStapledError::IdentifiableAbort { culprit: 2, stage: "co_outerlab71" }
        );
    }
}
