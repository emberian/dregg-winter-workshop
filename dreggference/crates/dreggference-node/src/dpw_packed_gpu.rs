// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Self-contained `DPW1` binary framing client for S4 multi-row ring-slot packed
//! `StreamReinsPIRe`, per-column `PTQ1_0` scales (`ColMaxNorm7` / `ColMaxNorm8` / `ColSharedExp`),
//! and post-quantum `108 B` `DTIK0001` (`TurboSHAKE256` PayWord) micropayment ticks against the
//! C++ GPU `llama-dark-pouw-worker`.
//!
//! Wire parity with `dark-pouw/stream_reinspire_constants.h` and `dark-pouw/dark-pouw-worker.cpp`:
//! - `DPW_MSG_REGISTER_PACKED_GROUP (18)`: registers a `PTQ1_0` matrix with explicit per-column
//!   scale quantization (`ColMaxNorm7`, `ColMaxNorm8`, or `ColSharedExp(11..=14)`) and verifies
//!   both the canonical weight digest and the `col_scales` SHA-256 commitment.
//! - `DPW_MSG_STAGE_PACKED_KSK (14)`: pre-stages ONE shared `KskUpload` across hosted `PTQ1_0`
//!   matrices on the worker's background GPU packer (`stream_gpu::chain_inputs_packed`).
//! - `DPW_MSG_STREAM_PACKED_QUERY (15)`: sends a multi-row packed [`PackedStreamBatchQuery`]
//!   (`R in {1, 2, 4, 8}`, 1-limb `i16` fused or multi-limb radix slices), receives compact
//!   `b*`-only [`PackedStreamResponse`] + Level-2 `Dispute58` `y_root` (batch + per-row) +
//!   `315 B` Ed448 [`WorkerReceipt`] + optional `371 B` Ed448 [`WorkerStreamReceipt`].
//! - `DPW_MSG_REGISTER_TAB_VERIFIER (17)` & `DPW_MSG_PAY_TAB_TICK (16)`: registers a pinned
//!   PayWord verifier (`max_step_ticks <= 4096`) and streams `108 B` `DTIK0001` [`TabTickFrame`]s
//!   **strictly AFTER** Ed448 receipt checks and pre-decrypt [`PackedDirectStreamSketch`]
//!   verification pass (`sk_reads == 0` and zero ticks emitted on any tamper).

use std::collections::{HashMap, HashSet};
use std::io::{Read, Write};
use std::net::{Shutdown, TcpStream};
use std::time::Duration;

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::proof_freivalds::weight_digest_i8;
use dark_pouw::stream_reinspire::{
    default_packed_block_cols, ksk_upload_dispute58_root, pack_bits, KskUpload,
    PackedDirectStreamSketch, PackedStreamBatchQuery, PackedStreamLayerParams, PackedStreamPending,
    PackedStreamResponse, PackedStreamServerLayer, StreamMaskPublic, StreamParams,
    StreamReinsPireProfile, StreamReject, StreamSession, WorkerReceipt, STREAM_Q_BITS,
    WORKER_MANIFEST_DOMAIN, WORKER_RECEIPT_WIRE_BYTES,
};
use dark_pouw::xof::{ds, Digest, SeedSource, Ts};
use dregg_id::ed448::{
    Ed448SigningKey, Ed448VerifyingKey, PUBLIC_KEY_LEN as ED448_PUBLIC_KEY_LEN,
};
use dreggference_wire::tab_voucher::{
    CheckpointedTabPayer, Digest32 as TabDigest32, TabTickFrame, TabTickVerifier,
    DEFAULT_MAX_STEP_TICKS, TAB_TICK_WIRE_BYTES,
};
use sha2::{Digest as Sha2Digest, Sha256};

use crate::binwire::PayTabTickBinResp;
use crate::bonsai_engine::{
    public_balanced_radix_plan_i16, split_balanced_radix_i16, BonsaiPtq1Weight,
};
use crate::gguf_import::{
    quantize_activations_absmax, quantize_ptq1_columns, recombine_balanced_radix_i128,
    ScaleQuantMode,
};
use crate::http_node::STREAM_CRS;
use crate::inference::InferenceError;
use crate::worker_ed448::{
    WorkerQueryAuth, WorkerStreamReceipt, WORKER_QAUTH_WIRE_BYTES, WORKER_STREAM_RECEIPT_WIRE_BYTES,
};

/// `DPW1` binary framing magic (`"DPW1"`, little-endian) matching `dark-pouw/dpw-split.h`.
pub const DPW_WIRE_MAGIC: u32 = 0x3157_5044;
pub const DPW_WIRE_VERSION: u32 = 1;

/// Core & packed S4 `DPW1` message opcodes matching `dark-pouw/stream_reinspire_constants.h`.
pub const DPW_MSG_HELLO: u32 = 1;
pub const DPW_MSG_STREAM_QUERY_AUTH: u32 = 13;
pub const DPW_MSG_STAGE_PACKED_KSK: u32 = 14;
pub const DPW_MSG_STREAM_PACKED_QUERY: u32 = 15;
pub const DPW_MSG_PAY_TAB_TICK: u32 = 16;
pub const DPW_MSG_REGISTER_TAB_VERIFIER: u32 = 17;
pub const DPW_MSG_REGISTER_PACKED_GROUP: u32 = 18;
pub const DPW_MSG_OK: u32 = 100;
pub const DPW_MSG_ERROR: u32 = 101;

/// Canonical wire identifiers for per-column `PTQ1_0` scale quantization modes.
pub const PTQ1_SCALE_COL_MAX_NORM7: u8 = 0;
pub const PTQ1_SCALE_COL_MAX_NORM8: u8 = 1;
pub const PTQ1_SCALE_COL_SHARED_EXP: u8 = 2;

/// `limb_flags` bit indicating a 1-limb `i16`-fused packed query (vs. multi-limb radix slice).
pub const DPW_LIMB_FLAG_I16_FUSED: u8 = 1;

const DPW_MAX_CTRL_FRAME_BYTES: usize = 64 * 1024;
const DPW_READ_CHUNK_BYTES: usize = 1024 * 1024;
const STREAM_OPERAND_LEAF_ENTRIES: usize = 65_536;
const STREAM_TAG_OPERAND_LEAF: &[u8] = b"dark-pouw/operand-leaf/v1";
const STREAM_TAG_OPERAND: &[u8] = b"dark-pouw/operand/v1";

fn client_err(msg: impl Into<String>) -> InferenceError {
    InferenceError::BlindHook(msg.into())
}

/// Convert [`ScaleQuantMode`] to `(wire_mode, wire_bits)` matching `dark-pouw/stream_reinspire_constants.h`.
pub fn scale_mode_to_wire(mode: ScaleQuantMode) -> Result<(u8, u8), InferenceError> {
    let _ = mode.q_max()?;
    match mode {
        ScaleQuantMode::ColMaxNorm7 => Ok((PTQ1_SCALE_COL_MAX_NORM7, 7)),
        ScaleQuantMode::ColMaxNorm8 => Ok((PTQ1_SCALE_COL_MAX_NORM8, 8)),
        ScaleQuantMode::ColSharedExp(m) => Ok((PTQ1_SCALE_COL_SHARED_EXP, m)),
    }
}

/// Canonical tree weight digest for signed `i16` weights (`ColMaxNorm8` / `ColSharedExp`),
/// matching `dpw::stream_weight::w_digest()` in `dark-pouw/stream-reinspire.cpp` byte-for-byte.
pub fn weight_digest_i16(w: &[i16], k: usize, n: usize) -> Digest {
    debug_assert_eq!(w.len(), k * n);
    let total = k * n;
    let n_leaves = total.div_ceil(STREAM_OPERAND_LEAF_ENTRIES);
    let mut leaves = Vec::with_capacity(n_leaves);
    for li in 0..n_leaves {
        let lo = li * STREAM_OPERAND_LEAF_ENTRIES;
        let hi = (lo + STREAM_OPERAND_LEAF_ENTRIES).min(total);
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(STREAM_TAG_OPERAND_LEAF)
            .absorb(&[b'W'])
            .absorb_u64(li as u64);
        let mut buf = Vec::with_capacity((hi - lo) * 2);
        for &v in &w[lo..hi] {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        h.absorb(&buf);
        leaves.push(h.digest());
    }
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(STREAM_TAG_OPERAND)
        .absorb(&[b'W', 2u8])
        .absorb_u64(k as u64)
        .absorb_u64(n as u64);
    for leaf in &leaves {
        h.absorb(leaf);
    }
    h.digest()
}

/// Canonical SHA-256 commitment over `n` IEEE-754 little-endian `f32` per-column scales.
pub fn col_scales_sha256(col_scales: &[f32]) -> [u8; 32] {
    let mut h = Sha256::new();
    for &s in col_scales {
        h.update(s.to_le_bytes());
    }
    h.finalize().into()
}

/// Canonical SHA-256 manifest commitment for `MSG_REGISTER_PACKED_GROUP`,
/// matching `compute_packed_group_manifest_root` in `dark-pouw/dark-pouw-worker.cpp`.
#[allow(clippy::too_many_arguments)]
pub fn compute_packed_group_manifest_root(
    gid: u64,
    layer_id: u64,
    seed: &Digest,
    params: &StreamParams,
    scale_mode: ScaleQuantMode,
    name: &str,
    k: usize,
    n: usize,
    w_digest: &Digest,
) -> Result<[u8; 32], InferenceError> {
    let (sm, sb) = scale_mode_to_wire(scale_mode)?;
    let mut h = Sha256::new();
    h.update(WORKER_MANIFEST_DOMAIN);
    h.update([1u8]); // stream scheme
    h.update(gid.to_le_bytes());
    h.update([sm, sb]);
    h.update(seed);
    h.update((params.n as u32).to_le_bytes());
    h.update(params.z_bits.to_le_bytes());
    h.update((params.ell as u32).to_le_bytes());
    h.update([u8::from(params.is_production())]);
    h.update(layer_id.to_le_bytes());
    h.update((name.len() as u32).to_le_bytes());
    h.update(name.as_bytes());
    h.update((k as u64).to_le_bytes());
    h.update((n as u64).to_le_bytes());
    h.update(w_digest);
    Ok(h.finalize().into())
}

// -----------------------------------------------------------------------------------------------
// Low-level DPW1 framing helpers
// -----------------------------------------------------------------------------------------------

fn write_dpw_frame<W: Write>(w: &mut W, msg_type: u32, payload: &[u8]) -> Result<(), InferenceError> {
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

fn read_dpw_frame_bounded<R: Read>(
    r: &mut R,
    max_len: usize,
) -> Result<(u32, Vec<u8>), InferenceError> {
    let mut hdr = [0u8; 16];
    r.read_exact(&mut hdr)?;
    let magic = u32::from_le_bytes(hdr[0..4].try_into().unwrap());
    if magic != DPW_WIRE_MAGIC {
        return Err(client_err(format!("DPW1 bad frame magic 0x{magic:08x}")));
    }
    let msg_type = u32::from_le_bytes(hdr[4..8].try_into().unwrap());
    let len_u64 = u64::from_le_bytes(hdr[8..16].try_into().unwrap());
    if len_u64 > max_len as u64 {
        return Err(client_err(format!(
            "DPW1 oversized frame {len_u64} bytes (max {max_len})"
        )));
    }
    let len = len_u64 as usize;
    if len == 0 {
        return Ok((msg_type, Vec::new()));
    }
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

fn put_wire_str(out: &mut Vec<u8>, s: &str) {
    out.extend_from_slice(&(s.len() as u32).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
}

fn read_wire_str(buf: &[u8], off: &mut usize) -> Result<String, InferenceError> {
    if *off + 4 > buf.len() {
        return Err(client_err("DPW1 truncated string length"));
    }
    let n = u32::from_le_bytes(buf[*off..*off + 4].try_into().unwrap()) as usize;
    *off += 4;
    if *off + n > buf.len() {
        return Err(client_err("DPW1 truncated string bytes"));
    }
    let s = String::from_utf8(buf[*off..*off + n].to_vec())
        .map_err(|_| client_err("DPW1 non-UTF8 string"))?;
    *off += n;
    Ok(s)
}

fn read_arr<const N: usize>(buf: &[u8], off: &mut usize) -> Result<[u8; N], InferenceError> {
    if *off + N > buf.len() {
        return Err(client_err("DPW1 truncated fixed field"));
    }
    let arr: [u8; N] = buf[*off..*off + N].try_into().unwrap();
    *off += N;
    Ok(arr)
}

fn read_u8(buf: &[u8], off: &mut usize) -> Result<u8, InferenceError> {
    Ok(read_arr::<1>(buf, off)?[0])
}

fn read_u16_le(buf: &[u8], off: &mut usize) -> Result<u16, InferenceError> {
    Ok(u16::from_le_bytes(read_arr::<2>(buf, off)?))
}

fn read_u32_le(buf: &[u8], off: &mut usize) -> Result<u32, InferenceError> {
    Ok(u32::from_le_bytes(read_arr::<4>(buf, off)?))
}

#[cfg(test)]
fn read_u64_le(buf: &[u8], off: &mut usize) -> Result<u64, InferenceError> {
    Ok(u64::from_le_bytes(read_arr::<8>(buf, off)?))
}

fn read_f64_le(buf: &[u8], off: &mut usize) -> Result<f64, InferenceError> {
    Ok(f64::from_le_bytes(read_arr::<8>(buf, off)?))
}

fn decode_error_msg(reply: &[u8]) -> String {
    let mut off = 0usize;
    read_wire_str(reply, &mut off).unwrap_or_else(|_| "worker error".to_string())
}

// -----------------------------------------------------------------------------------------------
// Public types, configs, and PayWord Tab Payer
// -----------------------------------------------------------------------------------------------

/// Worker identity & backend metadata returned by `DPW_MSG_HELLO`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DpwPackedWorkerInfo {
    pub backend: String,
    pub worker_pubkey: [u8; ED448_PUBLIC_KEY_LEN],
    pub manifest_root: [u8; 32],
}

/// Optional Ed448 `WorkerQueryAuth` / `WorkerStreamReceipt` channel binding for packed queries.
pub struct DpwPackedQAuthConfig {
    pub channel: [u8; 32],
    pub model_id: u64,
    pub fee_per_query: u64,
    pub client_ed448_sk: Ed448SigningKey,
    pub current_slot: u64,
    pub max_slot_skew: u64,
}

impl std::fmt::Debug for DpwPackedQAuthConfig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DpwPackedQAuthConfig")
            .field("model_id", &self.model_id)
            .field("fee_per_query", &self.fee_per_query)
            .field("current_slot", &self.current_slot)
            .field("max_slot_skew", &self.max_slot_skew)
            .field("client_ed448_pk", &self.client_ed448_sk.verifying_key())
            .finish()
    }
}

/// Configuration for [`DpwPackedGpuClient`].
#[derive(Debug)]
pub struct DpwPackedGpuConfig {
    pub params: StreamParams,
    pub crs_seed: Digest,
    pub scale_mode: ScaleQuantMode,
    /// Multi-row ring-slot packing factor `R` (typically `R in {1, 2, 4, 8}`).
    pub packed_rows: usize,
    /// Activation quantization bit width (`8..=12`, default `10`).
    pub act_bits: u8,
    /// Optional client-pinned global manifest root (when `None`, strictly verifies per-group manifest roots).
    pub expected_manifest_root: Option<[u8; 32]>,
    /// Optional Ed448 pre-execution `WorkerQueryAuth` / `WorkerStreamReceipt` channel config.
    pub qauth: Option<DpwPackedQAuthConfig>,
}

impl Default for DpwPackedGpuConfig {
    fn default() -> Self {
        Self {
            params: StreamReinsPireProfile::Everyday80.params(),
            crs_seed: STREAM_CRS,
            scale_mode: ScaleQuantMode::ColMaxNorm7,
            packed_rows: 4,
            act_bits: 10,
            expected_manifest_root: None,
            qauth: None,
        }
    }
}

impl DpwPackedGpuConfig {
    pub fn validate(&self) -> Result<(), InferenceError> {
        let p = &self.params;
        if !p.executable()
            || !p.n.is_power_of_two()
            || !(4..=4096).contains(&p.n)
            || !(6..=16).contains(&p.z_bits)
            || !(1..=64).contains(&p.ell)
            || (p.z_bits as usize) * p.ell < (STREAM_Q_BITS as usize) + 1
        {
            return Err(client_err(format!("invalid StreamParams {p:?}")));
        }
        let _ = scale_mode_to_wire(self.scale_mode)?;
        if self.packed_rows == 0 || self.packed_rows > self.params.n {
            return Err(client_err(format!(
                "invalid packed_rows {} for ring_n {}",
                self.packed_rows, self.params.n
            )));
        }
        if !(8..=12).contains(&self.act_bits) {
            return Err(client_err(format!(
                "act_bits {} outside supported range 8..=12",
                self.act_bits
            )));
        }
        Ok(())
    }
}

/// Parameters for `DPW_MSG_REGISTER_TAB_VERIFIER (17)` (`144 B` canonical wire payload).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DpwTabVerifierRegistration {
    pub tab_id: TabDigest32,
    pub allowance_id: TabDigest32,
    pub chain_id: TabDigest32,
    pub pay_root: TabDigest32,
    pub max_ticks: u32,
    pub unit_price: u64,
    pub max_step_ticks: u32,
}

impl DpwTabVerifierRegistration {
    pub const WIRE_BYTES: usize = 32 * 4 + 4 + 8 + 4;

    pub fn to_wire_bytes(&self) -> Result<[u8; Self::WIRE_BYTES], InferenceError> {
        let step = if self.max_step_ticks == 0 {
            DEFAULT_MAX_STEP_TICKS
        } else {
            self.max_step_ticks
        };
        if step > DEFAULT_MAX_STEP_TICKS {
            return Err(client_err(format!(
                "max_step_ticks {step} exceeds cap {DEFAULT_MAX_STEP_TICKS}"
            )));
        }
        let mut out = [0u8; Self::WIRE_BYTES];
        out[0..32].copy_from_slice(&self.tab_id);
        out[32..64].copy_from_slice(&self.allowance_id);
        out[64..96].copy_from_slice(&self.chain_id);
        out[96..128].copy_from_slice(&self.pay_root);
        out[128..132].copy_from_slice(&self.max_ticks.to_le_bytes());
        out[132..140].copy_from_slice(&self.unit_price.to_le_bytes());
        out[140..144].copy_from_slice(&step.to_le_bytes());
        Ok(out)
    }
}

/// Client-side post-quantum `Tab` / `PayWord` micropayment payer attached to [`DpwPackedGpuClient`].
/// Emits `108 B` `DTIK0001` [`TabTickFrame`]s strictly AFTER pre-decrypt [`PackedDirectStreamSketch`]
/// verification succeeds (`sk_reads == 0` and 0 ticks emitted on tamper).
pub struct DpwPackedTabPayer {
    payer: CheckpointedTabPayer,
    unit_price: u64,
    sent_ticks: u32,
    confirmed_ticks: u32,
    blocked_on_tamper: u32,
    last_tick: Option<TabTickFrame>,
    last_ack: Option<PayTabTickBinResp>,
}

impl DpwPackedTabPayer {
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
                .map_err(|e| client_err(format!("DpwPackedTabPayer init failed: {e}")))?;
        let verifier = TabTickVerifier::new(
            tab_id,
            allowance_id,
            chain_id,
            pay_root,
            max_ticks,
            unit_price,
            DEFAULT_MAX_STEP_TICKS,
        )
        .map_err(|e| client_err(format!("DpwPackedTabPayer verifier init failed: {e}")))?;
        Ok((
            Self {
                payer,
                unit_price,
                sent_ticks: 0,
                confirmed_ticks: 0,
                blocked_on_tamper: 0,
                last_tick: None,
                last_ack: None,
            },
            verifier,
        ))
    }

    pub fn ephemeral_os_seeded(
        max_ticks: u32,
        unit_price: u64,
    ) -> Result<(Self, TabTickVerifier), InferenceError> {
        let entropy = SeedSource::OsEntropy;
        let tab_id = entropy.draw(b"dreggference/dpw-packed-tab/tab-id");
        let allowance_id = entropy.draw(b"dreggference/dpw-packed-tab/allowance-id");
        let chain_id = entropy.draw(b"dreggference/dpw-packed-tab/chain-id");
        let pay_seed = entropy.draw(b"dreggference/dpw-packed-tab/pay-seed");
        Self::new(tab_id, allowance_id, chain_id, max_ticks, unit_price, pay_seed)
    }

    pub fn verifier_registration(&self, max_step_ticks: u32) -> DpwTabVerifierRegistration {
        DpwTabVerifierRegistration {
            tab_id: self.payer.tab_id(),
            allowance_id: self.payer.allowance_id(),
            chain_id: self.payer.chain_id(),
            pay_root: self.payer.pay_root(),
            max_ticks: self.payer.max_ticks(),
            unit_price: self.unit_price,
            max_step_ticks,
        }
    }

    #[inline]
    pub fn sent_ticks(&self) -> u32 {
        self.sent_ticks
    }

    #[inline]
    pub fn confirmed_ticks(&self) -> u32 {
        self.confirmed_ticks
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

/// Server acknowledgement for `DPW_MSG_STAGE_PACKED_KSK (14)`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct StagedPackedKskAck {
    pub sid: u64,
    pub packed_rows: usize,
    pub block_cols: usize,
    pub staged_groups: u32,
    pub ksk_root: [u8; 32],
    pub stage_ms: f64,
}

/// Summary metadata returned by `DPW_MSG_REGISTER_PACKED_GROUP (18)`.
#[derive(Clone, Debug, PartialEq)]
pub struct RegisteredPackedGpuSummary {
    pub gid: u64,
    pub layer_id: u64,
    pub scale_mode: ScaleQuantMode,
    pub w_digest: Digest,
    pub col_scales_sha256: [u8; 32],
    pub group_manifest_root: [u8; 32],
    pub remote_setup_ms: f64,
}

/// Explicit arguments for [`DpwPackedGpuClient::query_packed_batch`].
pub struct DpwPackedBatchRequest<'a> {
    pub sid: u64,
    pub gid: u64,
    pub scale_mode: ScaleQuantMode,
    /// `DPW_LIMB_FLAG_I16_FUSED` (bit 0) plus optional limb index in bits `1..7`.
    pub limb_flags: u8,
    pub session: &'a StreamSession,
    pub plp: &'a PackedStreamLayerParams,
    pub mask_public: &'a StreamMaskPublic,
    pub sketch: &'a PackedDirectStreamSketch,
    pub query: &'a PackedStreamBatchQuery,
    pub pending: PackedStreamPending,
    pub expected_group_manifest_root: [u8; 32],
}

/// Verified & decrypted result of [`DpwPackedGpuClient::query_packed_batch`].
#[derive(Clone, Debug)]
pub struct DpwPackedBatchResult {
    /// Decrypted exact integer outputs (`active_rows * n_cols`, row-major).
    pub decrypted: Vec<i64>,
    pub response: PackedStreamResponse,
    /// Level-2 `Dispute58` `y_root` (`DPW/Y58/CELL/v1`) for each packed row `0..packed_rows`.
    pub per_row_y_roots: Vec<[u8; 32]>,
    /// Strictly verified `315 B` Ed448 `WorkerReceipt` (`DPW/RECEIPT/v1`).
    pub worker_receipt: WorkerReceipt,
    /// Strictly verified `371 B` Ed448 `WorkerStreamReceipt` when `qauth` is configured.
    pub stream_receipt: Option<WorkerStreamReceipt>,
    /// Post-verify `DPW_MSG_PAY_TAB_TICK` acknowledgement when a [`DpwPackedTabPayer`] is attached.
    pub tab_tick_ack: Option<PayTabTickBinResp>,
    pub scan_ms: f64,
    pub wait_pack_ms: f64,
    pub pack_ms: f64,
}

/// Accumulated client telemetry for [`DpwPackedGpuClient`].
#[derive(Clone, Debug, Default)]
pub struct DpwPackedGpuStats {
    pub staged_ksks: u64,
    pub packed_queries: u64,
    pub rejected_queries: u64,
    pub rejected_sk_reads: u64,
    pub verified_receipts: u64,
    pub tab_ticks_released: u64,
    pub tab_ticks_blocked: u64,
    pub ksk_upload_bytes: usize,
    pub query_bytes: usize,
    pub response_bytes: usize,
    pub total_scan_ms: f64,
    pub total_pack_ms: f64,
}

struct RegisteredLocalPackedGroup {
    gid: u64,
    scale_mode: ScaleQuantMode,
    col_scale: Vec<f32>,
    group_manifest_root: [u8; 32],
    plp: PackedStreamLayerParams,
    mask_public: StreamMaskPublic,
    sketch: PackedDirectStreamSketch,
}

struct ActivePrestagedPackedSession {
    sid: u64,
    packed_rows: usize,
    session: StreamSession,
    used_layers: HashSet<String>,
}

/// Self-contained `DPW1` binary framing client for GPU `llama-dark-pouw-worker` S4 multi-row packed
/// `StreamReinsPIRe`, per-column `PTQ1_0` scales, and `108 B` `DTIK0001` PayWord ticks.
pub struct DpwPackedGpuClient {
    stream: TcpStream,
    broken: bool,
    pub cfg: DpwPackedGpuConfig,
    pub worker_info: DpwPackedWorkerInfo,
    groups: HashMap<String, RegisteredLocalPackedGroup>,
    active_prestaged: Option<ActivePrestagedPackedSession>,
    tab_payer: Option<DpwPackedTabPayer>,
    next_gid: u64,
    next_sid: u64,
    next_qauth_seq: u64,
    last_receipt_seq: u64,
    pub last_receipt: Option<WorkerReceipt>,
    stats: DpwPackedGpuStats,
}

impl DpwPackedGpuClient {
    /// Connect to a `llama-dark-pouw-worker` TCP endpoint (`host:port`), perform `DPW_MSG_HELLO`,
    /// and strictly pin the worker's `57 B` Ed448 verifying key (and optional manifest root).
    pub fn connect_pinned(
        addr: &str,
        expected_worker_pubkey: [u8; ED448_PUBLIC_KEY_LEN],
        cfg: DpwPackedGpuConfig,
    ) -> Result<Self, InferenceError> {
        let stream = TcpStream::connect(addr)?;
        Self::from_stream_pinned(stream, expected_worker_pubkey, cfg)
    }

    /// Perform `DPW_MSG_HELLO` over an already-connected [`TcpStream`] with strict Ed448 key pinning.
    pub fn from_stream_pinned(
        mut stream: TcpStream,
        expected_worker_pubkey: [u8; ED448_PUBLIC_KEY_LEN],
        cfg: DpwPackedGpuConfig,
    ) -> Result<Self, InferenceError> {
        cfg.validate()?;
        Ed448VerifyingKey::from_bytes(expected_worker_pubkey)
            .map_err(|_| client_err("pinned DPW1 worker Ed448 pubkey is non-canonical or small-order"))?;
        let _ = stream.set_nodelay(true);

        write_dpw_frame(&mut stream, DPW_MSG_HELLO, &DPW_WIRE_VERSION.to_le_bytes())?;
        let (rtype, reply) = read_dpw_frame_bounded(&mut stream, DPW_MAX_CTRL_FRAME_BYTES)?;
        if rtype == DPW_MSG_ERROR {
            return Err(client_err(format!(
                "DPW1 HELLO refused: {}",
                decode_error_msg(&reply)
            )));
        }
        if rtype != DPW_MSG_OK {
            return Err(client_err(format!("DPW1 unexpected HELLO reply type {rtype}")));
        }
        let mut off = 0usize;
        let backend = read_wire_str(&reply, &mut off)?;
        let worker_pubkey = read_arr::<ED448_PUBLIC_KEY_LEN>(&reply, &mut off)?;
        let manifest_root = read_arr::<32>(&reply, &mut off)?;
        Ed448VerifyingKey::from_bytes(worker_pubkey)
            .map_err(|_| client_err("DPW1 worker HELLO Ed448 pubkey is non-canonical or small-order"))?;
        if worker_pubkey != expected_worker_pubkey {
            return Err(client_err("DPW1 worker Ed448 pubkey mismatch against pinned key"));
        }
        if let Some(pin_root) = cfg.expected_manifest_root {
            if manifest_root != pin_root {
                return Err(client_err(
                    "DPW1 worker manifest_root mismatch against client-pinned root",
                ));
            }
        }
        Ok(Self {
            stream,
            broken: false,
            cfg,
            worker_info: DpwPackedWorkerInfo {
                backend,
                worker_pubkey,
                manifest_root,
            },
            groups: HashMap::new(),
            active_prestaged: None,
            tab_payer: None,
            next_gid: 1,
            next_sid: 1,
            next_qauth_seq: 1,
            last_receipt_seq: 0,
            last_receipt: None,
            stats: DpwPackedGpuStats::default(),
        })
    }

    pub fn set_io_timeout(&self, timeout: Option<Duration>) -> Result<(), InferenceError> {
        self.stream.set_read_timeout(timeout)?;
        self.stream.set_write_timeout(timeout)?;
        Ok(())
    }

    pub fn stats(&self) -> &DpwPackedGpuStats {
        &self.stats
    }

    pub fn tab_payer(&self) -> Option<&DpwPackedTabPayer> {
        self.tab_payer.as_ref()
    }

    fn ensure_connected(&self) -> Result<(), InferenceError> {
        if self.broken {
            return Err(client_err(
                "DPW1 packed GPU connection closed after prior transport or framing error",
            ));
        }
        Ok(())
    }

    fn mark_broken(&mut self) {
        self.broken = true;
        self.active_prestaged = None;
        let _ = self.stream.shutdown(Shutdown::Both);
    }

    fn write_frame_checked(&mut self, msg_type: u32, payload: &[u8]) -> Result<(), InferenceError> {
        self.ensure_connected()?;
        if let Err(err) = write_dpw_frame(&mut self.stream, msg_type, payload) {
            self.mark_broken();
            return Err(err);
        }
        Ok(())
    }

    fn read_frame_checked(&mut self, max_len: usize) -> Result<(u32, Vec<u8>), InferenceError> {
        self.ensure_connected()?;
        match read_dpw_frame_bounded(&mut self.stream, max_len) {
            Ok(v) => Ok(v),
            Err(err) => {
                self.mark_broken();
                Err(err)
            }
        }
    }

    /// Register a `TabTickVerifier` (`DTIK0001`, `max_step_ticks <= 4096`) on `dark-pouw-worker`.
    pub fn register_tab_verifier(
        &mut self,
        reg: &DpwTabVerifierRegistration,
    ) -> Result<u32, InferenceError> {
        let payload = reg.to_wire_bytes()?;
        self.write_frame_checked(DPW_MSG_REGISTER_TAB_VERIFIER, &payload)?;
        let (rtype, reply) = self.read_frame_checked(DPW_MAX_CTRL_FRAME_BYTES)?;
        if rtype == DPW_MSG_ERROR {
            return Err(client_err(format!(
                "DPW1 REGISTER_TAB_VERIFIER refused: {}",
                decode_error_msg(&reply)
            )));
        }
        if rtype != DPW_MSG_OK || reply.len() != 4 {
            return Err(client_err("DPW1 malformed REGISTER_TAB_VERIFIER reply"));
        }
        let mut off = 0usize;
        read_u32_le(&reply, &mut off)
    }

    /// Attach a [`DpwPackedTabPayer`] to stream `108 B` `DTIK0001` ticks strictly after pre-decrypt
    /// [`PackedDirectStreamSketch`] verification passes. When `register_on_worker` is `true`, sends
    /// `DPW_MSG_REGISTER_TAB_VERIFIER` immediately.
    pub fn attach_tab_payer(
        &mut self,
        payer: DpwPackedTabPayer,
        register_on_worker: bool,
        max_step_ticks: u32,
    ) -> Result<Option<u32>, InferenceError> {
        let resolved = if register_on_worker {
            let reg = payer.verifier_registration(max_step_ticks);
            Some(self.register_tab_verifier(&reg)?)
        } else {
            None
        };
        self.tab_payer = Some(payer);
        Ok(resolved)
    }

    /// Register a raw GGUF `PTQ1_0` matrix on `dark-pouw-worker` with explicit per-column scale
    /// quantization (`ColMaxNorm7`, `ColMaxNorm8`, or `ColSharedExp(11..=14)`), verifying exact
    /// weight digest and per-column `col_scales` SHA-256 parity.
    pub fn register_packed_group(
        &mut self,
        name: &str,
        raw_ptq1_blocks: &[u8],
        k: usize,
        n: usize,
        layer_id: u64,
        scale_mode: ScaleQuantMode,
    ) -> Result<RegisteredPackedGpuSummary, InferenceError> {
        self.ensure_connected()?;
        let (sm, sb) = scale_mode_to_wire(scale_mode)?;
        let qm = quantize_ptq1_columns(raw_ptq1_blocks, k, n, scale_mode)?;
        let local_scales_hash = col_scales_sha256(&qm.col_scales);
        let (w_digest, maybe_iw) = match scale_mode {
            ScaleQuantMode::ColMaxNorm7 => {
                let iw = qm.to_int_weight(name)?;
                let dig = weight_digest_i8(&iw.w, k, n);
                (dig, Some(iw))
            }
            ScaleQuantMode::ColMaxNorm8 | ScaleQuantMode::ColSharedExp(_) => {
                let kb = k / 128;
                let mut w16 = vec![0i16; k * n];
                for col in 0..n {
                    for bl in 0..kb {
                        let q = qm.group_scales[col * kb + bl] as i16;
                        if q == 0 {
                            continue;
                        }
                        let base_t = col * k + bl * 128;
                        for e in 0..128 {
                            let kk = bl * 128 + e;
                            w16[kk * n + col] = i16::from(qm.trits[base_t + e]) * q;
                        }
                    }
                }
                let dig = weight_digest_i16(&w16, k, n);
                (dig, None)
            }
        };

        let gid = self.next_gid;
        self.next_gid = self.next_gid.saturating_add(1);
        let group_manifest_root = compute_packed_group_manifest_root(
            gid,
            layer_id,
            &self.cfg.crs_seed,
            &self.cfg.params,
            scale_mode,
            name,
            k,
            n,
            &w_digest,
        )?;

        let mut payload = Vec::with_capacity(128 + name.len());
        payload.extend_from_slice(&gid.to_le_bytes());
        payload.extend_from_slice(&layer_id.to_le_bytes());
        payload.extend_from_slice(&self.cfg.crs_seed);
        payload.extend_from_slice(&(self.cfg.params.n as u32).to_le_bytes());
        payload.extend_from_slice(&self.cfg.params.z_bits.to_le_bytes());
        payload.extend_from_slice(&(self.cfg.params.ell as u32).to_le_bytes());
        payload.push(u8::from(self.cfg.params.is_production()));
        payload.push(sm);
        payload.push(sb);
        put_wire_str(&mut payload, name);
        payload.extend_from_slice(&(k as u64).to_le_bytes());
        payload.extend_from_slice(&(n as u64).to_le_bytes());
        payload.extend_from_slice(&w_digest);

        self.write_frame_checked(DPW_MSG_REGISTER_PACKED_GROUP, &payload)?;
        let (rtype, reply) = self.read_frame_checked(DPW_MAX_CTRL_FRAME_BYTES)?;
        if rtype == DPW_MSG_ERROR {
            return Err(client_err(format!(
                "DPW1 REGISTER_PACKED_GROUP {name} refused: {}",
                decode_error_msg(&reply)
            )));
        }
        if rtype != DPW_MSG_OK || reply.len() != 40 {
            return Err(client_err("DPW1 malformed REGISTER_PACKED_GROUP reply"));
        }
        let mut off = 0usize;
        let remote_setup_ms = read_f64_le(&reply, &mut off)?;
        let remote_scales_hash = read_arr::<32>(&reply, &mut off)?;
        if remote_scales_hash != local_scales_hash {
            return Err(client_err(format!(
                "DPW1 REGISTER_PACKED_GROUP {name}: per-column col_scales SHA-256 mismatch"
            )));
        }

        if let Some(iw) = maybe_iw {
            let block_cols = default_packed_block_cols(self.cfg.params.n, k, self.cfg.packed_rows)
                .ok_or_else(|| {
                    client_err(format!(
                        "invalid packed_rows {} for ring_n {}",
                        self.cfg.packed_rows, self.cfg.params.n
                    ))
                })?;
            let (server, mask_public) = PackedStreamServerLayer::setup(
                &self.cfg.params,
                &self.cfg.crs_seed,
                layer_id,
                &iw,
                self.cfg.packed_rows,
                block_cols,
            )?;
            let sketch =
                PackedDirectStreamSketch::build(&server.public, &iw, &SeedSource::OsEntropy)?;
            self.groups.insert(
                name.to_string(),
                RegisteredLocalPackedGroup {
                    gid,
                    scale_mode,
                    col_scale: iw.col_scale,
                    group_manifest_root,
                    plp: server.public,
                    mask_public,
                    sketch,
                },
            );
        }

        Ok(RegisteredPackedGpuSummary {
            gid,
            layer_id,
            scale_mode,
            w_digest,
            col_scales_sha256: local_scales_hash,
            group_manifest_root,
            remote_setup_ms,
        })
    }

    /// Pre-stage ONE shared `KskUpload` across all hosted `PTQ1_0` matrices on the GPU worker via
    /// `DPW_MSG_STAGE_PACKED_KSK (14)` (`block_cols == 0` uses `default_packed_block_cols` per matrix).
    pub fn stage_packed_ksk(
        &mut self,
        packed_rows: usize,
        block_cols: usize,
        session: &StreamSession,
    ) -> Result<StagedPackedKskAck, InferenceError> {
        self.ensure_connected()?;
        let params = *session.params();
        if params != self.cfg.params {
            return Err(client_err("stage_packed_ksk StreamParams mismatch"));
        }
        if packed_rows == 0 || packed_rows > params.n {
            return Err(client_err(format!(
                "stage_packed_ksk invalid packed_rows {packed_rows} for ring_n {}",
                params.n
            )));
        }
        if block_cols > 0
            && packed_rows
                .checked_mul(block_cols)
                .is_none_or(|v| v > params.n)
        {
            return Err(client_err(
                "stage_packed_ksk packed_rows * block_cols exceeds ring_n",
            ));
        }
        let upload: &KskUpload = session
            .upload()
            .first()
            .ok_or_else(|| client_err("stage_packed_ksk requires a non-empty StreamSession"))?;
        let expected_ksk_root = ksk_upload_dispute58_root(std::slice::from_ref(upload))
            .ok_or_else(|| client_err("non-canonical KskUpload residues"))?;

        let sid = self.next_sid;
        self.next_sid = self.next_sid.saturating_add(1);

        let mut flat = Vec::with_capacity(params.ell * params.n);
        for poly in &upload.b {
            flat.extend_from_slice(poly);
        }
        let ksk_packed = pack_bits(&flat, STREAM_Q_BITS);
        let mut payload = Vec::with_capacity(61 + ksk_packed.len());
        payload.extend_from_slice(&sid.to_le_bytes());
        payload.extend_from_slice(&(params.n as u32).to_le_bytes());
        payload.extend_from_slice(&params.z_bits.to_le_bytes());
        payload.extend_from_slice(&(params.ell as u32).to_le_bytes());
        payload.push(u8::from(params.is_production()));
        payload.extend_from_slice(&self.cfg.crs_seed);
        payload.extend_from_slice(&(packed_rows as u32).to_le_bytes());
        payload.extend_from_slice(&(block_cols as u32).to_le_bytes());
        payload.extend_from_slice(&ksk_packed);

        self.write_frame_checked(DPW_MSG_STAGE_PACKED_KSK, &payload)?;
        let (rtype, reply) = self.read_frame_checked(DPW_MAX_CTRL_FRAME_BYTES)?;
        if rtype == DPW_MSG_ERROR {
            return Err(client_err(format!(
                "DPW1 STAGE_PACKED_KSK refused: {}",
                decode_error_msg(&reply)
            )));
        }
        if rtype != DPW_MSG_OK || reply.len() != 44 {
            return Err(client_err("DPW1 malformed STAGE_PACKED_KSK reply"));
        }
        let mut off = 0usize;
        let staged_groups = read_u32_le(&reply, &mut off)?;
        let ksk_root = read_arr::<32>(&reply, &mut off)?;
        let stage_ms = read_f64_le(&reply, &mut off)?;
        if ksk_root != expected_ksk_root {
            return Err(client_err(
                "DPW1 STAGE_PACKED_KSK worker returned mismatched Dispute58 ksk_root",
            ));
        }

        self.stats.staged_ksks += 1;
        self.stats.ksk_upload_bytes += ksk_packed.len();
        Ok(StagedPackedKskAck {
            sid,
            packed_rows,
            block_cols,
            staged_groups,
            ksk_root,
            stage_ms,
        })
    }

    /// Stream one canonical `108 B` `DTIK0001` [`TabTickFrame`] via `DPW_MSG_PAY_TAB_TICK (16)`.
    pub fn pay_tab_tick(&mut self, frame: &TabTickFrame) -> Result<PayTabTickBinResp, InferenceError> {
        self.ensure_connected()?;
        let wire: [u8; TAB_TICK_WIRE_BYTES] = frame.to_wire_bytes();
        self.write_frame_checked(DPW_MSG_PAY_TAB_TICK, &wire)?;
        let (rtype, reply) = self.read_frame_checked(DPW_MAX_CTRL_FRAME_BYTES)?;
        if rtype == DPW_MSG_ERROR {
            return Err(client_err(format!(
                "DPW1 PAY_TAB_TICK refused: {}",
                decode_error_msg(&reply)
            )));
        }
        if rtype != DPW_MSG_OK || reply.len() != PayTabTickBinResp::LEN {
            return Err(client_err("DPW1 malformed PAY_TAB_TICK reply"));
        }
        let ack = PayTabTickBinResp::decode(&reply)
            .map_err(|e| client_err(format!("DPW1 PAY_TAB_TICK decode error: {e}")))?;
        if ack.highest_tick != frame.tick || ack.delta_ticks == 0 {
            return Err(client_err(format!(
                "DPW1 PAY_TAB_TICK ack mismatch: got delta={} highest={}, want tick={}",
                ack.delta_ticks, ack.highest_tick, frame.tick
            )));
        }
        Ok(ack)
    }

    /// Execute one S4 multi-row packed query via `DPW_MSG_STREAM_PACKED_QUERY (15)` with strict
    /// pre-decrypt Ed448 receipt verification AND [`PackedDirectStreamSketch`] verification
    /// (`sk_reads == 0` on tamper) strictly **BEFORE** decrypting OR sending `DPW_MSG_PAY_TAB_TICK`.
    pub fn query_packed_batch(
        &mut self,
        req: DpwPackedBatchRequest<'_>,
    ) -> Result<DpwPackedBatchResult, InferenceError> {
        self.ensure_connected()?;
        let (sm, sb) = scale_mode_to_wire(req.scale_mode)?;
        let before_reads = req.session.sk_reads();
        let q_bytes = req.query.to_bytes();
        let q_len = u32::try_from(q_bytes.len())
            .map_err(|_| client_err("PackedStreamBatchQuery exceeds u32 frame limit"))?;

        // Optional inline 291 B Ed448 WorkerQueryAuth.
        let maybe_qauth = if let Some(ref qa_cfg) = self.cfg.qauth {
            let seq = self.next_qauth_seq;
            self.next_qauth_seq = seq.saturating_add(1);
            let q_root = req
                .query
                .dispute58_query_root()
                .ok_or_else(|| client_err("non-canonical packed query residues for QAUTH"))?;
            let upload = req
                .session
                .upload()
                .first()
                .ok_or_else(|| client_err("missing KskUpload for QAUTH"))?;
            let ksk_root = ksk_upload_dispute58_root(std::slice::from_ref(upload))
                .ok_or_else(|| client_err("non-canonical KskUpload residues for QAUTH"))?;
            let auth = WorkerQueryAuth::sign(
                qa_cfg.channel,
                seq,
                q_root,
                ksk_root,
                qa_cfg.current_slot,
                qa_cfg.fee_per_query,
                &qa_cfg.client_ed448_sk,
            );
            Some(auth)
        } else {
            None
        };

        let qauth_bytes = if maybe_qauth.is_some() {
            WORKER_QAUTH_WIRE_BYTES
        } else {
            0
        };
        let mut payload = Vec::with_capacity(24 + qauth_bytes + q_bytes.len());
        payload.extend_from_slice(&req.sid.to_le_bytes());
        payload.extend_from_slice(&req.gid.to_le_bytes());
        payload.push(sm);
        payload.push(sb);
        payload.push(req.limb_flags);
        match &maybe_qauth {
            Some(auth) => {
                payload.push(1u8);
                payload.extend_from_slice(&auth.to_bytes());
            }
            None => payload.push(0u8),
        }
        payload.extend_from_slice(&q_len.to_le_bytes());
        payload.extend_from_slice(&q_bytes);

        let query_sha256: [u8; 32] = Sha256::digest(&payload).into();
        self.stats.packed_queries += 1;
        self.stats.query_bytes += payload.len();

        self.write_frame_checked(DPW_MSG_STREAM_PACKED_QUERY, &payload)?;

        let max_resp_bytes = 24
            + 4
            + (8 + (req.plp.packed_rows * req.plp.base.n_cols * STREAM_Q_BITS as usize).div_ceil(8) + 32)
            + 2
            + req.plp.packed_rows * 32
            + WORKER_RECEIPT_WIRE_BYTES
            + 1
            + WORKER_STREAM_RECEIPT_WIRE_BYTES
            + 1024;
        let (rtype, reply) = self.read_frame_checked(max_resp_bytes)?;
        if rtype == DPW_MSG_ERROR {
            return Err(client_err(format!(
                "DPW1 STREAM_PACKED_QUERY refused: {}",
                decode_error_msg(&reply)
            )));
        }
        if rtype != DPW_MSG_OK {
            return Err(client_err(format!(
                "DPW1 unexpected STREAM_PACKED_QUERY reply type {rtype}"
            )));
        }

        let record_pre_decrypt_reject = |this: &mut Self, delta_reads: u64, reject: StreamReject| -> InferenceError {
            this.stats.rejected_queries += 1;
            this.stats.rejected_sk_reads += delta_reads;
            if let Some(ref mut payer) = this.tab_payer {
                payer.blocked_on_tamper = payer.blocked_on_tamper.saturating_add(1);
                this.stats.tab_ticks_blocked += 1;
            }
            InferenceError::StreamRejected(reject)
        };

        let mut off = 0usize;
        let scan_ms = read_f64_le(&reply, &mut off)?;
        let wait_pack_ms = read_f64_le(&reply, &mut off)?;
        let pack_ms = read_f64_le(&reply, &mut off)?;
        let resp_len = read_u32_le(&reply, &mut off)? as usize;
        if off + resp_len > reply.len() || resp_len < 40 {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Shape));
        }
        let resp_bytes = &reply[off..off + resp_len];
        off += resp_len;
        let Some(resp) = PackedStreamResponse::from_bytes(resp_bytes) else {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Shape));
        };
        if resp.packed_rows != req.plp.packed_rows || resp.n_cols != req.plp.base.n_cols {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Shape));
        }

        let row_roots_cnt = usize::from(read_u16_le(&reply, &mut off)?);
        if row_roots_cnt != req.plp.packed_rows {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Shape));
        }
        let mut per_row_y_roots = Vec::with_capacity(row_roots_cnt);
        for _ in 0..row_roots_cnt {
            let yr = read_arr::<32>(&reply, &mut off)?;
            if yr == [0u8; 32] {
                return Err(record_pre_decrypt_reject(self, 0, StreamReject::Direct));
            }
            per_row_y_roots.push(yr);
        }

        let rc_raw = read_arr::<WORKER_RECEIPT_WIRE_BYTES>(&reply, &mut off)?;
        let Some(worker_receipt) = WorkerReceipt::from_bytes(&rc_raw) else {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Direct));
        };
        let has_stream_receipt = read_u8(&reply, &mut off)?;
        let stream_receipt = match has_stream_receipt {
            0 => None,
            1 => {
                let sr_raw = read_arr::<WORKER_STREAM_RECEIPT_WIRE_BYTES>(&reply, &mut off)?;
                let Some(sr) = WorkerStreamReceipt::from_bytes(&sr_raw) else {
                    return Err(record_pre_decrypt_reject(self, 0, StreamReject::Direct));
                };
                Some(sr)
            }
            _ => return Err(record_pre_decrypt_reject(self, 0, StreamReject::Shape)),
        };
        if off != reply.len() {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Shape));
        }

        // 1. Strict pre-decrypt Ed448 WorkerReceipt verification (sk_reads == 0!).
        let expected_manifest = self
            .cfg
            .expected_manifest_root
            .unwrap_or(req.expected_group_manifest_root);
        let expected_b_star_sha256: [u8; 32] =
            Sha256::digest(&resp_bytes[8..resp_bytes.len() - 32]).into();
        if !worker_receipt.verify_strict()
            || worker_receipt.worker_pubkey != self.worker_info.worker_pubkey
            || worker_receipt.manifest_root != expected_manifest
            || worker_receipt.layer_idx != req.plp.base.layer
            || worker_receipt.query_sha256 != query_sha256
            || worker_receipt.b_star_sha256 != expected_b_star_sha256
            || worker_receipt.seq <= self.last_receipt_seq
        {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Direct));
        }

        // 2. Strict pre-decrypt Ed448 WorkerStreamReceipt verification when QAUTH was sent.
        if let (Some(qauth), Some(qa_cfg)) = (&maybe_qauth, &self.cfg.qauth) {
            let Some(sr) = stream_receipt else {
                return Err(record_pre_decrypt_reject(self, 0, StreamReject::Direct));
            };
            let Some(b_batch_root) = resp.dispute58_b_star_root() else {
                return Err(record_pre_decrypt_reject(self, 0, StreamReject::Direct));
            };
            if sr.worker.0 != self.worker_info.worker_pubkey
                || sr.model_id != qa_cfg.model_id
                || sr.matrix_idx != req.plp.base.layer as u32
                || sr.m_rows != req.plp.packed_rows as u32
                || sr.y_root != resp.y_root
                || sr
                    .verify_against_client_auth(
                        qauth,
                        &b_batch_root,
                        qa_cfg.current_slot,
                        qa_cfg.max_slot_skew,
                    )
                    .is_err()
            {
                return Err(record_pre_decrypt_reject(self, 0, StreamReject::Direct));
            }
        } else if stream_receipt.is_some() {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Shape));
        }

        // 3. STRICT PRE-DECRYPT `PackedDirectStreamSketch` VERIFICATION (`sk_reads == 0` on tamper!)
        //    BEFORE decrypting AND BEFORE releasing any `DPW_MSG_PAY_TAB_TICK`!
        let dec_res = req.session.verify_and_decrypt_packed(
            req.pending,
            req.plp,
            &resp,
            req.mask_public,
            req.sketch,
        );
        let reads_delta = req.session.sk_reads().saturating_sub(before_reads);
        let decrypted = match dec_res {
            Ok(v) => v,
            Err(reject) => {
                debug_assert_eq!(
                    reads_delta, 0,
                    "PackedDirectStreamSketch must read 0 secret key material on rejection"
                );
                return Err(record_pre_decrypt_reject(self, reads_delta, reject));
            }
        };

        // 4. ONLY AFTER Ed448 receipt + pre-decrypt PackedDirectStreamSketch succeeded:
        //    stream one 108 B `DTIK0001` PayWord tick via `DPW_MSG_PAY_TAB_TICK (16)`.
        let tab_tick_ack = if self.tab_payer.is_some() {
            let tick_frame = {
                let payer = self.tab_payer.as_mut().expect("checked");
                payer
                    .payer
                    .next_tick()
                    .map_err(|e| client_err(format!("DpwPackedTabPayer exhausted/failed: {e}")))?
            };
            let ack = self.pay_tab_tick(&tick_frame)?;
            let payer = self.tab_payer.as_mut().expect("checked");
            payer.sent_ticks = payer.sent_ticks.saturating_add(1);
            payer.confirmed_ticks = payer.confirmed_ticks.saturating_add(ack.delta_ticks);
            payer.last_tick = Some(tick_frame);
            payer.last_ack = Some(ack);
            self.stats.tab_ticks_released += 1;
            Some(ack)
        } else {
            None
        };

        self.last_receipt_seq = worker_receipt.seq;
        self.last_receipt = Some(worker_receipt);
        self.stats.verified_receipts += 1;
        self.stats.response_bytes += resp.wire_bytes();
        self.stats.total_scan_ms += scan_ms;
        self.stats.total_pack_ms += pack_ms;

        Ok(DpwPackedBatchResult {
            decrypted,
            response: resp,
            per_row_y_roots,
            worker_receipt,
            stream_receipt,
            tab_tick_ack,
            scan_ms,
            wait_pack_ms,
            pack_ms,
        })
    }

    /// Pre-stage one fresh `StreamSession` via `DPW_MSG_STAGE_PACKED_KSK` across all
    /// registered matrices so the GPU worker overlaps background mask packing with client work.
    pub fn begin_packed_step(&mut self, rows: usize) -> Result<Option<StagedPackedKskAck>, InferenceError> {
        self.cfg.validate()?;
        self.active_prestaged = None;
        if rows == 0 {
            return Ok(None);
        }
        let packed_rows = self.cfg.packed_rows;
        let session =
            StreamSession::new_single(&self.cfg.params, &self.cfg.crs_seed, &SeedSource::OsEntropy)?;
        let ack = self.stage_packed_ksk(packed_rows, 0, &session)?;
        self.active_prestaged = Some(ActivePrestagedPackedSession {
            sid: ack.sid,
            packed_rows,
            session,
            used_layers: HashSet::new(),
        });
        Ok(Some(ack))
    }

    /// End-to-end Bonsai `PTQ1_0` packed GPU projection hook (ready for a 3-line hook from
    /// `bonsai_engine.rs`): auto-registers `weight`, splits activations with direct `i16` limb
    /// fusion (`DPW_LIMB_FLAG_I16_FUSED`), executes S4 multi-row packed GPU queries with strict
    /// pre-decrypt `PackedDirectStreamSketch` (`sk_reads == 0`) BEFORE releasing `MSG_PAY_TAB_TICK`,
    /// refreshes burned sketches on rejection, and dequantizes with per-token & per-column scales.
    pub fn project_rotated_packed(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        if self.cfg.scale_mode != ScaleQuantMode::ColMaxNorm7 {
            return Err(client_err(
                "project_rotated_packed requires ColMaxNorm7 for PackedDirectStreamSketch (use register_packed_group + query_packed_batch for raw ColSharedExp)",
            ));
        }
        if !self.groups.contains_key(&weight.name) {
            let layer_id = self.next_gid;
            let _ = self.register_packed_group(
                &weight.name,
                &weight.raw_blocks,
                weight.k,
                weight.n,
                layer_id,
                self.cfg.scale_mode,
            )?;
        }
        let packed_rows = self.cfg.packed_rows;
        let qa = quantize_activations_absmax(x_rot, rows, weight.k, self.cfg.act_bits)?;
        let (gid, plp, group_manifest_root) = {
            let reg = self.groups.get(&weight.name).expect("registered above");
            (reg.gid, reg.plp, reg.group_manifest_root)
        };
        let (lmax, n_limbs, base) = public_balanced_radix_plan_i16(&plp.base, qa.q_max)?;
        let limbs_i16 = split_balanced_radix_i16(&qa.data, rows, weight.k, lmax, n_limbs, base)?;
        let limb_stride = rows * weight.k;
        let out_limb_stride = rows * weight.n;
        let mut y_limbs = vec![0i64; n_limbs * out_limb_stride];

        for p_idx in 0..n_limbs {
            let limb_data = &limbs_i16[p_idx * limb_stride..(p_idx + 1) * limb_stride];
            let limb_flags = (if n_limbs == 1 {
                DPW_LIMB_FLAG_I16_FUSED
            } else {
                0u8
            }) | (((p_idx as u8) & 0x7F) << 1);

            let mut r0 = 0usize;
            while r0 < rows {
                let active_rows = (rows - r0).min(packed_rows);
                let chunk = &limb_data[r0 * weight.k..(r0 + active_rows) * weight.k];

                let use_pre = p_idx == 0
                    && r0 == 0
                    && self.active_prestaged.as_ref().is_some_and(|pre| {
                        pre.packed_rows == packed_rows && !pre.used_layers.contains(&weight.name)
                    });

                let (sid, one_shot_session, query, pending) = if use_pre {
                    let pre = self.active_prestaged.as_mut().unwrap();
                    pre.used_layers.insert(weight.name.clone());
                    let (q, pend) = pre.session.query_packed_rows_i16(&plp, chunk, active_rows)?;
                    (pre.sid, None, q, pend)
                } else {
                    let sess = StreamSession::new_single(
                        &self.cfg.params,
                        &self.cfg.crs_seed,
                        &SeedSource::OsEntropy,
                    )?;
                    let ack = self.stage_packed_ksk(packed_rows, plp.block_cols, &sess)?;
                    let (q, pend) = sess.query_packed_rows_i16(&plp, chunk, active_rows)?;
                    (ack.sid, Some(sess), q, pend)
                };

                // Temporarily take `reg` out of `self.groups` so we can borrow `&mut self` cleanly.
                let mut reg = self.groups.remove(&weight.name).expect("registered");
                let pre_taken = if one_shot_session.is_none() {
                    self.active_prestaged.take()
                } else {
                    None
                };

                let sess_ref = match one_shot_session.as_ref() {
                    Some(s) => s,
                    None => &pre_taken.as_ref().expect("prestaged").session,
                };
                let res = self.query_packed_batch(DpwPackedBatchRequest {
                    sid,
                    gid,
                    scale_mode: reg.scale_mode,
                    limb_flags,
                    session: sess_ref,
                    plp: &reg.plp,
                    mask_public: &reg.mask_public,
                    sketch: &reg.sketch,
                    query: &query,
                    pending,
                    expected_group_manifest_root: group_manifest_root,
                });

                match res {
                    Ok(batch_res) => {
                        if let Some(pre) = pre_taken {
                            self.active_prestaged = Some(pre);
                        }
                        self.groups.insert(weight.name.clone(), reg);
                        y_limbs[p_idx * out_limb_stride + r0 * weight.n
                            ..p_idx * out_limb_stride + (r0 + active_rows) * weight.n]
                            .copy_from_slice(&batch_res.decrypted);
                    }
                    Err(err) => {
                        // Retire & refresh burned PackedDirectStreamSketch immediately on rejection.
                        if let Ok(iw) = weight.to_col_max_norm7_int_weight() {
                            if let Ok(fresh) = PackedDirectStreamSketch::build(
                                &reg.plp,
                                &iw,
                                &SeedSource::OsEntropy,
                            ) {
                                reg.sketch = fresh;
                            }
                        }
                        self.groups.insert(weight.name.clone(), reg);
                        return Err(err);
                    }
                }
                r0 += active_rows;
            }
        }

        let col_scale = &self.groups.get(&weight.name).expect("registered").col_scale;
        let y_int = recombine_balanced_radix_i128(&y_limbs, rows, weight.n, n_limbs, base);
        let mut out = vec![0f32; rows * weight.n];
        for r in 0..rows {
            let asc = f64::from(qa.act_scales[r]);
            for col in 0..weight.n {
                out[r * weight.n + col] =
                    (y_int[r * weight.n + col] as f64 * asc * f64::from(col_scale[col])) as f32;
            }
        }
        Ok(out)
    }

    /// Helper for building a standalone `IntWeight` registration digest (matches C++ `stream_weight::w_digest`).
    pub fn int_weight_digest(iw: &IntWeight) -> Digest {
        weight_digest_i8(&iw.w, iw.k, iw.n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    use std::net::TcpListener;
    use std::thread;

    use dark_pouw::stream_reinspire::{unpack_bits, y_col_merkle_root, Q_STREAM};
    use dreggference_wire::col_dispute::dispute58::host::build_y58_tree;

    fn mock_dpw_packed_worker(
        listener: TcpListener,
        worker_seed: [u8; 57],
        iw: IntWeight,
        layer_id: u64,
        params: StreamParams,
        crs: Digest,
        tamper_b_star: bool,
    ) -> thread::JoinHandle<(u32, u64)> {
        thread::spawn(move || {
            let (mut sock, _) = listener.accept().expect("accept");
            let worker_sk = Ed448SigningKey::from_seed(worker_seed);
            let worker_pk = worker_sk.verifying_key().0;
            let mut tab_verifiers: BTreeMap<(TabDigest32, TabDigest32), TabTickVerifier> =
                BTreeMap::new();
            let mut staged_ksk: Option<(u64, usize, usize, KskUpload)> = None;
            let mut seq = 0u64;
            let mut verified_ticks = 0u32;
            let mut accrued_total = 0u64;

            while let Ok((mtype, payload)) = read_dpw_frame_bounded(&mut sock, 64 * 1024 * 1024) {
                match mtype {
                    DPW_MSG_HELLO => {
                        let mut out = Vec::new();
                        put_wire_str(&mut out, "mock-gpu");
                        out.extend_from_slice(&worker_pk);
                        out.extend_from_slice(&[0u8; 32]);
                        write_dpw_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    DPW_MSG_REGISTER_TAB_VERIFIER => {
                        let mut off = 0usize;
                        let tab_id = read_arr::<32>(&payload, &mut off).unwrap();
                        let aid = read_arr::<32>(&payload, &mut off).unwrap();
                        let chain_id = read_arr::<32>(&payload, &mut off).unwrap();
                        let pay_root = read_arr::<32>(&payload, &mut off).unwrap();
                        let max_ticks = read_u32_le(&payload, &mut off).unwrap();
                        let unit_price = read_u64_le(&payload, &mut off).unwrap();
                        let max_step = read_u32_le(&payload, &mut off).unwrap();
                        let v = TabTickVerifier::new(
                            tab_id, aid, chain_id, pay_root, max_ticks, unit_price, max_step,
                        )
                        .unwrap();
                        tab_verifiers.insert((tab_id, aid), v);
                        write_dpw_frame(&mut sock, DPW_MSG_OK, &max_step.to_le_bytes()).unwrap();
                    }
                    DPW_MSG_STAGE_PACKED_KSK => {
                        let mut off = 0usize;
                        let sid = read_u64_le(&payload, &mut off).unwrap();
                        let ring_n = read_u32_le(&payload, &mut off).unwrap() as usize;
                        let _z = read_u32_le(&payload, &mut off).unwrap();
                        let ell = read_u32_le(&payload, &mut off).unwrap() as usize;
                        let _prod = read_u8(&payload, &mut off).unwrap();
                        let _seed = read_arr::<32>(&payload, &mut off).unwrap();
                        let packed_rows = read_u32_le(&payload, &mut off).unwrap() as usize;
                        let block_cols = read_u32_le(&payload, &mut off).unwrap() as usize;
                        let flat = unpack_bits(&payload[off..], STREAM_Q_BITS, ell * ring_n).unwrap();
                        let b: Vec<Vec<u64>> = flat.chunks_exact(ring_n).map(|c| c.to_vec()).collect();
                        let upload = KskUpload { b };
                        let ksk_root =
                            ksk_upload_dispute58_root(std::slice::from_ref(&upload)).unwrap();
                        staged_ksk = Some((sid, packed_rows, block_cols, upload));
                        let mut out = Vec::with_capacity(44);
                        out.extend_from_slice(&1u32.to_le_bytes());
                        out.extend_from_slice(&ksk_root);
                        out.extend_from_slice(&0.5f64.to_le_bytes());
                        write_dpw_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    DPW_MSG_STREAM_PACKED_QUERY => {
                        let query_sha256: [u8; 32] = Sha256::digest(&payload).into();
                        let mut off = 0usize;
                        let _sid = read_u64_le(&payload, &mut off).unwrap();
                        let _gid = read_u64_le(&payload, &mut off).unwrap();
                        let _sm = read_u8(&payload, &mut off).unwrap();
                        let _sb = read_u8(&payload, &mut off).unwrap();
                        let _lf = read_u8(&payload, &mut off).unwrap();
                        let has_qa = read_u8(&payload, &mut off).unwrap();
                        if has_qa == 1 {
                            off += WORKER_QAUTH_WIRE_BYTES;
                        }
                        let q_len = read_u32_le(&payload, &mut off).unwrap() as usize;
                        let query =
                            PackedStreamBatchQuery::from_bytes(&payload[off..off + q_len]).unwrap();
                        let (_, packed_rows, _, ref upload) = staged_ksk.as_ref().unwrap();
                        let (srv, _) = PackedStreamServerLayer::setup(
                            &params,
                            &crs,
                            layer_id,
                            &iw,
                            *packed_rows,
                            query.block_cols,
                        )
                        .unwrap();
                        let (mut resp, rec, _) =
                            srv.respond_packed_rows(&iw, &query, upload).unwrap();
                        if tamper_b_star {
                            resp.b_star[0] = (resp.b_star[0] + 1) % Q_STREAM;
                        }
                        let y_rm = rec.y();
                        let y_batch_root = build_y58_tree(y_rm).unwrap().root();
                        resp.y_root = y_batch_root;
                        let mut row_roots = Vec::with_capacity(query.packed_rows);
                        for r in 0..query.packed_rows {
                            let row = &y_rm[r * iw.n..(r + 1) * iw.n];
                            row_roots.push(build_y58_tree(row).unwrap().root());
                        }
                        let resp_bytes = resp.to_bytes();
                        let b_star_sha256: [u8; 32] =
                            Sha256::digest(&resp_bytes[8..resp_bytes.len() - 32]).into();
                        let y_col_root = y_col_merkle_root(query.packed_rows, iw.n, y_rm);
                        seq += 1;
                        let mut rc = WorkerReceipt {
                            manifest_root: [0x42; 32],
                            layer_idx: layer_id,
                            query_sha256,
                            b_star_sha256,
                            y_col_merkle_root: y_col_root,
                            seq,
                            worker_pubkey: worker_pk,
                            signature: [0u8; 114],
                        };
                        rc.sign_with_seed(&worker_seed);

                        let mut out = Vec::new();
                        out.extend_from_slice(&0.2f64.to_le_bytes());
                        out.extend_from_slice(&0.0f64.to_le_bytes());
                        out.extend_from_slice(&0.3f64.to_le_bytes());
                        out.extend_from_slice(&(resp_bytes.len() as u32).to_le_bytes());
                        out.extend_from_slice(&resp_bytes);
                        out.extend_from_slice(&(row_roots.len() as u16).to_le_bytes());
                        for rr in &row_roots {
                            out.extend_from_slice(rr);
                        }
                        out.extend_from_slice(&rc.to_bytes());
                        out.push(0u8);
                        write_dpw_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    DPW_MSG_PAY_TAB_TICK => {
                        let frame = TabTickFrame::from_wire_bytes(&payload).unwrap();
                        let v = tab_verifiers
                            .get_mut(&(frame.tab_id, frame.allowance_id))
                            .unwrap();
                        let delta = v.verify_wire_tick(&payload).unwrap();
                        verified_ticks += delta;
                        accrued_total = v.accrued_payout().unwrap();
                        let ack = PayTabTickBinResp {
                            delta_ticks: delta,
                            highest_tick: v.highest_tick(),
                            accrued_payout: accrued_total,
                        };
                        write_dpw_frame(&mut sock, DPW_MSG_OK, &ack.encode()).unwrap();
                    }
                    _ => {
                        let mut err = Vec::new();
                        put_wire_str(&mut err, "unexpected opcode");
                        write_dpw_frame(&mut sock, DPW_MSG_ERROR, &err).unwrap();
                    }
                }
            }
            (verified_ticks, accrued_total)
        })
    }

    #[test]
    fn dpw_packed_gpu_honest_pays_tick_and_tamper_blocks_at_zero_sk_reads() {
        let params = StreamParams::insecure_test(64);
        let crs = [0x17u8; 32];
        let k = 32usize;
        let n = 32usize;
        let packed_rows = 4usize;
        let block_cols = default_packed_block_cols(params.n, k, packed_rows).unwrap();
        let w: Vec<i8> = (0..k * n)
            .map(|i| (((i * 7 + 3) % 11) as i8) - 5)
            .collect();
        let iw = IntWeight {
            name: "test.proj".into(),
            k,
            n,
            w,
            col_scale: vec![1.0f32; n],
            lq: 7,
            col_l2sq_max: (k as u64) * 25,
            wmax: 5,
            col_l1_max: (k as u64) * 5,
            scale_rel_err_rms: 0.0,
        };
        let layer_id = 9u64;
        let (srv, mask_public) =
            PackedStreamServerLayer::setup(&params, &crs, layer_id, &iw, packed_rows, block_cols)
                .unwrap();
        let worker_seed = [0x5Au8; 57];
        let worker_pk = Ed448SigningKey::from_seed(worker_seed).verifying_key().0;

        for tamper in [false, true] {
            let sketch =
                PackedDirectStreamSketch::build(&srv.public, &iw, &SeedSource::OsEntropy).unwrap();
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            let handle =
                mock_dpw_packed_worker(listener, worker_seed, iw.clone(), layer_id, params, crs, tamper);

            let cfg = DpwPackedGpuConfig {
                params,
                crs_seed: crs,
                scale_mode: ScaleQuantMode::ColMaxNorm7,
                packed_rows,
                act_bits: 10,
                expected_manifest_root: None,
                qauth: None,
            };
            let mut client =
                DpwPackedGpuClient::connect_pinned(&addr.to_string(), worker_pk, cfg).unwrap();
            let (payer, _v) = DpwPackedTabPayer::ephemeral_os_seeded(16, 100).unwrap();
            let resolved_step = client
                .attach_tab_payer(payer, true, DEFAULT_MAX_STEP_TICKS)
                .unwrap();
            assert_eq!(resolved_step, Some(DEFAULT_MAX_STEP_TICKS));

            let session = StreamSession::new_single(&params, &crs, &SeedSource::OsEntropy).unwrap();
            let ack = client
                .stage_packed_ksk(packed_rows, block_cols, &session)
                .unwrap();
            assert_eq!(ack.packed_rows, packed_rows);

            let x: Vec<i16> = (0..3 * k).map(|i| ((i % 7) as i16) - 3).collect();
            let (query, pending) = session.query_packed_rows_i16(&srv.public, &x, 3).unwrap();
            let res = client.query_packed_batch(DpwPackedBatchRequest {
                sid: ack.sid,
                gid: 1,
                scale_mode: ScaleQuantMode::ColMaxNorm7,
                limb_flags: DPW_LIMB_FLAG_I16_FUSED,
                session: &session,
                plp: &srv.public,
                mask_public: &mask_public,
                sketch: &sketch,
                query: &query,
                pending,
                expected_group_manifest_root: [0x42; 32],
            });

            if tamper {
                assert!(matches!(res, Err(InferenceError::StreamRejected(StreamReject::Direct))));
                assert_eq!(session.sk_reads(), 0, "sk_reads MUST remain 0 on tampered b*");
                assert_eq!(client.stats().rejected_sk_reads, 0);
                assert_eq!(client.stats().tab_ticks_released, 0);
                assert_eq!(client.stats().tab_ticks_blocked, 1);
                assert_eq!(client.tab_payer().unwrap().sent_ticks(), 0);
                drop(client);
                let (srv_ticks, srv_accrued) = handle.join().unwrap();
                assert_eq!(srv_ticks, 0);
                assert_eq!(srv_accrued, 0);
            } else {
                let out = res.expect("honest packed batch must verify & decrypt");
                assert_eq!(session.sk_reads(), 1);
                assert_eq!(out.per_row_y_roots.len(), packed_rows);
                assert_eq!(out.tab_tick_ack.unwrap().highest_tick, 1);
                assert_eq!(client.stats().tab_ticks_released, 1);
                assert_eq!(client.tab_payer().unwrap().confirmed_ticks(), 1);
                for r in 0..3 {
                    for c in 0..n {
                        let mut want = 0i64;
                        for kk in 0..k {
                            want += i64::from(x[r * k + kk]) * i64::from(iw.w[kk * n + c]);
                        }
                        assert_eq!(out.decrypted[r * n + c], want);
                    }
                }
                drop(client);
                let (srv_ticks, srv_accrued) = handle.join().unwrap();
                assert_eq!(srv_ticks, 1);
                assert_eq!(srv_accrued, 100);
            }
        }
    }
}
