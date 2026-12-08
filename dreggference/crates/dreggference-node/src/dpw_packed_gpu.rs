// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Self-contained `DPW1` binary framing client for S4 multi-row ring-slot packed
//! `StreamReinsPIRe`, per-column `PTQ1_0` scales (`ColMaxNorm7` / `ColMaxNorm8` / `ColSharedExp`),
//! and post-quantum `108 B` `DTIK0001` (`Keccak-256` PayWord) micropayment ticks against the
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

use std::collections::HashMap;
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
    Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, PUBLIC_KEY_LEN as ED448_PUBLIC_KEY_LEN,
    SIGNATURE_LEN as ED448_SIGNATURE_LEN,
};
use dreggference_wire::tab_voucher::{
    Digest32 as TabDigest32, TabTickFrame, DEFAULT_MAX_STEP_TICKS, TAB_TICK_WIRE_BYTES,
};
use sha2::{Digest as Sha2Digest, Sha256};

use crate::binwire::PayTabTickBinResp;
use crate::channel::PqTabPayer;
use crate::bonsai_engine::{
    public_balanced_radix_plan_i16, split_balanced_radix_i16, BonsaiProjStats,
    BonsaiProjectionBackend, BonsaiPtq1Weight, BonsaiWeightQuant,
};
use crate::gguf_import::{
    quantize_activations_absmax, quantize_ptq1_columns, quantize_q4_0_columns,
    recombine_balanced_radix_i128, ScaleQuantMode,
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

/// `DPW_MSG_STREAM_PACKED_QUERY` header flag bits (byte offset 19), matching
/// `dark-pouw/stream_reinspire_constants.h`.
pub const DPW_PACKED_QFLAG_INLINE_QAUTH: u8 = 0x01;
pub const DPW_PACKED_QFLAG_ROW_SLICE: u8 = 0x02;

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
    /// `SHA-256` of the worker's `ML-DSA-44` receipt key; every `WorkerStreamReceipt` must carry it.
    pub mldsa44_pk_hash: [u8; 32],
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
    /// Pre-stage the next `R`-row session in the background once the active session's
    /// `row_cursor` crosses `R / 2` so the worker's `pack_loop()` overlaps packing `sid_next`
    /// while slots `R / 2 .. R` are consumed.
    pub prestage_next_session: bool,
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
            prestage_next_session: false,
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

/// Domain of the Ed448 [`DpwTabOpenAttestation`] signature (`TAB_OPEN_ATTEST_DOMAIN_CONST`).
pub const TAB_OPEN_ATTEST_DOMAIN: &[u8; 14] = b"DPW/TABOPEN/v1";

/// Funding attestation appended (`227 B`) to `DPW_MSG_REGISTER_TAB_VERIFIER`: an attestor that
/// watched escrow `escrow_id` on chain signs with Ed448 that `funded_cap` atomic units back the
/// registration's PayWord terms for one worker key until `not_after_unix_s`. A worker started with
/// `--tab-attestor-pubkey` refuses a Tab without one (a self-minted `pay_root` over an unfunded
/// escrow) before it runs any GPU work for the connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DpwTabOpenAttestation {
    pub escrow_id: TabDigest32,
    pub funded_cap: u64,
    /// The escrow's on-chain expiry, bound by the signature.
    pub expiry_slot: u64,
    /// The attestor's validity deadline, checked against the worker's clock.
    pub not_after_unix_s: u64,
    pub attestor: [u8; ED448_PUBLIC_KEY_LEN],
    pub signature: [u8; ED448_SIGNATURE_LEN],
}

impl DpwTabOpenAttestation {
    pub const WIRE_BYTES: usize = 32 + 8 + 8 + 8 + ED448_PUBLIC_KEY_LEN + ED448_SIGNATURE_LEN;
    pub const SIGNING_BYTES: usize = 14 + ED448_PUBLIC_KEY_LEN + 32 * 5 + 4 + 8 * 4;

    /// `DPW/TABOPEN/v1 || worker_pubkey || escrow_id || tab_id || allowance_id || chain_id ||
    /// pay_root || max_ticks || unit_price || funded_cap || expiry_slot || not_after_unix_s` (LE).
    pub fn signing_bytes(
        &self,
        worker_pubkey: &[u8; ED448_PUBLIC_KEY_LEN],
        reg: &DpwTabVerifierRegistration,
    ) -> Vec<u8> {
        let mut m = Vec::with_capacity(Self::SIGNING_BYTES);
        m.extend_from_slice(TAB_OPEN_ATTEST_DOMAIN);
        m.extend_from_slice(worker_pubkey);
        m.extend_from_slice(&self.escrow_id);
        m.extend_from_slice(&reg.tab_id);
        m.extend_from_slice(&reg.allowance_id);
        m.extend_from_slice(&reg.chain_id);
        m.extend_from_slice(&reg.pay_root);
        m.extend_from_slice(&reg.max_ticks.to_le_bytes());
        m.extend_from_slice(&reg.unit_price.to_le_bytes());
        m.extend_from_slice(&self.funded_cap.to_le_bytes());
        m.extend_from_slice(&self.expiry_slot.to_le_bytes());
        m.extend_from_slice(&self.not_after_unix_s.to_le_bytes());
        m
    }

    /// Attestor side: sign that `funded_cap` backs `reg` for `worker_pubkey`.
    pub fn sign(
        attestor: &Ed448SigningKey,
        worker_pubkey: &[u8; ED448_PUBLIC_KEY_LEN],
        reg: &DpwTabVerifierRegistration,
        escrow_id: TabDigest32,
        funded_cap: u64,
        expiry_slot: u64,
        not_after_unix_s: u64,
    ) -> Self {
        let mut att = Self {
            escrow_id,
            funded_cap,
            expiry_slot,
            not_after_unix_s,
            attestor: attestor.verifying_key().0,
            signature: [0u8; ED448_SIGNATURE_LEN],
        };
        att.signature = attestor.sign(&att.signing_bytes(worker_pubkey, reg)).0;
        att
    }

    /// The worker's check: pinned attestor, `funded_cap >= max_ticks * unit_price > 0`, not
    /// expired at `now_unix_s`, and a strict Ed448 signature over this worker's key and `reg`.
    pub fn verify(
        &self,
        worker_pubkey: &[u8; ED448_PUBLIC_KEY_LEN],
        reg: &DpwTabVerifierRegistration,
        pinned: &[[u8; ED448_PUBLIC_KEY_LEN]],
        now_unix_s: u64,
    ) -> Result<(), &'static str> {
        if !pinned.contains(&self.attestor) {
            return Err("TabOpenAttestation attestor is not pinned by this worker");
        }
        if self.escrow_id == [0u8; 32] {
            return Err("TabOpenAttestation names no escrow");
        }
        let owed = u128::from(reg.max_ticks) * u128::from(reg.unit_price);
        if self.funded_cap == 0 || u128::from(self.funded_cap) < owed {
            return Err("TabOpenAttestation funded_cap does not cover max_ticks * unit_price");
        }
        if now_unix_s >= self.not_after_unix_s {
            return Err("TabOpenAttestation expired");
        }
        let vk = Ed448VerifyingKey::from_bytes(self.attestor)
            .map_err(|_| "TabOpenAttestation attestor key invalid")?;
        vk.verify_strict(
            &self.signing_bytes(worker_pubkey, reg),
            &Ed448Signature(self.signature),
        )
        .map_err(|_| "TabOpenAttestation Ed448 signature invalid")
    }

    pub fn to_wire_bytes(&self) -> [u8; Self::WIRE_BYTES] {
        let mut out = [0u8; Self::WIRE_BYTES];
        out[0..32].copy_from_slice(&self.escrow_id);
        out[32..40].copy_from_slice(&self.funded_cap.to_le_bytes());
        out[40..48].copy_from_slice(&self.expiry_slot.to_le_bytes());
        out[48..56].copy_from_slice(&self.not_after_unix_s.to_le_bytes());
        out[56..113].copy_from_slice(&self.attestor);
        out[113..].copy_from_slice(&self.signature);
        out
    }

    pub fn from_wire_bytes(src: &[u8]) -> Option<Self> {
        if src.len() != Self::WIRE_BYTES {
            return None;
        }
        Some(Self {
            escrow_id: src[0..32].try_into().ok()?,
            funded_cap: u64::from_le_bytes(src[32..40].try_into().ok()?),
            expiry_slot: u64::from_le_bytes(src[40..48].try_into().ok()?),
            not_after_unix_s: u64::from_le_bytes(src[48..56].try_into().ok()?),
            attestor: src[56..113].try_into().ok()?,
            signature: src[113..].try_into().ok()?,
        })
    }
}

/// Parameters for `DPW_MSG_REGISTER_TAB_VERIFIER (17)`: the `144 B` terms, followed by a
/// `227 B` [`DpwTabOpenAttestation`] when one is attached.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DpwTabVerifierRegistration {
    pub tab_id: TabDigest32,
    pub allowance_id: TabDigest32,
    pub chain_id: TabDigest32,
    pub pay_root: TabDigest32,
    pub max_ticks: u32,
    pub unit_price: u64,
    pub max_step_ticks: u32,
    pub attestation: Option<DpwTabOpenAttestation>,
}

impl DpwTabVerifierRegistration {
    pub const WIRE_BYTES: usize = 32 * 4 + 4 + 8 + 4;

    pub fn to_wire_bytes(&self) -> Result<Vec<u8>, InferenceError> {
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
        let mut out = Vec::with_capacity(Self::WIRE_BYTES + DpwTabOpenAttestation::WIRE_BYTES);
        out.extend_from_slice(&self.tab_id);
        out.extend_from_slice(&self.allowance_id);
        out.extend_from_slice(&self.chain_id);
        out.extend_from_slice(&self.pay_root);
        out.extend_from_slice(&self.max_ticks.to_le_bytes());
        out.extend_from_slice(&self.unit_price.to_le_bytes());
        out.extend_from_slice(&step.to_le_bytes());
        if let Some(att) = &self.attestation {
            out.extend_from_slice(&att.to_wire_bytes());
        }
        Ok(out)
    }
}

/// Worker reply to `DPW_MSG_REGISTER_TAB_VERIFIER (17)` plus the catch-up it triggered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DpwTabAttachAck {
    /// Step cap the worker's verifier enforces.
    pub max_step_ticks: u32,
    /// Highest tick the worker already held for this escrow when it answered the registration.
    pub worker_tick: u32,
    /// Ticks the session had released that the worker did not hold, re-presented on attach.
    pub resynced_ticks: u32,
}

/// The payer of a `DRGTAB01` escrow attached to [`DpwPackedGpuClient`]: owes `fee_per_query` per
/// packed query and releases the `108 B` `DTIK0001` [`TabTickFrame`]s covering it strictly AFTER
/// the query passes the Ed448 receipt and pre-decrypt [`PackedDirectStreamSketch`] checks. A
/// rejected query owes nothing. A session bound to a file records each release there first.
pub struct DpwPackedTabPayer {
    session: PqTabPayer,
    fee_per_query: u64,
    sent_ticks: u32,
    confirmed_ticks: u32,
    blocked_on_tamper: u32,
    last_tick: Option<TabTickFrame>,
    last_ack: Option<PayTabTickBinResp>,
    open_attestation: Option<DpwTabOpenAttestation>,
}

impl DpwPackedTabPayer {
    /// Pay `fee_per_query` atomic units of `session`'s escrow for every verified packed query.
    pub fn new(session: PqTabPayer, fee_per_query: u64) -> Result<Self, InferenceError> {
        if fee_per_query == 0 {
            return Err(client_err("tab fee per packed query must be > 0"));
        }
        Ok(Self {
            session,
            fee_per_query,
            sent_ticks: 0,
            confirmed_ticks: 0,
            blocked_on_tamper: 0,
            last_tick: None,
            last_ack: None,
            open_attestation: None,
        })
    }

    /// Present `att` (issued for this escrow's terms and the worker's key) when attaching, as a
    /// worker that pins Tab attestors requires.
    pub fn with_open_attestation(mut self, att: DpwTabOpenAttestation) -> Self {
        self.open_attestation = Some(att);
        self
    }

    /// The escrow session, positioned after every tick released so far.
    pub fn session(&self) -> &PqTabPayer {
        &self.session
    }

    #[inline]
    pub fn fee_per_query(&self) -> u64 {
        self.fee_per_query
    }

    pub fn verifier_registration(&self, max_step_ticks: u32) -> DpwTabVerifierRegistration {
        let open = self.session.open_args();
        DpwTabVerifierRegistration {
            tab_id: self.session.payword_id(),
            allowance_id: open.allowance_id,
            chain_id: self.session.chain_id(),
            pay_root: open.pay_root,
            max_ticks: open.max_ticks,
            unit_price: open.unit_price,
            max_step_ticks,
            attestation: self.open_attestation,
        }
    }

    /// Ticks sent to the worker by this process (catch-up on attach included).
    #[inline]
    pub fn sent_ticks(&self) -> u32 {
        self.sent_ticks
    }

    /// Of [`Self::sent_ticks`], those the worker acknowledged.
    #[inline]
    pub fn confirmed_ticks(&self) -> u32 {
        self.confirmed_ticks
    }

    #[inline]
    pub fn blocked_on_tamper(&self) -> u32 {
        self.blocked_on_tamper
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
    pub sk_reads: u64,
    pub rejected_sk_reads: u64,
    pub verified_receipts: u64,
    pub tab_ticks_released: u64,
    pub tab_ticks_blocked: u64,
    pub ksk_upload_bytes: usize,
    pub query_bytes: usize,
    pub response_bytes: usize,
    pub total_scan_ms: f64,
    /// Time queries spent on the worker waiting for their session mask after the scan finished.
    pub total_wait_pack_ms: f64,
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
    /// Next unreserved row slot `0..=packed_rows` for sequential `begin_packed_step` calls.
    row_cursor: usize,
    /// Active step slice `[step_row_offset .. step_row_offset + step_rows)` reserved by `begin_packed_step`.
    step_row_offset: usize,
    step_rows: usize,
    /// Per-weight consumed row-slot bitmap (each length `packed_rows`) enforcing strict 1-use per `(sid, layer, slot)`.
    used_slots: HashMap<String, Vec<bool>>,
}

impl ActivePrestagedPackedSession {
    fn new(sid: u64, packed_rows: usize, session: StreamSession) -> Self {
        Self {
            sid,
            packed_rows,
            session,
            row_cursor: 0,
            step_row_offset: 0,
            step_rows: 0,
            used_slots: HashMap::new(),
        }
    }

    fn slice_free(&self, weight_name: &str, row_offset: usize, active_rows: usize) -> bool {
        if active_rows == 0 || row_offset >= self.packed_rows || active_rows > self.packed_rows - row_offset {
            return false;
        }
        match self.used_slots.get(weight_name) {
            None => true,
            Some(slots) => slots[row_offset..row_offset + active_rows].iter().all(|&u| !u),
        }
    }

    fn first_free_slice(&self, weight_name: &str, active_rows: usize) -> Option<usize> {
        if active_rows == 0 || active_rows > self.packed_rows {
            return None;
        }
        match self.used_slots.get(weight_name) {
            None => Some(0),
            Some(slots) => (0..=self.packed_rows - active_rows)
                .find(|&off| slots[off..off + active_rows].iter().all(|&u| !u)),
        }
    }

    fn mark_used(&mut self, weight_name: &str, row_offset: usize, active_rows: usize) {
        let slots = self
            .used_slots
            .entry(weight_name.to_string())
            .or_insert_with(|| vec![false; self.packed_rows]);
        for slot in &mut slots[row_offset..row_offset + active_rows] {
            *slot = true;
        }
    }
}

/// Self-contained `DPW1` binary framing client for GPU `llama-dark-pouw-worker` S4 multi-row packed
/// `StreamReinsPIRe`, per-column `PTQ1_0`/`Q4_0` scales, and `108 B` `DTIK0001` PayWord ticks.
pub struct DpwPackedGpuClient {
    stream: TcpStream,
    broken: bool,
    pub cfg: DpwPackedGpuConfig,
    pub worker_info: DpwPackedWorkerInfo,
    groups: HashMap<String, RegisteredLocalPackedGroup>,
    active_prestaged: Option<ActivePrestagedPackedSession>,
    next_prestaged: Option<ActivePrestagedPackedSession>,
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
        let mldsa44_pk_hash = read_arr::<32>(&reply, &mut off)?;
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
                mldsa44_pk_hash,
            },
            groups: HashMap::new(),
            active_prestaged: None,
            next_prestaged: None,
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
        self.next_prestaged = None;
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
    /// Registering terms the worker already holds is accepted and changes nothing there. Returns
    /// `(max_step_ticks, highest tick the worker holds for these terms)`.
    pub fn register_tab_verifier(
        &mut self,
        reg: &DpwTabVerifierRegistration,
    ) -> Result<(u32, u32), InferenceError> {
        let payload = reg.to_wire_bytes()?;
        self.write_frame_checked(DPW_MSG_REGISTER_TAB_VERIFIER, &payload)?;
        let (rtype, reply) = self.read_frame_checked(DPW_MAX_CTRL_FRAME_BYTES)?;
        if rtype == DPW_MSG_ERROR {
            return Err(client_err(format!(
                "DPW1 REGISTER_TAB_VERIFIER refused: {}",
                decode_error_msg(&reply)
            )));
        }
        if rtype != DPW_MSG_OK || reply.len() != 8 {
            return Err(client_err("DPW1 malformed REGISTER_TAB_VERIFIER reply"));
        }
        let mut off = 0usize;
        let max_step_ticks = read_u32_le(&reply, &mut off)?;
        let worker_tick = read_u32_le(&reply, &mut off)?;
        Ok((max_step_ticks, worker_tick))
    }

    /// Attach the payer of an escrow: register its verifier on the worker, re-present any tick
    /// the session released that the worker does not hold, and from then on pay each packed
    /// query after its pre-decrypt [`PackedDirectStreamSketch`] check. Refuses a worker that
    /// claims more ticks than the session released.
    pub fn attach_tab_payer(
        &mut self,
        mut payer: DpwPackedTabPayer,
        max_step_ticks: u32,
    ) -> Result<DpwTabAttachAck, InferenceError> {
        let reg = payer.verifier_registration(max_step_ticks);
        let (max_step_ticks, worker_tick) = self.register_tab_verifier(&reg)?;
        let catch_up = payer.session.released_frames_after(worker_tick).map_err(|e| {
            client_err(format!(
                "worker holds tick {worker_tick} of this escrow, the session released {}: {e}",
                payer.session.released_ticks()
            ))
        })?;
        let mut resynced_ticks = 0u32;
        for frame in &catch_up {
            let ack = self.pay_tab_tick(frame)?;
            resynced_ticks += ack.delta_ticks;
            payer.sent_ticks += ack.delta_ticks;
            payer.confirmed_ticks += ack.delta_ticks;
            payer.last_tick = Some(*frame);
            payer.last_ack = Some(ack);
        }
        self.tab_payer = Some(payer);
        Ok(DpwTabAttachAck {
            max_step_ticks,
            worker_tick,
            resynced_ticks,
        })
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
        self.register_packed_group_with_quant(
            name,
            raw_ptq1_blocks,
            BonsaiWeightQuant::Ptq1_0,
            k,
            n,
            layer_id,
            scale_mode,
        )
    }

    /// Register a [`BonsaiPtq1Weight`] (`PTQ1_0` or `Q4_0`) on `dark-pouw-worker` with explicit
    /// per-column scale quantization, verifying exact weight digest and `col_scales` SHA-256 parity.
    pub fn register_packed_weight(
        &mut self,
        weight: &BonsaiPtq1Weight,
        layer_id: u64,
        scale_mode: ScaleQuantMode,
    ) -> Result<RegisteredPackedGpuSummary, InferenceError> {
        self.register_packed_group_with_quant(
            &weight.name,
            &weight.raw_blocks,
            weight.quant,
            weight.k,
            weight.n,
            layer_id,
            scale_mode,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn register_packed_group_with_quant(
        &mut self,
        name: &str,
        raw_blocks: &[u8],
        quant: BonsaiWeightQuant,
        k: usize,
        n: usize,
        layer_id: u64,
        scale_mode: ScaleQuantMode,
    ) -> Result<RegisteredPackedGpuSummary, InferenceError> {
        self.ensure_connected()?;
        let (sm, sb) = scale_mode_to_wire(scale_mode)?;
        let (local_scales_hash, w_digest, maybe_iw) = match quant {
            BonsaiWeightQuant::Ptq1_0 => {
                let qm = quantize_ptq1_columns(raw_blocks, k, n, scale_mode)?;
                let scales_hash = col_scales_sha256(&qm.col_scales);
                let (dig, iw) = match scale_mode {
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
                        (weight_digest_i16(&w16, k, n), None)
                    }
                };
                (scales_hash, dig, iw)
            }
            BonsaiWeightQuant::Q4_0 => {
                let qm = quantize_q4_0_columns(raw_blocks, k, n, scale_mode)?;
                let scales_hash = col_scales_sha256(&qm.col_scales);
                let (dig, iw) = match scale_mode {
                    ScaleQuantMode::ColMaxNorm7 => {
                        let iw = qm.to_int_weight(name)?;
                        let dig = weight_digest_i8(&iw.w, k, n);
                        (dig, Some(iw))
                    }
                    ScaleQuantMode::ColMaxNorm8 | ScaleQuantMode::ColSharedExp(_) => {
                        let dig = weight_digest_i16(&qm.w16, k, n);
                        (dig, None)
                    }
                };
                (scales_hash, dig, iw)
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

    /// Owe one verified query's fee on `payer` and deliver the ticks that cover it. Returns the
    /// worker's last acknowledgement (`None` when the fee was already covered by an earlier tick).
    fn pay_verified_query(
        &mut self,
        payer: &mut DpwPackedTabPayer,
    ) -> Result<Option<PayTabTickBinResp>, InferenceError> {
        let mut at = payer.session.released_ticks();
        let frames = payer
            .session
            .pay(payer.fee_per_query)
            .map_err(|e| client_err(format!("tab payment failed: {e}")))?;
        let mut last = None;
        for frame in &frames {
            payer.sent_ticks += frame.tick - at;
            at = frame.tick;
            let ack = self.pay_tab_tick(frame)?;
            payer.confirmed_ticks += ack.delta_ticks;
            payer.last_tick = Some(*frame);
            payer.last_ack = Some(ack);
            self.stats.tab_ticks_released += u64::from(ack.delta_ticks);
            last = Some(ack);
        }
        Ok(last)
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
        let row_offset = req.pending.row_offset();
        let send_rows = req.pending.send_rows();
        if send_rows == 0
            || row_offset >= req.plp.packed_rows
            || send_rows > req.plp.packed_rows - row_offset
            || req.query.packed_rows != send_rows
        {
            return Err(client_err(format!(
                "query_packed_batch invalid sub-row slice [{row_offset}..{}) for packed_rows={} query_rows={}",
                row_offset + send_rows,
                req.plp.packed_rows,
                req.query.packed_rows
            )));
        }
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
        let query_flags = DPW_PACKED_QFLAG_ROW_SLICE
            | if maybe_qauth.is_some() {
                DPW_PACKED_QFLAG_INLINE_QAUTH
            } else {
                0
            };
        let mut payload = Vec::with_capacity(32 + qauth_bytes + q_bytes.len());
        payload.extend_from_slice(&req.sid.to_le_bytes());
        payload.extend_from_slice(&req.gid.to_le_bytes());
        payload.push(sm);
        payload.push(sb);
        payload.push(req.limb_flags);
        payload.push(query_flags);
        if let Some(auth) = &maybe_qauth {
            payload.extend_from_slice(&auth.to_bytes());
        }
        payload.extend_from_slice(&(row_offset as u32).to_le_bytes());
        payload.extend_from_slice(&(send_rows as u32).to_le_bytes());
        payload.extend_from_slice(&q_len.to_le_bytes());
        payload.extend_from_slice(&q_bytes);

        let query_sha256: [u8; 32] = Sha256::digest(&payload).into();
        self.stats.packed_queries += 1;
        self.stats.query_bytes += payload.len();

        self.write_frame_checked(DPW_MSG_STREAM_PACKED_QUERY, &payload)?;

        let max_resp_bytes = 24
            + 4
            + (8 + (send_rows * req.plp.base.n_cols * STREAM_Q_BITS as usize).div_ceil(8) + 32)
            + 2
            + send_rows * 32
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
        if resp.packed_rows != send_rows || resp.n_cols != req.plp.base.n_cols {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Shape));
        }

        let row_roots_cnt = usize::from(read_u16_le(&reply, &mut off)?);
        if row_roots_cnt != send_rows {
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
                || sr.mldsa44_pk_hash() != self.worker_info.mldsa44_pk_hash
                || sr.model_id != qa_cfg.model_id
                || sr.matrix_idx != req.plp.base.layer as u32
                || sr.m_rows != send_rows as u32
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

        // 4. ONLY AFTER Ed448 receipt + pre-decrypt PackedDirectStreamSketch succeeded: owe the
        //    query's fee and stream the `DTIK0001` ticks covering it (`DPW_MSG_PAY_TAB_TICK`).
        //    The session file, if any, records the release before a frame is written.
        let tab_tick_ack = match self.tab_payer.take() {
            Some(mut payer) => {
                let paid = self.pay_verified_query(&mut payer);
                self.tab_payer = Some(payer);
                paid?
            }
            None => None,
        };

        self.last_receipt_seq = worker_receipt.seq;
        self.last_receipt = Some(worker_receipt);
        self.stats.verified_receipts += 1;
        self.stats.sk_reads += reads_delta;
        self.stats.response_bytes += resp.wire_bytes();
        self.stats.total_scan_ms += scan_ms;
        self.stats.total_wait_pack_ms += wait_pack_ms;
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

    /// Pre-stage a lookahead `R`-row session into `next_prestaged` when configured and the active
    /// session's cursor has crossed `R / 2`, so the worker's `pack_loop()` overlaps packing
    /// `sid_next` while slots `R / 2 .. R` are consumed.
    fn maybe_prestage_next(&mut self, packed_rows: usize) -> Result<Option<StagedPackedKskAck>, InferenceError> {
        if !self.cfg.prestage_next_session
            || self.next_prestaged.is_some()
            || packed_rows < 2
        {
            return Ok(None);
        }
        let crossed_half = self
            .active_prestaged
            .as_ref()
            .is_some_and(|pre| pre.packed_rows == packed_rows && pre.row_cursor >= packed_rows / 2);
        if !crossed_half {
            return Ok(None);
        }
        let session =
            StreamSession::new_single(&self.cfg.params, &self.cfg.crs_seed, &SeedSource::OsEntropy)?;
        let ack = self.stage_packed_ksk(packed_rows, 0, &session)?;
        self.next_prestaged = Some(ActivePrestagedPackedSession::new(ack.sid, packed_rows, session));
        Ok(Some(ack))
    }

    /// Reserve slice `[row_cursor .. row_cursor + need)` from the active `R`-row `StreamSession`
    /// across sequential decode steps without re-staging `ksk` until the session's `R` independent
    /// LWE row slots are exhausted (or `need > R - row_cursor`).
    ///
    /// When a fresh session is needed, promotes an already-packed lookahead `next_prestaged` session
    /// if present, otherwise stages one via `DPW_MSG_STAGE_PACKED_KSK`. Returns `Some(ack)` only
    /// when this call staged a new session on the wire, and `None` on amortized sub-row slot reuse.
    pub fn begin_packed_step(&mut self, rows: usize) -> Result<Option<StagedPackedKskAck>, InferenceError> {
        self.cfg.validate()?;
        if rows == 0 {
            return Ok(None);
        }
        let packed_rows = self.cfg.packed_rows;
        let need = rows.min(packed_rows);

        let can_reuse_active = self.active_prestaged.as_ref().is_some_and(|pre| {
            pre.packed_rows == packed_rows && pre.row_cursor + need <= pre.packed_rows
        });
        if can_reuse_active {
            let pre = self.active_prestaged.as_mut().unwrap();
            pre.step_row_offset = pre.row_cursor;
            pre.step_rows = need;
            pre.row_cursor += need;
            return self.maybe_prestage_next(packed_rows);
        }

        let promoted = self
            .next_prestaged
            .take()
            .filter(|next| next.packed_rows == packed_rows);
        if let Some(mut next) = promoted {
            next.step_row_offset = 0;
            next.step_rows = need;
            next.row_cursor = need;
            self.active_prestaged = Some(next);
            return self.maybe_prestage_next(packed_rows);
        }

        let session =
            StreamSession::new_single(&self.cfg.params, &self.cfg.crs_seed, &SeedSource::OsEntropy)?;
        let ack = self.stage_packed_ksk(packed_rows, 0, &session)?;
        let mut active = ActivePrestagedPackedSession::new(ack.sid, packed_rows, session);
        active.step_row_offset = 0;
        active.step_rows = need;
        active.row_cursor = need;
        self.active_prestaged = Some(active);
        let _ = self.maybe_prestage_next(packed_rows)?;
        Ok(Some(ack))
    }

    /// End-to-end Bonsai `PTQ1_0`/`Q4_0` packed GPU projection (the `BonsaiProjectionBackend`
    /// implementation below calls it): auto-registers `weight`, splits activations with direct `i16` limb
    /// fusion (`DPW_LIMB_FLAG_I16_FUSED`), consumes sub-row slices `[row_offset .. row_offset + active_rows)`
    /// of the active `StreamSession` with strict pre-decrypt `PackedDirectStreamSketch` (`sk_reads == 0`)
    /// BEFORE releasing `MSG_PAY_TAB_TICK`, refreshes burned sketches on rejection, and dequantizes with
    /// per-token & per-column scales.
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
            let _ = self.register_packed_weight(weight, layer_id, self.cfg.scale_mode)?;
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

                // Prefer the reserved step slice `[step_row_offset .. step_row_offset + active_rows)` on
                // the active session; for out-of-step callers (e.g. sequential `blk.64` MTP drafts without
                // `begin_step`), consume the next unused contiguous slice for this weight on `active_prestaged`.
                let pre_slot = if p_idx == 0 && r0 == 0 {
                    self.active_prestaged.as_ref().and_then(|pre| {
                        if pre.packed_rows != packed_rows {
                            return None;
                        }
                        if pre.step_rows == active_rows
                            && pre.slice_free(&weight.name, pre.step_row_offset, active_rows)
                        {
                            Some(pre.step_row_offset)
                        } else if pre.step_rows != active_rows {
                            pre.first_free_slice(&weight.name, active_rows)
                        } else {
                            None
                        }
                    })
                } else {
                    None
                };

                let (sid, one_shot_session, query, pending) = if let Some(row_offset) = pre_slot {
                    let pre = self.active_prestaged.as_mut().unwrap();
                    pre.mark_used(&weight.name, row_offset, active_rows);
                    let (q, pend) = pre
                        .session
                        .query_packed_slice_i16(&plp, chunk, row_offset, active_rows)?;
                    (pre.sid, None, q, pend)
                } else {
                    let sess = StreamSession::new_single(
                        &self.cfg.params,
                        &self.cfg.crs_seed,
                        &SeedSource::OsEntropy,
                    )?;
                    let ack = self.stage_packed_ksk(packed_rows, plp.block_cols, &sess)?;
                    let (q, pend) = sess.query_packed_slice_i16(&plp, chunk, 0, active_rows)?;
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
                        // Drop any staged sessions after an error/tamper so retries start clean,
                        // and retire & refresh the burned PackedDirectStreamSketch immediately.
                        self.active_prestaged = None;
                        self.next_prestaged = None;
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

/// `bonsai-infer` drives the packed GPU worker through this backend: every trunk projection is
/// one S4 multi-row packed query, verified before decryption.
impl BonsaiProjectionBackend for DpwPackedGpuClient {
    fn prepare_weight(&mut self, weight: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        if self.groups.contains_key(&weight.name) {
            return Ok(());
        }
        let layer_id = self.next_gid;
        self.register_packed_weight(weight, layer_id, self.cfg.scale_mode)
            .map(|_| ())
    }

    fn begin_step(&mut self, rows: usize) -> Result<(), InferenceError> {
        self.begin_packed_step(rows).map(|_| ())
    }

    fn project_rotated(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        self.project_rotated_packed(weight, x_rot, rows)
    }

    fn stats(&self) -> BonsaiProjStats {
        let s = &self.stats;
        BonsaiProjStats {
            packed_queries: s.packed_queries as usize,
            query_bytes: s.query_bytes,
            ksk_upload_bytes: s.ksk_upload_bytes,
            response_bytes: s.response_bytes,
            sk_reads: s.sk_reads,
            verified_receipts: s.verified_receipts as usize,
            rejected_queries: s.rejected_queries as usize,
            rejected_sk_reads: s.rejected_sk_reads,
            tab_ticks_released: s.tab_ticks_released as u32,
            tab_ticks_blocked: s.tab_ticks_blocked as u32,
            prestage_ms: s.total_pack_ms,
            infer_ms: s.total_scan_ms,
            ..BonsaiProjStats::default()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    use std::net::TcpListener;
    use std::thread;

    use dreggference_wire::tab_voucher::TabTickVerifier;
    use solana_address::Address;

    use crate::channel::PqTabTerms;

    use dark_pouw::stream_reinspire::{
        unpack_bits, y_col_merkle_root, PackedPrestagedMask, Q_STREAM,
    };
    use dreggference_wire::col_dispute::dispute58::host::build_y58_tree;

    /// Same seeds and terms as `tab_open_attestation_checks` in
    /// `dark-pouw/test-stream-reinspire.cpp`: Ed448 is deterministic, so the signature is a
    /// byte-exact known answer shared by the client and the C++ worker.
    #[test]
    fn tab_open_attestation_known_answer_and_refusals() {
        let attestor = Ed448SigningKey::from_seed(core::array::from_fn(|i| 0xa0 + i as u8));
        let worker_pk = Ed448SigningKey::from_seed(core::array::from_fn(|i| 0x10 + i as u8))
            .verifying_key()
            .0;
        let reg = DpwTabVerifierRegistration {
            tab_id: [1; 32],
            allowance_id: [2; 32],
            chain_id: [3; 32],
            pay_root: [4; 32],
            max_ticks: 1000,
            unit_price: 7,
            max_step_ticks: 0,
            attestation: None,
        };
        let att = DpwTabOpenAttestation::sign(&attestor, &worker_pk, &reg, [5; 32], 7000, 123_456, 2_000_000_000);
        let msg = att.signing_bytes(&worker_pk, &reg);
        assert_eq!(msg.len(), DpwTabOpenAttestation::SIGNING_BYTES);
        assert_eq!(
            hex_lower(&Sha256::digest(&msg)),
            "11b353feb09f3adb9d40d8342ed19d8ac22b84737022f495161186f958f79d04"
        );
        assert_eq!(
            hex_lower(&att.signature),
            concat!(
                "1a02becdf173db9fb1841c532cf5e5959744201e860ae78e5a8ddc651ce55689d18316a050483d99d7b3ad513dfc0a260c5542ff6db86765800db71a",
                "717f764e3e94e3e062dc2ee1e936019e6e28041d0d230d207ef1f18b8ba85bae91144aee0d1a718306e0ca0ce033c95ad58019cb3f00"
            )
        );
        let pinned = [attestor.verifying_key().0];
        let now = 1_900_000_000;
        assert_eq!(att.verify(&worker_pk, &reg, &pinned, now), Ok(()));
        assert_eq!(DpwTabOpenAttestation::from_wire_bytes(&att.to_wire_bytes()), Some(att));
        let wire = DpwTabVerifierRegistration { attestation: Some(att), ..reg }.to_wire_bytes().unwrap();
        assert_eq!(wire.len(), 144 + 227);
        assert_eq!(&wire[144..], &att.to_wire_bytes()[..]);
        assert_eq!(reg.to_wire_bytes().unwrap().len(), 144);

        assert!(att.verify(&attestor.verifying_key().0, &reg, &pinned, now).is_err());
        assert!(att.verify(&worker_pk, &reg, &[], now).is_err());
        assert!(att.verify(&worker_pk, &reg, &pinned, att.not_after_unix_s).is_err());
        let self_minted = DpwTabVerifierRegistration { pay_root: [9; 32], ..reg };
        assert!(att.verify(&worker_pk, &self_minted, &pinned, now).is_err());
        let over_cap = DpwTabVerifierRegistration { max_ticks: 1001, ..reg };
        assert!(att.verify(&worker_pk, &over_cap, &pinned, now).is_err());
        let unfunded = DpwTabOpenAttestation::sign(&attestor, &worker_pk, &reg, [5; 32], 0, 123_456, 2_000_000_000);
        assert!(unfunded.verify(&worker_pk, &reg, &pinned, now).is_err());
    }

    fn hex_lower(b: &[u8]) -> String {
        b.iter().map(|x| format!("{x:02x}")).collect()
    }

    struct MockWorkerSummary {
        verified_ticks: u32,
        accrued_total: u64,
        pack_count: u32,
        reuse_refusals: u32,
    }

    struct MockGroup {
        layer_id: u64,
        iw: IntWeight,
        manifest_root: [u8; 32],
    }

    struct MockSession {
        packed_rows: usize,
        upload: KskUpload,
        masks: BTreeMap<u64, (PackedStreamServerLayer, PackedPrestagedMask, Vec<bool>)>,
    }

    fn mock_dpw_packed_worker_multi(
        listener: TcpListener,
        worker_seed: [u8; 57],
        initial_groups: BTreeMap<u64, MockGroup>,
        registerable: HashMap<String, IntWeight>,
        params: StreamParams,
        crs: Digest,
        tamper_b_star: bool,
    ) -> thread::JoinHandle<MockWorkerSummary> {
        thread::spawn(move || {
            let (mut sock, _) = listener.accept().expect("accept");
            let worker_sk = Ed448SigningKey::from_seed(worker_seed);
            let worker_pk = worker_sk.verifying_key().0;
            let mut tab_verifiers: BTreeMap<(TabDigest32, TabDigest32), TabTickVerifier> =
                BTreeMap::new();
            let mut groups: BTreeMap<u64, MockGroup> = initial_groups;
            let mut sessions: BTreeMap<u64, MockSession> = BTreeMap::new();
            let mut seq = 0u64;
            let mut verified_ticks = 0u32;
            let mut accrued_total = 0u64;
            let mut pack_count = 0u32;
            let mut reuse_refusals = 0u32;

            while let Ok((mtype, payload)) = read_dpw_frame_bounded(&mut sock, 64 * 1024 * 1024) {
                match mtype {
                    DPW_MSG_HELLO => {
                        let mut out = Vec::new();
                        put_wire_str(&mut out, "mock-gpu");
                        out.extend_from_slice(&worker_pk);
                        out.extend_from_slice(&[0u8; 32]);
                        out.extend_from_slice(&crate::receipt_pq::ReceiptPqKey::from_ed448(&worker_sk).pk_hash());
                        write_dpw_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    DPW_MSG_REGISTER_PACKED_GROUP => {
                        let mut off = 0usize;
                        let gid = read_u64_le(&payload, &mut off).unwrap();
                        let layer_id = read_u64_le(&payload, &mut off).unwrap();
                        let seed = read_arr::<32>(&payload, &mut off).unwrap();
                        let _rn = read_u32_le(&payload, &mut off).unwrap();
                        let _zb = read_u32_le(&payload, &mut off).unwrap();
                        let _ell = read_u32_le(&payload, &mut off).unwrap();
                        let _prod = read_u8(&payload, &mut off).unwrap();
                        let _sm = read_u8(&payload, &mut off).unwrap();
                        let _sb = read_u8(&payload, &mut off).unwrap();
                        let name = read_wire_str(&payload, &mut off).unwrap();
                        let k = read_u64_le(&payload, &mut off).unwrap() as usize;
                        let n = read_u64_le(&payload, &mut off).unwrap() as usize;
                        let want_dig = read_arr::<32>(&payload, &mut off).unwrap();
                        let iw = registerable
                            .get(&name)
                            .expect("mock registerable weight")
                            .clone();
                        let got_dig = weight_digest_i8(&iw.w, k, n);
                        assert_eq!(got_dig, want_dig);
                        let scales_hash = col_scales_sha256(&iw.col_scale);
                        let mroot = compute_packed_group_manifest_root(
                            gid,
                            layer_id,
                            &seed,
                            &params,
                            ScaleQuantMode::ColMaxNorm7,
                            &name,
                            k,
                            n,
                            &got_dig,
                        )
                        .unwrap();
                        groups.insert(
                            gid,
                            MockGroup {
                                layer_id,
                                iw,
                                manifest_root: mroot,
                            },
                        );
                        let mut out = Vec::with_capacity(40);
                        out.extend_from_slice(&0.1f64.to_le_bytes());
                        out.extend_from_slice(&scales_hash);
                        write_dpw_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    DPW_MSG_REGISTER_TAB_VERIFIER => {
                        assert!(
                            payload.len() == DpwTabVerifierRegistration::WIRE_BYTES
                                || payload.len()
                                    == DpwTabVerifierRegistration::WIRE_BYTES
                                        + DpwTabOpenAttestation::WIRE_BYTES
                        );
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
                        let held = tab_verifiers.entry((tab_id, aid)).or_insert(v);
                        let mut out = max_step.to_le_bytes().to_vec();
                        out.extend_from_slice(&held.highest_tick().to_le_bytes());
                        write_dpw_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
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
                        let _block_cols = read_u32_le(&payload, &mut off).unwrap() as usize;
                        let flat = unpack_bits(&payload[off..], STREAM_Q_BITS, ell * ring_n).unwrap();
                        let b: Vec<Vec<u64>> = flat.chunks_exact(ring_n).map(|c| c.to_vec()).collect();
                        let upload = KskUpload { b };
                        let ksk_root =
                            ksk_upload_dispute58_root(std::slice::from_ref(&upload)).unwrap();
                        let staged_groups = groups.len().max(1) as u32;
                        sessions.insert(
                            sid,
                            MockSession {
                                packed_rows,
                                upload,
                                masks: BTreeMap::new(),
                            },
                        );
                        let mut out = Vec::with_capacity(44);
                        out.extend_from_slice(&staged_groups.to_le_bytes());
                        out.extend_from_slice(&ksk_root);
                        out.extend_from_slice(&0.5f64.to_le_bytes());
                        write_dpw_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    DPW_MSG_STREAM_PACKED_QUERY => {
                        let query_sha256: [u8; 32] = Sha256::digest(&payload).into();
                        let mut off = 0usize;
                        let sid = read_u64_le(&payload, &mut off).unwrap();
                        let gid = read_u64_le(&payload, &mut off).unwrap();
                        let _sm = read_u8(&payload, &mut off).unwrap();
                        let _sb = read_u8(&payload, &mut off).unwrap();
                        let _lf = read_u8(&payload, &mut off).unwrap();
                        let qflags = read_u8(&payload, &mut off).unwrap();
                        if (qflags & DPW_PACKED_QFLAG_INLINE_QAUTH) != 0 {
                            off += WORKER_QAUTH_WIRE_BYTES;
                        }
                        let (has_slice, req_off, req_act) =
                            if (qflags & DPW_PACKED_QFLAG_ROW_SLICE) != 0 {
                                (
                                    true,
                                    read_u32_le(&payload, &mut off).unwrap() as usize,
                                    read_u32_le(&payload, &mut off).unwrap() as usize,
                                )
                            } else {
                                (false, 0, 0)
                            };
                        let q_len = read_u32_le(&payload, &mut off).unwrap() as usize;
                        let query =
                            PackedStreamBatchQuery::from_bytes(&payload[off..off + q_len]).unwrap();
                        let sess = sessions.get_mut(&sid).expect("mock staged sid");
                        let grp = groups.get(&gid).expect("mock group gid");
                        let row_offset = if has_slice { req_off } else { 0 };
                        let active_rows = if has_slice { req_act } else { sess.packed_rows };
                        assert_eq!(query.packed_rows, active_rows);

                        let first_pack = !sess.masks.contains_key(&gid);
                        let (srv, pre, consumed_rows) = sess.masks.entry(gid).or_insert_with(|| {
                            pack_count += 1;
                            let (srv, _) = PackedStreamServerLayer::setup(
                                &params,
                                &crs,
                                grp.layer_id,
                                &grp.iw,
                                sess.packed_rows,
                                query.block_cols,
                            )
                            .unwrap();
                            let pre = srv.prestage_mask(&grp.iw, &sess.upload).unwrap();
                            (srv, pre, vec![false; sess.packed_rows])
                        });
                        if consumed_rows[row_offset..row_offset + active_rows]
                            .iter()
                            .any(|&u| u)
                        {
                            reuse_refusals += 1;
                            let mut err = Vec::new();
                            put_wire_str(&mut err, "packed mask row already consumed");
                            write_dpw_frame(&mut sock, DPW_MSG_ERROR, &err).unwrap();
                            continue;
                        }
                        for c in &mut consumed_rows[row_offset..row_offset + active_rows] {
                            *c = true;
                        }
                        let (mut resp, rec) = srv
                            .apply_prestaged_scan_slice(&grp.iw, &query, pre, row_offset)
                            .unwrap();
                        if tamper_b_star {
                            resp.b_star[0] = (resp.b_star[0] + 1) % Q_STREAM;
                        }
                        let y_rm = rec.y();
                        let y_batch_root = build_y58_tree(y_rm).unwrap().root();
                        resp.y_root = y_batch_root;
                        let mut row_roots = Vec::with_capacity(active_rows);
                        for r in 0..active_rows {
                            let row = &y_rm[r * grp.iw.n..(r + 1) * grp.iw.n];
                            row_roots.push(build_y58_tree(row).unwrap().root());
                        }
                        let resp_bytes = resp.to_bytes();
                        let b_star_sha256: [u8; 32] =
                            Sha256::digest(&resp_bytes[8..resp_bytes.len() - 32]).into();
                        let y_col_root = y_col_merkle_root(active_rows, grp.iw.n, y_rm);
                        seq += 1;
                        let mut rc = WorkerReceipt {
                            manifest_root: grp.manifest_root,
                            layer_idx: grp.layer_id,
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
                        out.extend_from_slice(&(if first_pack { 0.3f64 } else { 0.0f64 }).to_le_bytes());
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
            MockWorkerSummary {
                verified_ticks,
                accrued_total,
                pack_count,
                reuse_refusals,
            }
        })
    }

    fn mock_dpw_packed_worker(
        listener: TcpListener,
        worker_seed: [u8; 57],
        iw: IntWeight,
        layer_id: u64,
        params: StreamParams,
        crs: Digest,
        tamper_b_star: bool,
    ) -> thread::JoinHandle<(u32, u64)> {
        let mut initial_groups = BTreeMap::new();
        initial_groups.insert(
            1,
            MockGroup {
                layer_id,
                iw,
                manifest_root: [0x42; 32],
            },
        );
        let h = mock_dpw_packed_worker_multi(
            listener,
            worker_seed,
            initial_groups,
            HashMap::new(),
            params,
            crs,
            tamper_b_star,
        );
        thread::spawn(move || {
            let s = h.join().unwrap();
            (s.verified_ticks, s.accrued_total)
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
                prestage_next_session: false,
            };
            let mut client =
                DpwPackedGpuClient::connect_pinned(&addr.to_string(), worker_pk, cfg).unwrap();
            // A session that released 2 ticks before this connection: the fresh worker verifier
            // is caught up on attach, and the first verified query pays tick 3.
            let dir = tempfile::tempdir().unwrap();
            let session_path = dir.path().join("tab.session");
            let mut session = PqTabPayer::new(
                Address::new_from_array([3; 32]),
                &Address::new_from_array([4; 32]),
                Address::new_from_array([5; 32]),
                PqTabTerms {
                    nonce: [1; 32],
                    allowance_id: [2; 32],
                    max_ticks: 16,
                    unit_price: 100,
                    expiry_slot: 1_000,
                    claim_grace_slots: 300,
                    payer_pq_root: [6; 32],
                    worker_ed448_id: [7; 32],
                    model_id: 11,
                    payment_decimals: 9,
                },
                None,
                [8; 32],
            )
            .unwrap()
            .persist_to(&session_path)
            .unwrap();
            session.pay(200).unwrap();
            drop(session);
            let payer =
                DpwPackedTabPayer::new(PqTabPayer::resume(&session_path).unwrap(), 100).unwrap();
            let attached = client.attach_tab_payer(payer, DEFAULT_MAX_STEP_TICKS).unwrap();
            assert_eq!(
                attached,
                DpwTabAttachAck {
                    max_step_ticks: DEFAULT_MAX_STEP_TICKS,
                    worker_tick: 0,
                    resynced_ticks: 2,
                }
            );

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
                assert_eq!(client.tab_payer().unwrap().sent_ticks(), 2);
                assert_eq!(client.tab_payer().unwrap().session().released_ticks(), 2);
                drop(client);
                let (srv_ticks, srv_accrued) = handle.join().unwrap();
                assert_eq!(srv_ticks, 2);
                assert_eq!(srv_accrued, 200);
                assert_eq!(PqTabPayer::resume(&session_path).unwrap().released_ticks(), 2);
            } else {
                let out = res.expect("honest packed batch must verify & decrypt");
                assert_eq!(session.sk_reads(), 1);
                assert_eq!(out.per_row_y_roots.len(), packed_rows);
                assert_eq!(out.tab_tick_ack.unwrap().highest_tick, 3);
                assert_eq!(client.stats().tab_ticks_released, 1);
                assert_eq!(client.tab_payer().unwrap().confirmed_ticks(), 3);
                // The session file holds the release, and its voucher is the worker's.
                let on_disk = PqTabPayer::resume(&session_path).unwrap();
                assert_eq!(on_disk.released_ticks(), 3);
                let voucher = on_disk.released_voucher().unwrap().unwrap();
                assert_eq!(voucher.tick, 3);
                assert_eq!(
                    Some(voucher.preimage),
                    client.tab_payer().unwrap().last_tick().map(|t| t.preimage)
                );
                assert_eq!(on_disk.claim_voucher_at_open(&voucher).unwrap(), 300);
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
                assert_eq!(srv_ticks, 3);
                assert_eq!(srv_accrued, 300);
            }
        }
    }

    fn make_synth_q4_weight(name: &str, k: usize, n: usize) -> BonsaiPtq1Weight {
        assert_eq!(k % 32, 0);
        let kb = k / 32;
        let mut raw = Vec::with_capacity(n * kb * 18);
        let mut st = 0x9E37_79B9_7F4A_7C15u64;
        for col in 0..n {
            for bl in 0..kb {
                st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                // Mix positive and negative f16 scales (real GGUF Q4_0 uses signed d = max / -8).
                let mag_bits: u16 = 0x2c00 + ((col * 7 + bl * 3) % 0x0800) as u16;
                let sign_bit: u16 = if (col + bl) % 2 == 0 { 0x8000 } else { 0 };
                let f16_bits = sign_bit | mag_bits;
                raw.extend_from_slice(&f16_bits.to_le_bytes());
                for j in 0..16 {
                    st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    raw.push(((st >> 24) ^ (j as u64 * 17)) as u8);
                }
            }
        }
        BonsaiPtq1Weight {
            name: name.to_string(),
            k,
            n,
            rotated: false,
            quant: BonsaiWeightQuant::Q4_0,
            raw_blocks: raw,
        }
    }

    #[test]
    fn dpw_packed_gpu_subrow_session_amortizes_ksk_8x_cuts_wire_and_supports_q4_0() {
        let params = StreamParams::insecure_test(128);
        let crs = [0x29u8; 32];
        let (k, n, packed_rows) = (64usize, 48usize, 8usize);
        let q4_w = make_synth_q4_weight("blk.64.nextn.eh_proj.weight", k, n);
        let iw = q4_w.to_col_max_norm7_int_weight().unwrap();
        let worker_seed = [0x6Bu8; 57];
        let worker_pk = Ed448SigningKey::from_seed(worker_seed).verifying_key().0;

        for prestage_next in [false, true] {
            let mut registerable = HashMap::new();
            registerable.insert(q4_w.name.clone(), iw.clone());
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            let handle = mock_dpw_packed_worker_multi(
                listener,
                worker_seed,
                BTreeMap::new(),
                registerable,
                params,
                crs,
                false,
            );
            let cfg = DpwPackedGpuConfig {
                params,
                crs_seed: crs,
                scale_mode: ScaleQuantMode::ColMaxNorm7,
                packed_rows,
                act_bits: 10,
                expected_manifest_root: None,
                qauth: None,
                prestage_next_session: prestage_next,
            };
            let mut client =
                DpwPackedGpuClient::connect_pinned(&addr.to_string(), worker_pk, cfg).unwrap();
            client.prepare_weight(&q4_w).unwrap();

            // Run 8 sequential 1-row decode steps (consuming all 8 slots of session 1), then step 9 (session 2).
            let mut per_step_qbytes = Vec::new();
            let mut per_step_rbytes = Vec::new();
            for step in 0..9usize {
                let q0 = client.stats().query_bytes;
                let r0 = client.stats().response_bytes;
                client.begin_step(1).unwrap();
                let x: Vec<f32> = (0..k)
                    .map(|i| (((i * 11 + step * 5) % 19) as f32 - 9.0) * 0.125)
                    .collect();
                let got = client.project_rotated(&q4_w, &x, 1).unwrap();
                let want = q4_w
                    .apply_col_quant_rows(&x, 1, ScaleQuantMode::ColMaxNorm7, 10)
                    .unwrap();
                assert_eq!(got.len(), n);
                for c in 0..n {
                    assert!(
                        (got[c] - want[c]).abs() <= 1e-4 * want[c].abs().max(1.0),
                        "step {step} col {c}: got={} want={}",
                        got[c],
                        want[c]
                    );
                }
                per_step_qbytes.push(client.stats().query_bytes - q0);
                per_step_rbytes.push(client.stats().response_bytes - r0);
                if !prestage_next && step < 8 {
                    assert_eq!(
                        client.stats().staged_ksks,
                        1,
                        "steps 0..8 must amortize onto ONE staged KSK (step {step})"
                    );
                }
                if prestage_next && step == 3 {
                    // Cursor reached 4 == R / 2: lookahead staged session 2 in background.
                    assert_eq!(client.stats().staged_ksks, 2);
                }
                if prestage_next && step == 8 {
                    // Step 9 promotes pre-staged session 2 without staging a 3rd session!
                    assert_eq!(client.stats().staged_ksks, 2);
                }
            }
            assert_eq!(client.stats().staged_ksks, 2);
            assert_eq!(client.stats().packed_queries, 9);
            assert_eq!(client.stats().sk_reads, 9);
            // Verify 1-row wire volume is ~8x smaller than an 8-row full query/response.
            let full_q_approx = 24 + (packed_rows * k * STREAM_Q_BITS as usize).div_ceil(8);
            let full_r_approx = 8 + (packed_rows * n * STREAM_Q_BITS as usize).div_ceil(8) + 32;
            assert!(per_step_qbytes[0] * 5 < full_q_approx);
            assert!(per_step_rbytes[0] * 5 < full_r_approx);

            drop(client);
            let summary = handle.join().unwrap();
            assert_eq!(summary.pack_count, 2, "worker must pack only 2 masks across 9 decode steps");
            assert_eq!(summary.reuse_refusals, 0);
        }
    }

    #[test]
    fn dpw_packed_gpu_worker_refuses_reused_subrow_slot() {
        let params = StreamParams::insecure_test(64);
        let crs = [0x33u8; 32];
        let (k, n, packed_rows) = (32usize, 32usize, 4usize);
        let block_cols = default_packed_block_cols(params.n, k, packed_rows).unwrap();
        let w: Vec<i8> = (0..k * n).map(|i| (((i * 5 + 1) % 9) as i8) - 4).collect();
        let iw = IntWeight {
            name: "reuse.test".into(),
            k,
            n,
            w,
            col_scale: vec![1.0f32; n],
            lq: 7,
            col_l2sq_max: (k as u64) * 16,
            wmax: 4,
            col_l1_max: (k as u64) * 4,
            scale_rel_err_rms: 0.0,
        };
        let layer_id = 42u64;
        let (srv, mask_public) =
            PackedStreamServerLayer::setup(&params, &crs, layer_id, &iw, packed_rows, block_cols)
                .unwrap();
        let sketch =
            PackedDirectStreamSketch::build(&srv.public, &iw, &SeedSource::OsEntropy).unwrap();
        let worker_seed = [0x7Cu8; 57];
        let worker_pk = Ed448SigningKey::from_seed(worker_seed).verifying_key().0;

        let mut initial_groups = BTreeMap::new();
        initial_groups.insert(
            1,
            MockGroup {
                layer_id,
                iw: iw.clone(),
                manifest_root: [0x42; 32],
            },
        );
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let handle = mock_dpw_packed_worker_multi(
            listener,
            worker_seed,
            initial_groups,
            HashMap::new(),
            params,
            crs,
            false,
        );

        let cfg = DpwPackedGpuConfig {
            params,
            crs_seed: crs,
            scale_mode: ScaleQuantMode::ColMaxNorm7,
            packed_rows,
            act_bits: 10,
            expected_manifest_root: None,
            qauth: None,
            prestage_next_session: false,
        };
        let mut client =
            DpwPackedGpuClient::connect_pinned(&addr.to_string(), worker_pk, cfg).unwrap();
        let session = StreamSession::new_single(&params, &crs, &SeedSource::OsEntropy).unwrap();
        let ack = client
            .stage_packed_ksk(packed_rows, block_cols, &session)
            .unwrap();

        let x = vec![2i16; k];
        let (q1, p1) = session
            .query_packed_slice_i16(&srv.public, &x, 2, 1)
            .unwrap();
        client
            .query_packed_batch(DpwPackedBatchRequest {
                sid: ack.sid,
                gid: 1,
                scale_mode: ScaleQuantMode::ColMaxNorm7,
                limb_flags: DPW_LIMB_FLAG_I16_FUSED,
                session: &session,
                plp: &srv.public,
                mask_public: &mask_public,
                sketch: &sketch,
                query: &q1,
                pending: p1,
                expected_group_manifest_root: [0x42; 32],
            })
            .expect("first consumption of slot 2 must succeed");

        // Replaying the same row slot 2 on the same (sid, gid) MUST be refused by the worker.
        let session_replay = StreamSession::new_single(&params, &crs, &SeedSource::OsEntropy).unwrap();
        let (q2, p2) = session_replay
            .query_packed_slice_i16(&srv.public, &x, 2, 1)
            .unwrap();
        let err = client
            .query_packed_batch(DpwPackedBatchRequest {
                sid: ack.sid,
                gid: 1,
                scale_mode: ScaleQuantMode::ColMaxNorm7,
                limb_flags: DPW_LIMB_FLAG_I16_FUSED,
                session: &session_replay,
                plp: &srv.public,
                mask_public: &mask_public,
                sketch: &sketch,
                query: &q2,
                pending: p2,
                expected_group_manifest_root: [0x42; 32],
            })
            .unwrap_err();
        assert!(
            err.to_string().contains("packed mask row already consumed"),
            "unexpected error on slot reuse: {err}"
        );

        drop(client);
        let summary = handle.join().unwrap();
        assert_eq!(summary.reuse_refusals, 1);
    }

    /// Live C++ `llama-dark-pouw-worker` <-> Rust `DpwPackedGpuClient` end-to-end check on a real
    /// `27B-mtp` GGUF (`blk.64` `Q4_0` single + `+`-fused weights): verifies bit-exact Rust/C++
    /// `Q4_0` `w_digest` + `col_scales` SHA-256 parity, 8-step `R = 8` sub-row `StreamSession`
    /// amortization (`1` KSK + `1` mask pack + `8x` wire cut + exact decryption parity), and
    /// fail-closed C++ worker rejection (`"packed mask row already consumed"`) on slot replay.
    #[test]
    #[ignore = "requires DPW_LIVE_WORKER_BIN and DPW_LIVE_27B_GGUF"]
    fn dpw_packed_gpu_live_cpp_worker_q4_0_and_subrow_slot_e2e() {
        use std::fs::File;
        use std::io::BufReader;
        use std::process::{Child, Command, Stdio};

        use crate::bonsai_engine::BonsaiFusedProj;
        use crate::gguf_import::{GgufHeader, PrismHadamardMeta};

        struct KillChild(Child);
        impl Drop for KillChild {
            fn drop(&mut self) {
                let _ = self.0.kill();
                let _ = self.0.wait();
            }
        }

        let worker_bin = std::env::var("DPW_LIVE_WORKER_BIN").expect("DPW_LIVE_WORKER_BIN");
        let gguf_path = std::env::var("DPW_LIVE_27B_GGUF").expect("DPW_LIVE_27B_GGUF");
        let dir = tempfile::tempdir().unwrap();
        let port_file = dir.path().join("worker.port");
        let key_file = dir.path().join("worker.key");
        let worker_seed = [0x4Du8; 57];
        std::fs::write(&key_file, worker_seed).unwrap();
        let worker_pk = Ed448SigningKey::from_seed(worker_seed).verifying_key().0;

        let child = Command::new(&worker_bin)
            .args([
                "--model",
                &gguf_path,
                "--host",
                "127.0.0.1",
                "--port",
                "0",
                "--port-file",
                port_file.to_str().unwrap(),
                "--key-file",
                key_file.to_str().unwrap(),
                "--no-prestage",
                "--once",
            ])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("spawn llama-dark-pouw-worker");
        let _guard = KillChild(child);

        let mut port = None;
        for _ in 0..200 {
            if let Ok(s) = std::fs::read_to_string(&port_file) {
                if let Ok(p) = s.trim().parse::<u16>() {
                    if p > 0 {
                        port = Some(p);
                        break;
                    }
                }
            }
            thread::sleep(Duration::from_millis(25));
        }
        let port = port.expect("worker failed to publish listening port");

        // Load real Q4_0 blk.64 weights directly from the 27B-mtp GGUF.
        let mut f = BufReader::new(File::open(&gguf_path).unwrap());
        let header = GgufHeader::read(&mut f).unwrap();
        let hadamard = header.hadamard.clone().unwrap_or_default();
        assert!(header.mtp_head_is_supported(64));
        let w_k = BonsaiPtq1Weight::load(&header, &mut f, "blk.64.attn_k.weight", &hadamard).unwrap();
        let w_v = BonsaiPtq1Weight::load(&header, &mut f, "blk.64.attn_v.weight", &hadamard).unwrap();
        assert_eq!(w_k.quant, BonsaiWeightQuant::Q4_0);
        assert_eq!(w_v.quant, BonsaiWeightQuant::Q4_0);
        let fused_kv = BonsaiFusedProj::fuse(vec![w_k.clone(), w_v]).unwrap();
        assert_eq!(fused_kv.weight.quant, BonsaiWeightQuant::Q4_0);
        let _ = PrismHadamardMeta::default();

        let cfg = DpwPackedGpuConfig {
            params: StreamReinsPireProfile::Everyday80.params(),
            crs_seed: STREAM_CRS,
            scale_mode: ScaleQuantMode::ColMaxNorm7,
            packed_rows: 8,
            act_bits: 10,
            expected_manifest_root: None,
            qauth: None,
            prestage_next_session: false,
        };
        let mut client =
            DpwPackedGpuClient::connect_pinned(&format!("127.0.0.1:{port}"), worker_pk, cfg)
                .expect("connect to live C++ worker");

        // 1. Register single & '+'-fused real Q4_0 blk.64 weights (proves exact Rust <-> C++ digest & col_scales SHA-256).
        client.prepare_weight(&w_k).expect("register real blk.64.attn_k Q4_0");
        client
            .prepare_weight(&fused_kv.weight)
            .expect("register real fused blk.64.attn_k+attn_v Q4_0");

        // 2. Execute 8 sequential 1-row decode steps over ONE R=8 StreamSession on live GPU worker.
        let mut step_pack_ms = Vec::new();
        let mut step_qbytes = Vec::new();
        let mut step_rbytes = Vec::new();
        for step in 0..8usize {
            let q0 = client.stats().query_bytes;
            let r0 = client.stats().response_bytes;
            let p0 = client.stats().total_pack_ms;
            client.begin_step(1).unwrap();
            let x: Vec<f32> = (0..w_k.k)
                .map(|i| (((i * 13 + step * 7) % 23) as f32 - 11.0) * 0.0625)
                .collect();
            let got = client.project_rotated(&w_k, &x, 1).unwrap();
            let want = w_k
                .apply_col_quant_rows(&x, 1, ScaleQuantMode::ColMaxNorm7, 10)
                .unwrap();
            assert_eq!(got.len(), w_k.n);
            for c in 0..w_k.n {
                assert!(
                    (got[c] - want[c]).abs() <= 1e-4 * want[c].abs().max(1.0),
                    "live C++ Q4_0 sub-row step {step} col {c}: got={} want={}",
                    got[c],
                    want[c]
                );
            }
            step_qbytes.push(client.stats().query_bytes - q0);
            step_rbytes.push(client.stats().response_bytes - r0);
            step_pack_ms.push(client.stats().total_pack_ms - p0);
        }
        assert_eq!(client.stats().staged_ksks, 1, "all 8 decode steps must share 1 staged KSK");
        assert_eq!(client.stats().packed_queries, 8);
        assert_eq!(client.stats().rejected_queries, 0);
        assert_eq!(client.stats().sk_reads, 8);
        assert!(step_pack_ms[0] > 0.0, "step 0 packs the R=8 mask");
        for step in 1..8 {
            assert_eq!(step_pack_ms[step], 0.0, "step {step} must reuse cached mask with 0 ms pack");
        }

        // 3. Replay an already-consumed slot on the live C++ worker -> MUST fail closed!
        let replay_sess = StreamSession::new_single(
            &StreamReinsPireProfile::Everyday80.params(),
            &STREAM_CRS,
            &SeedSource::OsEntropy,
        )
        .unwrap();
        let reg = client.groups.get(&w_k.name).unwrap();
        let (gid, plp, mask_pub, group_mroot) = (
            reg.gid,
            reg.plp,
            reg.mask_public.clone(),
            reg.group_manifest_root,
        );
        let ack = client.stage_packed_ksk(8, plp.block_cols, &replay_sess).unwrap();
        let x_i16 = vec![3i16; w_k.k];
        let (q_ok, p_ok) = replay_sess.query_packed_slice_i16(&plp, &x_i16, 3, 1).unwrap();
        let sk_copy = PackedDirectStreamSketch::build(
            &plp,
            &w_k.to_col_max_norm7_int_weight().unwrap(),
            &SeedSource::OsEntropy,
        )
        .unwrap();
        client
            .query_packed_batch(DpwPackedBatchRequest {
                sid: ack.sid,
                gid,
                scale_mode: ScaleQuantMode::ColMaxNorm7,
                limb_flags: DPW_LIMB_FLAG_I16_FUSED,
                session: &replay_sess,
                plp: &plp,
                mask_public: &mask_pub,
                sketch: &sk_copy,
                query: &q_ok,
                pending: p_ok,
                expected_group_manifest_root: group_mroot,
            })
            .expect("first slot 3 query succeeds");
        let replay_sess2 = StreamSession::new_single(
            &StreamReinsPireProfile::Everyday80.params(),
            &STREAM_CRS,
            &SeedSource::OsEntropy,
        )
        .unwrap();
        let (q_dup, p_dup) = replay_sess2.query_packed_slice_i16(&plp, &x_i16, 3, 1).unwrap();
        let err = client
            .query_packed_batch(DpwPackedBatchRequest {
                sid: ack.sid,
                gid,
                scale_mode: ScaleQuantMode::ColMaxNorm7,
                limb_flags: DPW_LIMB_FLAG_I16_FUSED,
                session: &replay_sess2,
                plp: &plp,
                mask_public: &mask_pub,
                sketch: &sk_copy,
                query: &q_dup,
                pending: p_dup,
                expected_group_manifest_root: group_mroot,
            })
            .unwrap_err();
        assert!(
            err.to_string().contains("packed mask row already consumed"),
            "live C++ worker must refuse reused sub-row slot, got: {err}"
        );
        eprintln!(
            "LIVE_CPP_Q4_SUBROW_PASS: backend={} 8_steps_staged_ksks=1 step0_pack_ms={:.1} step1_7_pack_ms=0.0 query_B={} resp_B={} replay_refused=true",
            client.worker_info.backend,
            step_pack_ms[0],
            step_qbytes[0],
            step_rbytes[0],
        );
    }
}
