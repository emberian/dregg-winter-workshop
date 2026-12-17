// SPDX-License-Identifier: AGPL-3.0-or-later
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
//! - `DPW_MSG_QUERY_PACKED_MULTI (19)`: one barrier of `1..=8` independent packed queries plus the
//!   `DTIK0001` ticks paying the previous barrier, in one round trip. The worker refuses a barrier
//!   while the one before it is unpaid, so the client still pays only after its pre-decrypt checks.
//! - `DPW_MSG_HELLO` carries the worker's `1,312 B` `ML-DSA-44` key once; with
//!   `DPW_HELLO_FLAG_COMPACT_RECEIPTS` stream receipts omit it (`2,823 B` instead of `4,135 B`) and
//!   the client rebuilds the self-contained `WorkerStreamReceipt`.

pub(crate) mod registration;
pub mod private_replay;

use std::collections::HashMap;
use std::io::{Read, Write};
use std::net::{Shutdown, TcpStream, ToSocketAddrs};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::proof_freivalds::weight_digest_i8;
use dark_pouw::stream_reinspire::sketch_io::PackedSketchRecord;
use dark_pouw::stream_reinspire::{
    default_packed_block_cols, pack_bits, KskUpload,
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
use dregg_onion::blind_stream::{BlindRoute, BlindStreamClient, BlindStreamConfig};
use dreggference_wire::tab_voucher::{
    Digest32 as TabDigest32, TabTickFrame, DEFAULT_MAX_STEP_TICKS, TAB_TICK_WIRE_BYTES,
};
use sha2::{Digest as Sha2Digest, Sha256};

use crate::binwire::PayTabTickBinResp;
use crate::channel::PqTabPayer;
use crate::row_bucket::{pad_rows_repeat_last, pad_speculative_rows_to_bucket, RowBucket};
use crate::slot_clock::SlotClock;
use crate::verified_receipt::{ReceiptExpectation, VerifiedPayment, VerifiedReceipt};
use crate::bonsai_engine::{
    public_balanced_radix_plan_i16, split_balanced_radix_i16, BonsaiProjStats,
    BonsaiProjectionBackend, BonsaiPtq1Weight, BonsaiWeightQuant,
};
use crate::dsketch::{
    validate_packed_record, DsketchReader, SketchBank, SketchBankError, SketchMacKey,
};
use crate::gguf_import::{
    quantize_activations_absmax, quantize_ptq1_columns, quantize_q4_0_columns,
    recombine_balanced_radix_i128, ScaleQuantMode,
};
use crate::http_node::STREAM_CRS;
use crate::inference::InferenceError;
use crate::worker_ed448::{
    WorkerQueryAuth, WorkerStreamReceipt, WORKER_QAUTH_WIRE_BYTES,
    WORKER_STREAM_RECEIPT_COMPACT_WIRE_BYTES, WORKER_STREAM_RECEIPT_WIRE_BYTES,
};
use dreggference_wire::mldsa44::MLDSA44_PK_LEN;

pub mod cpp_header;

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
pub const DPW_MSG_QUERY_PACKED_MULTI: u32 = 19;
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
/// Trailing byte of the `DPW_MSG_REGISTER_TAB_VERIFIER` reply, sent only when non-zero: this
/// connection does not hold the tab's barrier credit on the worker and claims it by delivering a
/// tick the worker has not seen (the registration alone is a bearer token).
pub const DPW_TAB_REG_FLAG_CLAIM_REQUIRED: u8 = 0x01;
pub const DPW_PACKED_QFLAG_ROW_SLICE: u8 = 0x02;

/// `DPW_MSG_QUERY_PACKED_MULTI` limits and header sizes.
pub const DPW_MULTI_MAX_QUERIES: usize = 8;
pub const DPW_MULTI_MAX_TICKS: usize = 4;
pub const DPW_MULTI_HEADER_BYTES: usize = 1 + 1 + 2 + 8;
pub const DPW_MULTI_REPLY_HEADER_BYTES: usize = 1 + 1 + 2 + 4 + 4 + 8;

/// Optional flags word after the `DPW_MSG_HELLO` wire version.
pub const DPW_HELLO_FLAG_COMPACT_RECEIPTS: u32 = 0x01;

/// `has_stream_receipt` byte of a packed query reply.
pub const DPW_STREAM_RECEIPT_NONE: u8 = 0;
pub const DPW_STREAM_RECEIPT_FULL: u8 = 1;
pub const DPW_STREAM_RECEIPT_COMPACT: u8 = 2;

const DPW_MAX_CTRL_FRAME_BYTES: usize = 64 * 1024;
const DPW_READ_CHUNK_BYTES: usize = 1024 * 1024;
const DPW_CONNECT_TIMEOUT: Duration = Duration::from_secs(15);
const DPW_DEFAULT_IO_TIMEOUT: Duration = Duration::from_secs(30);
const STREAM_OPERAND_LEAF_ENTRIES: usize = 65_536;
const STREAM_TAG_OPERAND_LEAF: &[u8] = b"dark-pouw/operand-leaf/v1";
const STREAM_TAG_OPERAND: &[u8] = b"dark-pouw/operand/v1";

fn client_err(msg: impl Into<String>) -> InferenceError {
    InferenceError::BlindHook(msg.into())
}

fn load_validated_packed_record(
    reader: &mut DsketchReader,
    name: &str,
    params: &StreamParams,
    crs: &Digest,
    layer: u64,
    iw: &IntWeight,
    packed_rows: usize,
) -> Result<PackedSketchRecord, InferenceError> {
    let rec = reader
        .load_packed(name)
        .map_err(|e| client_err(format!("load DRGSKT04 entry {name:?}: {e}")))?;
    validate_packed_record(&rec, params, crs, layer, iw, packed_rows)
        .map_err(|e| client_err(format!("validate DRGSKT04 entry {name:?}: {e}")))?;
    Ok(rec)
}

/// Convert [`ScaleQuantMode`] to `(wire_mode, wire_bits)` matching `dark-pouw/stream_reinspire_constants.h`.
pub fn scale_mode_to_wire(mode: ScaleQuantMode) -> Result<(u8, u8), InferenceError> {
    let _ = mode.q_max().map_err(InferenceError::Gguf)?;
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

/// Fake-worker side of the test harness; production reads go through
/// [`read_dpw_stream_frame_bounded`], which also bounds each socket read.
#[cfg(test)]
fn read_dpw_frame_bounded<R: Read>(
    r: &mut R,
    max_len: usize,
) -> Result<(u32, Vec<u8>), InferenceError> {
    read_dpw_frame_bounded_at(r, max_len, Instant::now() + DPW_DEFAULT_IO_TIMEOUT)
}

#[cfg(test)]
fn read_dpw_frame_bounded_at<R: Read>(
    r: &mut R,
    max_len: usize,
    deadline: Instant,
) -> Result<(u32, Vec<u8>), InferenceError> {
    read_dpw_frame_bounded_inner(r, max_len, deadline, Instant::now, |_, _| Ok(()))
}

fn read_dpw_stream_frame_bounded(
    stream: &mut DpwPackedStream,
    max_len: usize,
) -> Result<(u32, Vec<u8>), InferenceError> {
    read_dpw_frame_bounded_inner(
        stream,
        max_len,
        Instant::now() + DPW_DEFAULT_IO_TIMEOUT,
        Instant::now,
        |stream, remaining| stream.set_read_timeout(Some(remaining)),
    )
}

fn read_dpw_exact_deadline<R: Read>(
    r: &mut R,
    mut buf: &mut [u8],
    deadline: Instant,
    now: &mut impl FnMut() -> Instant,
    prepare_read: &mut impl FnMut(&mut R, Duration) -> std::io::Result<()>,
) -> Result<(), InferenceError> {
    while !buf.is_empty() {
        let remaining = deadline.saturating_duration_since(now());
        if remaining.is_zero() {
            return Err(client_err("DPW1 frame read deadline exceeded"));
        }
        prepare_read(r, remaining)?;
        match r.read(buf) {
            Ok(0) => {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::UnexpectedEof,
                    "DPW1 frame ended before its declared length",
                )
                .into());
            }
            Ok(n) => {
                let (_, rest) = buf.split_at_mut(n);
                buf = rest;
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e.into()),
        }
        if now() >= deadline {
            return Err(client_err("DPW1 frame read deadline exceeded"));
        }
    }
    Ok(())
}

fn read_dpw_frame_bounded_inner<R: Read>(
    r: &mut R,
    max_len: usize,
    deadline: Instant,
    mut now: impl FnMut() -> Instant,
    mut prepare_read: impl FnMut(&mut R, Duration) -> std::io::Result<()>,
) -> Result<(u32, Vec<u8>), InferenceError> {
    let mut hdr = [0u8; 16];
    read_dpw_exact_deadline(r, &mut hdr, deadline, &mut now, &mut prepare_read)?;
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
        read_dpw_exact_deadline(
            r,
            &mut payload[old_len..old_len + step],
            deadline,
            &mut now,
            &mut prepare_read,
        )?;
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
    /// The `ML-DSA-44` key itself, checked against `mldsa44_pk_hash`; compact receipts are rebuilt with it.
    pub mldsa44_pk: [u8; MLDSA44_PK_LEN],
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
    /// The worker operator's on-chain `OperatorNodeIdentity.mldsa44_pk_hash`. When set, HELLO must
    /// present exactly this key, and an all-zero pin is refused: `OPEN_BOND_DISPUTE` cannot slash an
    /// operator without one.
    pub expected_mldsa44_pk_hash: Option<[u8; 32]>,
    /// Ask the worker for compact stream receipts (its `ML-DSA-44` key arrives once, in HELLO).
    pub compact_receipts: bool,
    /// Send each projection's packed queries as one `DPW_MSG_QUERY_PACKED_MULTI` barrier that also
    /// carries the ticks for the previous barrier (one round trip instead of query + tick).
    pub barrier_multi: bool,
    /// Pad every projection's row count to this bucket before encryption, so the worker does not
    /// learn how many speculative drafts a round accepted.
    pub row_bucket: RowBucket,
    /// Live slot for `QAUTH.min_slot` and receipt freshness; `None` uses `qauth.current_slot`.
    pub slot_clock: Option<SlotClock>,
    /// Synthetic unit tests only. Production library builds have no unbacked-payment escape hatch.
    #[cfg(test)]
    pub(crate) allow_unbacked_dev_payment: bool,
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
            expected_mldsa44_pk_hash: None,
            compact_receipts: true,
            barrier_multi: true,
            row_bucket: RowBucket::default(),
            slot_clock: None,
            #[cfg(test)]
            allow_unbacked_dev_payment: false,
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
        if self.qauth.is_some() && self.expected_mldsa44_pk_hash.is_none() {
            return Err(client_err(
                "QAUTH receipts require the operator's nonzero ML-DSA-44 pin",
            ));
        }
        if self.expected_mldsa44_pk_hash == Some([0u8; 32]) {
            return Err(client_err("operator ML-DSA-44 pin must be nonzero"));
        }
        Ok(())
    }

    fn unbacked_dev_payment_allowed(&self) -> bool {
        #[cfg(test)]
        {
            self.allow_unbacked_dev_payment
        }
        #[cfg(not(test))]
        {
            false
        }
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
    /// Ticks released ahead of the next answer because the worker asked this connection to show
    /// the escrow's `PayWord` chain and no re-presented tick did. The fee of the answers that
    /// follow is counted against them first.
    pub claim_ticks: u32,
}

/// The payer of a `DRGTAB01` escrow attached to [`DpwPackedGpuClient`]: owes `fee_per_query` per
/// packed query and releases the `108 B` `DTIK0001` [`TabTickFrame`]s covering it strictly AFTER
/// the query passes the Ed448 receipt and pre-decrypt [`PackedDirectStreamSketch`] checks. A
/// rejected query owes nothing. A session bound to a file records each release there first.
/// Releases one write of the session file covers by default in the CLI. The exact released
/// position is stored separately, so a hard crash never turns the unused lease into worker revenue.
pub const DEFAULT_TAB_SYNC_LEASE_TICKS: u32 = crate::channel::MAX_TAB_SYNC_LEASE_TICKS;

pub struct DpwPackedTabPayer {
    session: PqTabPayer,
    fee_per_query: u64,
    sent_ticks: u32,
    confirmed_ticks: u32,
    blocked_on_tamper: u32,
    last_tick: Option<TabTickFrame>,
    last_ack: Option<PayTabTickBinResp>,
    open_attestation: Option<DpwTabOpenAttestation>,
    /// Ticks released for a verified barrier and recorded in the session, not yet delivered: they
    /// ride on the next `DPW_MSG_QUERY_PACKED_MULTI`, or [`DpwPackedGpuClient::settle_pending_ticks`].
    pending: Vec<TabTickFrame>,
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
            pending: Vec::new(),
        })
    }

    // The blocking DPW client admits work before signing or sending it. A
    // verified answer can then be paid without waiting on replenishment.
    fn await_release(&mut self, fee: u64) -> Result<(), InferenceError> {
        loop {
            match self.session.check_release(fee) {
                Ok(()) => return Ok(()),
                Err(crate::channel::PqTabSessionError::RefillPending(wait)) => std::thread::sleep(wait),
                Err(e) => return Err(client_err(format!("tab admission failed: {e}"))),
            }
        }
    }

    /// Present `att` (issued for this escrow's terms and the worker's key) when attaching, as a
    /// worker that pins Tab attestors requires.
    pub fn with_open_attestation(mut self, att: DpwTabOpenAttestation) -> Self {
        self.open_attestation = Some(att);
        self
    }

    /// Let the session file cover up to 16 releases per write ([`PqTabPayer::with_release_lease`])
    /// instead of one, while recording the exact released position separately from the lease.
    /// [`DpwPackedGpuClient::settle_pending_ticks`] hands the unused part back.
    pub fn with_release_lease(mut self, ticks: u32) -> Self {
        self.session.set_release_lease(ticks);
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

    /// Ticks released and owed to the worker but not yet delivered to it.
    #[inline]
    pub fn pending_ticks(&self) -> usize {
        self.pending.len()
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

/// Public slash evidence captured when an already verified worker receipt is followed by a sketch
/// rejection. The private sketch probes are deliberately excluded; a watchtower can adjudicate from
/// the signed query, KSK, response, QAUTH and receipt.
#[derive(Clone)]
pub struct DpwPackedGpuSlashEvidence {
    pub gid: u64,
    pub layer_idx: u64,
    pub query: PackedStreamBatchQuery,
    pub ksk: KskUpload,
    pub response: PackedStreamResponse,
    pub qauth: WorkerQueryAuth,
    pub receipt: WorkerStreamReceipt,
    pub reject: StreamReject,
}

impl DpwPackedGpuSlashEvidence {
    /// Self-contained JSON form for `--dispute-evidence-out`: every signed or public byte a
    /// watchtower needs to recompute the honest response and open the case. `params` is the
    /// session geometry the KSK upload was encoded under.
    pub fn to_json(&self, params: &StreamParams) -> serde_json::Value {
        let hex = crate::channel::hex_encode;
        serde_json::json!({
            "format": "DRGPKEV1",
            "gid": self.gid,
            "layer_idx": self.layer_idx,
            "reject": format!("{:?}", self.reject),
            "worker_hex": hex(self.receipt.worker.as_bytes()),
            "channel_hex": hex(&self.receipt.channel),
            "seq": self.receipt.seq,
            "issued_slot": self.receipt.issued_slot,
            "fee": self.receipt.fee,
            "y_root_hex": hex(&self.receipt.y_root),
            "b_star_root_hex": hex(&self.receipt.b_star_root),
            "receipt_digest_hex": hex(&self.receipt.digest()),
            "receipt_wire_hex": hex(&self.receipt.to_bytes()),
            "qauth_wire_hex": hex(&self.qauth.to_bytes()),
            "query_wire_hex": hex(&self.query.to_bytes()),
            "ksk_wire_hex": hex(&self.ksk.to_bytes(params)),
            "response_wire_hex": hex(&self.response.to_bytes()),
        })
    }
}

/// Verified & decrypted result of [`DpwPackedGpuClient::query_packed_batch`]. Not `Clone`: its
/// [`VerifiedPayment`] pays for this one response at most once.
#[derive(Debug)]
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
    /// The verified receipt bound to this response's sketch-verified output: the capability the
    /// payment gate consumes. `None` only for a non-paying, unpinned client.
    pub verified_payment: Option<VerifiedPayment>,
    /// Post-verify `DPW_MSG_PAY_TAB_TICK` acknowledgement when a [`DpwPackedTabPayer`] is attached.
    pub tab_tick_ack: Option<PayTabTickBinResp>,
    pub scan_ms: f64,
    pub wait_pack_ms: f64,
    pub pack_ms: f64,
}

/// A packed query payload ready for the wire, with what its reply is checked against.
struct PreparedPackedQuery {
    payload: Vec<u8>,
    query_sha256: [u8; 32],
    qauth: Option<WorkerQueryAuth>,
    max_reply_bytes: usize,
}

/// Accumulated client telemetry for [`DpwPackedGpuClient`].
#[derive(Clone, Debug, Default)]
pub struct DpwPackedGpuStats {
    pub staged_ksks: u64,
    pub packed_queries: u64,
    /// `DPW_MSG_QUERY_PACKED_MULTI` barriers sent (each holds one or more of `packed_queries`).
    pub multi_barriers: u64,
    /// Stream receipts that arrived without the `ML-DSA-44` key and were rebuilt from HELLO's copy.
    pub compact_stream_receipts: u64,
    /// Packed records loaded and verified from the attached DRGSKT04 cache.
    pub dsketch_hits: u64,
    /// Authenticated projection reads after registration, one per projection
    /// even if the query needs several limbs or row slices.
    pub dsketch_projection_reads: u64,
    /// Largest decoded file record held across the queries of one projection.
    /// Excludes scales, index, temporary decode buffers, session and model.
    pub dsketch_largest_projection_bytes: usize,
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
    /// Connection-local `DPW1` group handle (`1..=m`) sent on the wire.
    gid: u64,
    /// Canonical 0-based `ModelManifest` index (`0..m`) signed into `WorkerStreamReceipt.matrix_idx`.
    canonical_manifest_idx: u32,
    scale_mode: ScaleQuantMode,
    col_scale: Vec<f32>,
    group_manifest_root: [u8; 32],
    verifier: RegisteredVerifier,
}

/// The ordinary file cache already authenticates a complete, indexed record.
/// Keep its pin across projections, including while a registration batch is
/// awaiting acknowledgements. Non-file and rotating-bank groups stay resident.
enum RegisteredVerifier {
    Resident(Box<PackedSketchRecord>),
    Indexed { digest: [u8; 32] },
}

impl RegisteredVerifier {
    #[cfg(test)]
    fn resident(&self) -> &PackedSketchRecord {
        match self {
            Self::Resident(r) => r,
            Self::Indexed { .. } => panic!("expected a resident verification record"),
        }
    }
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

/// The sessions of activation limbs `1..` that ride along one limb-0 session (`parent_sid`): limb
/// `p` queries `limbs[p - 1]` at the row slots limb 0 takes on its own session. Each is an
/// independent `StreamSession`, so no mask or key is shared between limbs, and each is staged
/// once and then serves every matrix of every step its parent serves.
#[derive(Default)]
struct StepLimbSessions {
    parent_sid: u64,
    limbs: Vec<ActivePrestagedPackedSession>,
}

enum DpwPackedStream {
    DirectTcp(TcpStream),
    BlindTunnel(BlindStreamClient),
}

impl Read for DpwPackedStream {
    fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
        match self {
            Self::DirectTcp(stream) => stream.read(out),
            Self::BlindTunnel(stream) => stream.read(out),
        }
    }
}

impl Write for DpwPackedStream {
    fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
        match self {
            Self::DirectTcp(stream) => stream.write(data),
            Self::BlindTunnel(stream) => stream.write(data),
        }
    }

    fn flush(&mut self) -> std::io::Result<()> {
        match self {
            Self::DirectTcp(stream) => stream.flush(),
            Self::BlindTunnel(stream) => stream.flush(),
        }
    }
}

impl DpwPackedStream {
    fn set_read_timeout(&self, timeout: Option<Duration>) -> std::io::Result<()> {
        match self {
            Self::DirectTcp(stream) => stream.set_read_timeout(timeout),
            Self::BlindTunnel(stream) => stream.set_read_timeout(timeout),
        }
    }

    fn set_write_timeout(&self, timeout: Option<Duration>) -> std::io::Result<()> {
        match self {
            Self::DirectTcp(stream) => stream.set_write_timeout(timeout),
            Self::BlindTunnel(stream) => stream.set_write_timeout(timeout),
        }
    }

    fn shutdown(&mut self, how: Shutdown) -> std::io::Result<()> {
        match self {
            Self::DirectTcp(stream) => stream.shutdown(how),
            Self::BlindTunnel(stream) => stream.shutdown(how),
        }
    }
}

/// Self-contained `DPW1` binary framing client for GPU `llama-dark-pouw-worker` S4 multi-row packed
/// `StreamReinsPIRe`, per-column `PTQ1_0`/`Q4_0` scales, and `108 B` `DTIK0001` PayWord ticks.
pub struct DpwPackedGpuClient {
    stream: DpwPackedStream,
    broken: bool,
    before_send: Option<Box<dyn FnMut(u32, &[u8]) -> Result<(), InferenceError> + Send>>,
    recovery: Option<private_replay::Hooks>,
    pub cfg: DpwPackedGpuConfig,
    pub worker_info: DpwPackedWorkerInfo,
    groups: HashMap<String, RegisteredLocalPackedGroup>,
    dsketch: Option<(PathBuf, DsketchReader, SketchMacKey)>,
    /// `--sketch-bank`: verify every registered group through its file-backed multi-slot bank.
    sketch_bank: Option<(PathBuf, SketchMacKey)>,
    /// Open bank of each registered group, by group id.
    banks: HashMap<u64, SketchBank>,
    active_prestaged: Option<ActivePrestagedPackedSession>,
    next_prestaged: Option<ActivePrestagedPackedSession>,
    /// Limb sessions of `active_prestaged`, staged when a projection first splits into that limb.
    active_limbs: StepLimbSessions,
    /// Limb sessions staged ahead with `next_prestaged`.
    next_limbs: StepLimbSessions,
    tab_payer: Option<DpwPackedTabPayer>,
    /// Connection-local `DPW1` group handle (`1, 2, ...`), distinct from 0-based `ModelManifest` index.
    next_gid: u64,
    /// Next auto-assigned 0-based canonical `ModelManifest` index (`0, 1, ..., m - 1`).
    next_manifest_idx: u32,
    /// Canonical 0-based `ModelManifest` index per weight name (seeded from provenance or registration order).
    manifest_indices: HashMap<String, u32>,
    next_sid: u64,
    next_qauth_seq: u64,
    last_receipt_seq: u64,
    pub last_receipt: Option<WorkerReceipt>,
    pub last_stream_receipt: Option<WorkerStreamReceipt>,
    // Moved out of the sole R1 batch before its plaintext buffers are dropped.
    verified_projection: Option<Box<(WorkerStreamReceipt, VerifiedPayment)>>,
    pending_slash_evidence: Vec<DpwPackedGpuSlashEvidence>,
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
        let mut last_error = None;
        let mut connected = None;
        for socket_addr in addr.to_socket_addrs()? {
            match TcpStream::connect_timeout(&socket_addr, DPW_CONNECT_TIMEOUT) {
                Ok(stream) => {
                    connected = Some(stream);
                    break;
                }
                Err(e) => last_error = Some(e),
            }
        }
        let stream = connected.ok_or_else(|| {
            last_error.unwrap_or_else(|| {
                std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    "DPW1 worker address resolved to no socket addresses",
                )
            })
        })?;
        Self::from_stream_pinned(stream, expected_worker_pubkey, cfg)
    }

    /// Perform `DPW_MSG_HELLO` over an already-connected [`TcpStream`] with strict Ed448 key pinning.
    pub fn from_stream_pinned(
        stream: TcpStream,
        expected_worker_pubkey: [u8; ED448_PUBLIC_KEY_LEN],
        cfg: DpwPackedGpuConfig,
    ) -> Result<Self, InferenceError> {
        let _ = stream.set_nodelay(true);
        Self::from_transport_pinned(DpwPackedStream::DirectTcp(stream), expected_worker_pubkey, cfg)
    }

    /// Connect to the worker of `route` through two pinned `DRGBLND1` relays, then run the same
    /// `DPW_MSG_HELLO` and all later binary frames over the encrypted tunnel byte stream.
    pub fn connect_blind_pinned(
        route: &BlindRoute<'_>,
        expected_worker_pubkey: [u8; ED448_PUBLIC_KEY_LEN],
        cfg: DpwPackedGpuConfig,
    ) -> Result<Self, InferenceError> {
        let stream = BlindStreamClient::connect(route, &BlindStreamConfig::default())
            .map_err(|e| client_err(format!("DRGBLND1 connect: {e}")))?;
        Self::from_transport_pinned(DpwPackedStream::BlindTunnel(stream), expected_worker_pubkey, cfg)
    }

    fn from_transport_pinned(
        mut stream: DpwPackedStream,
        expected_worker_pubkey: [u8; ED448_PUBLIC_KEY_LEN],
        cfg: DpwPackedGpuConfig,
    ) -> Result<Self, InferenceError> {
        cfg.validate()?;
        Ed448VerifyingKey::from_bytes(expected_worker_pubkey)
            .map_err(|_| client_err("pinned DPW1 worker Ed448 pubkey is non-canonical or small-order"))?;
        stream.set_read_timeout(Some(DPW_DEFAULT_IO_TIMEOUT))?;
        stream.set_write_timeout(Some(DPW_DEFAULT_IO_TIMEOUT))?;

        let mut hello = DPW_WIRE_VERSION.to_le_bytes().to_vec();
        if cfg.compact_receipts {
            hello.extend_from_slice(&DPW_HELLO_FLAG_COMPACT_RECEIPTS.to_le_bytes());
        }
        write_dpw_frame(&mut stream, DPW_MSG_HELLO, &hello)?;
        let (rtype, reply) = read_dpw_stream_frame_bounded(&mut stream, DPW_MAX_CTRL_FRAME_BYTES)?;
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
        let mldsa44_pk = read_arr::<MLDSA44_PK_LEN>(&reply, &mut off)
            .map_err(|_| client_err("DPW1 worker HELLO is missing its ML-DSA-44 public key"))?;
        if off != reply.len() {
            return Err(client_err("DPW1 trailing bytes in HELLO reply"));
        }
        Ed448VerifyingKey::from_bytes(worker_pubkey)
            .map_err(|_| client_err("DPW1 worker HELLO Ed448 pubkey is non-canonical or small-order"))?;
        if worker_pubkey != expected_worker_pubkey {
            return Err(client_err("DPW1 worker Ed448 pubkey mismatch against pinned key"));
        }
        let pk_hash: [u8; 32] = Sha256::digest(mldsa44_pk).into();
        if pk_hash != mldsa44_pk_hash {
            return Err(client_err("DPW1 worker HELLO ML-DSA-44 key does not hash to its announced pin"));
        }
        if let Some(pin) = cfg.expected_mldsa44_pk_hash {
            if pin == [0u8; 32] {
                return Err(client_err(
                    "worker operator has no on-chain ML-DSA-44 pin: its receipts cannot open a bond dispute",
                ));
            }
            if pin != mldsa44_pk_hash {
                return Err(client_err(
                    "DPW1 worker ML-DSA-44 key does not match its operator's on-chain pin",
                ));
            }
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
            before_send: None,
            recovery: None,
            cfg,
            worker_info: DpwPackedWorkerInfo {
                backend,
                worker_pubkey,
                manifest_root,
                mldsa44_pk_hash,
                mldsa44_pk,
            },
            groups: HashMap::new(),
            dsketch: None,
            sketch_bank: None,
            banks: HashMap::new(),
            active_prestaged: None,
            next_prestaged: None,
            active_limbs: StepLimbSessions::default(),
            next_limbs: StepLimbSessions::default(),
            tab_payer: None,
            next_gid: 1,
            next_manifest_idx: 0,
            manifest_indices: HashMap::new(),
            next_sid: 1,
            next_qauth_seq: 1,
            last_receipt_seq: 0,
            last_receipt: None,
            last_stream_receipt: None,
            verified_projection: None,
            pending_slash_evidence: Vec::new(),
            stats: DpwPackedGpuStats::default(),
        })
    }

    /// Run a local authorization step against the exact DPW payload before
    /// writing it. The callback may persist a pending decision or ask a
    /// wallet. An error retires this connection, including its private
    /// query state, without sending the frame. The callback must finish its
    /// own durability work before returning success.
    pub fn set_before_send(
        &mut self,
        hook: impl FnMut(u32, &[u8]) -> Result<(), InferenceError> + Send + 'static,
    ) -> Result<(), InferenceError> {
        if self.before_send.is_some() {
            return Err(client_err("before-send hook already installed"));
        }
        self.before_send = Some(Box::new(hook));
        Ok(())
    }

    /// Pin the 0-based canonical `ModelManifest` index (`0..m`) for `weight_name`.
    pub fn register_manifest_index(&mut self, weight_name: &str, canonical_manifest_idx: u32) {
        self.manifest_indices
            .insert(weight_name.to_string(), canonical_manifest_idx);
        self.next_manifest_idx = self
            .next_manifest_idx
            .max(canonical_manifest_idx.saturating_add(1));
    }

    /// Return the 0-based canonical `ModelManifest` index (`0..m`) for `weight_name`,
    /// allocating the next sequential 0-based index when not already pinned.
    pub fn manifest_idx_for(&mut self, weight_name: &str) -> u32 {
        if let Some(&idx) = self.manifest_indices.get(weight_name) {
            return idx;
        }
        let idx = self.next_manifest_idx;
        self.next_manifest_idx = self.next_manifest_idx.saturating_add(1);
        self.manifest_indices.insert(weight_name.to_string(), idx);
        idx
    }

    /// Return `(canonical_manifest_idx, conn_group_id)` for a registered weight name.
    pub fn registered_group_ids(&self, weight_name: &str) -> Option<(u32, u64)> {
        self.groups
            .get(weight_name)
            .map(|g| (g.canonical_manifest_idx, g.gid))
    }

    pub fn set_io_timeout(&self, timeout: Option<Duration>) -> Result<(), InferenceError> {
        self.stream.set_read_timeout(timeout)?;
        self.stream.set_write_timeout(timeout)?;
        Ok(())
    }

    pub fn stats(&self) -> &DpwPackedGpuStats {
        &self.stats
    }

    /// Consume an externally billed, one-query R1 projection. Neither an
    /// earlier success nor the last limb of a split projection can qualify.
    /// Direct batch callers get their own payment from the returned batch.
    pub fn take_verified_projection(&mut self) -> Option<(WorkerStreamReceipt, VerifiedPayment)> {
        self.verified_projection.take().map(|pair| *pair)
    }

    pub fn pending_slash_evidence(&self) -> &[DpwPackedGpuSlashEvidence] {
        &self.pending_slash_evidence
    }

    pub fn take_pending_slash_evidence(&mut self) -> Vec<DpwPackedGpuSlashEvidence> {
        std::mem::take(&mut self.pending_slash_evidence)
    }

    /// Attach an indexed DRGSKT04 cache. The container MAC under `key` and its CRS seed (the
    /// derived epoch CRS this client registers under) are checked now; every entry is checked
    /// against its actual quantized weight and packed public layer when registered. A mismatch
    /// fails closed. A registered group retains its scales and entry digest.
    /// Each projection rechecks one body through the same authenticated reader.
    /// The caller must hold exclusive ownership through retirement, as for
    /// registration. Never replace the underlying file during this session.
    pub fn load_dsketch(&mut self, path: &Path, key: &SketchMacKey) -> Result<usize, InferenceError> {
        if self.sketch_bank.is_some() {
            return Err(client_err("--dsketch and --sketch-bank are mutually exclusive"));
        }
        if self.groups.values().any(|g| matches!(g.verifier, RegisteredVerifier::Indexed { .. })) {
            return Err(client_err("cannot replace a registered DRGSKT04 cache"));
        }
        let reader = DsketchReader::open(path, key)
            .map_err(|e| client_err(format!("open DRGSKT04 {}: {e}", path.display())))?;
        reader
            .provenance()
            .require_crs(&self.cfg.crs_seed)
            .map_err(|e| client_err(format!("DRGSKT04 {}: {e}", path.display())))?;
        let entries = reader.entries().len();
        for (name, binding) in &reader.provenance().bindings {
            self.register_manifest_index(name, binding.matrix_idx);
        }
        self.dsketch = Some((path.to_path_buf(), reader, key.clone()));
        Ok(entries)
    }

    fn projection_record(&mut self, name: &str, digest: &[u8; 32]) -> Result<PackedSketchRecord, InferenceError> {
        let (_, reader, _) = self.dsketch.as_mut()
            .ok_or_else(|| client_err("missing registered DRGSKT04 cache"))?;
        if reader.entry(name).map(|e| &e.digest) != Some(digest) {
            return Err(client_err(format!("registered DRGSKT04 pin mismatch for {name:?}")));
        }
        // load_packed rehashes the body against the authenticated index,
        // checks the descriptor and refuses retired (zeroed) records.
        let record = reader.load_packed(name)
            .map_err(|e| client_err(format!("reload DRGSKT04 entry {name:?}: {e}")))?;
        self.stats.dsketch_projection_reads += 1;
        self.stats.dsketch_largest_projection_bytes = self.stats.dsketch_largest_projection_bytes
            .max(record.decoded_residue_bytes());
        Ok(record)
    }

    /// Attach a DRGSKT04 file of [`SketchBank`]s. Every group registered afterwards loads its bank,
    /// checks the active slot against its quantized weight and packed public layer, and verifies
    /// every reply through [`SketchBank::verify_and_decrypt_packed`], which persists a burned slot
    /// before the error returns and advances to the next fresh slot without a weight rebuild.
    /// Bank mode requires worker stream receipts (the burned-slot dispute export carries one).
    pub fn load_sketch_bank(&mut self, path: &Path, key: &SketchMacKey) -> Result<usize, InferenceError> {
        if self.dsketch.is_some() {
            return Err(client_err("--dsketch and --sketch-bank are mutually exclusive"));
        }
        let reader = DsketchReader::open(path, key)
            .map_err(|e| client_err(format!("open sketch bank {}: {e}", path.display())))?;
        reader
            .provenance()
            .require_crs(&self.cfg.crs_seed)
            .map_err(|e| client_err(format!("sketch bank {}: {e}", path.display())))?;
        let banks = reader.provenance().bindings.len();
        for (name, binding) in &reader.provenance().bindings {
            self.register_manifest_index(name, binding.matrix_idx);
        }
        self.sketch_bank = Some((path.to_path_buf(), key.clone()));
        Ok(banks)
    }

    /// The open sketch bank of group `gid`, when bank mode is on.
    pub fn sketch_bank_of(&self, gid: u64) -> Option<&SketchBank> {
        self.banks.get(&gid)
    }

    pub fn tab_payer(&self) -> Option<&DpwPackedTabPayer> {
        self.tab_payer.as_ref()
    }

    /// The `QAUTH` sequence number the next query signs.
    pub fn next_qauth_seq(&self) -> u64 {
        self.next_qauth_seq
    }

    /// Continue the channel's `QAUTH` sequence from a persisted value; never moves backward.
    pub fn resume_qauth_seq(&mut self, seq: u64) {
        self.next_qauth_seq = self.next_qauth_seq.max(seq);
    }

    /// The slot to sign `QAUTH.min_slot` at and to judge receipt freshness by.
    fn live_slot(&self, configured: u64) -> u64 {
        match &self.cfg.slot_clock {
            Some(c) => {
                c.observe(configured);
                c.now()
            }
            None => configured,
        }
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
        self.active_limbs = StepLimbSessions::default();
        self.next_limbs = StepLimbSessions::default();
        let _ = self.stream.shutdown(Shutdown::Both);
    }

    fn write_frame_checked(&mut self, msg_type: u32, payload: &[u8]) -> Result<(), InferenceError> {
        self.ensure_connected()?;
        if let Some(hook) = self.before_send.as_mut() {
            if let Err(err) = hook(msg_type, payload) {
                self.mark_broken();
                return Err(err);
            }
        }
        if let Err(err) = write_dpw_frame(&mut self.stream, msg_type, payload) {
            self.mark_broken();
            return Err(err);
        }
        Ok(())
    }

    fn read_frame_checked(&mut self, max_len: usize) -> Result<(u32, Vec<u8>), InferenceError> {
        self.ensure_connected()?;
        match read_dpw_stream_frame_bounded(&mut self.stream, max_len) {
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
        let (max_step_ticks, worker_tick, _claim_required) = self.register_tab_verifier_claim(reg)?;
        Ok((max_step_ticks, worker_tick))
    }

    /// [`Self::register_tab_verifier`], also returning whether the worker asks this connection to
    /// claim the tab's barrier credit with a fresh tick before it serves a barrier here.
    fn register_tab_verifier_claim(
        &mut self,
        reg: &DpwTabVerifierRegistration,
    ) -> Result<(u32, u32, bool), InferenceError> {
        let payload = reg.to_wire_bytes()?;
        self.write_frame_checked(DPW_MSG_REGISTER_TAB_VERIFIER, &payload)?;
        let (rtype, reply) = self.read_frame_checked(DPW_MAX_CTRL_FRAME_BYTES)?;
        if rtype == DPW_MSG_ERROR {
            return Err(client_err(format!(
                "DPW1 REGISTER_TAB_VERIFIER refused: {}",
                decode_error_msg(&reply)
            )));
        }
        if rtype != DPW_MSG_OK || (reply.len() != 8 && reply.len() != 9) {
            return Err(client_err("DPW1 malformed REGISTER_TAB_VERIFIER reply"));
        }
        let mut off = 0usize;
        let max_step_ticks = read_u32_le(&reply, &mut off)?;
        let worker_tick = read_u32_le(&reply, &mut off)?;
        let flags = if reply.len() == 9 { read_u8(&reply, &mut off)? } else { 0 };
        if flags & !DPW_TAB_REG_FLAG_CLAIM_REQUIRED != 0 {
            return Err(client_err("DPW1 unknown REGISTER_TAB_VERIFIER reply flags"));
        }
        Ok((max_step_ticks, worker_tick, flags & DPW_TAB_REG_FLAG_CLAIM_REQUIRED != 0))
    }

    /// Attach the payer of an escrow: register its verifier on the worker, re-present any tick
    /// the session released that the worker does not hold, and from then on pay each packed
    /// query after its pre-decrypt [`PackedDirectStreamSketch`] check. Refuses a worker that
    /// claims more ticks than the session released.
    ///
    /// Paying requires recourse: unless `allow_unbacked_dev_payment` (synthetic tests), the
    /// client must sign `QAUTH` and pin the operator's on-chain `ML-DSA-44` key, so every paid
    /// answer carries a worker stream receipt the court can slash.
    pub fn attach_tab_payer(
        &mut self,
        mut payer: DpwPackedTabPayer,
        max_step_ticks: u32,
    ) -> Result<DpwTabAttachAck, InferenceError> {
        if let Some(qauth) = &self.cfg.qauth {
            if qauth.fee_per_query != payer.fee_per_query {
                return Err(client_err(format!(
                    "tab fee_per_query mismatch: QAUTH declares {}, payer charges {}",
                    qauth.fee_per_query, payer.fee_per_query
                )));
            }
        }
        if !self.cfg.unbacked_dev_payment_allowed() {
            if self.cfg.qauth.is_none() {
                return Err(client_err(
                    "refusing to pay a worker without recourse: a tab needs QAUTH (--dispute-keypair) so every paid answer carries a disputable ML-DSA-44 stream receipt",
                ));
            }
            if self.cfg.expected_mldsa44_pk_hash.is_none() {
                return Err(client_err(
                    "refusing to pay a worker without recourse: a tab needs the operator's on-chain ML-DSA-44 pin (--worker-operator or --mldsa44-pin)",
                ));
            }
        }
        // Continue this escrow channel's QAUTH sequence: never reuse a (channel, seq) signed
        // on an earlier connection or by an earlier process.
        self.next_qauth_seq = self.next_qauth_seq.max(payer.session.qauth_next_seq());
        let reg = payer.verifier_registration(max_step_ticks);
        let (max_step_ticks, worker_tick, claim_required) = self.register_tab_verifier_claim(&reg)?;
        let catch_up = payer.session.released_frames_after(worker_tick).map_err(|e| {
            client_err(format!(
                "worker holds tick {worker_tick} of this escrow, the session released {}: {e}",
                payer.session.released_ticks()
            ))
        })?;
        let mut resynced_ticks = 0u32;
        for frame in &catch_up {
            let ack = self.send_released_tab_tick(frame)?;
            resynced_ticks += ack.delta_ticks;
            payer.sent_ticks += ack.delta_ticks;
            payer.confirmed_ticks += ack.delta_ticks;
            payer.last_tick = Some(*frame);
            payer.last_ack = Some(ack);
        }
        // The worker serves a tab's barriers only to a connection that has shown the escrow's
        // PayWord chain. A re-presented tick did that; otherwise release the next tick ahead of its
        // answer. The session owes nothing more for it: the fees accepted next count against it.
        let mut claim_ticks = 0u32;
        if claim_required && resynced_ticks == 0 {
            let unit = payer.session.open_args().unit_price;
            let mut ahead = unit;
            let frames = loop {
                payer.await_release(ahead)?;
                let frames = payer
                    .session
                    .prepay(ahead)
                    .map_err(|e| client_err(format!("tab claim tick failed: {e}")))?;
                if !frames.is_empty() {
                    break frames;
                }
                ahead = ahead
                    .checked_add(unit)
                    .ok_or_else(|| client_err("tab claim tick overflows the escrow"))?;
            };
            for frame in &frames {
                let ack = self.send_released_tab_tick(frame)?;
                claim_ticks += ack.delta_ticks;
                payer.sent_ticks += ack.delta_ticks;
                payer.confirmed_ticks += ack.delta_ticks;
                payer.last_tick = Some(*frame);
                payer.last_ack = Some(ack);
            }
        }
        self.tab_payer = Some(payer);
        Ok(DpwTabAttachAck {
            max_step_ticks,
            worker_tick,
            resynced_ticks,
            claim_ticks,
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

        let summary = self.exchange_group(name, k, n, layer_id, scale_mode, w_digest, local_scales_hash)?;
        let gid = summary.gid;
        let group_manifest_root = summary.group_manifest_root;
        let canonical_manifest_idx = layer_id as u32; // checked by exchange_group

        if let Some(iw) = maybe_iw {
            let mut bank = None;
            let cached = match (self.dsketch.as_mut(), self.sketch_bank.as_ref()) {
                (_, Some((path, key))) => {
                    let opened = SketchBank::open(path, key, name)
                        .map_err(|e| client_err(format!("open sketch bank {name:?}: {e}")))?;
                    let rec = opened
                        .active_record()
                        .map_err(|e| client_err(format!("sketch bank {name:?}: {e}")))?;
                    validate_packed_record(&rec, &self.cfg.params, &self.cfg.crs_seed, layer_id, &iw, self.cfg.packed_rows)
                        .map_err(|e| client_err(format!("validate sketch bank {name:?}: {e}")))?;
                    bank = Some(opened);
                    Some(rec)
                }
                (Some((_, reader, _)), None) => Some(load_validated_packed_record(
                    reader,
                    name,
                    &self.cfg.params,
                    &self.cfg.crs_seed,
                    layer_id,
                    &iw,
                    self.cfg.packed_rows,
                )?),
                (None, None) => None,
            };
            if let Some(bank) = bank {
                self.banks.insert(gid, bank);
            }
            let verifier = if let Some(rec) = cached {
                self.stats.dsketch_hits += 1;
                if let Some((_, reader, _)) = &self.dsketch {
                    let entry = reader.entry(name).ok_or_else(|| client_err("missing registered sketch"))?;
                    RegisteredVerifier::Indexed { digest: entry.digest }
                } else {
                    RegisteredVerifier::Resident(Box::new(rec))
                }
            } else {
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
                RegisteredVerifier::Resident(Box::new(PackedSketchRecord {
                    layer: server.public,
                    mask: mask_public,
                    sketch,
                }))
            };
            self.groups.insert(
                name.to_string(),
                RegisteredLocalPackedGroup {
                    gid,
                    canonical_manifest_idx,
                    scale_mode,
                    col_scale: iw.col_scale,
                    group_manifest_root,
                    verifier,
                },
            );
        }

        Ok(summary)
    }

    #[allow(clippy::too_many_arguments)]
    fn exchange_group(
        &mut self, name: &str, k: usize, n: usize, layer_id: u64, scale_mode: ScaleQuantMode,
        w_digest: Digest, local_scales_hash: [u8; 32],
    ) -> Result<RegisteredPackedGpuSummary, InferenceError> {
        let mut summary = self.send_group(name, k, n, layer_id, scale_mode, w_digest, local_scales_hash)?;
        self.receive_group(name, &mut summary)?;
        Ok(summary)
    }

    #[allow(clippy::too_many_arguments)]
    fn send_group(
        &mut self, name: &str, k: usize, n: usize, layer_id: u64, scale_mode: ScaleQuantMode,
        w_digest: Digest, local_scales_hash: [u8; 32],
    ) -> Result<RegisteredPackedGpuSummary, InferenceError> {
        let (sm, sb) = scale_mode_to_wire(scale_mode)?;
        let canonical_manifest_idx = u32::try_from(layer_id).map_err(|_| {
            client_err(format!(
                "canonical_manifest_idx {layer_id} overflows u32 for {name}"
            ))
        })?;
        self.register_manifest_index(name, canonical_manifest_idx);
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
        Ok(RegisteredPackedGpuSummary {
            gid,
            layer_id,
            scale_mode,
            w_digest,
            col_scales_sha256: local_scales_hash,
            group_manifest_root,
            remote_setup_ms: 0.0,
        })
    }

    fn receive_group(
        &mut self,
        name: &str,
        summary: &mut RegisteredPackedGpuSummary,
    ) -> Result<(), InferenceError> {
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
        if remote_scales_hash != summary.col_scales_sha256 {
            return Err(client_err(format!(
                "DPW1 REGISTER_PACKED_GROUP {name}: per-column col_scales SHA-256 mismatch"
            )));
        }

        summary.remote_setup_ms = remote_setup_ms;
        Ok(())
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
        let expected_ksk_root = session.packed_ksk_root()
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
    fn send_released_tab_tick(&mut self, frame: &TabTickFrame) -> Result<PayTabTickBinResp, InferenceError> {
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
        payment: VerifiedPayment,
    ) -> Result<Option<PayTabTickBinResp>, InferenceError> {
        // Consume the capability here, after both receipt verification and successful decryption.
        let (_receipt_digest, _output_digest) = (payment.receipt_digest(), payment.output_digest());
        self.release_query_fee(payer, payer.fee_per_query)
    }

    fn release_query_fee(
        &mut self,
        payer: &mut DpwPackedTabPayer,
        fee: u64,
    ) -> Result<Option<PayTabTickBinResp>, InferenceError> {
        let mut at = payer.session.released_ticks();
        let frames = payer
            .session
            .pay(fee)
            .map_err(|e| client_err(format!("tab payment failed: {e}")))?;
        let mut last = None;
        for frame in &frames {
            payer.sent_ticks += frame.tick - at;
            at = frame.tick;
            let ack = self.send_released_tab_tick(frame)?;
            payer.confirmed_ticks += ack.delta_ticks;
            payer.last_tick = Some(*frame);
            payer.last_ack = Some(ack);
            self.stats.tab_ticks_released += u64::from(ack.delta_ticks);
            last = Some(ack);
        }
        Ok(last)
    }

    fn defer_verified_barrier_fee(
        payer: &mut DpwPackedTabPayer,
        fee: u64,
        payments: Vec<VerifiedPayment>,
    ) -> Result<(), InferenceError> {
        if payments.is_empty() {
            return Err(client_err("refusing an unpaid barrier without verified outputs"));
        }
        for payment in payments {
            let (_receipt_digest, _output_digest) = (payment.receipt_digest(), payment.output_digest());
        }
        let frames = payer
            .session
            .pay(fee)
            .map_err(|e| client_err(format!("tab payment failed: {e}")))?;
        payer.pending.extend(frames);
        Ok(())
    }

    /// Build the `DPW_MSG_STREAM_PACKED_QUERY` payload of `req` (the same bytes ride inside a
    /// `DPW_MSG_QUERY_PACKED_MULTI` barrier), signing its `WorkerQueryAuth` when configured.
    fn prepare_packed_query(
        &mut self,
        req: &DpwPackedBatchRequest<'_>,
    ) -> Result<PreparedPackedQuery, InferenceError> {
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
        let q_bytes = req.query.to_bytes();
        let q_len = u32::try_from(q_bytes.len())
            .map_err(|_| client_err("PackedStreamBatchQuery exceeds u32 frame limit"))?;

        // Optional inline 291 B Ed448 WorkerQueryAuth.
        let qauth = if self.cfg.qauth.is_some() {
            // With a tab attached the seq comes from (and is persisted by) its session file.
            let seq = match self.tab_payer.as_mut() {
                Some(payer) => {
                    let reserved = payer
                        .session
                        .reserve_qauth_seqs(1)
                        .map_err(|e| client_err(format!("QAUTH seq reservation failed: {e}")))?;
                    reserved.max(self.next_qauth_seq)
                }
                None => self.next_qauth_seq,
            };
            self.next_qauth_seq = seq.saturating_add(1);
            let min_slot = self.live_slot(self.cfg.qauth.as_ref().expect("checked").current_slot);
            let qa_cfg = self.cfg.qauth.as_ref().expect("checked");
            let q_root = req
                .query
                .dispute58_query_root()
                .ok_or_else(|| client_err("non-canonical packed query residues for QAUTH"))?;
            let ksk_root = req.session.packed_ksk_root()
                .ok_or_else(|| client_err("missing or non-canonical KskUpload for QAUTH"))?;
            Some(WorkerQueryAuth::sign(
                qa_cfg.channel,
                seq,
                q_root,
                ksk_root,
                min_slot,
                qa_cfg.fee_per_query,
                &qa_cfg.client_ed448_sk,
            ))
        } else {
            None
        };

        if let Some(hooks) = &mut self.recovery {
            let auth = qauth.as_ref().ok_or_else(|| client_err("R1 recovery requires QAUTH"))?;
            hooks.pending(auth, req.session, &q_bytes, req.plp.base.layer)?;
        }
        let qauth_bytes = if qauth.is_some() { WORKER_QAUTH_WIRE_BYTES } else { 0 };
        let query_flags = DPW_PACKED_QFLAG_ROW_SLICE
            | if qauth.is_some() { DPW_PACKED_QFLAG_INLINE_QAUTH } else { 0 };
        let mut payload = Vec::with_capacity(32 + qauth_bytes + q_bytes.len());
        payload.extend_from_slice(&req.sid.to_le_bytes());
        payload.extend_from_slice(&req.gid.to_le_bytes());
        payload.push(sm);
        payload.push(sb);
        payload.push(req.limb_flags);
        payload.push(query_flags);
        if let Some(auth) = &qauth {
            payload.extend_from_slice(&auth.to_bytes());
        }
        payload.extend_from_slice(&(row_offset as u32).to_le_bytes());
        payload.extend_from_slice(&(send_rows as u32).to_le_bytes());
        payload.extend_from_slice(&q_len.to_le_bytes());
        payload.extend_from_slice(&q_bytes);

        let query_sha256: [u8; 32] = Sha256::digest(&payload).into();
        let max_reply_bytes = 24
            + 4
            + (8 + (send_rows * req.plp.base.n_cols * STREAM_Q_BITS as usize).div_ceil(8) + 32)
            + 2
            + send_rows * 32
            + WORKER_RECEIPT_WIRE_BYTES
            + 1
            + WORKER_STREAM_RECEIPT_WIRE_BYTES
            + 1024;
        Ok(PreparedPackedQuery {
            payload,
            query_sha256,
            qauth,
            max_reply_bytes,
        })
    }

    /// The checks of one packed query reply, in order: shape, Ed448 `WorkerReceipt`, the
    /// `WorkerStreamReceipt` when `QAUTH` was sent, and the pre-decrypt [`PackedDirectStreamSketch`]
    /// (`sk_reads == 0` on tamper); then decryption. Releases nothing: the caller pays.
    fn verify_packed_reply(
        &mut self,
        req: DpwPackedBatchRequest<'_>,
        prep: &PreparedPackedQuery,
        reply: &[u8],
    ) -> Result<DpwPackedBatchResult, InferenceError> {
        let send_rows = req.pending.send_rows();
        let before_reads = req.session.sk_reads();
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
        let scan_ms = read_f64_le(reply, &mut off)?;
        let wait_pack_ms = read_f64_le(reply, &mut off)?;
        let pack_ms = read_f64_le(reply, &mut off)?;
        let resp_len = read_u32_le(reply, &mut off)? as usize;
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

        let row_roots_cnt = usize::from(read_u16_le(reply, &mut off)?);
        if row_roots_cnt != send_rows {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Shape));
        }
        let mut per_row_y_roots = Vec::with_capacity(row_roots_cnt);
        for _ in 0..row_roots_cnt {
            let yr = read_arr::<32>(reply, &mut off)?;
            if yr == [0u8; 32] {
                return Err(record_pre_decrypt_reject(self, 0, StreamReject::Direct));
            }
            per_row_y_roots.push(yr);
        }

        let rc_raw = read_arr::<WORKER_RECEIPT_WIRE_BYTES>(reply, &mut off)?;
        let Some(worker_receipt) = WorkerReceipt::from_bytes(&rc_raw) else {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Direct));
        };
        let has_stream_receipt = read_u8(reply, &mut off)?;
        let stream_receipt = match has_stream_receipt {
            DPW_STREAM_RECEIPT_NONE => None,
            DPW_STREAM_RECEIPT_FULL | DPW_STREAM_RECEIPT_COMPACT => {
                let decoded = if has_stream_receipt == DPW_STREAM_RECEIPT_FULL {
                    let sr_raw = read_arr::<WORKER_STREAM_RECEIPT_WIRE_BYTES>(reply, &mut off)?;
                    WorkerStreamReceipt::from_bytes(&sr_raw)
                } else {
                    let sr_raw = read_arr::<WORKER_STREAM_RECEIPT_COMPACT_WIRE_BYTES>(reply, &mut off)?;
                    WorkerStreamReceipt::from_compact_bytes(&sr_raw, &self.worker_info.mldsa44_pk)
                };
                let Some(sr) = decoded else {
                    return Err(record_pre_decrypt_reject(self, 0, StreamReject::Direct));
                };
                if has_stream_receipt == DPW_STREAM_RECEIPT_COMPACT {
                    self.stats.compact_stream_receipts += 1;
                }
                Some(sr)
            }
            _ => return Err(record_pre_decrypt_reject(self, 0, StreamReject::Shape)),
        };
        if off != reply.len() {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Shape));
        }

        // 1. Strict pre-decrypt Ed448 WorkerReceipt verification (sk_reads == 0!).
        // A global pin is additive: it never replaces this group's own manifest commitment.
        let expected_b_star_sha256: [u8; 32] =
            Sha256::digest(&resp_bytes[8..resp_bytes.len() - 32]).into();
        if !worker_receipt.verify_strict()
            || worker_receipt.worker_pubkey != self.worker_info.worker_pubkey
            || self
                .cfg
                .expected_manifest_root
                .is_some_and(|pin| worker_receipt.manifest_root != pin)
            || worker_receipt.manifest_root != req.expected_group_manifest_root
            || worker_receipt.layer_idx != req.plp.base.layer
            || worker_receipt.query_sha256 != prep.query_sha256
            || worker_receipt.b_star_sha256 != expected_b_star_sha256
            || worker_receipt.seq <= self.last_receipt_seq
            || worker_receipt.y_col_merkle_root == [0u8; 32]
            || worker_receipt.y_col_merkle_root == resp.y_root
        {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Direct));
        }
        // Paying needs recourse: the stream receipt is what binds `resp.y_root` (and so the
        // column-dispute commitment) under the worker's Ed448 and ML-DSA-44 keys.
        if self.tab_payer.is_some() && !self.cfg.unbacked_dev_payment_allowed() && stream_receipt.is_none() {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Direct));
        }

        // 2. The single proof-carrying constructor covers identity, model, matrix, rows, the
        // operator's nonzero ML-DSA pin, QAUTH, both response roots, and the live slot clock.
        let mut verified_receipt = None;
        if let (Some(qauth), Some(qa_cfg)) = (&prep.qauth, &self.cfg.qauth) {
            let Some(sr) = stream_receipt else {
                return Err(record_pre_decrypt_reject(self, 0, StreamReject::Direct));
            };
            let configured_slot = qa_cfg.current_slot;
            let clock = self
                .cfg
                .slot_clock
                .clone()
                .unwrap_or_else(|| SlotClock::manual(self.live_slot(configured_slot)));
            let Ok(expected_matrix_idx) = u32::try_from(req.plp.base.layer) else {
                return Err(record_pre_decrypt_reject(self, 0, StreamReject::Shape));
            };
            let expected = ReceiptExpectation {
                expected_worker_pk: self.worker_info.worker_pubkey,
                expected_model_id: qa_cfg.model_id,
                expected_matrix_idx,
                expected_m_rows: send_rows as u32,
                non_zero_mldsa44_pin: self
                    .cfg
                    .expected_mldsa44_pk_hash
                    .expect("validated QAUTH configuration requires the pin"),
                max_slot_skew: qa_cfg.max_slot_skew,
            };
            verified_receipt = Some(
                VerifiedReceipt::verify(&sr, expected, qauth, &resp, &clock)
                    .map_err(|_| record_pre_decrypt_reject(self, 0, StreamReject::Direct))?,
            );
            if let Some(hooks) = &mut self.recovery {
                hooks.arrived(qauth.seq, &sr, resp_bytes)?;
            }
        } else if stream_receipt.is_some() {
            return Err(record_pre_decrypt_reject(self, 0, StreamReject::Shape));
        }

        // 3. STRICT PRE-DECRYPT `PackedDirectStreamSketch` VERIFICATION (`sk_reads == 0` on tamper!)
        //    BEFORE decrypting AND BEFORE releasing any tick.
        let dec_res = if let Some(mut bank) = self.banks.remove(&req.gid) {
            // Bank mode: the bank's own slot record (same layer and mask, checked on registration)
            // verifies, and a burned slot is durable before this returns.
            let (Some(sr), Some(ksk)) = (stream_receipt.as_ref(), req.session.upload().first()) else {
                self.banks.insert(req.gid, bank);
                return Err(record_pre_decrypt_reject(self, 0, StreamReject::Direct));
            };
            let ksk = ksk.clone();
            let res = bank.verify_and_decrypt_packed(req.session, req.pending, req.query, &ksk, &resp, sr);
            self.banks.insert(req.gid, bank);
            match res {
                Ok(v) => Ok(v),
                Err(SketchBankError::WorkerRejected { reject, .. }) | Err(SketchBankError::RejectedNoBurn(reject)) => {
                    Err(reject)
                }
                Err(e) => {
                    self.stats.rejected_queries += 1;
                    return Err(client_err(format!("sketch bank (gid {}): {e}", req.gid)));
                }
            }
        } else {
            crate::verified_receipt::sketch_verify_packed(
                req.session,
                req.pending,
                req.plp,
                &resp,
                req.mask_public,
                req.sketch,
            )
        };
        let reads_delta = req.session.sk_reads().saturating_sub(before_reads);
        let (decrypted, sketch_pass) = match dec_res {
            Ok(v) => v,
            Err(reject) => {
                debug_assert_eq!(
                    reads_delta, 0,
                    "PackedDirectStreamSketch must read 0 secret key material on rejection"
                );
                if verified_receipt.is_some() {
                    let receipt = stream_receipt.expect("a verified packed receipt is present");
                    let qauth = prep.qauth.expect("verified packed receipts have QAUTH");
                    let ksk = req
                        .session
                        .upload()
                        .first()
                        .expect("packed queries have one KSK upload")
                        .clone();
                    self.pending_slash_evidence.push(DpwPackedGpuSlashEvidence {
                        gid: req.gid,
                        layer_idx: req.plp.base.layer,
                        query: req.query.clone(),
                        ksk,
                        response: resp.clone(),
                        qauth,
                        receipt,
                        reject,
                    });
                }
                return Err(record_pre_decrypt_reject(self, reads_delta, reject));
            }
        };

        let verified_payment = verified_receipt
            .map(|v| v.bind_decrypted_output(sketch_pass))
            .transpose()
            .map_err(|e| client_err(e.to_string()))?;
        self.last_receipt_seq = worker_receipt.seq;
        self.last_receipt = Some(worker_receipt);
        self.last_stream_receipt = stream_receipt.clone();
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
            verified_payment,
            tab_tick_ack: None,
            scan_ms,
            wait_pack_ms,
            pack_ms,
        })
    }

    /// Execute one S4 multi-row packed query via `DPW_MSG_STREAM_PACKED_QUERY (15)` with strict
    /// pre-decrypt Ed448 receipt verification AND [`PackedDirectStreamSketch`] verification
    /// (`sk_reads == 0` on tamper) strictly **BEFORE** decrypting OR sending `DPW_MSG_PAY_TAB_TICK`.
    pub fn query_packed_batch(
        &mut self,
        req: DpwPackedBatchRequest<'_>,
    ) -> Result<DpwPackedBatchResult, InferenceError> {
        self.verified_projection = None;
        self.ensure_connected()?;
        // A barrier's deferred ticks are owed before the worker serves another one.
        self.settle_pending_ticks()?;
        if let Some(payer) = self.tab_payer.as_mut() {
            payer.await_release(payer.fee_per_query)?;
        }
        let prep = self.prepare_packed_query(&req)?;
        self.stats.packed_queries += 1;
        self.stats.query_bytes += prep.payload.len();
        self.write_frame_checked(DPW_MSG_STREAM_PACKED_QUERY, &prep.payload)?;
        let (rtype, reply) = self.read_frame_checked(prep.max_reply_bytes)?;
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
        let mut res = self.verify_packed_reply(req, &prep, &reply)?;

        // 4. ONLY AFTER Ed448 receipt + pre-decrypt PackedDirectStreamSketch succeeded: owe the
        //    query's fee and stream the `DTIK0001` ticks covering it (`DPW_MSG_PAY_TAB_TICK`).
        //    The session file, if any, records the release before a frame is written.
        res.tab_tick_ack = match self.tab_payer.take() {
            Some(mut payer) => {
                let paid = if self.cfg.unbacked_dev_payment_allowed() {
                    let fee = payer.fee_per_query;
                    self.release_query_fee(&mut payer, fee)
                } else {
                    match res.verified_payment.take() {
                        Some(payment) => self.pay_verified_query(&mut payer, payment),
                        None => Err(client_err("refusing payment without a VerifiedReceipt")),
                    }
                };
                self.tab_payer = Some(payer);
                paid?
            }
            None => None,
        };
        Ok(res)
    }

    /// One barrier: `reqs` (`1..=8` independent packed queries) in a single
    /// `DPW_MSG_QUERY_PACKED_MULTI (19)` round trip, carrying the deferred ticks of the previous
    /// barrier. Every reply passes the checks of [`Self::query_packed_batch`] before anything is
    /// decrypted; only when all of them pass does the session release this barrier's fee, and its
    /// ticks wait for the next barrier (the worker serves at most one unpaid barrier). A rejected
    /// barrier releases nothing.
    pub fn query_packed_multi(
        &mut self,
        reqs: Vec<DpwPackedBatchRequest<'_>>,
    ) -> Result<Vec<DpwPackedBatchResult>, InferenceError> {
        self.verified_projection = None;
        self.ensure_connected()?;
        let m = reqs.len();
        if m == 0 || m > DPW_MULTI_MAX_QUERIES {
            return Err(client_err(format!(
                "a packed query barrier holds 1..={DPW_MULTI_MAX_QUERIES} queries, got {m}"
            )));
        }
        let fee = if let Some(payer) = self.tab_payer.as_mut() {
            let fee = payer.fee_per_query.checked_mul(m as u64)
                .ok_or_else(|| client_err("packed barrier fee overflow"))?;
            // Settle work already done before a refill wait or an admission
            // refusal. Keep the normal pipelined path when credit is ready.
            if payer.session.check_release(fee).is_err() {
                self.settle_pending_ticks()?;
                self.tab_payer.as_mut().expect("settlement retains payer").await_release(fee)?;
            }
            fee
        } else {
            0
        };
        // More deferred ticks than one frame carries (a huge fee): deliver the excess first.
        while self
            .tab_payer
            .as_ref()
            .is_some_and(|p| p.pending.len() > DPW_MULTI_MAX_TICKS)
        {
            let frame = self.tab_payer.as_mut().expect("checked").pending.remove(0);
            self.deliver_tick(&frame)?;
        }
        let mut preps = Vec::with_capacity(m);
        for req in &reqs {
            preps.push(self.prepare_packed_query(req)?);
        }
        let ticks: Vec<TabTickFrame> = self
            .tab_payer
            .as_ref()
            .map(|p| p.pending.clone())
            .unwrap_or_default();

        let mut payload = Vec::with_capacity(
            DPW_MULTI_HEADER_BYTES
                + ticks.len() * TAB_TICK_WIRE_BYTES
                + preps.iter().map(|q| 4 + q.payload.len()).sum::<usize>(),
        );
        payload.push(ticks.len() as u8);
        payload.push(m as u8);
        payload.extend_from_slice(&[0u8; 2]);
        payload.extend_from_slice(&fee.to_le_bytes());
        for t in &ticks {
            payload.extend_from_slice(&t.to_wire_bytes());
        }
        for prep in &preps {
            let len = u32::try_from(prep.payload.len())
                .map_err(|_| client_err("packed query exceeds u32 frame limit"))?;
            payload.extend_from_slice(&len.to_le_bytes());
            payload.extend_from_slice(&prep.payload);
            self.stats.packed_queries += 1;
            self.stats.query_bytes += prep.payload.len();
        }
        self.stats.multi_barriers += 1;
        self.write_frame_checked(DPW_MSG_QUERY_PACKED_MULTI, &payload)?;
        let max_reply = DPW_MULTI_REPLY_HEADER_BYTES
            + preps.iter().map(|q| 4 + q.max_reply_bytes).sum::<usize>();
        let (rtype, reply) = self.read_frame_checked(max_reply)?;
        if rtype == DPW_MSG_ERROR {
            let msg = decode_error_msg(&reply);
            // Whether the worker applied the ticks before refusing is not in the error: ask it.
            if !ticks.is_empty() {
                self.resync_pending_ticks()?;
            }
            return Err(client_err(format!("DPW1 QUERY_PACKED_MULTI refused: {msg}")));
        }
        if rtype != DPW_MSG_OK || reply.len() < DPW_MULTI_REPLY_HEADER_BYTES {
            return Err(client_err(format!(
                "DPW1 unexpected QUERY_PACKED_MULTI reply type {rtype}"
            )));
        }
        let mut off = 0usize;
        let echo_ticks = usize::from(read_u8(&reply, &mut off)?);
        let echo_m = usize::from(read_u8(&reply, &mut off)?);
        let _reserved = read_u16_le(&reply, &mut off)?;
        let ack = PayTabTickBinResp {
            delta_ticks: read_u32_le(&reply, &mut off)?,
            highest_tick: read_u32_le(&reply, &mut off)?,
            accrued_payout: read_u64_le(&reply, &mut off)?,
        };
        if echo_ticks != ticks.len() || echo_m != m {
            return Err(client_err("DPW1 QUERY_PACKED_MULTI reply header does not echo the barrier"));
        }
        if let Some(last) = ticks.last() {
            if ack.highest_tick != last.tick || ack.delta_ticks == 0 {
                return Err(client_err(format!(
                    "DPW1 QUERY_PACKED_MULTI tick ack mismatch: got delta={} highest={}, want tick={}",
                    ack.delta_ticks, ack.highest_tick, last.tick
                )));
            }
            let payer = self.tab_payer.as_mut().expect("ticks come from the payer");
            let mut at = payer.last_tick.map_or(0, |t| t.tick);
            for t in &ticks {
                payer.sent_ticks += t.tick.saturating_sub(at);
                at = t.tick;
            }
            payer.confirmed_ticks += ack.delta_ticks;
            payer.last_tick = Some(*last);
            payer.last_ack = Some(ack);
            payer.pending.clear();
            self.stats.tab_ticks_released += u64::from(ack.delta_ticks);
        }

        let mut subs = Vec::with_capacity(m);
        for _ in 0..m {
            let len = read_u32_le(&reply, &mut off)? as usize;
            if reply.len() - off < len {
                return Err(client_err("DPW1 truncated QUERY_PACKED_MULTI reply"));
            }
            subs.push(off..off + len);
            off += len;
        }
        if off != reply.len() {
            return Err(client_err("DPW1 trailing bytes in QUERY_PACKED_MULTI reply"));
        }
        let mut results = Vec::with_capacity(m);
        for ((req, prep), range) in reqs.into_iter().zip(&preps).zip(subs) {
            results.push(self.verify_packed_reply(req, prep, &reply[range])?);
        }

        // Every query of the barrier passed: owe its fee now, deliver the ticks with the next barrier.
        if let Some(payer) = self.tab_payer.as_mut() {
            if self.cfg.unbacked_dev_payment_allowed() {
                let frames = payer
                    .session
                    .pay(fee)
                    .map_err(|e| client_err(format!("tab payment failed: {e}")))?;
                payer.pending.extend(frames);
            } else {
                let mut payments = Vec::with_capacity(results.len());
                for result in &mut results {
                    payments.push(result.verified_payment.take().ok_or_else(|| {
                        client_err("refusing barrier payment without every VerifiedReceipt")
                    })?);
                }
                Self::defer_verified_barrier_fee(payer, fee, payments)?;
            }
        }
        Ok(results)
    }

    /// Deliver one released tick with `DPW_MSG_PAY_TAB_TICK` and account for it.
    fn deliver_tick(&mut self, frame: &TabTickFrame) -> Result<PayTabTickBinResp, InferenceError> {
        let ack = self.send_released_tab_tick(frame)?;
        if let Some(payer) = self.tab_payer.as_mut() {
            payer.sent_ticks += frame.tick.saturating_sub(payer.last_tick.map_or(0, |t| t.tick));
            payer.confirmed_ticks += ack.delta_ticks;
            payer.last_tick = Some(*frame);
            payer.last_ack = Some(ack);
        }
        self.stats.tab_ticks_released += u64::from(ack.delta_ticks);
        Ok(ack)
    }

    /// Deliver every deferred tick now (end of a run, or before a single query). Returns the
    /// worker's last acknowledgement, `None` when nothing was pending.
    pub fn settle_pending_ticks(&mut self) -> Result<Option<PayTabTickBinResp>, InferenceError> {
        let mut last = None;
        while let Some(frame) = self
            .tab_payer
            .as_mut()
            .and_then(|p| (!p.pending.is_empty()).then(|| p.pending.remove(0)))
        {
            last = Some(self.deliver_tick(&frame)?);
        }
        if let Some(payer) = self.tab_payer.as_mut() {
            payer
                .session
                .sync_session()
                .map_err(|e| client_err(format!("tab session sync failed: {e}")))?;
        }
        Ok(last)
    }

    /// After a refused barrier that carried ticks: ask the worker (re-registering the same terms
    /// changes nothing there) which tick it holds, and keep only the deferred ticks above it.
    fn resync_pending_ticks(&mut self) -> Result<(), InferenceError> {
        let Some(reg) = self
            .tab_payer
            .as_ref()
            .map(|p| p.verifier_registration(DEFAULT_MAX_STEP_TICKS))
        else {
            return Ok(());
        };
        let (_, worker_tick) = self.register_tab_verifier(&reg)?;
        let payer = self.tab_payer.as_mut().expect("checked");
        let mut at = payer.last_tick.map_or(0, |t| t.tick);
        let mut kept = Vec::new();
        for t in payer.pending.drain(..) {
            if t.tick <= worker_tick {
                payer.sent_ticks += t.tick.saturating_sub(at);
                payer.confirmed_ticks += t.tick.saturating_sub(at);
                self.stats.tab_ticks_released += u64::from(t.tick.saturating_sub(at));
                at = t.tick;
                payer.last_tick = Some(t);
            } else {
                kept.push(t);
            }
        }
        payer.pending = kept;
        Ok(())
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
        // The limbs in use now will be in use on the next session too: pack them ahead with it.
        let mut next_limbs = StepLimbSessions { parent_sid: ack.sid, limbs: Vec::new() };
        for _ in 0..self.active_limbs.limbs.len() {
            next_limbs.limbs.push(self.stage_limb_session(packed_rows)?);
        }
        self.next_limbs = next_limbs;
        Ok(Some(ack))
    }

    /// Stage one more step-wide session, for an activation limb past the first.
    fn stage_limb_session(&mut self, packed_rows: usize) -> Result<ActivePrestagedPackedSession, InferenceError> {
        let session =
            StreamSession::new_single(&self.cfg.params, &self.cfg.crs_seed, &SeedSource::OsEntropy)?;
        let ack = self.stage_packed_ksk(packed_rows, 0, &session)?;
        Ok(ActivePrestagedPackedSession::new(ack.sid, packed_rows, session))
    }

    /// Make `limbs` hold the session of activation limb `limb >= 1` under the limb-0 session
    /// `parent_sid`: the ones staged ahead for that parent are adopted, the rest are staged now.
    fn ensure_limb_session(
        &mut self,
        parent_sid: u64,
        packed_rows: usize,
        limbs: &mut StepLimbSessions,
        limb: usize,
    ) -> Result<(), InferenceError> {
        if limbs.parent_sid != parent_sid {
            *limbs = if self.next_limbs.parent_sid == parent_sid {
                std::mem::take(&mut self.next_limbs)
            } else {
                StepLimbSessions { parent_sid, limbs: Vec::new() }
            };
        }
        while limbs.limbs.len() < limb {
            let staged = self.stage_limb_session(packed_rows)?;
            limbs.limbs.push(staged);
        }
        Ok(())
    }

    /// Reserve slice `[row_cursor .. row_cursor + need)` from the active `R`-row `StreamSession`
    /// across sequential decode steps without re-staging `ksk` until the session's `R` independent
    /// LWE row slots are exhausted (or `need > R - row_cursor`).
    ///
    /// When a fresh session is needed, promotes an already-packed lookahead `next_prestaged` session
    /// if present, otherwise stages one via `DPW_MSG_STAGE_PACKED_KSK`. Returns `Some(ack)` only
    /// when this call staged a new session on the wire, and `None` on amortized sub-row slot reuse.
    pub fn begin_packed_step(&mut self, rows: usize) -> Result<Option<StagedPackedKskAck>, InferenceError> {
        self.verified_projection = None;
        self.cfg.validate()?;
        if rows == 0 {
            return Ok(None);
        }
        let rows = pad_speculative_rows_to_bucket(rows, self.cfg.row_bucket, usize::MAX);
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

        let session = match &mut self.recovery {
            Some(hooks) => hooks.start(&self.cfg, rows)?,
            None => StreamSession::new_single(&self.cfg.params, &self.cfg.crs_seed, &SeedSource::OsEntropy)?,
        };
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
    /// BEFORE releasing any tick, retires burned file records on rejection, and dequantizes with
    /// per-token & per-column scales. With `barrier_multi` the projection's queries (every limb and
    /// row chunk) go out as `DPW_MSG_QUERY_PACKED_MULTI` barriers of up to 8.
    ///
    /// The row count is padded to `cfg.row_bucket` (repeating the last row) before encryption and
    /// the padding rows' outputs are dropped.
    pub fn project_rotated_packed(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        self.verified_projection = None;
        self.ensure_connected()?;
        let padded = pad_speculative_rows_to_bucket(rows, self.cfg.row_bucket, usize::MAX);
        if padded == rows || x_rot.len() != rows * weight.k {
            return self.project_rotated_packed_exact(weight, x_rot, rows);
        }
        let x_pad = pad_rows_repeat_last(x_rot, rows, weight.k, padded);
        let mut out = self.project_rotated_packed_exact(weight, &x_pad, padded)?;
        out.truncate(rows * weight.n);
        Ok(out)
    }

    fn project_rotated_packed_exact(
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
            let canonical_manifest_idx = u64::from(self.manifest_idx_for(&weight.name));
            let _ = self.register_packed_weight(weight, canonical_manifest_idx, self.cfg.scale_mode)?;
        }
        let qa = quantize_activations_absmax(x_rot, rows, weight.k, self.cfg.act_bits)?;
        // Take `reg` and the active session out of `self` so the queries can borrow them while
        // `self` sends; both go back afterwards (the session only on success).
        let mut reg = self.groups.remove(&weight.name).expect("registered above");
        // The only decoded file-backed record lives on this stack. Load it
        // before reserving any projection slots, sending a query or releasing
        // a payment. Never regenerate a missing or invalid cache entry here.
        let loaded;
        let record = match &reg.verifier {
            RegisteredVerifier::Resident(r) => r.as_ref(),
            RegisteredVerifier::Indexed { digest } => {
                loaded = match self.projection_record(&weight.name, digest) {
                    Ok(r) => r,
                    Err(err) => {
                        self.groups.insert(weight.name.clone(), reg);
                        self.mark_broken();
                        return Err(err);
                    }
                };
                &loaded
            }
        };
        if record.layer.base.k != weight.k || record.layer.base.n_cols != weight.n
            || reg.col_scale.len() != weight.n
            || record.layer.packed_rows != self.cfg.packed_rows
            || record.layer.base.layer != u64::from(reg.canonical_manifest_idx)
        {
            self.groups.insert(weight.name.clone(), reg);
            return Err(client_err("projection differs from the registered packed geometry"));
        }
        let mut pre = self.active_prestaged.take();
        let mut limbs = std::mem::take(&mut self.active_limbs);
        let res = self.run_packed_projection(weight, &qa.data, rows, qa.q_max, &reg, record, &mut pre, &mut limbs);
        match res {
            Ok(y_limbs_and_plan) => {
                self.active_prestaged = pre;
                self.active_limbs = limbs;
                let (y_limbs, n_limbs, base) = y_limbs_and_plan;
                let y_int = recombine_balanced_radix_i128(&y_limbs, rows, weight.n, n_limbs, base);
                let mut out = vec![0f32; rows * weight.n];
                for r in 0..rows {
                    let asc = f64::from(qa.act_scales[r]);
                    for col in 0..weight.n {
                        out[r * weight.n + col] =
                            (y_int[r * weight.n + col] as f64 * asc * f64::from(reg.col_scale[col])) as f32;
                    }
                }
                self.groups.insert(weight.name.clone(), reg);
                Ok(out)
            }
            Err(err) => {
                // A burned file record must stay burned. Only resident groups
                // can rebuild a verifier locally on this connection.
                self.active_prestaged = None;
                self.next_prestaged = None;
                self.active_limbs = StepLimbSessions::default();
                self.next_limbs = StepLimbSessions::default();
                let retirement_error = if record.sketch.is_retired()
                    && matches!(reg.verifier, RegisteredVerifier::Indexed { .. })
                {
                    let err = self.dsketch
                        .as_ref()
                        .and_then(|(path, reader, _)| reader.retire_packed(path, &weight.name).err());
                    self.mark_broken();
                    err
                } else {
                    None
                };
                if let RegisteredVerifier::Resident(r) = &mut reg.verifier {
                    if let Ok(iw) = weight.to_col_max_norm7_int_weight() {
                        if let Ok(fresh) =
                            PackedDirectStreamSketch::build(&r.layer, &iw, &SeedSource::OsEntropy)
                        {
                            r.sketch = fresh;
                        }
                    }
                }
                self.groups.insert(weight.name.clone(), reg);
                if let Some(retirement) = retirement_error {
                    return Err(client_err(format!(
                        "{err}; failed to persist DRGSKT04 retirement for {:?}: {retirement}",
                        weight.name
                    )));
                }
                Err(err)
            }
        }
    }

    /// The packed queries of one projection: plan every (limb, row chunk), take its row slot from
    /// its limb's step-wide session (the first row chunk: limb 0 on the active session, limb `p`
    /// on `limbs`, all at the same slot) or a freshly staged one-shot session (later row chunks),
    /// send them (as barriers when `barrier_multi`), and return the decrypted limbs with the
    /// radix plan. Every query consumes a row slot of its own session and matrix exactly once.
    fn run_packed_projection(
        &mut self,
        weight: &BonsaiPtq1Weight,
        q_data: &[i16],
        rows: usize,
        q_max: i32,
        reg: &RegisteredLocalPackedGroup,
        record: &PackedSketchRecord,
        pre: &mut Option<ActivePrestagedPackedSession>,
        limbs: &mut StepLimbSessions,
    ) -> Result<(Vec<i64>, usize, i64), InferenceError> {
        let packed_rows = self.cfg.packed_rows;
        let plp = record.layer;
        let (lmax, n_limbs, base) = public_balanced_radix_plan_i16(&plp.base, q_max)?;
        let limbs_i16 = split_balanced_radix_i16(q_data, rows, weight.k, lmax, n_limbs, base)?;
        let limb_stride = rows * weight.k;
        let out_limb_stride = rows * weight.n;

        /// The session a planned query draws its row slot from.
        #[derive(Clone, Copy)]
        enum QuerySession {
            /// The step-wide session of this activation limb.
            Limb(usize),
            /// `one_shots[i]`.
            OneShot(usize),
        }
        struct Planned {
            out_at: usize,
            active_rows: usize,
            limb_flags: u8,
            sid: u64,
            from: QuerySession,
            query: PackedStreamBatchQuery,
            pending: PackedStreamPending,
        }
        let mut one_shots: Vec<StreamSession> = Vec::new();
        let mut planned: Vec<Planned> = Vec::new();
        // The slot the first row chunk takes on the active (limb-0) session. Prefer the reserved
        // step slice `[step_row_offset .. step_row_offset + active_rows)`; for out-of-step callers
        // (e.g. sequential `blk.64` MTP drafts without `begin_step`), the next unused contiguous
        // slice for this weight. Every further limb takes the same slot on its own session.
        let first_rows = rows.min(packed_rows);
        let step_slot = pre.as_ref().and_then(|ps| {
            if ps.packed_rows != packed_rows {
                None
            } else if ps.step_rows == first_rows {
                ps.slice_free(&weight.name, ps.step_row_offset, first_rows)
                    .then_some((ps.sid, ps.step_row_offset))
            } else {
                ps.first_free_slice(&weight.name, first_rows).map(|off| (ps.sid, off))
            }
        });
        for p_idx in 0..n_limbs {
            let limb_data = &limbs_i16[p_idx * limb_stride..(p_idx + 1) * limb_stride];
            let limb_flags = (if n_limbs == 1 { DPW_LIMB_FLAG_I16_FUSED } else { 0u8 })
                | (((p_idx as u8) & 0x7F) << 1);
            let mut r0 = 0usize;
            while r0 < rows {
                let active_rows = (rows - r0).min(packed_rows);
                let chunk = &limb_data[r0 * weight.k..(r0 + active_rows) * weight.k];
                let limb_slot = match step_slot {
                    Some((_, row_offset)) if r0 == 0 && p_idx == 0 => Some(row_offset),
                    Some((parent_sid, row_offset)) if r0 == 0 => {
                        self.ensure_limb_session(parent_sid, packed_rows, limbs, p_idx)?;
                        limbs.limbs[p_idx - 1]
                            .slice_free(&weight.name, row_offset, active_rows)
                            .then_some(row_offset)
                    }
                    _ => None,
                };
                let (sid, from, query, pending) = if let Some(row_offset) = limb_slot {
                    let ps = if p_idx == 0 {
                        pre.as_mut().expect("slot came from it")
                    } else {
                        &mut limbs.limbs[p_idx - 1]
                    };
                    ps.mark_used(&weight.name, row_offset, active_rows);
                    let (q, pend) =
                        ps.session.query_packed_slice_i16(&plp, chunk, row_offset, active_rows)?;
                    (ps.sid, QuerySession::Limb(p_idx), q, pend)
                } else {
                    let sess =
                        StreamSession::new_single(&self.cfg.params, &self.cfg.crs_seed, &SeedSource::OsEntropy)?;
                    let ack = self.stage_packed_ksk(packed_rows, plp.block_cols, &sess)?;
                    let (q, pend) = sess.query_packed_slice_i16(&plp, chunk, 0, active_rows)?;
                    one_shots.push(sess);
                    (ack.sid, QuerySession::OneShot(one_shots.len() - 1), q, pend)
                };
                planned.push(Planned {
                    out_at: p_idx * out_limb_stride + r0 * weight.n,
                    active_rows,
                    limb_flags,
                    sid,
                    from,
                    query,
                    pending,
                });
                r0 += active_rows;
            }
        }

        let mut y_limbs = vec![0i64; n_limbs * out_limb_stride];
        let single = rows == 1 && packed_rows == 1 && planned.len() == 1 && self.tab_payer.is_none();
        let per_frame = if self.cfg.barrier_multi { DPW_MULTI_MAX_QUERIES } else { 1 };
        let mut it = planned.into_iter().peekable();
        while it.peek().is_some() {
            // Queries stay in `metas` (requests borrow them); pendings move into the requests.
            let (metas, pendings): (Vec<_>, Vec<_>) = it
                .by_ref()
                .take(per_frame)
                .map(|pq| ((pq.out_at, pq.active_rows, pq.limb_flags, pq.sid, pq.from, pq.query), pq.pending))
                .unzip();
            let spans: Vec<(usize, usize)> =
                metas.iter().map(|m| (m.0, m.1 * weight.n)).collect();
            let built: Vec<DpwPackedBatchRequest<'_>> = metas
                .iter()
                .zip(pendings)
                .map(|((_, _, limb_flags, sid, from, query), pending)| DpwPackedBatchRequest {
                    sid: *sid,
                    gid: reg.gid,
                    scale_mode: reg.scale_mode,
                    limb_flags: *limb_flags,
                    session: match *from {
                        QuerySession::OneShot(i) => &one_shots[i],
                        QuerySession::Limb(0) => &pre.as_ref().expect("planned from the active session").session,
                        QuerySession::Limb(p) => &limbs.limbs[p - 1].session,
                    },
                    plp: &record.layer,
                    mask_public: &record.mask,
                    sketch: &record.sketch,
                    query,
                    pending,
                    expected_group_manifest_root: reg.group_manifest_root,
                })
                .collect();
            let outs = if self.cfg.barrier_multi {
                self.query_packed_multi(built)?
            } else {
                let mut v = Vec::with_capacity(built.len());
                for req in built {
                    v.push(self.query_packed_batch(req)?);
                }
                v
            };
            for ((at, len), out) in spans.into_iter().zip(outs) {
                y_limbs[at..at + len].copy_from_slice(&out.decrypted);
                if single {
                    self.verified_projection = out.stream_receipt.filter(|sr| sr.fee == 0)
                        .zip(out.verified_payment)
                        .map(Box::new);
                }
            }
        }
        Ok((y_limbs, n_limbs, base))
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
        let canonical_manifest_idx = u64::from(self.manifest_idx_for(&weight.name));
        self.register_packed_weight(weight, canonical_manifest_idx, self.cfg.scale_mode)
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
    use dregg_onion::blind_stream::{BlindEgressRelay, BlindIngressRelay, BlindRelayPolicy};
    use dregg_onion::hornet::generate_worker_keypair;
    use solana_address::Address;

    use crate::channel::PqTabTerms;

    use dark_pouw::stream_reinspire::{
        unpack_bits, y_col_merkle_root, PackedPrestagedMask, Q_STREAM,
    };
    use dreggference_wire::col_dispute::dispute58::host::build_y58_tree;

    #[test]
    fn dpw_frame_deadline_bounds_each_dripped_read_across_header_and_payload() {
        use std::cell::{Cell, RefCell};
        use std::rc::Rc;

        struct DripReader {
            wire: Vec<u8>,
            pos: usize,
            clock: Rc<Cell<Instant>>,
        }

        impl Read for DripReader {
            fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
                if out.is_empty() || self.pos == self.wire.len() {
                    return Ok(0);
                }
                out[0] = self.wire[self.pos];
                self.pos += 1;
                self.clock.set(self.clock.get() + Duration::from_millis(1));
                Ok(1)
            }
        }

        let mut wire = Vec::new();
        write_dpw_frame(&mut wire, DPW_MSG_OK, b"four").unwrap();
        assert_eq!(wire.len(), 20);
        let start = Instant::now();
        let clock = Rc::new(Cell::new(start));
        let mut drip = DripReader {
            wire: wire.clone(),
            pos: 0,
            clock: clock.clone(),
        };
        let timeouts = Rc::new(RefCell::new(Vec::new()));
        let observed_timeouts = timeouts.clone();
        let err = read_dpw_frame_bounded_inner(
            &mut drip,
            64,
            start + Duration::from_millis(18),
            || clock.get(),
            move |_, remaining| {
                observed_timeouts.borrow_mut().push(remaining);
                Ok(())
            },
        )
        .unwrap_err();
        assert!(err.to_string().contains("frame read deadline exceeded"), "{err}");
        assert_eq!(drip.pos, 18, "the shared deadline expires in the payload, not a fresh header phase");
        let timeouts = timeouts.borrow();
        assert_eq!(timeouts.len(), 18);
        assert_eq!(timeouts[0], Duration::from_millis(18));
        assert_eq!(timeouts[17], Duration::from_millis(1));

        // Control: exactly the same valid one-byte-dripped frame fits a 21 ms whole-frame budget.
        let control_start = Instant::now();
        let control_clock = Rc::new(Cell::new(control_start));
        let mut control = DripReader {
            wire,
            pos: 0,
            clock: control_clock.clone(),
        };
        let (msg_type, payload) = read_dpw_frame_bounded_inner(
            &mut control,
            64,
            control_start + Duration::from_millis(21),
            || control_clock.get(),
            |_, _| Ok(()),
        )
        .unwrap();
        assert_eq!(msg_type, DPW_MSG_OK);
        assert_eq!(payload, b"four");
    }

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
        /// `DPW_MSG_PAY_TAB_TICK` frames (ticks that did not ride on a barrier).
        standalone_tick_frames: u32,
        multi_barriers: u32,
        gate_refusals: u32,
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

    /// Mirror of the C++ worker's per-tab barrier ledger (`tab_verifier_store::admit_barrier`).
    #[derive(Default)]
    struct MockLedger {
        started: bool,
        paid_base: u64,
        owed: u64,
    }

    struct MockWorker {
        worker_seed: [u8; 57],
        worker_pk: [u8; ED448_PUBLIC_KEY_LEN],
        params: StreamParams,
        crs: Digest,
        tamper_b_star: bool,
        registerable: HashMap<String, IntWeight>,
        tab_verifiers: BTreeMap<(TabDigest32, TabDigest32), TabTickVerifier>,
        ledgers: BTreeMap<(TabDigest32, TabDigest32), MockLedger>,
        tab: Option<(TabDigest32, TabDigest32)>,
        groups: BTreeMap<u64, MockGroup>,
        sessions: BTreeMap<u64, MockSession>,
        seq: u64,
        summary: MockWorkerSummary,
    }

    fn mock_err(msg: &str) -> Vec<u8> {
        let mut err = Vec::new();
        put_wire_str(&mut err, msg);
        err
    }

    impl MockWorker {
        fn tick(&mut self, wire: &[u8]) -> Result<PayTabTickBinResp, String> {
            let frame = TabTickFrame::from_wire_bytes(wire).map_err(|e| format!("{e:?}"))?;
            let v = self
                .tab_verifiers
                .get_mut(&(frame.tab_id, frame.allowance_id))
                .ok_or("unknown tab")?;
            let delta = v.verify_wire_tick(wire).map_err(|e| format!("{e:?}"))?;
            self.summary.verified_ticks += delta;
            self.summary.accrued_total = v.accrued_payout().unwrap();
            Ok(PayTabTickBinResp {
                delta_ticks: delta,
                highest_tick: v.highest_tick(),
                accrued_payout: self.summary.accrued_total,
            })
        }

        fn admit(&mut self, fee: u64, queries: u64) -> Result<(), String> {
            let Some(key) = self.tab else { return Ok(()) };
            let v = &self.tab_verifiers[&key];
            let (unit, accrued) = (v.unit_price(), v.accrued_payout().unwrap());
            if fee < unit * queries {
                return Err("barrier fee is below this worker's price".into());
            }
            let led = self.ledgers.entry(key).or_default();
            if !led.started {
                led.started = true;
                led.paid_base = accrued;
            }
            let paid = accrued - led.paid_base;
            if led.owed > paid && led.owed - paid >= unit {
                self.summary.gate_refusals += 1;
                return Err("previous query barrier unpaid".into());
            }
            led.owed += fee;
            Ok(())
        }

        fn refund(&mut self, fee: u64) {
            if let Some(key) = self.tab {
                let led = self.ledgers.entry(key).or_default();
                led.owed -= fee.min(led.owed);
            }
        }

        fn unit_price(&self) -> u64 {
            self.tab.map_or(0, |k| self.tab_verifiers[&k].unit_price())
        }

        fn serve_query(&mut self, payload: &[u8]) -> Result<Vec<u8>, String> {
            let query_sha256: [u8; 32] = Sha256::digest(payload).into();
            let mut off = 0usize;
            let sid = read_u64_le(payload, &mut off).unwrap();
            let gid = read_u64_le(payload, &mut off).unwrap();
            let _sm = read_u8(payload, &mut off).unwrap();
            let _sb = read_u8(payload, &mut off).unwrap();
            let _lf = read_u8(payload, &mut off).unwrap();
            let qflags = read_u8(payload, &mut off).unwrap();
            let qauth = if (qflags & DPW_PACKED_QFLAG_INLINE_QAUTH) != 0 {
                let raw: [u8; WORKER_QAUTH_WIRE_BYTES] = payload[off..off + WORKER_QAUTH_WIRE_BYTES]
                    .try_into()
                    .unwrap();
                off += WORKER_QAUTH_WIRE_BYTES;
                Some(WorkerQueryAuth::from_bytes(&raw).expect("valid mock inline qauth"))
            } else {
                None
            };
            let (has_slice, req_off, req_act) = if (qflags & DPW_PACKED_QFLAG_ROW_SLICE) != 0 {
                (
                    true,
                    read_u32_le(payload, &mut off).unwrap() as usize,
                    read_u32_le(payload, &mut off).unwrap() as usize,
                )
            } else {
                (false, 0, 0)
            };
            let q_len = read_u32_le(payload, &mut off).unwrap() as usize;
            let query = PackedStreamBatchQuery::from_bytes(&payload[off..off + q_len]).unwrap();
            let (params, crs) = (self.params, self.crs);
            let sess = self.sessions.get_mut(&sid).expect("mock staged sid");
            let grp = self.groups.get(&gid).expect("mock group gid");
            let row_offset = if has_slice { req_off } else { 0 };
            let active_rows = if has_slice { req_act } else { sess.packed_rows };
            assert_eq!(query.packed_rows, active_rows);

            let first_pack = !sess.masks.contains_key(&gid);
            let pack_count = &mut self.summary.pack_count;
            let (srv, pre, consumed_rows) = sess.masks.entry(gid).or_insert_with(|| {
                *pack_count += 1;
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
            if consumed_rows[row_offset..row_offset + active_rows].iter().any(|&u| u) {
                self.summary.reuse_refusals += 1;
                return Err("packed mask row already consumed".into());
            }
            for c in &mut consumed_rows[row_offset..row_offset + active_rows] {
                *c = true;
            }
            let (mut resp, rec) = srv
                .apply_prestaged_scan_slice(&grp.iw, &query, pre, row_offset)
                .unwrap();
            if self.tamper_b_star {
                resp.b_star[0] = (resp.b_star[0] + 1) % Q_STREAM;
            }
            let y_rm = rec.y();
            resp.y_root = build_y58_tree(y_rm).unwrap().root();
            let mut row_roots = Vec::with_capacity(active_rows);
            for r in 0..active_rows {
                let row = &y_rm[r * grp.iw.n..(r + 1) * grp.iw.n];
                row_roots.push(build_y58_tree(row).unwrap().root());
            }
            let resp_bytes = resp.to_bytes();
            let b_star_sha256: [u8; 32] = Sha256::digest(&resp_bytes[8..resp_bytes.len() - 32]).into();
            let y_col_root = y_col_merkle_root(active_rows, grp.iw.n, y_rm);
            self.seq += 1;
            let mut rc = WorkerReceipt {
                manifest_root: grp.manifest_root,
                layer_idx: grp.layer_id,
                query_sha256,
                b_star_sha256,
                y_col_merkle_root: y_col_root,
                seq: self.seq,
                worker_pubkey: self.worker_pk,
                signature: [0u8; 114],
            };
            rc.sign_with_seed(&self.worker_seed);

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
            if let Some(auth) = qauth {
                let worker_sk = Ed448SigningKey::from_seed(self.worker_seed);
                let pq_key = crate::receipt_pq::ReceiptPqKey::from_ed448(&worker_sk);
                let b_star_root = resp.dispute58_b_star_root().unwrap();
                let sr = WorkerStreamReceipt {
                    channel: auth.channel,
                    worker: worker_sk.verifying_key(),
                    model_id: 1,
                    matrix_idx: u32::try_from(grp.layer_id).expect("mock layer_id fits u32"),
                    m_rows: active_rows as u32,
                    seq: auth.seq,
                    issued_slot: auth.min_slot,
                    query_root: auth.query_root,
                    ksk_root: auth.ksk_root,
                    y_root: resp.y_root,
                    b_star_root,
                    fee: auth.fee,
                    signature: dregg_id::ed448::Ed448Signature([0u8; 114]),
                    pq: dreggference_wire::pq_receipt::PqAttestation::UNSIGNED,
                }
                .sign_with(&worker_sk, &pq_key);
                out.push(DPW_STREAM_RECEIPT_FULL);
                out.extend_from_slice(&sr.to_bytes());
            } else {
                out.push(DPW_STREAM_RECEIPT_NONE);
            }
            Ok(out)
        }

        fn serve_multi(&mut self, payload: &[u8]) -> Result<Vec<u8>, String> {
            let (n_ticks, m) = (usize::from(payload[0]), usize::from(payload[1]));
            let fee = u64::from_le_bytes(payload[4..12].try_into().unwrap());
            let mut off = DPW_MULTI_HEADER_BYTES;
            let mut ack = PayTabTickBinResp {
                delta_ticks: 0,
                highest_tick: 0,
                accrued_payout: 0,
            };
            for _ in 0..n_ticks {
                let a = self.tick(&payload[off..off + TAB_TICK_WIRE_BYTES])?;
                ack = PayTabTickBinResp {
                    delta_ticks: ack.delta_ticks + a.delta_ticks,
                    ..a
                };
                off += TAB_TICK_WIRE_BYTES;
            }
            self.admit(fee, m as u64)?;
            self.summary.multi_barriers += 1;
            let mut subs = Vec::new();
            for _ in 0..m {
                let len = u32::from_le_bytes(payload[off..off + 4].try_into().unwrap()) as usize;
                off += 4;
                match self.serve_query(&payload[off..off + len]) {
                    Ok(r) => subs.push(r),
                    Err(e) => {
                        self.refund(fee);
                        return Err(e);
                    }
                }
                off += len;
            }
            let mut out = vec![n_ticks as u8, m as u8, 0, 0];
            out.extend_from_slice(&ack.delta_ticks.to_le_bytes());
            out.extend_from_slice(&ack.highest_tick.to_le_bytes());
            out.extend_from_slice(&ack.accrued_payout.to_le_bytes());
            for r in subs {
                out.extend_from_slice(&(r.len() as u32).to_le_bytes());
                out.extend_from_slice(&r);
            }
            Ok(out)
        }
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
            let mut w = MockWorker {
                worker_seed,
                worker_pk: worker_sk.verifying_key().0,
                params,
                crs,
                tamper_b_star,
                registerable,
                tab_verifiers: BTreeMap::new(),
                ledgers: BTreeMap::new(),
                tab: None,
                groups: initial_groups,
                sessions: BTreeMap::new(),
                seq: 0,
                summary: MockWorkerSummary {
                    verified_ticks: 0,
                    accrued_total: 0,
                    pack_count: 0,
                    reuse_refusals: 0,
                    standalone_tick_frames: 0,
                    multi_barriers: 0,
                    gate_refusals: 0,
                },
            };

            while let Ok((mtype, payload)) = read_dpw_frame_bounded(&mut sock, 64 * 1024 * 1024) {
                let reply: Result<Vec<u8>, String> = match mtype {
                    DPW_MSG_HELLO => {
                        assert!(payload.len() == 4 || payload.len() == 8);
                        let pq = crate::receipt_pq::ReceiptPqKey::from_ed448(&worker_sk);
                        let mut out = Vec::new();
                        put_wire_str(&mut out, "mock-gpu");
                        out.extend_from_slice(&w.worker_pk);
                        out.extend_from_slice(&[0u8; 32]);
                        out.extend_from_slice(&pq.pk_hash());
                        out.extend_from_slice(pq.pk());
                        Ok(out)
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
                        let iw = w.registerable.get(&name).expect("mock registerable weight").clone();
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
                        w.groups.insert(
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
                        Ok(out)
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
                        let held = w.tab_verifiers.entry((tab_id, aid)).or_insert(v);
                        let mut out = max_step.to_le_bytes().to_vec();
                        out.extend_from_slice(&held.highest_tick().to_le_bytes());
                        w.tab = Some((tab_id, aid));
                        Ok(out)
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
                        let ksk_root = dark_pouw::stream_reinspire::ksk_upload_dispute58_root(
                            std::slice::from_ref(&upload),
                        ).unwrap();
                        let staged_groups = w.groups.len().max(1) as u32;
                        w.sessions.insert(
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
                        Ok(out)
                    }
                    DPW_MSG_STREAM_PACKED_QUERY => {
                        let fee = w.unit_price();
                        w.admit(fee, 1).and_then(|()| {
                            w.serve_query(&payload).inspect_err(|_| w.refund(fee))
                        })
                    }
                    DPW_MSG_QUERY_PACKED_MULTI => w.serve_multi(&payload),
                    DPW_MSG_PAY_TAB_TICK => {
                        w.summary.standalone_tick_frames += 1;
                        w.tick(&payload).map(|ack| ack.encode().to_vec())
                    }
                    _ => Err("unexpected opcode".into()),
                };
                match reply {
                    Ok(out) => write_dpw_frame(&mut sock, DPW_MSG_OK, &out).unwrap(),
                    Err(e) => write_dpw_frame(&mut sock, DPW_MSG_ERROR, &mock_err(&e)).unwrap(),
                }
            }
            w.summary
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
                // The mock worker sends no stream receipt: this test covers tick accounting only.
                allow_unbacked_dev_payment: true,
                ..DpwPackedGpuConfig::default()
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
                    claim_ticks: 0,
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
                // Inspect a crash-image copy while the live client owns the original session.
                let on_disk_path = dir.path().join("tab-inspect.session");
                std::fs::copy(&session_path, &on_disk_path).unwrap();
                let on_disk = PqTabPayer::resume(&on_disk_path).unwrap();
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

    #[test]
    fn dpw_global_manifest_pin_does_not_disable_per_group_check() {
        // A single signed root cannot authenticate two different commitments.
        // Exercise both the C++ global override and the group-only alternative.
        for receipt_root in [[0; 32], [0x42; 32]] {
            reject_split_manifest_roots(receipt_root);
        }
    }

    fn reject_split_manifest_roots(receipt_root: [u8; 32]) {
        let params = StreamParams::insecure_test(64);
        let crs = [0x17u8; 32];
        let (k, n, packed_rows) = (32usize, 32usize, 4usize);
        let block_cols = default_packed_block_cols(params.n, k, packed_rows).unwrap();
        let w: Vec<i8> = (0..k * n)
            .map(|i| (((i * 7 + 3) % 11) as i8) - 5)
            .collect();
        let iw = IntWeight {
            name: "dual-root.proj".into(),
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
        let sketch = PackedDirectStreamSketch::build(&srv.public, &iw, &SeedSource::OsEntropy).unwrap();
        let worker_seed = [0x5Au8; 57];
        let worker_pk = Ed448SigningKey::from_seed(worker_seed).verifying_key().0;

        // HELLO carries global root zero. The request independently expects
        // group root 0x42. Neither signed value satisfies both expectations.
        let mut initial_groups = BTreeMap::new();
        initial_groups.insert(
            1,
            MockGroup {
                layer_id,
                iw: iw.clone(),
                manifest_root: receipt_root,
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
        let mut client = DpwPackedGpuClient::connect_pinned(
            &addr.to_string(),
            worker_pk,
            DpwPackedGpuConfig {
                params,
                crs_seed: crs,
                packed_rows,
                expected_manifest_root: Some([0u8; 32]),
                ..DpwPackedGpuConfig::default()
            },
        )
        .unwrap();
        let session = StreamSession::new_single(&params, &crs, &SeedSource::OsEntropy).unwrap();
        let ack = client.stage_packed_ksk(packed_rows, block_cols, &session).unwrap();
        let x: Vec<i16> = (0..3 * k).map(|i| ((i % 7) as i16) - 3).collect();
        let (query, pending) = session.query_packed_rows_i16(&srv.public, &x, 3).unwrap();
        let err = client
            .query_packed_batch(DpwPackedBatchRequest {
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
            })
            .unwrap_err();
        assert!(matches!(err, InferenceError::StreamRejected(StreamReject::Direct)), "{err}");
        assert_eq!(session.sk_reads(), 0, "the dual-root mismatch is rejected before decryption");
        assert_eq!(client.stats().rejected_queries, 1);
        assert!(client.last_receipt.is_none());
        drop(client);
        assert_eq!(handle.join().unwrap().verified_ticks, 0);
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
    fn bonsai_infer_dsketch_reload_is_byte_exact_and_digest_checked() {
        use crate::dsketch::DsketchWriter;

        let params = StreamParams::insecure_test(128);
        let crs = [0xC3u8; 32];
        let (k, n, packed_rows, layer) = (64usize, 48usize, 8usize, 0u64);
        let weight = make_synth_q4_weight("blk.64.nextn.eh_proj.weight", k, n);
        let iw = weight.to_col_max_norm7_int_weight().unwrap();
        let block_cols = default_packed_block_cols(params.n, k, packed_rows).unwrap();
        let (server, mask, sketch) = PackedStreamServerLayer::setup_and_build_sketch_streaming(
            &params,
            &crs,
            layer,
            &iw,
            packed_rows,
            block_cols,
            &SeedSource::FixedForBenchmark(b"cache-reload-test"),
        )
        .unwrap();
        let record = PackedSketchRecord::new(server.public, mask, sketch).unwrap();
        let expected_bytes = record.encode().unwrap();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("model.dsketch");
        let key = SketchMacKey::from_secret(&[0x3C; 32]);
        let binding = crate::dsketch::WeightBinding {
            matrix_idx: 0,
            dim_k: k as u32,
            dim_n: n as u32,
            w_digest: record.layer.base.w_digest,
            w_mat_root: None,
            manifest_path: Vec::new(),
        };
        let mut writer = DsketchWriter::create(&path, &key, &crs).unwrap();
        writer.append_packed(&weight.name, &record, binding.clone()).unwrap();
        writer.finish().unwrap();
        // The same records under another epoch's CRS seed are refused on attach.
        let stale_path = dir.path().join("stale-epoch.dsketch");
        let mut stale = DsketchWriter::create(&stale_path, &key, &[0xC4; 32]).unwrap();
        assert!(stale.append_packed(&weight.name, &record, binding).is_err(), "record seed != container CRS");
        stale.finish().unwrap();

        let mut reader = DsketchReader::open(&path, &key).unwrap();
        let loaded = load_validated_packed_record(
            &mut reader, &weight.name, &params, &crs, layer, &iw, packed_rows,
        )
        .unwrap();
        assert_eq!(loaded.encode().unwrap(), expected_bytes);
        let mut wrong_weight = iw.clone();
        wrong_weight.w[0] ^= 1;
        assert!(load_validated_packed_record(
            &mut reader, &weight.name, &params, &crs, layer, &wrong_weight, packed_rows,
        )
        .is_err());
        assert!(load_validated_packed_record(
            &mut reader, &weight.name, &params, &crs, layer + 1, &iw, packed_rows,
        )
        .is_err());

        let worker_seed = [0x6Bu8; 57];
        let worker_pk = Ed448SigningKey::from_seed(worker_seed).verifying_key().0;
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let handle = mock_dpw_packed_worker_multi(
            listener,
            worker_seed,
            BTreeMap::new(),
            HashMap::from([(weight.name.clone(), iw)]),
            params,
            crs,
            false,
        );
        let mut client = DpwPackedGpuClient::connect_pinned(
            &addr.to_string(),
            worker_pk,
            DpwPackedGpuConfig {
                params,
                crs_seed: crs,
                packed_rows,
                ..DpwPackedGpuConfig::default()
            },
        )
        .unwrap();
        let err = client.load_dsketch(&stale_path, &key).unwrap_err();
        assert!(err.to_string().contains("CRS"), "{err}");
        let other_key = SketchMacKey::from_secret(&[0x3D; 32]);
        assert!(client.load_dsketch(&path, &other_key).is_err(), "a cache under another key is refused");
        assert_eq!(client.load_dsketch(&path, &key).unwrap(), 2);
        client.prepare_weight(&weight).unwrap();
        assert_eq!(client.stats().dsketch_hits, 1);
        let RegisteredVerifier::Indexed { digest } = client.groups[&weight.name].verifier else {
            panic!("registered file record retained in memory");
        };
        let loaded = client.projection_record(&weight.name, &digest).unwrap();
        assert!(loaded.layer == record.layer);
        assert!(loaded.mask == record.mask);
        drop(client);
        handle.join().unwrap();
    }

    /// `--sketch-bank`: registration loads the group's bank and checks its active slot against the
    /// quantized weight; a reply with no worker stream receipt (nothing to export if it burned a
    /// slot) is refused before any secret is read and burns nothing.
    #[test]
    fn dpw_sketch_bank_registers_active_slot_and_refuses_receiptless_replies() {
        use crate::dsketch::{DsketchWriter, WeightBinding};

        let params = StreamParams::insecure_test(128);
        let crs = [0xC5u8; 32];
        let (k, n, packed_rows, layer) = (64usize, 48usize, 8usize, 0u64);
        let weight = make_synth_q4_weight("blk.3.ffn_down.weight", k, n);
        let iw = weight.to_col_max_norm7_int_weight().unwrap();
        let block_cols = default_packed_block_cols(params.n, k, packed_rows).unwrap();
        let (server, mask) =
            PackedStreamServerLayer::setup(&params, &crs, layer, &iw, packed_rows, block_cols).unwrap();
        let records: Vec<_> = (0..2)
            .map(|_| {
                let sk = PackedDirectStreamSketch::build(&server.public, &iw, &SeedSource::OsEntropy).unwrap();
                PackedSketchRecord::new(server.public, mask.clone(), sk).unwrap()
            })
            .collect();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("bank.dsketch");
        let key = SketchMacKey::from_secret(&[0x3E; 32]);
        let binding = WeightBinding {
            matrix_idx: 0,
            dim_k: k as u32,
            dim_n: n as u32,
            w_digest: server.public.base.w_digest,
            w_mat_root: None,
            manifest_path: Vec::new(),
        };
        let mut writer = DsketchWriter::create(&path, &key, &crs).unwrap();
        writer.append_packed_sketch_bank(&weight.name, &records, binding).unwrap();
        writer.finish().unwrap();

        let worker_seed = [0x6Bu8; 57];
        let worker_pk = Ed448SigningKey::from_seed(worker_seed).verifying_key().0;
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let handle = mock_dpw_packed_worker_multi(
            listener,
            worker_seed,
            BTreeMap::new(),
            HashMap::from([(weight.name.clone(), iw)]),
            params,
            crs,
            false,
        );
        let mut client = DpwPackedGpuClient::connect_pinned(
            &addr.to_string(),
            worker_pk,
            DpwPackedGpuConfig { params, crs_seed: crs, packed_rows, ..DpwPackedGpuConfig::default() },
        )
        .unwrap();
        assert_eq!(client.load_sketch_bank(&path, &key).unwrap(), 1);
        assert!(client.load_dsketch(&path, &key).is_err(), "one cache mode per client");
        client.prepare_weight(&weight).unwrap();
        assert_eq!(client.stats().dsketch_hits, 1);
        let reg = client.groups.remove(&weight.name).unwrap();
        let (gid, plp, mask_public, sketch, manifest) =
            (reg.gid, reg.verifier.resident().layer, &reg.verifier.resident().mask,
             &reg.verifier.resident().sketch, reg.group_manifest_root);
        assert!(plp == records[0].layer && *mask_public == records[0].mask);
        assert_eq!(client.sketch_bank_of(gid).unwrap().active_slot(), Some(0));

        let session = StreamSession::new_single(&params, &crs, &SeedSource::OsEntropy).unwrap();
        let ack = client.stage_packed_ksk(packed_rows, block_cols, &session).unwrap();
        let x: Vec<i16> = (0..2 * k).map(|i| ((i % 5) as i16) - 2).collect();
        let (query, pending) = session.query_packed_rows_i16(&plp, &x, 2).unwrap();
        let err = client
            .query_packed_batch(DpwPackedBatchRequest {
                sid: ack.sid,
                gid,
                scale_mode: ScaleQuantMode::ColMaxNorm7,
                limb_flags: DPW_LIMB_FLAG_I16_FUSED,
                session: &session,
                plp: &plp,
                mask_public,
                sketch,
                query: &query,
                pending,
                expected_group_manifest_root: manifest,
            })
            .unwrap_err();
        assert!(matches!(err, InferenceError::StreamRejected(StreamReject::Direct)), "{err}");
        assert_eq!(session.sk_reads(), 0);
        let bank = client.sketch_bank_of(gid).unwrap();
        assert_eq!((bank.retired_mask(), bank.active_slot()), (0, Some(0)), "no slot burned");
        drop(client);
        handle.join().unwrap();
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
                ..DpwPackedGpuConfig::default()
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

    fn tab_payer_at(path: &std::path::Path, unit_price: u64) -> DpwPackedTabPayer {
        let session = PqTabPayer::new(
            Address::new_from_array([3; 32]),
            &Address::new_from_array([4; 32]),
            Address::new_from_array([5; 32]),
            PqTabTerms {
                nonce: [9; 32],
                allowance_id: [2; 32],
                max_ticks: 64,
                unit_price,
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
        .persist_to(path)
        .unwrap();
        DpwPackedTabPayer::new(session, unit_price).unwrap()
    }

    #[test]
    fn dpw_attach_rejects_qauth_fee_mismatch_before_registration_or_claim_tick() {
        let worker_seed = [0x6Du8; 57];
        let worker_pk = Ed448SigningKey::from_seed(worker_seed).verifying_key().0;
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let server = thread::spawn(move || {
            let (mut sock, _) = listener.accept().unwrap();
            let worker_sk = Ed448SigningKey::from_seed(worker_seed);
            let mut registrations = 0u32;
            let mut claim_ticks = 0u32;
            while let Ok((mtype, payload)) = read_dpw_frame_bounded(&mut sock, 64 * 1024) {
                match mtype {
                    DPW_MSG_HELLO => {
                        let pq = crate::receipt_pq::ReceiptPqKey::from_ed448(&worker_sk);
                        let mut out = Vec::new();
                        put_wire_str(&mut out, "fee-mismatch-worker");
                        out.extend_from_slice(&worker_pk);
                        out.extend_from_slice(&[0u8; 32]);
                        out.extend_from_slice(&pq.pk_hash());
                        out.extend_from_slice(pq.pk());
                        write_dpw_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    DPW_MSG_REGISTER_TAB_VERIFIER => {
                        registrations += 1;
                        let mut off = 140usize;
                        let max_step = read_u32_le(&payload, &mut off).unwrap();
                        let mut out = max_step.to_le_bytes().to_vec();
                        out.extend_from_slice(&0u32.to_le_bytes());
                        out.push(DPW_TAB_REG_FLAG_CLAIM_REQUIRED);
                        write_dpw_frame(&mut sock, DPW_MSG_OK, &out).unwrap();
                    }
                    DPW_MSG_PAY_TAB_TICK => {
                        claim_ticks += 1;
                        let frame = TabTickFrame::from_wire_bytes(&payload).unwrap();
                        let ack = PayTabTickBinResp {
                            delta_ticks: frame.tick,
                            highest_tick: frame.tick,
                            accrued_payout: 100 * u64::from(frame.tick),
                        };
                        write_dpw_frame(&mut sock, DPW_MSG_OK, &ack.encode()).unwrap();
                    }
                    other => panic!("unexpected opcode {other}"),
                }
            }
            (registrations, claim_ticks)
        });

        let mut cfg = DpwPackedGpuConfig {
            allow_unbacked_dev_payment: true,
            // QAUTH receipts are accepted only under the operator's ML-DSA-44 pin.
            expected_mldsa44_pk_hash: Some(
                crate::receipt_pq::ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(worker_seed)).pk_hash(),
            ),
            ..DpwPackedGpuConfig::default()
        };
        cfg.qauth = Some(DpwPackedQAuthConfig {
            channel: [0xC5; 32],
            model_id: 11,
            fee_per_query: 99,
            client_ed448_sk: Ed448SigningKey::from_seed([0x72; 57]),
            current_slot: 5_000,
            max_slot_skew: 64,
        });
        let mut client = DpwPackedGpuClient::connect_pinned(&addr.to_string(), worker_pk, cfg).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let session_path = dir.path().join("tab.session");
        let err = client
            .attach_tab_payer(tab_payer_at(&session_path, 100), DEFAULT_MAX_STEP_TICKS)
            .unwrap_err();
        assert!(err.to_string().contains("fee_per_query mismatch"), "{err}");
        assert!(client.tab_payer().is_none());
        assert_eq!(PqTabPayer::resume(&session_path).unwrap().released_ticks(), 0);
        drop(client);
        assert_eq!(server.join().unwrap(), (0, 0), "no registration or claim tick may escape");
    }

    /// One projection with more rows than `R` is ONE `QUERY_PACKED_MULTI` barrier of two queries;
    /// its fee is released only after both pass their pre-decrypt checks, and its ticks ride on the
    /// next barrier. A client that withholds them is refused by the worker's lag-one gate, and a
    /// tampered barrier releases nothing.
    #[test]
    fn dpw_packed_gpu_multi_barrier_piggybacks_ticks_gate_refuses_unpaid_and_tamper_pays_nothing() {
        let params = StreamParams::insecure_test(128);
        let crs = [0x3Bu8; 32];
        let (k, n, packed_rows) = (64usize, 32usize, 4usize);
        let w = make_synth_q4_weight("multi.proj", k, n);
        let iw = w.to_col_max_norm7_int_weight().unwrap();
        let worker_seed = [0x5Du8; 57];
        let worker_pk = Ed448SigningKey::from_seed(worker_seed).verifying_key().0;
        let x_of = |rows: usize, salt: usize| -> Vec<f32> {
            (0..rows * k).map(|i| (((i * 7 + salt) % 17) as f32 - 8.0) * 0.125).collect()
        };

        for (tamper, blind_tunnel, limited) in [
            (false, false, false), (true, false, false), (false, true, false), (false, false, true),
        ] {
            let mut registerable = HashMap::new();
            registerable.insert(w.name.clone(), iw.clone());
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            let handle = mock_dpw_packed_worker_multi(
                listener,
                worker_seed,
                BTreeMap::new(),
                registerable,
                params,
                crs,
                tamper,
            );
            let cfg = DpwPackedGpuConfig {
                params,
                crs_seed: crs,
                packed_rows,
                // The mock worker sends no stream receipt: this test covers tick accounting only.
                allow_unbacked_dev_payment: true,
                ..DpwPackedGpuConfig::default()
            };
            let mut _relay_handles = None;
            let mut client = if blind_tunnel {
                let worker_addr = addr.to_string();
                let ingress_keypair = generate_worker_keypair();
                let ingress_pk = ingress_keypair.public.clone();
                let egress = BlindEgressRelay::new(
                    generate_worker_keypair(),
                    BlindRelayPolicy::only([worker_addr.clone()]),
                )
                .with_ingress(ingress_pk.clone());
                let egress_pk = egress.public_key().clone();
                let egress = egress.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
                let ingress = BlindIngressRelay::new(
                    ingress_keypair,
                    BlindRelayPolicy::only([egress.local_addr().to_string()]),
                )
                .spawn(TcpListener::bind("127.0.0.1:0").unwrap())
                .unwrap();
                let (ingress_addr, egress_addr) =
                    (ingress.local_addr().to_string(), egress.local_addr().to_string());
                let route = BlindRoute {
                    ingress_addr: &ingress_addr,
                    ingress_pk: &ingress_pk,
                    egress_addr: &egress_addr,
                    egress_pk: &egress_pk,
                    worker_addr: &worker_addr,
                };
                let client = DpwPackedGpuClient::connect_blind_pinned(&route, worker_pk, cfg).unwrap();
                _relay_handles = Some((ingress, egress));
                client
            } else {
                DpwPackedGpuClient::connect_pinned(&addr.to_string(), worker_pk, cfg).unwrap()
            };
            let dir = tempfile::tempdir().unwrap();
            let session_path = dir.path().join("tab.session");
            let mut payer = tab_payer_at(&session_path, 100);
            if limited {
                payer.session = payer.session.with_release_window(1, std::time::Duration::from_secs(1)).unwrap();
            }
            client.attach_tab_payer(payer, DEFAULT_MAX_STEP_TICKS).unwrap();
            client.prepare_weight(&w).unwrap();

            // Barrier 1: 6 rows = a 4-row slice of the step session + a 2-row one-shot session.
            client.begin_step(6).unwrap();
            let x1 = x_of(6, 1);
            let got = client.project_rotated(&w, &x1, 6);
            if limited {
                assert!(got.unwrap_err().to_string().contains("window limit"));
                assert_eq!(client.tab_payer().unwrap().session().released_ticks(), 0);
                drop(client);
                let summary = handle.join().unwrap();
                assert_eq!((summary.multi_barriers, summary.verified_ticks), (0, 0));
                continue;
            }
            if tamper {
                assert!(matches!(got, Err(InferenceError::StreamRejected(_))), "{got:?}");
                let payer = client.tab_payer().unwrap();
                assert_eq!(payer.session().released_ticks(), 0, "a rejected barrier releases nothing");
                assert_eq!(payer.pending_ticks(), 0);
                assert_eq!(client.stats().tab_ticks_blocked, 1);
                assert_eq!(client.stats().sk_reads, 0);
                drop(client);
                let summary = handle.join().unwrap();
                assert_eq!((summary.multi_barriers, summary.verified_ticks), (1, 0));
                continue;
            }
            let got = got.unwrap();
            let want = w.apply_col_quant_rows(&x1, 6, ScaleQuantMode::ColMaxNorm7, 10).unwrap();
            for (g, e) in got.iter().zip(&want) {
                assert!((g - e).abs() <= 1e-4 * e.abs().max(1.0), "got={g} want={e}");
            }
            assert_eq!((client.stats().multi_barriers, client.stats().packed_queries), (1, 2));
            {
                let payer = client.tab_payer().unwrap();
                assert_eq!(payer.session().released_ticks(), 2, "fee of both queries owed after checks");
                assert_eq!(payer.pending_ticks(), 1, "its tick waits for the next barrier");
                assert_eq!(payer.confirmed_ticks(), 0);
            }
            let recorded: serde_json::Value =
                serde_json::from_slice(&std::fs::read(&session_path).unwrap()).unwrap();
            assert_eq!(recorded["released_ticks"], 2, "recorded first");

            // Barrier 2 carries barrier 1's tick.
            client.begin_step(1).unwrap();
            client.project_rotated(&w, &x_of(1, 2), 1).unwrap();
            {
                let payer = client.tab_payer().unwrap();
                assert_eq!((payer.confirmed_ticks(), payer.pending_ticks()), (2, 1));
                assert_eq!(payer.last_ack().unwrap().highest_tick, 2);
            }
            // End of run: the last barrier's tick goes out on its own.
            let ack = client.settle_pending_ticks().unwrap().unwrap();
            assert_eq!(ack.highest_tick, 3);
            assert_eq!(client.tab_payer().unwrap().confirmed_ticks(), 3);

            // Barrier 3 is served; withholding its tick gets barrier 4 refused.
            client.begin_step(1).unwrap();
            client.project_rotated(&w, &x_of(1, 3), 1).unwrap();
            client.tab_payer.as_mut().unwrap().pending.clear();
            client.begin_step(1).unwrap();
            let err = client.project_rotated(&w, &x_of(1, 4), 1).unwrap_err();
            assert!(err.to_string().contains("previous query barrier unpaid"), "{err}");

            drop(client);
            let summary = handle.join().unwrap();
            assert_eq!(summary.multi_barriers, 3, "the refused barrier is not served");
            assert_eq!(summary.gate_refusals, 1);
            assert_eq!(summary.standalone_tick_frames, 1);
            assert_eq!((summary.verified_ticks, summary.accrued_total), (3, 300));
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
            ..DpwPackedGpuConfig::default()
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
            ..DpwPackedGpuConfig::default()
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
            reg.verifier.resident().layer,
            reg.verifier.resident().mask.clone(),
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

    /// Live C++ `llama-dark-pouw-worker` check of the barrier wire on a real 2B weight: HELLO's
    /// `ML-DSA-44` key against an operator pin (zero and foreign pins refused, the Rust-derived pin
    /// of the worker's seed accepted), compact `QAUTH` stream receipts rebuilt from that key, a
    /// two-query `QUERY_PACKED_MULTI` barrier whose ticks ride on the next one, and the C++
    /// worker's lag-one gate refusing a barrier whose predecessor was never paid.
    #[test]
    #[ignore = "requires DPW_LIVE_WORKER_BIN and DPW_LIVE_2B_GGUF"]
    fn dpw_packed_gpu_live_cpp_worker_barrier_multi_compact_receipts_and_gate() {
        use std::fs::File;
        use std::io::BufReader;
        use std::process::{Child, Command, Stdio};

        use crate::gguf_import::GgufHeader;
        use crate::receipt_pq::ReceiptPqKey;

        struct KillChild(Child);
        impl Drop for KillChild {
            fn drop(&mut self) {
                let _ = self.0.kill();
                let _ = self.0.wait();
            }
        }

        let worker_bin = std::env::var("DPW_LIVE_WORKER_BIN").expect("DPW_LIVE_WORKER_BIN");
        let gguf_path = std::env::var("DPW_LIVE_2B_GGUF").expect("DPW_LIVE_2B_GGUF");
        let dir = tempfile::tempdir().unwrap();
        let port_file = dir.path().join("worker.port");
        let key_file = dir.path().join("worker.key");
        let worker_seed = [0x2Eu8; 57];
        std::fs::write(&key_file, worker_seed).unwrap();
        let worker_sk = Ed448SigningKey::from_seed(worker_seed);
        let worker_pk = worker_sk.verifying_key().0;
        let pin = ReceiptPqKey::from_ed448(&worker_sk).pk_hash();

        let child = Command::new(&worker_bin)
            .args(["--model", &gguf_path, "--host", "127.0.0.1", "--port", "0", "--port-file"])
            .arg(&port_file)
            .arg("--key-file")
            .arg(&key_file)
            .args(["--mode", "stream", "--model-id", "1"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("spawn llama-dark-pouw-worker");
        let _guard = KillChild(child);
        let mut port = None;
        for _ in 0..400 {
            if let Some(p) = std::fs::read_to_string(&port_file)
                .ok()
                .and_then(|s| s.trim().parse::<u16>().ok())
                .filter(|&p| p > 0)
            {
                port = Some(p);
                break;
            }
            thread::sleep(Duration::from_millis(25));
        }
        let addr = format!("127.0.0.1:{}", port.expect("worker port"));
        let packed_rows = 4usize;
        let cfg = |pin: Option<[u8; 32]>| DpwPackedGpuConfig {
            packed_rows,
            expected_mldsa44_pk_hash: pin,
            ..DpwPackedGpuConfig::default()
        };

        // 1. Operator pin at HELLO.
        let e = DpwPackedGpuClient::connect_pinned(&addr, worker_pk, cfg(Some([0u8; 32]))).err().unwrap();
        assert!(e.to_string().contains("no on-chain ML-DSA-44 pin"), "{e}");
        let e = DpwPackedGpuClient::connect_pinned(&addr, worker_pk, cfg(Some([1u8; 32]))).err().unwrap();
        assert!(e.to_string().contains("does not match its operator's on-chain pin"), "{e}");
        let mut c = cfg(Some(pin));
        c.qauth = Some(DpwPackedQAuthConfig {
            channel: [0xC4; 32],
            model_id: 1,
            fee_per_query: 100,
            client_ed448_sk: Ed448SigningKey::from_seed([0x71; 57]),
            current_slot: 5_000,
            max_slot_skew: 64,
        });
        let mut client = DpwPackedGpuClient::connect_pinned(&addr, worker_pk, c).expect("pinned worker");
        assert_eq!(client.worker_info.mldsa44_pk_hash, pin, "C++ and Rust derive the same ML-DSA-44 key");

        // 2. A real 2B projection, paid from a tab.
        let mut f = BufReader::new(File::open(&gguf_path).unwrap());
        let header = GgufHeader::read(&mut f).unwrap();
        let hadamard = header.hadamard.clone().unwrap_or_default();
        let w = BonsaiPtq1Weight::load(&header, &mut f, "blk.0.ffn_gate.weight", &hadamard).unwrap();
        let session_path = dir.path().join("tab.session");
        client
            .attach_tab_payer(tab_payer_at(&session_path, 100), DEFAULT_MAX_STEP_TICKS)
            .unwrap();
        client.prepare_weight(&w).unwrap();
        let x_of = |rows: usize, salt: usize| -> Vec<f32> {
            (0..rows * w.k).map(|i| (((i * 13 + salt) % 23) as f32 - 11.0) * 0.0625).collect()
        };
        let check = |got: &[f32], x: &[f32], rows: usize| {
            let want = w.apply_col_quant_rows(x, rows, ScaleQuantMode::ColMaxNorm7, 10).unwrap();
            for (g, e) in got.iter().zip(&want) {
                assert!((g - e).abs() <= 1e-4 * e.abs().max(1.0), "got={g} want={e}");
            }
        };

        // Barrier 1: 6 rows -> two queries in one frame, both with compact receipts.
        let r0 = client.stats().response_bytes;
        client.begin_step(6).unwrap();
        let x1 = x_of(6, 1);
        let y1 = client.project_rotated(&w, &x1, 6).expect("live barrier 1");
        check(&y1, &x1, 6);
        let st = client.stats().clone();
        assert_eq!((st.multi_barriers, st.packed_queries, st.compact_stream_receipts), (1, 2, 2));
        assert_eq!(client.tab_payer().unwrap().pending_ticks(), 1);
        assert_eq!(client.tab_payer().unwrap().confirmed_ticks(), 0);

        // Barrier 2 carries barrier 1's ticks (fee 200 = 2 ticks).
        client.begin_step(1).unwrap();
        let x2 = x_of(1, 2);
        check(&client.project_rotated(&w, &x2, 1).expect("live barrier 2"), &x2, 1);
        assert_eq!(client.tab_payer().unwrap().confirmed_ticks(), 2);
        assert_eq!(client.tab_payer().unwrap().last_ack().unwrap().highest_tick, 2);
        let ack = client.settle_pending_ticks().unwrap().unwrap();
        assert_eq!(ack.highest_tick, 3);

        // 3. Barrier 3 served, its tick withheld: the C++ worker refuses barrier 4.
        client.begin_step(1).unwrap();
        client.project_rotated(&w, &x_of(1, 3), 1).expect("live barrier 3");
        client.tab_payer.as_mut().unwrap().pending.clear();
        client.begin_step(1).unwrap();
        let err = client.project_rotated(&w, &x_of(1, 4), 1).unwrap_err();
        assert!(err.to_string().contains("previous query barrier unpaid"), "{err}");
        eprintln!(
            "LIVE_CPP_BARRIER_MULTI_PASS: backend={} barriers={} packed_queries={} compact_receipts={} resp_bytes_barrier1={} ticks_confirmed={} gate_refused_unpaid=true pin_zero_refused=true pin_foreign_refused=true",
            client.worker_info.backend,
            client.stats().multi_barriers,
            client.stats().packed_queries,
            client.stats().compact_stream_receipts,
            st.response_bytes - r0,
            client.tab_payer().unwrap().confirmed_ticks(),
        );
    }

    /// Live `llama-dark-pouw-worker`: a tab registration replayed on a second connection buys
    /// nothing (the worker serves a tab's barriers only to a connection that showed the escrow's
    /// `PayWord` chain), the payer's own reconnect claims the tab with one tick released ahead and
    /// is not charged again for it, and a `QAUTH` whose fee is not the charged fee is refused.
    #[test]
    #[ignore = "requires DPW_LIVE_WORKER_BIN and DPW_LIVE_2B_GGUF"]
    fn dpw_packed_gpu_live_cpp_worker_replayed_tab_registration_and_qauth_fee() {
        use std::fs::File;
        use std::io::BufReader;
        use std::process::{Child, Command, Stdio};

        use crate::gguf_import::GgufHeader;
        use crate::receipt_pq::ReceiptPqKey;

        struct KillChild(Child);
        impl Drop for KillChild {
            fn drop(&mut self) {
                let _ = self.0.kill();
                let _ = self.0.wait();
            }
        }

        let worker_bin = std::env::var("DPW_LIVE_WORKER_BIN").expect("DPW_LIVE_WORKER_BIN");
        let gguf_path = std::env::var("DPW_LIVE_2B_GGUF").expect("DPW_LIVE_2B_GGUF");
        let dir = tempfile::tempdir().unwrap();
        let port_file = dir.path().join("worker.port");
        let key_file = dir.path().join("worker.key");
        let worker_seed = [0x2Eu8; 57];
        std::fs::write(&key_file, worker_seed).unwrap();
        let worker_sk = Ed448SigningKey::from_seed(worker_seed);
        let worker_pk = worker_sk.verifying_key().0;
        let pin = ReceiptPqKey::from_ed448(&worker_sk).pk_hash();

        let child = Command::new(&worker_bin)
            .args(["--model", &gguf_path, "--host", "127.0.0.1", "--port", "0", "--port-file"])
            .arg(&port_file)
            .arg("--key-file")
            .arg(&key_file)
            .args(["--mode", "stream", "--model-id", "1"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("spawn llama-dark-pouw-worker");
        let _guard = KillChild(child);
        let mut port = None;
        for _ in 0..400 {
            if let Some(p) = std::fs::read_to_string(&port_file)
                .ok()
                .and_then(|s| s.trim().parse::<u16>().ok())
                .filter(|&p| p > 0)
            {
                port = Some(p);
                break;
            }
            thread::sleep(Duration::from_millis(25));
        }
        let addr = format!("127.0.0.1:{}", port.expect("worker port"));
        let packed_rows = 4usize;
        let cfg = |qauth_fee: Option<u64>| {
            let mut c = DpwPackedGpuConfig {
                packed_rows,
                expected_mldsa44_pk_hash: Some(pin),
                ..DpwPackedGpuConfig::default()
            };
            c.qauth = qauth_fee.map(|fee_per_query| DpwPackedQAuthConfig {
                channel: [0xC5; 32],
                model_id: 1,
                fee_per_query,
                client_ed448_sk: Ed448SigningKey::from_seed([0x72; 57]),
                current_slot: 5_000,
                max_slot_skew: 64,
            });
            c
        };

        let mut f = BufReader::new(File::open(&gguf_path).unwrap());
        let header = GgufHeader::read(&mut f).unwrap();
        let hadamard = header.hadamard.clone().unwrap_or_default();
        let w = BonsaiPtq1Weight::load(&header, &mut f, "blk.0.ffn_gate.weight", &hadamard).unwrap();
        let x_of = |salt: usize| -> Vec<f32> {
            (0..w.k).map(|i| (((i * 13 + salt) % 23) as f32 - 11.0) * 0.0625).collect()
        };
        let check = |got: &[f32], x: &[f32]| {
            let want = w.apply_col_quant_rows(x, 1, ScaleQuantMode::ColMaxNorm7, 10).unwrap();
            for (g, e) in got.iter().zip(&want) {
                assert!((g - e).abs() <= 1e-4 * e.abs().max(1.0), "got={g} want={e}");
            }
        };
        let session_path = dir.path().join("tab.session");

        // 1. The payer: first connection to attach the tab, one barrier, paid in full.
        let mut payer_conn =
            DpwPackedGpuClient::connect_pinned(&addr, worker_pk, cfg(Some(100))).expect("payer connection");
        let first = payer_conn
            .attach_tab_payer(tab_payer_at(&session_path, 100), DEFAULT_MAX_STEP_TICKS)
            .unwrap();
        assert_eq!((first.worker_tick, first.resynced_ticks, first.claim_ticks), (0, 0, 0));
        payer_conn.prepare_weight(&w).unwrap();
        payer_conn.begin_step(1).unwrap();
        let x1 = x_of(1);
        check(&payer_conn.project_rotated(&w, &x1, 1).expect("payer barrier"), &x1);
        let ack = payer_conn.settle_pending_ticks().unwrap().unwrap();
        assert_eq!(ack.highest_tick, 1);
        let reg = payer_conn
            .tab_payer()
            .unwrap()
            .verifier_registration(DEFAULT_MAX_STEP_TICKS);
        drop(payer_conn);

        // 2. The same registration bytes on another connection: the terms are known, the credit
        //    is not this connection's, and no barrier is served against the payer's ticks.
        let mut replay =
            DpwPackedGpuClient::connect_pinned(&addr, worker_pk, cfg(None)).expect("second connection");
        let (_, held_tick) = replay.register_tab_verifier(&reg).expect("known terms are accepted");
        assert_eq!(held_tick, 1);
        replay.prepare_weight(&w).unwrap();
        replay.begin_step(1).unwrap();
        let err = replay.project_rotated(&w, &x_of(2), 1).unwrap_err();
        assert!(err.to_string().contains("held by another connection"), "{err}");
        drop(replay);

        // 3. The payer reconnects, settled: one tick released ahead claims the tab, the barrier it
        //    covers releases no further tick, and the next barrier is owed as usual.
        let mut back =
            DpwPackedGpuClient::connect_pinned(&addr, worker_pk, cfg(Some(100))).expect("payer reconnect");
        let resumed = DpwPackedTabPayer::new(PqTabPayer::resume(&session_path).unwrap(), 100).unwrap();
        let again = back.attach_tab_payer(resumed, DEFAULT_MAX_STEP_TICKS).unwrap();
        assert_eq!((again.worker_tick, again.resynced_ticks, again.claim_ticks), (1, 0, 1));
        back.prepare_weight(&w).unwrap();
        back.begin_step(1).unwrap();
        let x3 = x_of(3);
        check(&back.project_rotated(&w, &x3, 1).expect("barrier after the claim"), &x3);
        assert_eq!(back.tab_payer().unwrap().pending_ticks(), 0, "the claim tick covers this barrier");
        assert_eq!(back.tab_payer().unwrap().session().released_ticks(), 2);
        back.begin_step(1).unwrap();
        let x4 = x_of(4);
        check(&back.project_rotated(&w, &x4, 1).expect("next barrier"), &x4);
        assert_eq!(back.tab_payer().unwrap().pending_ticks(), 1);
        let ack = back.settle_pending_ticks().unwrap().unwrap();
        assert_eq!(ack.highest_tick, 3);
        drop(back);

        // 4. A QAUTH declaring 99 against a charged fee of 100 is refused at attach, before the
        // worker can request (and this client release) another claim tick.
        let mut odd =
            DpwPackedGpuClient::connect_pinned(&addr, worker_pk, cfg(Some(99))).expect("odd-fee connection");
        let resumed = DpwPackedTabPayer::new(PqTabPayer::resume(&session_path).unwrap(), 100).unwrap();
        let err = odd.attach_tab_payer(resumed, DEFAULT_MAX_STEP_TICKS).unwrap_err();
        assert!(err.to_string().contains("fee_per_query mismatch"), "{err}");
        assert!(odd.tab_payer().is_none());
        assert_eq!(PqTabPayer::resume(&session_path).unwrap().released_ticks(), 3);
        drop(odd);
        eprintln!("LIVE_CPP_TAB_REPLAY_PASS: replay_refused=true claim_ticks=1 qauth_fee_mismatch_refused_before_attach=true");
    }

    #[cfg(unix)]
    mod registered_model {
        include!("dpw_packed_gpu/model_window_test.rs");
    }

    /// Cold and memoized registration both use the paid R1 client's PTQ1
    /// call path. The loopback peer computes real encrypted projections on a
    /// small ring and signs the worker receipts. No settlement is simulated.
    #[cfg(unix)]
    #[test]
    fn r1_indexed_window_carries_four_complete_groups() {
        use crate::paid_service::r1_group::evidence::GroupEvidence;
        use crate::dsketch::{DsketchError, retire_entry};
        let dir = tempfile::tempdir().unwrap();
        let key = SketchMacKey::from_secret(&[9; 32]);
        let path = dir.path().join("packed");
        let params = StreamParams::insecure_test(64);
        let seed = [0x61; 57];
        let sk = Ed448SigningKey::from_seed(seed);
        let pk = sk.verifying_key().0;
        let pq = crate::receipt_pq::ReceiptPqKey::from_ed448(&sk).pk_hash();
        let channel = [0x77; 32];
        let config = || DpwPackedGpuConfig {
            params, packed_rows: 1, act_bits: 10,
            expected_mldsa44_pk_hash: Some(pq),
            qauth: Some(DpwPackedQAuthConfig {
                channel, model_id: 1, fee_per_query: 0,
                client_ed448_sk: Ed448SigningKey::from_seed([0x72; 57]),
                current_slot: 5000, max_slot_skew: 64,
            }),
            ..Default::default()
        };
        let (weights, _) = registration::pipeline_tests::cached_ptq1_fixture(&path, &key, &config());
        let registerable: HashMap<_, _> = weights.iter()
            .map(|w| (w.name.clone(), w.to_col_max_norm7_int_weight().unwrap())).collect();
        let mut reader = DsketchReader::open(&path, &key).unwrap();
        let sizes: Vec<_> = weights.iter().map(|w| {
            reader.load_packed(&w.name).unwrap().decoded_residue_bytes()
        }).collect();
        let peak = *sizes.iter().max().unwrap();
        assert_eq!(sizes.iter().sum::<usize>(), 96 * peak);
        let connect = |tamper| {
            let cfg = config();
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            let handle = mock_dpw_packed_worker_multi(
                listener, seed, BTreeMap::new(), registerable.clone(), params, cfg.crs_seed, tamper,
            );
            let mut client = DpwPackedGpuClient::connect_pinned(&addr.to_string(), pk, cfg).unwrap();
            client.load_dsketch(&path, &key).unwrap();
            (client, handle)
        };
        let all: Vec<_> = weights.iter().collect();
        let x: Vec<f32> = (0..128).map(|i| ((i % 17) as f32 - 7.0) / 8.0).collect();
        for warm in [false, true] {
            let (mut client, handle) = connect(false);
            let results = client.register_cached_ptq1_batch(&all, 0, dir.path(), 16).unwrap();
            assert_eq!(results.len(), 96);
            assert!(results.iter().all(|(_, hit)| *hit == warm));
            assert!(client.groups.values().all(|g| matches!(g.verifier, RegisteredVerifier::Indexed { .. })));
            assert_eq!(client.stats().dsketch_projection_reads, 0);
            client.begin_step(1).unwrap();
            for (j, chunk) in all.chunks_exact(24).enumerate() {
                let mut group = GroupEvidence::new(channel, pk, pq, (j * 24) as u32).unwrap();
                for w in chunk {
                    let actual = client.project_rotated(w, &x, 1).unwrap();
                    let clear = w.apply_col_quant_rows(&x, 1, ScaleQuantMode::ColMaxNorm7, 10).unwrap();
                    assert!(actual.iter().map(|v| v.to_bits()).eq(clear.iter().map(|v| v.to_bits())));
                    let (receipt, payment) = client.take_verified_projection().unwrap();
                    group.push(receipt, payment).unwrap();
                    assert!(client.take_verified_projection().is_none());
                    assert!(matches!(client.groups[&w.name].verifier, RegisteredVerifier::Indexed { .. }));
                }
                assert_eq!(group.finish().unwrap().records().len(), 24);
            }
            assert_eq!(client.stats().dsketch_projection_reads, 96);
            assert_eq!(client.stats().dsketch_largest_projection_bytes, peak);
            assert_eq!(client.stats().packed_queries, 96);
            assert_eq!(client.stats().sk_reads, 96);
            drop(client);
            assert_eq!(handle.join().unwrap().pack_count, 96);
        }
        // One projection may consume two independently encrypted row slots.
        // Its single authenticated record covers both. This is not eligible
        // for a single-query R1 payment witness.
        let (mut sliced, peer) = connect(false);
        sliced.register_cached_ptq1(&weights[0], 0, dir.path()).unwrap();
        sliced.begin_step(2).unwrap();
        let twice = x.repeat(2);
        let got = sliced.project_rotated(&weights[0], &twice, 2).unwrap();
        let want = weights[0].apply_col_quant_rows(&twice, 2, ScaleQuantMode::ColMaxNorm7, 10).unwrap();
        assert!(got.iter().map(|v| v.to_bits()).eq(want.iter().map(|v| v.to_bits())));
        assert_eq!(sliced.stats().packed_queries, 2);
        assert_eq!(sliced.stats().dsketch_projection_reads, 1);
        assert!(sliced.take_verified_projection().is_none());
        drop(sliced);
        assert_eq!(peer.join().unwrap().pack_count, 2);

        // Between registration and use the retained descriptor must observe
        // a durable retirement. No worker query or output witness occurs.
        let (mut client, handle) = connect(false);
        client.register_cached_ptq1(&weights[0], 0, dir.path()).unwrap();
        retire_entry(&path, &key, &weights[0].name).unwrap();
        let err = client.project_rotated(&weights[0], &x, 1).unwrap_err();
        assert!(err.to_string().contains("reload DRGSKT04"), "{err}");
        assert_eq!(client.stats().packed_queries, 0);
        assert_eq!(client.stats().sk_reads, 0);
        assert!(client.take_verified_projection().is_none());
        drop(client);
        assert_eq!(handle.join().unwrap().pack_count, 0);
        // A bad worker result burns its own record. Valid neighbours survive.
        let (mut client, handle) = connect(true);
        client.register_cached_ptq1(&weights[1], 1, dir.path()).unwrap();
        client.resume_qauth_seq(2);
        client.begin_step(1).unwrap();
        let err = client.project_rotated(&weights[1], &x, 1).unwrap_err();
        assert!(matches!(err, InferenceError::StreamRejected(_)), "{err}");
        assert_eq!(client.stats().sk_reads, 0);
        assert!(client.take_verified_projection().is_none());
        assert!(client.ensure_connected().is_err());
        drop(client);
        handle.join().unwrap();
        let mut reopened = DsketchReader::open(&path, &key).unwrap();
        assert!(matches!(reopened.load_packed(&weights[1].name), Err(DsketchError::Retired(_))));
        assert!(reopened.load_packed(&weights[2].name).is_ok());
    }

    // Small-ring transport control only. Exercise real payment witnesses,
    // including the absolute positions of a replacement's first group.
    #[cfg(unix)]
    #[test]
    fn r1_projection_evidence_is_single_use_and_ordered() {
        use crate::paid_service::r1_group::evidence::GroupEvidence;
        let params = StreamParams::insecure_test(128);
        let seed = [0x61; 57];
        let sk = Ed448SigningKey::from_seed(seed);
        let pk = sk.verifying_key().0;
        let pq = crate::receipt_pq::ReceiptPqKey::from_ed448(&sk).pk_hash();
        let channel = [0x77; 32];
        let weights: Vec<_> = (24..50)
            .map(|i| make_synth_q4_weight(&format!("matrix-{i}"), 64, 32))
            .collect();
        let registerable = weights.iter()
            .map(|w| (w.name.clone(), w.to_col_max_norm7_int_weight().unwrap()))
            .collect();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let cfg = DpwPackedGpuConfig {
            params,
            packed_rows: 1,
            expected_mldsa44_pk_hash: Some(pq),
            qauth: Some(DpwPackedQAuthConfig {
                channel,
                model_id: 1,
                fee_per_query: 0,
                client_ed448_sk: Ed448SigningKey::from_seed([0x72; 57]),
                current_slot: 5000,
                max_slot_skew: 64,
            }),
            ..Default::default()
        };
        let handle = mock_dpw_packed_worker_multi(
            listener, seed, BTreeMap::new(), registerable, params, cfg.crs_seed, false,
        );
        let mut client = DpwPackedGpuClient::connect_pinned(&addr.to_string(), pk, cfg).unwrap();
        client.resume_qauth_seq(25);
        for (i, w) in weights.iter().enumerate() {
            client.register_manifest_index(&w.name, 24 + i as u32);
            client.prepare_weight(w).unwrap();
        }
        client.begin_step(1).unwrap();
        let mut group = GroupEvidence::new(channel, pk, pq, 24).unwrap();
        for (i, w) in weights.iter().enumerate() {
            client.project_rotated(w, &[0.25; 64], 1).unwrap();
            if i == 25 {
                assert!(client.project_rotated(w, &[], 1).is_err());
                assert!(client.take_verified_projection().is_none());
                break;
            }
            let (receipt, payment) = client.take_verified_projection().unwrap();
            assert!(client.take_verified_projection().is_none());
            assert_eq!(receipt.digest(), payment.receipt_digest());
            let accepted = group.push(receipt, payment);
            assert_eq!(accepted.is_ok(), i < 24);
        }
        let checked = group.finish().unwrap();
        assert_eq!(checked.records().len(), 24);
        assert_ne!(checked.digest(), [0; 32]);
        drop(client);
        handle.join().unwrap();
    }

    /// Regression: `DpwPackedGpuClient` separates 1-based connection group ids (`conn_group_id`)
    /// from 0-based `canonical_manifest_idx` (`0..m`) so single-matrix receipts sign
    /// `matrix_idx == 0` and the `m`-th matrix of an `m`-entry `ModelManifest` signs
    /// `matrix_idx == m - 1` (accepted by `bond_dispute.rs` and `scan_slash.rs`, whereas 1-based
    /// `next_gid` signed `matrix_idx == m` and failed on-chain court opening).
    #[test]
    fn dpw_packed_gpu_signs_zero_based_canonical_manifest_idx_for_single_and_multi_matrix_court() {
        use dreggference_wire::receipt::{
            manifest_root_from_path_bytes, manifest_tree, sha256, ManifestEntry,
        };

        let params = StreamParams::insecure_test(128);
        let crs = [0x4Eu8; 32];
        let (k, n, packed_rows) = (64usize, 32usize, 4usize);
        let worker_seed = [0x61u8; 57];
        let worker_sk = Ed448SigningKey::from_seed(worker_seed);
        let worker_pk = worker_sk.verifying_key().0;
        let pq_hash = crate::receipt_pq::ReceiptPqKey::from_ed448(&worker_sk).pk_hash();

        let weights: Vec<BonsaiPtq1Weight> = (0..3)
            .map(|i| make_synth_q4_weight(&format!("blk.{i}.ffn_down.weight"), k, n))
            .collect();
        let registerable: HashMap<String, IntWeight> = weights
            .iter()
            .map(|w| (w.name.clone(), w.to_col_max_norm7_int_weight().unwrap()))
            .collect();
        let entries: Vec<ManifestEntry> = (0..3u32)
            .map(|i| ManifestEntry {
                matrix_idx: i,
                dim_k: k as u32,
                dim_n: n as u32,
                matrix_ptq1_root: [0xA0 + i as u8; 32],
            })
            .collect();
        let (expected_model_root, _) = manifest_tree(sha256, &entries, 0).unwrap();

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

        let mut cfg = DpwPackedGpuConfig {
            params,
            crs_seed: crs,
            packed_rows,
            expected_mldsa44_pk_hash: Some(pq_hash),
            barrier_multi: false,
            ..DpwPackedGpuConfig::default()
        };
        cfg.qauth = Some(DpwPackedQAuthConfig {
            channel: [0x77; 32],
            model_id: 1,
            fee_per_query: 0,
            client_ed448_sk: Ed448SigningKey::from_seed([0x72; 57]),
            current_slot: 5_000,
            max_slot_skew: 64,
        });
        let mut client = DpwPackedGpuClient::connect_pinned(&addr.to_string(), worker_pk, cfg).unwrap();

        for (idx, w) in weights.iter().enumerate() {
            client.prepare_weight(w).unwrap();
            // Connection-local `conn_group_id` is 1-based (`1..=3`); `canonical_manifest_idx` is 0-based (`0..3`).
            assert_eq!(
                client.registered_group_ids(&w.name),
                Some((idx as u32, idx as u64 + 1)),
                "weight {} must map to (canonical_manifest_idx={idx}, conn_group_id={})",
                w.name,
                idx + 1
            );
        }

        let x: Vec<f32> = (0..k).map(|i| ((i % 7) as f32 - 3.0) * 0.25).collect();
        client.begin_step(1).unwrap();
        for (idx, w) in weights.iter().enumerate() {
            let _out = client.project_rotated(w, &x, 1).unwrap();
            let sr = client
                .last_stream_receipt
                .as_ref()
                .expect("QAUTH run must verify and retain WorkerStreamReceipt");
            // 1-matrix court check (`idx == 0` requires `matrix_idx == 0`) and m-matrix court check (`0..m`):
            assert_eq!(sr.matrix_idx, idx as u32);
            assert_eq!(client.last_receipt.as_ref().unwrap().layer_idx, idx as u64);
            let (root, path) = manifest_tree(sha256, &entries, sr.matrix_idx as usize)
                .expect("0-based matrix_idx must be in 0..m");
            assert_eq!(root, expected_model_root);
            let path_bytes: Vec<u8> = path.iter().flat_map(|s| s.iter().copied()).collect();
            assert_eq!(
                manifest_root_from_path_bytes(sha256, entries.len() as u32, &entries[idx], &path_bytes),
                Some(expected_model_root),
                "m-th matrix (idx={idx}) receipt must open against the on-chain ModelManifest root"
            );
        }

        drop(client);
        handle.join().unwrap();
    }
}
