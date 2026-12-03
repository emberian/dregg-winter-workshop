// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Real HTTP/1.1 `Keep-Alive` + Persistent Multiplexed Binary (`DRGBIN01`) transport for `dreggference-node`:
//! - [`WorkerHttpServer`] (`dreggference-node serve`): bounded thread pool (`0` per-request thread spawns),
//!   persistent HTTP/1.1 `Keep-Alive` (`application/json` & `application/octet-stream` `DRGBIN01`) AND raw
//!   multiplexed `DRGBIN01` TCP framing, wavefront background `ksk` pre-staging (`H' * vec(ksk)` off the
//!   critical path), `b*`-only compact happy-path downlink (`0 B` of `Y_q5`/`Z_wrap`), `/evidence/row`
//!   challenge fallback, multi-matrix `ModelManifest` serving, and Solana channel settlement.
//! - [`WatcherHttpServer`] (`dreggference-node watcher`): receives zero-leakage [`EvidenceWire`]
//!   (single-matrix or multi-matrix `ModelManifest`), locates forged column `j*` via [`ColumnWatcher::convict`],
//!   and submits `DISPUTE_CHANNEL_PROJECTION -> PTC1 -> PTJ1 -> SLASH_FROM_CHANNEL_DISPUTE` on Solana.
//! - [`HttpWorkerClient`] & [`HttpWatcherClient`]: pooled `TCP_NODELAY` `DRGBIN01` + HTTP/1.1 Keep-Alive drivers.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use dark_pouw::stream_reinspire::{
    KskUpload, PrestagedMask, StreamLayerParams, StreamMaskPublic, StreamParams, StreamResponse,
};
use dreggference_sdk::channel::{
    dispute_record_pda, ix_channel_signatures, ix_checkpoint_channel, ix_dispute_channel,
    ix_ed25519, ix_slash_channel_dispute, ChannelKeys, ChannelToken, Payees,
};
use dreggference_sdk::{
    ix_col_close, ix_col_import_tile, ix_col_init_cache, ix_col_resolve_cell,
    ix_compute_unit_limit, LOADER_BUFFER_HEADER,
};
use dreggference_wire::channel::{
    case_len, manifest_aux_tag, manifest_root, nonce_open_slot, sha256, statement_digest,
    ChannelState, ManifestEntry, Projection, OPEN_WINDOW_SLOTS,
};
use dreggference_wire::col_dispute::col_dispute_cache_size;
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use ed25519_dalek::SigningKey;
use serde::{Deserialize, Serialize};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_system_interface::instruction as system_ix;

use crate::binwire::{
    decode_ack_bin_req, decode_cosigned_bin, decode_evidence_row_req, encode_ack_bin_req,
    encode_cosigned_bin, encode_evidence_row_req, DrgBinFrame, EvidenceRowBinResp, QueryBinReq,
    QueryCompactBinResp, QueryFullBinResp, StageKskBin, DRGBIN_MAGIC, FLAG_COMPACT_BSTAR_ONLY,
    FLAG_MANIFEST_MATRIX, OP_ACK, OP_ERROR, OP_EVIDENCE_ROW, OP_INFO, OP_QUERY_COMPACT,
    OP_QUERY_FULL, OP_RESP_BIT, OP_SETTLE, OP_STAGE_KSK, OP_STREAM_PARAMS,
};
use crate::chain::{derive_ata, ChainClient, RpcChainClient};
use crate::channel::{
    hex_decode_fixed, hex_encode, Acknowledgement, AttestedResponse, CoSigned, ColumnWatcher,
    Conviction, Evidence, EvidenceWire, WorkerChannel,
};
use crate::connections::Permit;
use crate::inference::{
    stream_query_from_bytes, Ptq1MatrixWorker, SecurityTier, StreamReinsPireServer, PTJ1_Q5,
};
use crate::NodeError;

const MAX_HTTP_BODY: usize = 32 * 1024 * 1024;
const WORKER_POOL_THREADS: usize = 16;
const MAX_EVIDENCE_CACHE_PER_CHANNEL: usize = 32;
pub const STREAM_CRS: [u8; 32] = *b"dreggference/stream-reinspire/v1";

// -----------------------------------------------------------------------------------------------
// Bounded Connection Worker Pool (`0` per-request thread spawns)
// -----------------------------------------------------------------------------------------------

struct ConnPool<T: Send + 'static> {
    queue: Arc<(Mutex<VecDeque<T>>, Condvar)>,
    closed: Arc<AtomicBool>,
    workers: Vec<JoinHandle<()>>,
}

impl<T: Send + 'static> ConnPool<T> {
    fn new<F>(threads: usize, handler: F) -> Self
    where
        F: Fn(T) + Send + Sync + 'static,
    {
        let queue = Arc::new((Mutex::new(VecDeque::new()), Condvar::new()));
        let closed = Arc::new(AtomicBool::new(false));
        let handler = Arc::new(handler);
        let mut workers = Vec::with_capacity(threads);
        for _ in 0..threads {
            let q = Arc::clone(&queue);
            let cl = Arc::clone(&closed);
            let h = Arc::clone(&handler);
            workers.push(thread::spawn(move || loop {
                let item = {
                    let (lock, cv) = &*q;
                    let mut guard = lock.lock().unwrap();
                    while guard.is_empty() && !cl.load(Ordering::Relaxed) {
                        guard = cv.wait(guard).unwrap();
                    }
                    guard.pop_front()
                };
                match item {
                    Some(job) => h(job),
                    None if cl.load(Ordering::Relaxed) => break,
                    None => {}
                }
            }));
        }
        Self {
            queue,
            closed,
            workers,
        }
    }

    fn submit(&self, item: T) {
        let (lock, cv) = &*self.queue;
        let mut guard = lock.lock().unwrap();
        guard.push_back(item);
        cv.notify_one();
    }

    fn shutdown(mut self) {
        self.closed.store(true, Ordering::Relaxed);
        self.queue.1.notify_all();
        for w in self.workers.drain(..) {
            let _ = w.join();
        }
    }
}

// -----------------------------------------------------------------------------------------------
// JSON/Base64 HTTP Wire Payloads (preserved for HTTP/1.1 Keep-Alive & browser callers)
// -----------------------------------------------------------------------------------------------

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WorkerInfoResponse {
    pub status: String,
    pub worker_pubkey: String,
    pub program_id: String,
    pub model_id: u64,
    pub dim_k: u32,
    pub dim_n: u32,
    #[serde(default = "default_one_u32")]
    pub num_layers: u32,
    pub weight_root_hex: String,
    pub security_tier: String,
    pub fee_per_prompt: u64,
    pub stream_enabled: bool,
    #[serde(default = "default_true")]
    pub drgbin_enabled: bool,
    #[serde(default)]
    pub prestaged_hits: u64,
}

fn default_one_u32() -> u32 {
    1
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct StreamParamsWire {
    pub security_bits: u32,
    pub ring_n: usize,
    pub q_bits: u32,
    pub z_bits: u32,
    pub ell: usize,
    pub seed_hex: String,
    pub layer: u64,
    pub k: usize,
    pub n_cols: usize,
    pub delta_bits: u32,
    pub msg_abs_max: i64,
    pub col_l1_max: u64,
    pub col_l2sq_max: u64,
    pub max_rows: usize,
    pub noise_bound: u64,
    pub w_digest_hex: String,
    pub mask_digest_hex: String,
    pub a1_b64: Vec<String>,
    pub a2_b64: Vec<String>,
}

impl StreamParamsWire {
    pub fn from_server(tier: SecurityTier, srv: &StreamReinsPireServer) -> Self {
        let lp = &srv.layer.public;
        Self {
            security_bits: tier.bits(),
            ring_n: lp.params.n,
            q_bits: lp.params.q_bits,
            z_bits: lp.params.z_bits,
            ell: lp.params.ell,
            seed_hex: hex_encode(&lp.seed),
            layer: lp.layer,
            k: lp.k,
            n_cols: lp.n_cols,
            delta_bits: lp.delta_bits,
            msg_abs_max: lp.msg_abs_max,
            col_l1_max: lp.col_l1_max,
            col_l2sq_max: lp.col_l2sq_max,
            max_rows: lp.max_rows,
            noise_bound: lp.noise_bound,
            w_digest_hex: hex_encode(&lp.w_digest),
            mask_digest_hex: hex_encode(&lp.mask_digest),
            a1_b64: srv
                .mask_public
                .a1
                .iter()
                .map(|p| encode_u64_slice(p))
                .collect(),
            a2_b64: srv
                .mask_public
                .a2
                .iter()
                .map(|p| encode_u64_slice(p))
                .collect(),
        }
    }

    pub fn to_layer_and_mask(
        &self,
        allow_insecure_test: bool,
    ) -> Result<(StreamLayerParams, StreamMaskPublic), NodeError> {
        let params = if self.ring_n == 2048 && self.security_bits == 80 {
            SecurityTier::Everyday80.stream_profile().params()
        } else if self.ring_n == 4096 && self.security_bits == 128 {
            SecurityTier::Standard128.stream_profile().params()
        } else if allow_insecure_test {
            StreamParams::insecure_test(self.ring_n)
        } else {
            return Err(NodeError::Serialization(format!(
                "refusing non-production StreamReinsPIRe ring_n={}",
                self.ring_n
            )));
        };
        let lp = StreamLayerParams {
            params,
            seed: hex_decode_fixed::<32>(&self.seed_hex).map_err(NodeError::Serialization)?,
            layer: self.layer,
            k: self.k,
            n_cols: self.n_cols,
            delta_bits: self.delta_bits,
            msg_abs_max: self.msg_abs_max,
            col_l1_max: self.col_l1_max,
            col_l2sq_max: self.col_l2sq_max,
            max_rows: self.max_rows,
            noise_bound: self.noise_bound,
            w_digest: hex_decode_fixed::<32>(&self.w_digest_hex)
                .map_err(NodeError::Serialization)?,
            mask_digest: hex_decode_fixed::<32>(&self.mask_digest_hex)
                .map_err(NodeError::Serialization)?,
        };
        let a1 = self
            .a1_b64
            .iter()
            .map(|s| decode_u64_slice(s))
            .collect::<Result<Vec<_>, _>>()?;
        let a2 = self
            .a2_b64
            .iter()
            .map(|s| decode_u64_slice(s))
            .collect::<Result<Vec<_>, _>>()?;
        Ok((lp, StreamMaskPublic { a1, a2 }))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct KskUploadRequest {
    pub session_id: String,
    pub rows_b_b64: Vec<Vec<String>>,
    #[serde(default)]
    pub matrix_idx: u32,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct QueryRequest {
    pub channel_hex: String,
    pub user_hex: String,
    pub deposit_cap: u64,
    pub seq: u64,
    pub fee: u64,
    pub m_rows: u32,
    /// With a `session_id`: the 54-bit packed stream query. Without: `PTJ1` signed-`i40` rows.
    pub query_b64: String,
    #[serde(default)]
    pub session_id: Option<String>,
    #[serde(default)]
    pub matrix_idx: u32,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct QueryResponse {
    pub seq: u64,
    pub model_id: u64,
    pub m: u32,
    pub n: u32,
    pub prompt_root_hex: String,
    pub response_root_hex: String,
    pub fee: u64,
    pub aux_tag_hex: String,
    #[serde(default)]
    pub y_q5_b64: String,
    #[serde(default)]
    pub z_wrap_b64: String,
    pub attestation_hex: String,
    /// Stream queries: the `StreamResponse` (`b*` at 54 bits and the `y_root`).
    #[serde(default)]
    pub stream_b64: Option<String>,
}

impl QueryResponse {
    pub fn to_attested(&self) -> Result<(AttestedResponse, Option<StreamResponse>), NodeError> {
        let y_q5 = if self.y_q5_b64.is_empty() {
            Vec::new()
        } else {
            decode_u64_slice(&self.y_q5_b64)?
        };
        let z_wrap = if self.z_wrap_b64.is_empty() {
            Vec::new()
        } else {
            decode_i64_slice(&self.z_wrap_b64)?
        };
        let resp = AttestedResponse {
            seq: self.seq,
            projection: Projection {
                model_id: self.model_id,
                m: self.m,
                n: self.n,
                prompt_root: hex_decode_fixed::<32>(&self.prompt_root_hex)
                    .map_err(NodeError::Serialization)?,
                response_root: hex_decode_fixed::<32>(&self.response_root_hex)
                    .map_err(NodeError::Serialization)?,
            },
            fee: self.fee,
            aux_tag: hex_decode_fixed::<32>(&self.aux_tag_hex)
                .map_err(NodeError::Serialization)?,
            y_q5,
            z_wrap,
            attestation: hex_decode_fixed::<64>(&self.attestation_hex)
                .map_err(NodeError::Serialization)?,
        };
        let stream = match &self.stream_b64 {
            Some(s) => Some(
                BASE64
                    .decode(s)
                    .ok()
                    .and_then(|b| StreamResponse::from_bytes(&b))
                    .ok_or_else(|| NodeError::Serialization("malformed StreamResponse".into()))?,
            ),
            None => None,
        };
        Ok((resp, stream))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EvidenceRowRequest {
    pub channel_hex: String,
    pub seq: u64,
    #[serde(default)]
    pub row: u32,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EvidenceRowResponse {
    pub seq: u64,
    pub n_cols: u32,
    pub y_q5_b64: String,
    pub z_wrap_b64: String,
}

impl EvidenceRowResponse {
    pub fn decode_vecs(&self) -> Result<(Vec<u64>, Vec<i64>), NodeError> {
        Ok((
            decode_u64_slice(&self.y_q5_b64)?,
            decode_i64_slice(&self.z_wrap_b64)?,
        ))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct AckRequest {
    pub channel_hex: String,
    pub seq: u64,
    pub cum_fee: u64,
    pub settled_mmr_root_hex: String,
    pub receipt_leaf_hex: String,
    pub user_signature_hex: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct AckResponse {
    pub seq: u64,
    pub cum_fee: u64,
    pub settled_mmr_root_hex: String,
    pub receipt_leaf_hex: String,
    pub user_signature_hex: String,
    pub worker_signature_hex: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SettleChannelRequest {
    pub channel_hex: String,
    pub user_hex: String,
    pub owner_hex: String,
    pub nonce_hex: String,
    pub close: bool,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SettleChannelResponse {
    pub settled_seq: u64,
    pub settled_cum_fee: u64,
    pub closed: bool,
    pub signature: String,
    pub compute_units: u64,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WatcherEvidenceRequest {
    pub worker_hex: String,
    pub evidence: EvidenceWire,
    #[serde(default = "default_true")]
    pub submit_onchain: bool,
}

fn default_true() -> bool {
    true
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WatcherEvidenceResponse {
    pub convicted: bool,
    pub row: u32,
    pub col: u32,
    pub claimed: u64,
    pub actual: u64,
    pub dispute_sig: Option<String>,
    pub resolve_sig: Option<String>,
    pub slash_sig: Option<String>,
    #[serde(default)]
    pub close_sig: Option<String>,
    #[serde(default)]
    pub dispute_cu: Option<u64>,
    pub resolve_cu: Option<u64>,
    pub slash_cu: Option<u64>,
}

fn encode_u64_slice(vals: &[u64]) -> String {
    let mut raw = Vec::with_capacity(vals.len() * 8);
    for &v in vals {
        raw.extend_from_slice(&v.to_le_bytes());
    }
    BASE64.encode(raw)
}

fn decode_u64_slice(s: &str) -> Result<Vec<u64>, NodeError> {
    let raw = BASE64
        .decode(s)
        .map_err(|e| NodeError::Serialization(e.to_string()))?;
    if raw.len() % 8 != 0 {
        return Err(NodeError::Serialization(
            "u64 slice length not multiple of 8".into(),
        ));
    }
    Ok(raw
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
        .collect())
}

fn encode_i64_slice(vals: &[i64]) -> String {
    let mut raw = Vec::with_capacity(vals.len() * 8);
    for &v in vals {
        raw.extend_from_slice(&v.to_le_bytes());
    }
    BASE64.encode(raw)
}

fn decode_i64_slice(s: &str) -> Result<Vec<i64>, NodeError> {
    let raw = BASE64
        .decode(s)
        .map_err(|e| NodeError::Serialization(e.to_string()))?;
    if raw.len() % 8 != 0 {
        return Err(NodeError::Serialization(
            "i64 slice length not multiple of 8".into(),
        ));
    }
    Ok(raw
        .chunks_exact(8)
        .map(|c| i64::from_le_bytes(c.try_into().unwrap()))
        .collect())
}

// -----------------------------------------------------------------------------------------------
// Persistent HTTP/1.1 `Keep-Alive` Framing (`application/json` & `application/octet-stream`)
// -----------------------------------------------------------------------------------------------

struct HttpReq {
    method: String,
    path: String,
    content_type: String,
    keep_alive: bool,
    body: Vec<u8>,
}

fn write_http_response(
    stream: &mut TcpStream,
    status: &str,
    content_type: &str,
    body: &[u8],
    keep_alive: bool,
) -> std::io::Result<()> {
    let conn = if keep_alive { "keep-alive" } else { "close" };
    let header = format!(
        "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: {conn}\r\n\r\n",
        body.len()
    );
    stream.write_all(header.as_bytes())?;
    stream.write_all(body)?;
    stream.flush()
}

fn read_http_request_keepalive(
    reader: &mut BufReader<TcpStream>,
) -> std::io::Result<Option<HttpReq>> {
    let mut req_line = String::new();
    let n = {
        let mut limited = reader.take(8192);
        limited.read_line(&mut req_line)?
    };
    if n == 0 {
        return Ok(None);
    }
    let mut parts = req_line.split_whitespace();
    let method = parts.next().unwrap_or("").to_string();
    let path = parts.next().unwrap_or("").to_string();
    let version = parts.next().unwrap_or("HTTP/1.1");
    let mut keep_alive = !version.eq_ignore_ascii_case("HTTP/1.0");
    let mut content_len = 0usize;
    let mut content_type = String::new();
    let mut header_bytes = n;
    loop {
        let mut line = String::new();
        let ln = {
            let mut limited = reader.take(8192);
            limited.read_line(&mut line)?
        };
        if ln == 0 || line == "\r\n" || line == "\n" {
            break;
        }
        header_bytes += ln;
        if header_bytes > 32 * 1024 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "HTTP headers too large",
            ));
        }
        if let Some((k, v)) = line.split_once(':') {
            let k = k.trim();
            let v = v.trim();
            if k.eq_ignore_ascii_case("content-length") {
                if let Ok(len) = v.parse::<usize>() {
                    content_len = len;
                }
            } else if k.eq_ignore_ascii_case("content-type") {
                content_type = v.to_ascii_lowercase();
            } else if k.eq_ignore_ascii_case("connection") {
                if v.eq_ignore_ascii_case("close") {
                    keep_alive = false;
                } else if v.eq_ignore_ascii_case("keep-alive") {
                    keep_alive = true;
                }
            }
        }
    }
    if content_len > MAX_HTTP_BODY {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "body exceeds 32 MiB limit",
        ));
    }
    let mut body = vec![0u8; content_len];
    if content_len > 0 {
        reader.read_exact(&mut body)?;
    }
    Ok(Some(HttpReq {
        method,
        path,
        content_type,
        keep_alive,
        body,
    }))
}

// -----------------------------------------------------------------------------------------------
// Real Worker Server (`dreggference-node serve`): Persistent `DRGBIN01` + HTTP/1.1 `Keep-Alive`
// -----------------------------------------------------------------------------------------------

pub struct WorkerServerConfig {
    pub program_id: Address,
    pub model_id: u64,
    pub worker_keypair: Keypair,
    pub weights: Ptq1MatrixWorker,
    /// Optional additional matrices for multi-matrix `ModelManifest` serving (index `1..num_layers`).
    pub extra_matrices: Vec<Ptq1MatrixWorker>,
    pub security: SecurityTier,
    pub stream_params_override: Option<StreamParams>,
    pub fee_per_prompt: u64,
    pub rpc_url: Option<String>,
    /// Optional adversarial fault `(row, col)` adding `+1 mod Q5` (strictly for fraud-slashing tests).
    pub cheat_cell: Option<(usize, usize)>,
}

struct MatrixSlot {
    weights: Ptq1MatrixWorker,
    stream: Option<Arc<StreamReinsPireServer>>,
}

struct StagedSession {
    uploads: Vec<KskUpload>,
    prestaged: Arc<(Mutex<BTreeMap<usize, Result<Arc<PrestagedMask>, String>>>, Condvar)>,
    started: Mutex<BTreeSet<usize>>,
}

struct CachedEvidence {
    n_cols: u32,
    y_q5: Vec<u64>,
    z_wrap: Vec<i64>,
}

struct WorkerState {
    program_id: Address,
    model_id: u64,
    worker_kp: Keypair,
    worker_sk: SigningKey,
    matrices: Vec<MatrixSlot>,
    manifest_root: [u8; 32],
    security: SecurityTier,
    fee_per_prompt: u64,
    rpc_url: Option<String>,
    cheat_cell: Option<(usize, usize)>,
    sessions: Mutex<BTreeMap<String, Arc<StagedSession>>>,
    channels: Mutex<BTreeMap<[u8; 32], WorkerChannel>>,
    evidence_cache: Mutex<BTreeMap<([u8; 32], u64), CachedEvidence>>,
    prestaged_hits: AtomicU64,
}

impl WorkerState {
    fn matrix(&self, idx: usize) -> Result<&MatrixSlot, String> {
        self.matrices
            .get(idx)
            .ok_or_else(|| format!("matrix_idx {idx} out of range (num_layers={})", self.matrices.len()))
    }

    /// Spawn off-critical-path wavefront `prestage_mask` (`H' * vec(ksk)`) for `matrix_idx`
    /// (and next matrix in a multi-matrix manifest!) as soon as `ksk` is staged.
    fn trigger_wavefront_prestage(
        &self,
        session: &Arc<StagedSession>,
        start_matrix: usize,
    ) {
        let mut to_run = Vec::new();
        {
            let mut started = session.started.lock().unwrap();
            for m_idx in start_matrix..self.matrices.len() {
                if started.insert(m_idx) {
                    if let Some(ref srv) = self.matrices[m_idx].stream {
                        to_run.push((m_idx, Arc::clone(srv)));
                    }
                }
            }
        }
        if to_run.is_empty() {
            return;
        }
        let uploads = session.uploads.clone();
        let prestaged = Arc::clone(&session.prestaged);
        thread::spawn(move || {
            for (m_idx, srv) in to_run {
                let res = srv
                    .prestage(&uploads)
                    .map(Arc::new)
                    .map_err(|e| e.to_string());
                let (lock, cv) = &*prestaged;
                let mut map = lock.lock().unwrap();
                map.insert(m_idx, res);
                cv.notify_all();
            }
        });
    }

    fn stage_session_ksk(&self, session_id: String, uploads: Vec<KskUpload>, matrix_idx: usize) {
        let staged = Arc::new(StagedSession {
            uploads,
            prestaged: Arc::new((Mutex::new(BTreeMap::new()), Condvar::new())),
            started: Mutex::new(BTreeSet::new()),
        });
        self.sessions
            .lock()
            .unwrap()
            .insert(session_id, Arc::clone(&staged));
        self.trigger_wavefront_prestage(&staged, matrix_idx.min(self.matrices.len().saturating_sub(1)));
    }

    fn wait_prestaged(
        &self,
        session: &Arc<StagedSession>,
        matrix_idx: usize,
    ) -> Result<Arc<PrestagedMask>, String> {
        self.trigger_wavefront_prestage(session, matrix_idx);
        let (lock, cv) = &*session.prestaged;
        let mut map = lock.lock().unwrap();
        loop {
            if let Some(res) = map.get(&matrix_idx) {
                return res.clone();
            }
            map = cv.wait(map).unwrap();
        }
    }

    fn execute_query(
        &self,
        matrix_idx: usize,
        channel: [u8; 32],
        user: [u8; 32],
        deposit_cap: u64,
        seq: u64,
        req_fee: u64,
        m_rows: u32,
        query: &[u8],
        session_id: Option<&str>,
    ) -> Result<(AttestedResponse, Option<StreamResponse>), (&'static str, String)> {
        let slot = self
            .matrix(matrix_idx)
            .map_err(|e| ("400 Bad Request", e))?;
        let fee = req_fee.max(self.fee_per_prompt);
        let aux_tag = if self.matrices.len() > 1 {
            manifest_aux_tag(sha256, matrix_idx as u32)
        } else {
            [0u8; 32]
        };
        let mut chans = self.channels.lock().unwrap();
        let ch = chans.entry(channel).or_insert_with(|| {
            WorkerChannel::new(
                channel,
                user,
                self.model_id,
                deposit_cap,
                self.worker_sk.clone(),
            )
        });

        if let Some(sid) = session_id {
            drop(chans);
            let Some(ref srv) = slot.stream else {
                return Err(("400 Bad Request", "StreamReinsPIRe disabled".into()));
            };
            let staged = self
                .sessions
                .lock()
                .unwrap()
                .get(sid)
                .cloned()
                .ok_or_else(|| ("404 Not Found", "unknown session_id".into()))?;
            let prestaged = self
                .wait_prestaged(&staged, matrix_idx)
                .map_err(|e| ("400 Bad Request", e))?;
            self.prestaged_hits.fetch_add(1, Ordering::Relaxed);
            let lp = &srv.layer.public;
            let stream_query =
                stream_query_from_bytes(lp.layer, m_rows as usize, lp.k, query).ok_or((
                    "400 Bad Request",
                    "malformed stream query".to_string(),
                ))?;
            // `Y` stays unopened: the signed receipt commits the worker to its `y_root`.
            let (mut resp, _scan) = srv
                .respond(&stream_query, &prestaged)
                .map_err(|e| ("400 Bad Request", e.to_string()))?;
            if let Some((row, col)) = self.cheat_cell {
                let idx = row * resp.n_cols + col;
                if idx < resp.b_star.len() {
                    resp.b_star[idx] = (resp.b_star[idx] + 1) % dark_pouw::stream_reinspire::Q_STREAM;
                }
            }
            let mut chans = self.channels.lock().unwrap();
            let ch = chans.get_mut(&channel).expect("channel inserted above");
            let attested = ch
                .attest_stream(seq, query, &resp, fee, aux_tag)
                .map_err(|e| ("409 Conflict", e.to_string()))?;
            return Ok((attested, Some(resp)));
        }

        let (mut y_q5, z_wrap) = slot
            .weights
            .eval_q5_with_wrap(query, m_rows as usize)
            .map_err(|e| ("400 Bad Request", e.to_string()))?;
        if let Some((row, col)) = self.cheat_cell {
            let n = slot.weights.n_cols as usize;
            let idx = row * n + col;
            if idx < y_q5.len() {
                y_q5[idx] = (y_q5[idx] + 1) % (PTJ1_Q5 as u64);
            }
        }
        let attested = ch
            .attest_with_aux(
                seq,
                query,
                y_q5.clone(),
                z_wrap.clone(),
                slot.weights.n_cols as usize,
                fee,
                aux_tag,
            )
            .map_err(|e| ("409 Conflict", e.to_string()))?;
        drop(chans);

        // Retain recent (y_q5, z_wrap) for `/evidence/row` challenge fallback.
        let mut cache = self.evidence_cache.lock().unwrap();
        if cache.len() >= MAX_EVIDENCE_CACHE_PER_CHANNEL * 8 {
            if let Some(first_key) = cache.keys().next().copied() {
                cache.remove(&first_key);
            }
        }
        cache.insert(
            (channel, seq),
            CachedEvidence {
                n_cols: slot.weights.n_cols,
                y_q5,
                z_wrap,
            },
        );

        Ok((attested, None))
    }
}

pub struct WorkerHttpServer {
    addr: SocketAddr,
    stop: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
    state: Arc<WorkerState>,
}

impl WorkerHttpServer {
    pub fn start(bind_addr: &str, cfg: WorkerServerConfig) -> Result<Self, NodeError> {
        let seed: [u8; 32] = cfg.worker_keypair.to_bytes()[..32].try_into().unwrap();
        let worker_sk = SigningKey::from_bytes(&seed);
        let stream_params = cfg
            .stream_params_override
            .unwrap_or_else(|| cfg.security.stream_profile().params());

        let mut all_workers = Vec::with_capacity(1 + cfg.extra_matrices.len());
        all_workers.push(cfg.weights);
        all_workers.extend(cfg.extra_matrices);

        let mut matrices = Vec::with_capacity(all_workers.len());
        let mut manifest_entries = Vec::with_capacity(all_workers.len());
        for (idx, w) in all_workers.into_iter().enumerate() {
            let weight_root = w.weight_root()?;
            manifest_entries.push(ManifestEntry {
                matrix_idx: idx as u32,
                dim_k: w.k_cols,
                dim_n: w.n_cols,
                matrix_ptq1_root: weight_root,
            });
            let stream = StreamReinsPireServer::setup(
                &stream_params,
                &STREAM_CRS,
                idx as u64,
                &w,
                w.m_rows.max(1) as usize,
            )
            .ok()
            .map(Arc::new);
            matrices.push(MatrixSlot {
                weights: w,
                stream,
            });
        }
        let mroot = manifest_root(sha256, &manifest_entries)
            .ok_or_else(|| NodeError::Serialization("invalid ModelManifest entries".into()))?;

        let state = Arc::new(WorkerState {
            program_id: cfg.program_id,
            model_id: cfg.model_id,
            worker_kp: cfg.worker_keypair,
            worker_sk,
            matrices,
            manifest_root: mroot,
            security: cfg.security,
            fee_per_prompt: cfg.fee_per_prompt,
            rpc_url: cfg.rpc_url,
            cheat_cell: cfg.cheat_cell,
            sessions: Mutex::new(BTreeMap::new()),
            channels: Mutex::new(BTreeMap::new()),
            evidence_cache: Mutex::new(BTreeMap::new()),
            prestaged_hits: AtomicU64::new(0),
        });
        let listener = TcpListener::bind(bind_addr)?;
        listener.set_nonblocking(true)?;
        let addr = listener.local_addr()?;
        let stop = Arc::new(AtomicBool::new(false));
        let stop_flag = Arc::clone(&stop);
        let st = Arc::clone(&state);

        let handle = thread::spawn(move || {
            let pool_state = Arc::clone(&st);
            let pool: ConnPool<(TcpStream, Permit)> =
                ConnPool::new(WORKER_POOL_THREADS, move |(stream, _permit)| {
                    serve_worker_connection(&pool_state, stream);
                });
            let slots = &crate::connections::HTTP_REQUESTS;
            while !stop_flag.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((stream, peer)) => {
                        let Some(permit) = slots.acquire(peer.ip(), &stream) else {
                            continue;
                        };
                        pool.submit((stream, permit));
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
            pool.shutdown();
        });

        Ok(Self {
            addr,
            stop,
            handle: Some(handle),
            state,
        })
    }

    pub fn local_addr(&self) -> SocketAddr {
        self.addr
    }

    pub fn base_url(&self) -> String {
        format!("http://{}", self.addr)
    }

    pub fn manifest_root(&self) -> [u8; 32] {
        self.state.manifest_root
    }

    pub fn prestaged_hits(&self) -> u64 {
        self.state.prestaged_hits.load(Ordering::Relaxed)
    }

    pub fn latest_cosigned(&self, channel: &[u8; 32]) -> Option<CoSigned> {
        self.state
            .channels
            .lock()
            .unwrap()
            .get(channel)
            .and_then(|c| c.latest().copied())
    }

    pub fn stream_server(&self) -> Option<&StreamReinsPireServer> {
        self.state.matrices[0].stream.as_deref()
    }

    pub fn shutdown(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

impl Drop for WorkerHttpServer {
    fn drop(&mut self) {
        self.shutdown();
    }
}

fn serve_worker_connection(state: &WorkerState, mut stream: TcpStream) {
    let _ = stream.set_nonblocking(false);
    let _ = stream.set_nodelay(true);
    let _ = stream.set_read_timeout(Some(Duration::from_secs(240)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(240)));

    // Peek first 8 bytes: raw persistent DRGBIN01 binary stream vs HTTP/1.1 Keep-Alive.
    let mut magic = [0u8; 8];
    let n = match stream.peek(&mut magic) {
        Ok(n) if n > 0 => n,
        _ => return,
    };
    if n >= 8 && magic == DRGBIN_MAGIC {
        let mut discard = [0u8; 8];
        if stream.read_exact(&mut discard).is_err() {
            return;
        }
        let Ok(writer_stream) = stream.try_clone() else {
            return;
        };
        let mut reader = BufReader::new(stream);
        let mut writer = writer_stream;
        while let Ok(Some(frame)) = DrgBinFrame::read_from(&mut reader) {
            let resp = handle_worker_bin_frame(state, frame);
            if resp.write_to(&mut writer).is_err() {
                break;
            }
        }
        return;
    }

    // Persistent HTTP/1.1 Keep-Alive loop over one single BufReader.
    let Ok(mut writer) = stream.try_clone() else {
        return;
    };
    let mut reader = BufReader::new(stream);
    while let Ok(Some(req)) = read_http_request_keepalive(&mut reader) {
        let (status, ctype, resp_bytes) =
            handle_worker_http_req(state, &req.method, &req.path, &req.content_type, &req.body);
        if write_http_response(&mut writer, status, ctype, &resp_bytes, req.keep_alive).is_err() {
            break;
        }
        if !req.keep_alive {
            break;
        }
    }
}

fn handle_worker_bin_frame(state: &WorkerState, frame: DrgBinFrame) -> DrgBinFrame {
    let sid = frame.stream_id;
    let m_idx = usize::from(frame.matrix_idx);
    match frame.op {
        OP_INFO => {
            let info = build_worker_info(state);
            DrgBinFrame::response(sid, OP_INFO, 0, frame.matrix_idx, serde_json::to_vec(&info).unwrap())
        }
        OP_STREAM_PARAMS => match state.matrix(m_idx).ok().and_then(|s| s.stream.as_ref()) {
            Some(srv) => {
                let wire = StreamParamsWire::from_server(state.security, srv);
                DrgBinFrame::response(
                    sid,
                    OP_STREAM_PARAMS,
                    0,
                    frame.matrix_idx,
                    serde_json::to_vec(&wire).unwrap(),
                )
            }
            None => DrgBinFrame::error(sid, "StreamReinsPIRe not enabled for matrix_idx"),
        },
        OP_STAGE_KSK => match StageKskBin::decode(&frame.payload) {
            Ok(staged) => {
                state.stage_session_ksk(staged.session_id, staged.uploads, m_idx);
                DrgBinFrame::response(sid, OP_STAGE_KSK, 0, frame.matrix_idx, vec![1])
            }
            Err(e) => DrgBinFrame::error(sid, e.to_string()),
        },
        OP_QUERY_COMPACT => {
            let req = match QueryBinReq::decode(&frame.payload) {
                Ok(r) => r,
                Err(e) => return DrgBinFrame::error(sid, e.to_string()),
            };
            match state.execute_query(
                m_idx,
                req.channel,
                req.user,
                req.deposit_cap,
                req.seq,
                req.fee,
                req.m_rows,
                &req.query,
                req.session_id.as_deref(),
            ) {
                Ok((attested, Some(resp))) => {
                    let payload = QueryCompactBinResp::encode(&attested, &resp);
                    let mut flags = FLAG_COMPACT_BSTAR_ONLY;
                    if state.matrices.len() > 1 {
                        flags |= FLAG_MANIFEST_MATRIX;
                    }
                    DrgBinFrame::response(sid, OP_QUERY_COMPACT, flags, frame.matrix_idx, payload)
                }
                Ok((_, None)) => DrgBinFrame::error(sid, "stream query requires session_id"),
                Err((_, msg)) => DrgBinFrame::error(sid, msg),
            }
        }
        OP_QUERY_FULL => {
            let req = match QueryBinReq::decode(&frame.payload) {
                Ok(r) => r,
                Err(e) => return DrgBinFrame::error(sid, e.to_string()),
            };
            match state.execute_query(
                m_idx,
                req.channel,
                req.user,
                req.deposit_cap,
                req.seq,
                req.fee,
                req.m_rows,
                &req.query,
                req.session_id.as_deref(),
            ) {
                Ok((attested, None)) => DrgBinFrame::response(
                    sid,
                    OP_QUERY_FULL,
                    0,
                    frame.matrix_idx,
                    QueryFullBinResp::encode(&attested),
                ),
                Ok((_, Some(_))) => {
                    DrgBinFrame::error(sid, "full PTJ1 wire carries no stream session")
                }
                Err((_, msg)) => DrgBinFrame::error(sid, msg),
            }
        }
        OP_ACK => {
            let (channel, ack) = match decode_ack_bin_req(&frame.payload) {
                Ok(v) => v,
                Err(e) => return DrgBinFrame::error(sid, e.to_string()),
            };
            let mut chans = state.channels.lock().unwrap();
            let Some(ch) = chans.get_mut(&channel) else {
                return DrgBinFrame::error(sid, "unknown channel");
            };
            match ch.countersign(&ack) {
                Ok(cs) => DrgBinFrame::response(sid, OP_ACK, 0, frame.matrix_idx, encode_cosigned_bin(&cs)),
                Err(e) => DrgBinFrame::error(sid, e.to_string()),
            }
        }
        OP_EVIDENCE_ROW => {
            let (channel, seq, _row) = match decode_evidence_row_req(&frame.payload) {
                Ok(v) => v,
                Err(e) => return DrgBinFrame::error(sid, e.to_string()),
            };
            let cache = state.evidence_cache.lock().unwrap();
            let Some(entry) = cache.get(&(channel, seq)) else {
                return DrgBinFrame::error(sid, "no cached evidence for (channel, seq)");
            };
            let resp = EvidenceRowBinResp {
                seq,
                n_cols: entry.n_cols,
                y_q5: entry.y_q5.clone(),
                z_wrap: entry.z_wrap.clone(),
            };
            DrgBinFrame::response(sid, OP_EVIDENCE_ROW, 0, frame.matrix_idx, resp.encode())
        }
        OP_SETTLE => {
            let req: SettleChannelRequest = match serde_json::from_slice(&frame.payload) {
                Ok(r) => r,
                Err(e) => return DrgBinFrame::error(sid, e.to_string()),
            };
            match handle_settle(state, req) {
                Ok(rep) => DrgBinFrame::response(
                    sid,
                    OP_SETTLE,
                    0,
                    frame.matrix_idx,
                    serde_json::to_vec(&rep).unwrap(),
                ),
                Err((_, msg)) => DrgBinFrame::error(sid, msg),
            }
        }
        other => DrgBinFrame::error(sid, format!("unknown DRGBIN01 opcode {other}")),
    }
}

fn build_worker_info(state: &WorkerState) -> WorkerInfoResponse {
    let m0 = &state.matrices[0];
    WorkerInfoResponse {
        status: "ok".into(),
        worker_pubkey: state.worker_kp.pubkey().to_string(),
        program_id: state.program_id.to_string(),
        model_id: state.model_id,
        dim_k: m0.weights.k_cols,
        dim_n: m0.weights.n_cols,
        num_layers: state.matrices.len() as u32,
        weight_root_hex: hex_encode(&state.manifest_root),
        security_tier: state.security.name().into(),
        fee_per_prompt: state.fee_per_prompt,
        stream_enabled: m0.stream.is_some(),
        drgbin_enabled: true,
        prestaged_hits: state.prestaged_hits.load(Ordering::Relaxed),
    }
}

fn handle_settle(
    state: &WorkerState,
    req: SettleChannelRequest,
) -> Result<SettleChannelResponse, (&'static str, String)> {
    let Some(ref rpc_url) = state.rpc_url else {
        return Err(("400 Bad Request", "worker has no Solana RPC configured".into()));
    };
    let channel = hex_decode_fixed::<32>(&req.channel_hex).map_err(|e| ("400 Bad Request", e))?;
    let user = hex_decode_fixed::<32>(&req.user_hex).map_err(|e| ("400 Bad Request", e))?;
    let owner = hex_decode_fixed::<32>(&req.owner_hex).map_err(|e| ("400 Bad Request", e))?;
    let nonce = hex_decode_fixed::<32>(&req.nonce_hex).map_err(|e| ("400 Bad Request", e))?;
    let latest = state
        .channels
        .lock()
        .unwrap()
        .get(&channel)
        .and_then(|c| c.latest().copied())
        .ok_or_else(|| ("404 Not Found", "no co-signed state for channel".into()))?;
    let mut rpc = RpcChainClient::new(rpc_url).map_err(|e| ("500 Internal Server Error", e.to_string()))?;
    submit_worker_checkpoint_or_close(
        &mut rpc,
        &state.program_id,
        &state.worker_kp,
        state.model_id,
        &Address::new_from_array(user),
        &Address::new_from_array(owner),
        nonce,
        &latest,
        req.close,
    )
    .map_err(|e| {
        eprintln!("[worker] /settle error: {e}");
        ("500 Internal Server Error", e.to_string())
    })
}

fn ureq_err_msg(e: ureq::Error) -> String {
    match e {
        ureq::Error::Status(code, resp) => {
            let body = resp.into_string().unwrap_or_default();
            format!("HTTP {code}: {body}")
        }
        other => other.to_string(),
    }
}

fn err_json(msg: impl std::fmt::Display) -> Vec<u8> {
    serde_json::to_vec(&serde_json::json!({ "error": msg.to_string() }))
        .unwrap_or_else(|_| b"{}".to_vec())
}

fn handle_worker_http_req(
    state: &WorkerState,
    method: &str,
    path: &str,
    _content_type: &str,
    body: &[u8],
) -> (&'static str, &'static str, Vec<u8>) {
    if method == "POST" && path == "/bin" {
        return match DrgBinFrame::decode_http_body(body) {
            Ok(frame) => {
                let resp = handle_worker_bin_frame(state, frame);
                let status = if resp.op == OP_ERROR {
                    "400 Bad Request"
                } else {
                    "200 OK"
                };
                (status, "application/octet-stream", resp.encode_http_body())
            }
            Err(e) => (
                "400 Bad Request",
                "application/octet-stream",
                DrgBinFrame::error(0, e.to_string()).encode_http_body(),
            ),
        };
    }
    let (status, resp) = handle_worker_json_req(state, method, path, body);
    (status, "application/json", resp)
}

fn handle_worker_json_req(
    state: &WorkerState,
    method: &str,
    path: &str,
    body: &[u8],
) -> (&'static str, Vec<u8>) {
    let (base_path, query_str) = path.split_once('?').unwrap_or((path, ""));
    let query_matrix_idx: usize = query_str
        .split('&')
        .find_map(|kv| kv.strip_prefix("matrix_idx="))
        .and_then(|v| v.parse().ok())
        .unwrap_or(0);
    match (method, base_path) {
        ("GET", "/health") | ("GET", "/info") => {
            let info = build_worker_info(state);
            ("200 OK", serde_json::to_vec(&info).unwrap())
        }
        ("GET", "/stream/params") => {
            match state.matrix(query_matrix_idx).ok().and_then(|s| s.stream.as_ref()) {
                Some(srv) => {
                    let wire = StreamParamsWire::from_server(state.security, srv);
                    ("200 OK", serde_json::to_vec(&wire).unwrap())
                }
                None => (
                    "404 Not Found",
                    err_json("StreamReinsPIRe not enabled on this worker"),
                ),
            }
        }
        ("POST", "/session/ksk") => {
            let req: KskUploadRequest = match serde_json::from_slice(body) {
                Ok(r) => r,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let mut uploads = Vec::with_capacity(req.rows_b_b64.len());
            for row in &req.rows_b_b64 {
                let mut b = Vec::with_capacity(row.len());
                for poly_b64 in row {
                    match decode_u64_slice(poly_b64) {
                        Ok(p) => b.push(p),
                        Err(e) => return ("400 Bad Request", err_json(e)),
                    }
                }
                uploads.push(KskUpload { b });
            }
            state.stage_session_ksk(req.session_id.clone(), uploads, req.matrix_idx as usize);
            (
                "200 OK",
                serde_json::to_vec(&serde_json::json!({
                    "ok": true,
                    "session_id": req.session_id,
                    "wavefront_prestaged": true,
                }))
                .unwrap(),
            )
        }
        ("POST", "/query") => {
            let req: QueryRequest = match serde_json::from_slice(body) {
                Ok(r) => r,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let channel = match hex_decode_fixed::<32>(&req.channel_hex) {
                Ok(c) => c,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let user = match hex_decode_fixed::<32>(&req.user_hex) {
                Ok(u) => u,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let query = match BASE64.decode(&req.query_b64) {
                Ok(b) => b,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let (attested, stream) = match state.execute_query(
                req.matrix_idx as usize,
                channel,
                user,
                req.deposit_cap,
                req.seq,
                req.fee,
                req.m_rows,
                &query,
                req.session_id.as_deref(),
            ) {
                Ok(v) => v,
                Err((status, msg)) => return (status, err_json(msg)),
            };
            let resp = QueryResponse {
                seq: attested.seq,
                model_id: attested.projection.model_id,
                m: attested.projection.m,
                n: attested.projection.n,
                prompt_root_hex: hex_encode(&attested.projection.prompt_root),
                response_root_hex: hex_encode(&attested.projection.response_root),
                fee: attested.fee,
                aux_tag_hex: hex_encode(&attested.aux_tag),
                y_q5_b64: encode_u64_slice(&attested.y_q5),
                z_wrap_b64: encode_i64_slice(&attested.z_wrap),
                attestation_hex: hex_encode(&attested.attestation),
                stream_b64: stream.map(|r| BASE64.encode(r.to_bytes())),
            };
            ("200 OK", serde_json::to_vec(&resp).unwrap())
        }
        ("POST", "/evidence/row") => {
            let req: EvidenceRowRequest = match serde_json::from_slice(body) {
                Ok(r) => r,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let channel = match hex_decode_fixed::<32>(&req.channel_hex) {
                Ok(c) => c,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let cache = state.evidence_cache.lock().unwrap();
            let Some(entry) = cache.get(&(channel, req.seq)) else {
                return ("404 Not Found", err_json("no cached evidence for (channel, seq)"));
            };
            let resp = EvidenceRowResponse {
                seq: req.seq,
                n_cols: entry.n_cols,
                y_q5_b64: encode_u64_slice(&entry.y_q5),
                z_wrap_b64: encode_i64_slice(&entry.z_wrap),
            };
            ("200 OK", serde_json::to_vec(&resp).unwrap())
        }
        ("POST", "/ack") => {
            let req: AckRequest = match serde_json::from_slice(body) {
                Ok(r) => r,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let channel = match hex_decode_fixed::<32>(&req.channel_hex) {
                Ok(c) => c,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let ack = Acknowledgement {
                state: ChannelState {
                    seq: req.seq,
                    cum_fee: req.cum_fee,
                    settled_mmr_root: match hex_decode_fixed::<32>(&req.settled_mmr_root_hex) {
                        Ok(r) => r,
                        Err(e) => return ("400 Bad Request", err_json(e)),
                    },
                    receipt_leaf: match hex_decode_fixed::<32>(&req.receipt_leaf_hex) {
                        Ok(r) => r,
                        Err(e) => return ("400 Bad Request", err_json(e)),
                    },
                },
                user_signature: match hex_decode_fixed::<64>(&req.user_signature_hex) {
                    Ok(s) => s,
                    Err(e) => return ("400 Bad Request", err_json(e)),
                },
            };
            let mut chans = state.channels.lock().unwrap();
            let Some(ch) = chans.get_mut(&channel) else {
                return ("404 Not Found", err_json("unknown channel"));
            };
            match ch.countersign(&ack) {
                Ok(cs) => {
                    let out = AckResponse {
                        seq: cs.state.seq,
                        cum_fee: cs.state.cum_fee,
                        settled_mmr_root_hex: hex_encode(&cs.state.settled_mmr_root),
                        receipt_leaf_hex: hex_encode(&cs.state.receipt_leaf),
                        user_signature_hex: hex_encode(&cs.user_signature),
                        worker_signature_hex: hex_encode(&cs.worker_signature),
                    };
                    ("200 OK", serde_json::to_vec(&out).unwrap())
                }
                Err(e) => ("403 Forbidden", err_json(e)),
            }
        }
        ("POST", "/settle") => {
            let req: SettleChannelRequest = match serde_json::from_slice(body) {
                Ok(r) => r,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            match handle_settle(state, req) {
                Ok(rep) => ("200 OK", serde_json::to_vec(&rep).unwrap()),
                Err((status, msg)) => (status, err_json(msg)),
            }
        }
        _ => ("404 Not Found", err_json("not found")),
    }
}

/// Submit `CHECKPOINT_OR_CLOSE_CHANNEL` (`[Ed25519SigVerify, op 8]`) on any [`ChainClient`].
#[allow(clippy::too_many_arguments)]
pub fn submit_worker_checkpoint_or_close<C: ChainClient>(
    chain: &mut C,
    program_id: &Address,
    worker_kp: &Keypair,
    model_id: u64,
    user: &Address,
    owner: &Address,
    nonce: [u8; 32],
    cosigned: &CoSigned,
    close: bool,
) -> Result<SettleChannelResponse, NodeError> {
    let keys = ChannelKeys {
        program: *program_id,
        user: *user,
        worker: worker_kp.pubkey(),
        owner: *owner,
        model_id,
        nonce,
    };
    let onchain = chain
        .fetch_channel(&keys.address())?
        .ok_or_else(|| NodeError::Dispute(format!("channel {} missing on chain", keys.address())))?;
    let cfg = chain.fetch_config(program_id)?;
    let model = chain.fetch_model(program_id, model_id)?;
    if close {
        // Add small slot safety margin so preflight simulation clock is strictly past OPEN_WINDOW_SLOTS.
        let min_close_slot = nonce_open_slot(&nonce).saturating_add(OPEN_WINDOW_SLOTS + 5);
        if chain.get_slot()? < min_close_slot {
            chain.wait_for_slot(min_close_slot)?;
        }
    }
    let (payees, owner_ta) = if onchain.payment_mint == NATIVE_SOL_MINT {
        (
            Payees {
                worker: worker_kp.pubkey(),
                treasury: Address::new_from_array(cfg.builder_treasury),
                royalty: Address::new_from_array(model.creator_royalty_pubkey),
                token: None,
            },
            None,
        )
    } else {
        let mint = Address::new_from_array(onchain.payment_mint);
        let token_program = chain
            .get_account_owner(&mint)?
            .ok_or_else(|| NodeError::Dispute(format!("mint {mint} missing")))?;
        let bond = chain.fetch_operator_bond(program_id, &worker_kp.pubkey())?;
        let is_dregg = onchain.payment_mint == cfg.dregg_mint;
        let worker_dst = if is_dregg && bond.can_compound() {
            Address::new_from_array(bond.vault)
        } else {
            derive_ata(&worker_kp.pubkey(), &mint, &token_program)
        };
        (
            Payees {
                worker: worker_dst,
                treasury: derive_ata(
                    &Address::new_from_array(cfg.builder_treasury),
                    &mint,
                    &token_program,
                ),
                royalty: derive_ata(
                    &Address::new_from_array(model.creator_royalty_pubkey),
                    &mint,
                    &token_program,
                ),
                token: Some(ChannelToken {
                    mint,
                    token_program,
                }),
            },
            Some(derive_ata(owner, &mint, &token_program)),
        )
    };

    let ixs = [
        ix_channel_signatures(
            &keys,
            &cosigned.state,
            &cosigned.user_signature,
            &cosigned.worker_signature,
        ),
        ix_checkpoint_channel(&keys, &cosigned.state, &payees, close, owner_ta),
    ];
    let tx = chain.send_and_confirm(&ixs, worker_kp, &[worker_kp])?;
    Ok(SettleChannelResponse {
        settled_seq: cosigned.state.seq,
        settled_cum_fee: cosigned.state.cum_fee,
        closed: close,
        signature: tx.signature,
        compute_units: tx.compute_units,
    })
}

// -----------------------------------------------------------------------------------------------
// Real HTTP/1.1 Keep-Alive Bounty Watcher (`dreggference-node watcher`)
// -----------------------------------------------------------------------------------------------

pub struct WatcherServerConfig {
    pub program_id: Address,
    pub court_id: Address,
    pub model_id: u64,
    pub watcher_keypair: Keypair,
    pub watcher: ColumnWatcher,
    /// Optional additional matrix watchers for multi-matrix `ModelManifest` models (`1..num_layers`).
    pub extra_watchers: Vec<ColumnWatcher>,
    pub rpc_url: Option<String>,
    pub watcher_dregg_ata: Option<Address>,
    pub treasury_dregg_ata: Option<Address>,
}

struct WatcherState {
    program_id: Address,
    court_id: Address,
    model_id: u64,
    watcher_kp: Keypair,
    watchers: Vec<ColumnWatcher>,
    rpc_url: Option<String>,
    watcher_dregg_ata: Option<Address>,
    treasury_dregg_ata: Option<Address>,
}

pub struct WatcherHttpServer {
    addr: SocketAddr,
    stop: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
}

impl WatcherHttpServer {
    pub fn start(bind_addr: &str, cfg: WatcherServerConfig) -> Result<Self, NodeError> {
        let mut watchers = Vec::with_capacity(1 + cfg.extra_watchers.len());
        watchers.push(cfg.watcher);
        watchers.extend(cfg.extra_watchers);
        let state = Arc::new(WatcherState {
            program_id: cfg.program_id,
            court_id: cfg.court_id,
            model_id: cfg.model_id,
            watcher_kp: cfg.watcher_keypair,
            watchers,
            rpc_url: cfg.rpc_url,
            watcher_dregg_ata: cfg.watcher_dregg_ata,
            treasury_dregg_ata: cfg.treasury_dregg_ata,
        });
        let listener = TcpListener::bind(bind_addr)?;
        listener.set_nonblocking(true)?;
        let addr = listener.local_addr()?;
        let stop = Arc::new(AtomicBool::new(false));
        let stop_flag = Arc::clone(&stop);

        let handle = thread::spawn(move || {
            let pool_state = Arc::clone(&state);
            let pool: ConnPool<(TcpStream, Permit)> =
                ConnPool::new(8, move |(stream, _permit): (TcpStream, Permit)| {
                    let _ = stream.set_nonblocking(false);
                    let _ = stream.set_nodelay(true);
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(300)));
                    let _ = stream.set_write_timeout(Some(Duration::from_secs(300)));
                    let Ok(mut writer) = stream.try_clone() else {
                        return;
                    };
                    let mut reader = BufReader::new(stream);
                    while let Ok(Some(req)) = read_http_request_keepalive(&mut reader) {
                        let (status, resp) =
                            handle_watcher_req(&pool_state, &req.method, &req.path, &req.body);
                        if write_http_response(
                            &mut writer,
                            status,
                            "application/json",
                            &resp,
                            req.keep_alive,
                        )
                        .is_err()
                        {
                            break;
                        }
                        if !req.keep_alive {
                            break;
                        }
                    }
                });
            let slots = &crate::connections::HTTP_REQUESTS;
            while !stop_flag.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((stream, peer)) => {
                        let Some(permit) = slots.acquire(peer.ip(), &stream) else {
                            continue;
                        };
                        pool.submit((stream, permit));
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
            pool.shutdown();
        });

        Ok(Self {
            addr,
            stop,
            handle: Some(handle),
        })
    }

    pub fn local_addr(&self) -> SocketAddr {
        self.addr
    }

    pub fn base_url(&self) -> String {
        format!("http://{}", self.addr)
    }

    pub fn shutdown(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

impl Drop for WatcherHttpServer {
    fn drop(&mut self) {
        self.shutdown();
    }
}

fn handle_watcher_req(
    state: &WatcherState,
    method: &str,
    path: &str,
    body: &[u8],
) -> (&'static str, Vec<u8>) {
    match (method, path) {
        ("GET", "/health") => (
            "200 OK",
            serde_json::to_vec(&serde_json::json!({
                "status": "ok",
                "watcher": state.watcher_kp.pubkey().to_string(),
                "model_id": state.model_id,
                "num_layers": state.watchers.len(),
                "dim_k": state.watchers[0].dim_k(),
                "dim_n": state.watchers[0].dim_n(),
                "weight_root_hex": hex_encode(&state.watchers[0].weight_root()),
            }))
            .unwrap(),
        ),
        ("POST", "/evidence") => {
            let req: WatcherEvidenceRequest = match serde_json::from_slice(body) {
                Ok(r) => r,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let worker = match hex_decode_fixed::<32>(&req.worker_hex) {
                Ok(w) => w,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let evidence = match Evidence::from_wire(&req.evidence) {
                Ok(ev) => ev,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let m_idx = evidence
                .manifest
                .as_ref()
                .map_or(0usize, |m| m.entry.matrix_idx as usize);
            let Some(col_watcher) = state.watchers.get(m_idx) else {
                return ("400 Bad Request", err_json(format!("unknown matrix_idx {m_idx}")));
            };
            let conv = match col_watcher.convict(&worker, &evidence) {
                Ok(c) => c,
                Err(e) => return ("422 Unprocessable Entity", err_json(e)),
            };
            if req.submit_onchain {
                if let Some(ref rpc_url) = state.rpc_url {
                    let mut rpc = match RpcChainClient::new(rpc_url) {
                        Ok(r) => r,
                        Err(e) => return ("500 Internal Server Error", err_json(e)),
                    };
                    match execute_onchain_conviction(
                        &mut rpc,
                        &state.program_id,
                        &state.court_id,
                        &state.watcher_kp,
                        &Address::new_from_array(evidence.channel),
                        &Address::new_from_array(worker),
                        col_watcher.dim_k(),
                        col_watcher.dim_n(),
                        col_watcher.weight_root(),
                        &conv,
                        state.watcher_dregg_ata,
                        state.treasury_dregg_ata,
                    ) {
                        Ok(out) => return ("200 OK", serde_json::to_vec(&out).unwrap()),
                        Err(e) => {
                            eprintln!("[watcher] /evidence on-chain error: {e}");
                            return ("500 Internal Server Error", err_json(e));
                        }
                    }
                }
            }
            let out = WatcherEvidenceResponse {
                convicted: true,
                row: conv.row,
                col: conv.col,
                claimed: conv.claimed,
                actual: conv.actual,
                dispute_sig: None,
                resolve_sig: None,
                slash_sig: None,
                close_sig: None,
                dispute_cu: None,
                resolve_cu: None,
                slash_cu: None,
            };
            ("200 OK", serde_json::to_vec(&out).unwrap())
        }
        _ => ("404 Not Found", err_json("not found")),
    }
}

/// Execute the full live on-chain fraud court sequence for a [`Conviction`]:
/// `DISPUTE_CHANNEL_PROJECTION -> PTC1 (K/128 tiles) -> PTJ1 resolve -> SLASH_FROM_CHANNEL_DISPUTE`,
/// reclaiming all temporary buffer, cache, and case rent on completion.
#[allow(clippy::too_many_arguments)]
pub fn execute_onchain_conviction<C: ChainClient>(
    chain: &mut C,
    program_id: &Address,
    court_id: &Address,
    watcher_kp: &Keypair,
    channel: &Address,
    worker: &Address,
    dim_k: u32,
    dim_n: u32,
    weight_root: [u8; 32],
    conv: &Conviction,
    watcher_dregg_ata: Option<Address>,
    treasury_dregg_ata: Option<Address>,
) -> Result<WatcherEvidenceResponse, NodeError> {
    let cfg = chain.fetch_config(program_id)?;
    let dregg_mint = Address::new_from_array(cfg.dregg_mint);
    let token_2022 = dreggference_sdk::token_2022_program_address();
    let watcher_ata = watcher_dregg_ata
        .unwrap_or_else(|| derive_ata(&watcher_kp.pubkey(), &dregg_mint, &token_2022));
    let treasury_ata = treasury_dregg_ata.unwrap_or_else(|| {
        derive_ata(
            &Address::new_from_array(cfg.builder_treasury),
            &dregg_mint,
            &token_2022,
        )
    });

    // 1. Allocate PTJ1 case account and open dispute via DISPUTE_CHANNEL_PROJECTION.
    let case_kp = Keypair::new();
    let csize = case_len(dim_k);
    let case_rent = chain.minimum_balance_for_rent_exemption(csize)?;
    let create_case = system_ix::create_account(
        &watcher_kp.pubkey(),
        &case_kp.pubkey(),
        case_rent,
        csize as u64,
        court_id,
    );
    let ed_ix = ix_ed25519(&[(
        worker.as_array(),
        &conv.attestation,
        &conv.attest_message,
    )]);
    let dispute_ix = ix_dispute_channel(
        program_id,
        &watcher_kp.pubkey(),
        channel,
        worker,
        court_id,
        &case_kp.pubkey(),
        &conv.dispute,
    );
    let dispute_tx = chain.send_and_confirm(
        &[create_case, ed_ix, dispute_ix],
        watcher_kp,
        &[watcher_kp, &case_kp],
    )?;

    // 2. Upload column tile witness buffer, create PTC1 cache, and import all K/128 tiles.
    let col_buf = chain.upload_loader_buffer(watcher_kp, &conv.column_witness)?;
    let cache_kp = Keypair::new();
    let cache_len = col_dispute_cache_size(dim_k as usize);
    let cache_rent = chain.minimum_balance_for_rent_exemption(cache_len)?;
    let create_cache = system_ix::create_account(
        &watcher_kp.pubkey(),
        &cache_kp.pubkey(),
        cache_rent,
        cache_len as u64,
        court_id,
    );
    let init_cache = ix_col_init_cache(court_id, &cache_kp.pubkey(), &weight_root, dim_n, conv.col);
    chain.send_and_confirm(
        &[create_cache, init_cache],
        watcher_kp,
        &[watcher_kp, &cache_kp],
    )?;
    let groups = (dim_k as usize) / 128;
    // Batch up to 5 sequential PTC1 tile imports per Solana tx (~201k CU/tile -> ~1.005M CU <= 1.2M CU limit).
    const TILES_PER_TX: usize = 5;
    let mut g = 0;
    while g < groups {
        let end = (g + TILES_PER_TX).min(groups);
        let mut ixs = Vec::with_capacity(1 + (end - g));
        ixs.push(ix_compute_unit_limit(1_200_000));
        for tile_idx in g..end {
            let off = (LOADER_BUFFER_HEADER + tile_idx * conv.column_record_len) as u32;
            ixs.push(ix_col_import_tile(
                court_id,
                &cache_kp.pubkey(),
                &col_buf.pubkey(),
                off,
            ));
        }
        chain.send_and_confirm(&ixs, watcher_kp, &[watcher_kp])?;
        g = end;
    }

    // 3. Upload resolve witness and judge the forged cell via PTJ1 op 4.
    let res_buf = chain.upload_loader_buffer(watcher_kp, &conv.resolve_witness)?;
    let resolve_ix = ix_col_resolve_cell(
        court_id,
        &case_kp.pubkey(),
        &cache_kp.pubkey(),
        &res_buf.pubkey(),
        LOADER_BUFFER_HEADER as u32,
        conv.row,
    );
    let resolve_cu_budget = if dim_k > 10_240 { 1_000_000 } else { 400_000 };
    let resolve_tx = chain.send_and_confirm(
        &[ix_compute_unit_limit(resolve_cu_budget), resolve_ix],
        watcher_kp,
        &[watcher_kp],
    )?;

    // 4. Slash the cheating worker's $DREGG bond 50/50 via SLASH_FROM_CHANNEL_DISPUTE.
    let proj = conv.dispute.receipt.projection();
    let stmt = statement_digest(
        dreggference_wire::channel::sha256,
        &weight_root,
        proj.n,
        proj.m,
        &proj.prompt_root,
        &proj.response_root,
        dim_k,
    );
    let mut slash_ix = ix_slash_channel_dispute(
        program_id,
        &watcher_kp.pubkey(),
        channel,
        worker,
        &case_kp.pubkey(),
        &stmt,
        &watcher_kp.pubkey(),
        &watcher_ata,
        &treasury_ata,
    );
    // Replace default DREGG_MINT with the cluster's configured dregg_mint.
    slash_ix.accounts[8].pubkey = dregg_mint;
    let slash_tx = chain.send_and_confirm(&[slash_ix], watcher_kp, &[watcher_kp])?;

    // 5. Reclaim 100% rent from buffers, PTC1 cache, and PTJ1 case (DisputeRecord is now closed).
    let record_pda = dispute_record_pda(program_id, &case_kp.pubkey());
    chain.close_loader_buffer(watcher_kp, &col_buf.pubkey())?;
    chain.close_loader_buffer(watcher_kp, &res_buf.pubkey())?;
    let close_cache = ix_col_close(court_id, &cache_kp.pubkey(), &watcher_kp.pubkey(), None);
    let close_case = ix_col_close(
        court_id,
        &case_kp.pubkey(),
        &watcher_kp.pubkey(),
        Some(&record_pda),
    );
    let close_tx = chain.send_and_confirm(
        &[close_cache, close_case],
        watcher_kp,
        &[watcher_kp, &cache_kp, &case_kp],
    )?;

    Ok(WatcherEvidenceResponse {
        convicted: true,
        row: conv.row,
        col: conv.col,
        claimed: conv.claimed,
        actual: conv.actual,
        dispute_sig: Some(dispute_tx.signature),
        resolve_sig: Some(resolve_tx.signature),
        slash_sig: Some(slash_tx.signature),
        close_sig: Some(close_tx.signature),
        dispute_cu: Some(dispute_tx.compute_units),
        resolve_cu: Some(resolve_tx.compute_units),
        slash_cu: Some(slash_tx.compute_units),
    })
}

// -----------------------------------------------------------------------------------------------
// Persistent Pooled Binary (`DRGBIN01`) + HTTP/1.1 Keep-Alive Clients
// -----------------------------------------------------------------------------------------------

struct PooledDrgBin {
    reader: BufReader<TcpStream>,
    writer: TcpStream,
}

pub struct HttpWorkerClient {
    base_url: String,
    tcp_addr: String,
    agent: ureq::Agent,
    bin_pool: Mutex<Option<PooledDrgBin>>,
    bin_read_timeout: Duration,
    next_stream_id: AtomicU32,
    tcp_conns_opened: AtomicU64,
    bin_uplink_bytes: AtomicU64,
    bin_downlink_bytes: AtomicU64,
}

fn extract_host_port(base_url: &str) -> String {
    let trimmed = base_url
        .strip_prefix("http://")
        .or_else(|| base_url.strip_prefix("https://"))
        .unwrap_or(base_url);
    trimmed.split('/').next().unwrap_or(trimmed).to_string()
}

impl HttpWorkerClient {
    pub fn new(base_url: impl Into<String>) -> Self {
        let base_url = base_url.into().trim_end_matches('/').to_string();
        let tcp_addr = extract_host_port(&base_url);
        let agent = ureq::AgentBuilder::new()
            .timeout_connect(Duration::from_secs(15))
            .timeout_read(Duration::from_secs(240))
            .timeout_write(Duration::from_secs(60))
            .build();
        Self {
            base_url,
            tcp_addr,
            agent,
            bin_pool: Mutex::new(None),
            bin_read_timeout: Duration::from_secs(120),
            next_stream_id: AtomicU32::new(1),
            tcp_conns_opened: AtomicU64::new(0),
            bin_uplink_bytes: AtomicU64::new(0),
            bin_downlink_bytes: AtomicU64::new(0),
        }
    }

    /// How long one `DRGBIN01` reply may take.
    pub fn with_bin_read_timeout(mut self, timeout: Duration) -> Self {
        self.bin_read_timeout = timeout;
        self
    }

    pub fn tcp_connections_opened(&self) -> u64 {
        self.tcp_conns_opened.load(Ordering::Relaxed)
    }

    pub fn bin_uplink_bytes(&self) -> u64 {
        self.bin_uplink_bytes.load(Ordering::Relaxed)
    }

    pub fn bin_downlink_bytes(&self) -> u64 {
        self.bin_downlink_bytes.load(Ordering::Relaxed)
    }

    fn send_bin_frame(&self, frame: &DrgBinFrame) -> Result<(DrgBinFrame, usize), NodeError> {
        let mut guard = self.bin_pool.lock().unwrap();
        for attempt in 0..2 {
            if guard.is_none() {
                let mut stream = TcpStream::connect(&self.tcp_addr)
                    .map_err(|e| NodeError::Http(format!("DRGBIN01 connect {}: {e}", self.tcp_addr)))?;
                let _ = stream.set_nodelay(true);
                let _ = stream.set_read_timeout(Some(self.bin_read_timeout));
                let _ = stream.set_write_timeout(Some(Duration::from_secs(60)));
                stream.write_all(&DRGBIN_MAGIC)?;
                stream.flush()?;
                let writer = stream.try_clone()?;
                *guard = Some(PooledDrgBin {
                    reader: BufReader::new(stream),
                    writer,
                });
                self.tcp_conns_opened.fetch_add(1, Ordering::Relaxed);
            }
            let conn = guard.as_mut().unwrap();
            let sent = match frame.write_to(&mut conn.writer) {
                Ok(n) => n,
                Err(_) if attempt == 0 => {
                    *guard = None;
                    continue;
                }
                Err(e) => return Err(NodeError::Io(e)),
            };
            self.bin_uplink_bytes
                .fetch_add(sent as u64, Ordering::Relaxed);
            match DrgBinFrame::read_from(&mut conn.reader) {
                Ok(Some(resp)) => {
                    let recvd = crate::binwire::FRAME_HEADER_LEN + resp.payload.len();
                    self.bin_downlink_bytes
                        .fetch_add(recvd as u64, Ordering::Relaxed);
                    if resp.op == OP_ERROR {
                        let msg = String::from_utf8_lossy(&resp.payload).into_owned();
                        return Err(NodeError::Http(format!("DRGBIN01 server error: {msg}")));
                    }
                    if resp.stream_id != frame.stream_id || resp.op != (frame.op | OP_RESP_BIT) {
                        return Err(NodeError::Serialization("DRGBIN01 frame mismatch".into()));
                    }
                    return Ok((resp, recvd));
                }
                // A reply that is merely late must not be asked for again.
                Err(e) if matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut) => {
                    *guard = None;
                    return Err(NodeError::Http(format!("DRGBIN01 reply from {} timed out", self.tcp_addr)));
                }
                Ok(None) | Err(_) if attempt == 0 => {
                    *guard = None;
                    continue;
                }
                Ok(None) => return Err(NodeError::Http("DRGBIN01 connection closed by peer".into())),
                Err(e) => return Err(NodeError::Io(e)),
            }
        }
        Err(NodeError::Http("DRGBIN01 retry exhausted".into()))
    }

    /// Send a `DRGBIN01` frame over HTTP/1.1 `Keep-Alive` (`POST /bin`, `application/octet-stream`).
    pub fn post_http_bin(&self, frame: &DrgBinFrame) -> Result<(DrgBinFrame, usize), NodeError> {
        let raw = frame.encode_http_body();
        let resp = self
            .agent
            .post(&format!("{}/bin", self.base_url))
            .set("Content-Type", "application/octet-stream")
            .send_bytes(&raw)
            .map_err(|e| NodeError::Http(e.to_string()))?;
        let mut out = Vec::new();
        resp.into_reader()
            .read_to_end(&mut out)
            .map_err(NodeError::Io)?;
        let len = out.len();
        let decoded = DrgBinFrame::decode_http_body(&out)?;
        if decoded.op == OP_ERROR {
            return Err(NodeError::Http(
                String::from_utf8_lossy(&decoded.payload).into_owned(),
            ));
        }
        Ok((decoded, len))
    }

    /// Pre-stage session `ksk` over persistent `DRGBIN01` (`54.0 KiB` `Everyday80` / `108.0 KiB` `Standard128`,
    /// exact 54-bit packing, triggers immediate background wavefront `H' * vec(ksk)` on the worker!).
    pub fn stage_ksk_bin(
        &self,
        matrix_idx: u16,
        session_id: &str,
        uploads: &[KskUpload],
    ) -> Result<(), NodeError> {
        let payload = StageKskBin::encode(session_id, uploads)?;
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_STAGE_KSK,
            flags: 0,
            matrix_idx,
            payload,
        };
        let _ = self.send_bin_frame(&frame)?;
        Ok(())
    }

    /// Execute a **stream query** over persistent `DRGBIN01`: `b*` and the `y_root` come back, with
    /// `0 B` of `Y`.
    pub fn query_compact_bin(
        &self,
        matrix_idx: u16,
        req: &QueryBinReq,
    ) -> Result<(AttestedResponse, StreamResponse, usize), NodeError> {
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_QUERY_COMPACT,
            flags: FLAG_COMPACT_BSTAR_ONLY,
            matrix_idx,
            payload: req.encode(),
        };
        let (resp, wire_bytes) = self.send_bin_frame(&frame)?;
        let decoded = QueryCompactBinResp::decode(&resp.payload)?;
        Ok((decoded.attested, decoded.resp, wire_bytes))
    }

    /// Execute a full flat-binary `PTJ1` query (`Y_q5` at 5 B/elem + `Z_wrap`) over `DRGBIN01`.
    pub fn query_full_bin(
        &self,
        matrix_idx: u16,
        req: &QueryBinReq,
    ) -> Result<(AttestedResponse, usize), NodeError> {
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_QUERY_FULL,
            flags: 0,
            matrix_idx,
            payload: req.encode(),
        };
        let (resp, wire_bytes) = self.send_bin_frame(&frame)?;
        let decoded = QueryFullBinResp::decode(&resp.payload)?;
        Ok((decoded.attested, wire_bytes))
    }

    /// Send signed channel `Acknowledgement` over persistent `DRGBIN01`.
    pub fn ack_bin(&self, channel: &[u8; 32], ack: &Acknowledgement) -> Result<CoSigned, NodeError> {
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_ACK,
            flags: 0,
            matrix_idx: 0,
            payload: encode_ack_bin_req(channel, ack),
        };
        let (resp, _) = self.send_bin_frame(&frame)?;
        decode_cosigned_bin(&resp.payload)
    }

    /// Challenge fallback: fetch `(y_q5, z_wrap)` for a rejected `b*`-only prompt over `DRGBIN01`.
    pub fn evidence_row_bin(
        &self,
        channel: &[u8; 32],
        seq: u64,
        row: u32,
    ) -> Result<EvidenceRowBinResp, NodeError> {
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_EVIDENCE_ROW,
            flags: 0,
            matrix_idx: 0,
            payload: encode_evidence_row_req(channel, seq, row),
        };
        let (resp, _) = self.send_bin_frame(&frame)?;
        EvidenceRowBinResp::decode(&resp.payload)
    }

    /// One request over the persistent `DRGBIN01` socket; returns the response payload.
    pub fn call_bin(&self, op: u8, payload: &[u8]) -> Result<Vec<u8>, NodeError> {
        let stream_id = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame { stream_id, op, flags: 0, matrix_idx: 0, payload: payload.to_vec() };
        Ok(self.send_bin_frame(&frame)?.0.payload)
    }

    pub fn info(&self) -> Result<WorkerInfoResponse, NodeError> {
        self.agent
            .get(&format!("{}/info", self.base_url))
            .call()
            .map_err(|e| NodeError::Http(e.to_string()))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    pub fn stream_params(&self) -> Result<StreamParamsWire, NodeError> {
        self.stream_params_for_matrix(0)
    }

    pub fn stream_params_for_matrix(&self, matrix_idx: u32) -> Result<StreamParamsWire, NodeError> {
        self.agent
            .get(&format!(
                "{}/stream/params?matrix_idx={matrix_idx}",
                self.base_url
            ))
            .call()
            .map_err(|e| NodeError::Http(e.to_string()))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    pub fn upload_ksk(&self, session_id: &str, uploads: &[KskUpload]) -> Result<(), NodeError> {
        let req = KskUploadRequest {
            session_id: session_id.to_string(),
            rows_b_b64: uploads
                .iter()
                .map(|u| u.b.iter().map(|p| encode_u64_slice(p)).collect())
                .collect(),
            matrix_idx: 0,
        };
        self.agent
            .post(&format!("{}/session/ksk", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(e.to_string()))?;
        Ok(())
    }

    pub fn query(&self, req: &QueryRequest) -> Result<QueryResponse, NodeError> {
        self.agent
            .post(&format!("{}/query", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(e.to_string()))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    pub fn evidence_row_http(
        &self,
        channel: &[u8; 32],
        seq: u64,
        row: u32,
    ) -> Result<EvidenceRowResponse, NodeError> {
        let req = EvidenceRowRequest {
            channel_hex: hex_encode(channel),
            seq,
            row,
        };
        self.agent
            .post(&format!("{}/evidence/row", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(e.to_string()))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    pub fn ack(&self, channel: &[u8; 32], ack: &Acknowledgement) -> Result<CoSigned, NodeError> {
        let req = AckRequest {
            channel_hex: hex_encode(channel),
            seq: ack.state.seq,
            cum_fee: ack.state.cum_fee,
            settled_mmr_root_hex: hex_encode(&ack.state.settled_mmr_root),
            receipt_leaf_hex: hex_encode(&ack.state.receipt_leaf),
            user_signature_hex: hex_encode(&ack.user_signature),
        };
        let resp: AckResponse = self
            .agent
            .post(&format!("{}/ack", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(e.to_string()))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))?;
        Ok(CoSigned {
            state: ChannelState {
                seq: resp.seq,
                cum_fee: resp.cum_fee,
                settled_mmr_root: hex_decode_fixed::<32>(&resp.settled_mmr_root_hex)
                    .map_err(NodeError::Serialization)?,
                receipt_leaf: hex_decode_fixed::<32>(&resp.receipt_leaf_hex)
                    .map_err(NodeError::Serialization)?,
            },
            user_signature: hex_decode_fixed::<64>(&resp.user_signature_hex)
                .map_err(NodeError::Serialization)?,
            worker_signature: hex_decode_fixed::<64>(&resp.worker_signature_hex)
                .map_err(NodeError::Serialization)?,
        })
    }

    pub fn settle(&self, req: &SettleChannelRequest) -> Result<SettleChannelResponse, NodeError> {
        self.agent
            .post(&format!("{}/settle", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }
}

pub struct HttpWatcherClient {
    base_url: String,
    agent: ureq::Agent,
}

impl HttpWatcherClient {
    pub fn new(base_url: impl Into<String>) -> Self {
        let base_url = base_url.into().trim_end_matches('/').to_string();
        let agent = ureq::AgentBuilder::new()
            .timeout_connect(Duration::from_secs(15))
            .timeout_read(Duration::from_secs(300))
            .timeout_write(Duration::from_secs(30))
            .build();
        Self { base_url, agent }
    }

    pub fn report_evidence(
        &self,
        worker: &[u8; 32],
        evidence: &Evidence,
        submit_onchain: bool,
    ) -> Result<WatcherEvidenceResponse, NodeError> {
        let req = WatcherEvidenceRequest {
            worker_hex: hex_encode(worker),
            evidence: evidence.to_wire(),
            submit_onchain,
        };
        self.agent
            .post(&format!("{}/evidence", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }
}
