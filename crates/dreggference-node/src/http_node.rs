// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Real HTTP/TCP transport for `dreggference-node`:
//! - [`WorkerHttpServer`] (`dreggference-node serve`): serves `DRGCHN01` inference over HTTP/1.1
//!   supporting both Zero-Custodian Hintless `StreamReinsPIRe-PTQ1` (`Everyday80` default) and
//!   reusable `TCH1` masked `B_i40` rows, signs `AttestedResponse`, verifies `Acknowledgement`s,
//!   and checkpoints/closes channels on Solana.
//! - [`WatcherHttpServer`] (`dreggference-node watcher`): receives zero-leakage [`EvidenceWire`],
//!   locates the forged column `j*` via [`ColumnWatcher::convict`], and submits
//!   `DISPUTE_CHANNEL_PROJECTION -> PTC1 -> PTJ1 -> SLASH_FROM_CHANNEL_DISPUTE` on Solana.
//! - [`HttpWorkerClient`] & [`HttpWatcherClient`]: client drivers used by `dreggference-node query`.

use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use dark_pouw::stream_reinspire::{
    KskUpload, StreamLayerParams, StreamMaskPublic, StreamParams,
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
    case_len, nonce_open_slot, statement_digest, ChannelState, Projection, OPEN_WINDOW_SLOTS,
};
use dreggference_wire::col_dispute::col_dispute_cache_size;
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use ed25519_dalek::SigningKey;
use serde::{Deserialize, Serialize};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_system_interface::instruction as system_ix;

use crate::chain::{derive_ata, ChainClient, RpcChainClient};
use crate::channel::{
    hex_decode_fixed, hex_encode, Acknowledgement, AttestedResponse, CoSigned, ColumnWatcher,
    Conviction, Evidence, EvidenceWire, WorkerChannel,
};
use crate::inference::{Ptq1MatrixWorker, SecurityTier, StreamReinsPireServer, PTJ1_Q5};
use crate::NodeError;

const MAX_HTTP_BODY: usize = 16 * 1024 * 1024;
const STREAM_CRS: [u8; 32] = *b"dreggference/stream-reinspire/v1";

// -----------------------------------------------------------------------------------------------
// JSON/Base64 HTTP Wire Payloads
// -----------------------------------------------------------------------------------------------

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WorkerInfoResponse {
    pub status: String,
    pub worker_pubkey: String,
    pub program_id: String,
    pub model_id: u64,
    pub dim_k: u32,
    pub dim_n: u32,
    pub weight_root_hex: String,
    pub security_tier: String,
    pub fee_per_prompt: u64,
    pub stream_enabled: bool,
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
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct QueryRequest {
    pub channel_hex: String,
    pub user_hex: String,
    pub deposit_cap: u64,
    pub seq: u64,
    pub fee: u64,
    pub m_rows: u32,
    pub b_i40_b64: String,
    #[serde(default)]
    pub session_id: Option<String>,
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
    pub y_q5_b64: String,
    pub z_wrap_b64: String,
    pub attestation_hex: String,
    #[serde(default)]
    pub b_star_b64: Option<String>,
}

impl QueryResponse {
    pub fn to_attested(&self) -> Result<(AttestedResponse, Option<Vec<u64>>), NodeError> {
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
            y_q5: decode_u64_slice(&self.y_q5_b64)?,
            z_wrap: decode_i64_slice(&self.z_wrap_b64)?,
            attestation: hex_decode_fixed::<64>(&self.attestation_hex)
                .map_err(NodeError::Serialization)?,
        };
        let b_star = match &self.b_star_b64 {
            Some(s) => Some(decode_u64_slice(s)?),
            None => None,
        };
        Ok((resp, b_star))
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
        return Err(NodeError::Serialization("u64 slice length not multiple of 8".into()));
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
        return Err(NodeError::Serialization("i64 slice length not multiple of 8".into()));
    }
    Ok(raw
        .chunks_exact(8)
        .map(|c| i64::from_le_bytes(c.try_into().unwrap()))
        .collect())
}

// -----------------------------------------------------------------------------------------------
// Shared Minimal HTTP/1.1 Server Loop
// -----------------------------------------------------------------------------------------------

fn write_http_json(stream: &mut TcpStream, status: &str, body: &[u8]) -> std::io::Result<()> {
    let header = format!(
        "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        body.len()
    );
    stream.write_all(header.as_bytes())?;
    stream.write_all(body)?;
    stream.flush()
}

fn read_http_request(stream: &mut TcpStream) -> std::io::Result<Option<(String, String, Vec<u8>)>> {
    stream.set_read_timeout(Some(Duration::from_secs(30)))?;
    stream.set_write_timeout(Some(Duration::from_secs(30)))?;
    let mut reader = BufReader::new(stream.try_clone()?);
    let mut header = (&mut reader).take(8192);
    let mut req_line = String::new();
    if header.read_line(&mut req_line)? == 0 {
        return Ok(None);
    }
    let mut parts = req_line.split_whitespace();
    let method = parts.next().unwrap_or("").to_string();
    let path = parts.next().unwrap_or("").to_string();
    let mut content_len = None;
    loop {
        let mut line = String::new();
        let n = header.read_line(&mut line)?;
        if n == 0 || line == "\r\n" || line == "\n" {
            break;
        }
        if let Some((k, v)) = line.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                if let Ok(len) = v.trim().parse::<usize>() {
                    content_len = Some(len);
                }
            }
        }
    }
    let len = content_len.unwrap_or(0);
    if len > MAX_HTTP_BODY {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "body exceeds 16 MiB limit",
        ));
    }
    let mut body = vec![0u8; len];
    if len > 0 {
        reader.read_exact(&mut body)?;
    }
    Ok(Some((method, path, body)))
}

// -----------------------------------------------------------------------------------------------
// Real HTTP/TCP Worker Server (`dreggference-node serve`)
// -----------------------------------------------------------------------------------------------

pub struct WorkerServerConfig {
    pub program_id: Address,
    pub model_id: u64,
    pub worker_keypair: Keypair,
    pub weights: Ptq1MatrixWorker,
    pub security: SecurityTier,
    pub stream_params_override: Option<StreamParams>,
    pub fee_per_prompt: u64,
    pub rpc_url: Option<String>,
    /// Optional adversarial fault `(row, col)` adding `+1 mod Q5` (strictly for fraud-slashing tests).
    pub cheat_cell: Option<(usize, usize)>,
}

struct WorkerState {
    program_id: Address,
    model_id: u64,
    worker_kp: Keypair,
    worker_sk: SigningKey,
    weights: Ptq1MatrixWorker,
    weight_root: [u8; 32],
    security: SecurityTier,
    fee_per_prompt: u64,
    rpc_url: Option<String>,
    cheat_cell: Option<(usize, usize)>,
    stream: Option<StreamReinsPireServer>,
    sessions: Mutex<BTreeMap<String, Vec<KskUpload>>>,
    channels: Mutex<BTreeMap<[u8; 32], WorkerChannel>>,
}

pub struct WorkerHttpServer {
    addr: SocketAddr,
    stop: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
    state: Arc<WorkerState>,
}

impl WorkerHttpServer {
    pub fn start(bind_addr: &str, cfg: WorkerServerConfig) -> Result<Self, NodeError> {
        let weight_root = cfg.weights.weight_root()?;
        let seed: [u8; 32] = cfg.worker_keypair.to_bytes()[..32].try_into().unwrap();
        let worker_sk = SigningKey::from_bytes(&seed);
        let stream_params = cfg
            .stream_params_override
            .unwrap_or_else(|| cfg.security.stream_profile().params());
        let stream = StreamReinsPireServer::setup(
            &stream_params,
            &STREAM_CRS,
            0,
            &cfg.weights,
            cfg.weights.m_rows.max(1) as usize,
        )
        .ok();
        let state = Arc::new(WorkerState {
            program_id: cfg.program_id,
            model_id: cfg.model_id,
            worker_kp: cfg.worker_keypair,
            worker_sk,
            weights: cfg.weights,
            weight_root,
            security: cfg.security,
            fee_per_prompt: cfg.fee_per_prompt,
            rpc_url: cfg.rpc_url,
            cheat_cell: cfg.cheat_cell,
            stream,
            sessions: Mutex::new(BTreeMap::new()),
            channels: Mutex::new(BTreeMap::new()),
        });
        let listener = TcpListener::bind(bind_addr)?;
        listener.set_nonblocking(true)?;
        let addr = listener.local_addr()?;
        let stop = Arc::new(AtomicBool::new(false));
        let stop_flag = Arc::clone(&stop);
        let st = Arc::clone(&state);

        let handle = thread::spawn(move || {
            let slots = &crate::connections::HTTP_REQUESTS;
            while !stop_flag.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut stream, peer)) => {
                        let Some(permit) = slots.acquire(peer.ip(), &stream) else {
                            continue;
                        };
                        let state = Arc::clone(&st);
                        thread::spawn(move || {
                            let _permit = permit;
                            let _ = stream.set_nonblocking(false);
                            if let Ok(Some((method, path, body))) = read_http_request(&mut stream) {
                                let (status, resp) = handle_worker_req(&state, &method, &path, &body);
                                let _ = write_http_json(&mut stream, status, &resp);
                            }
                        });
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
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

    pub fn latest_cosigned(&self, channel: &[u8; 32]) -> Option<CoSigned> {
        self.state
            .channels
            .lock()
            .unwrap()
            .get(channel)
            .and_then(|c| c.latest().copied())
    }

    pub fn stream_server(&self) -> Option<&StreamReinsPireServer> {
        self.state.stream.as_ref()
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

fn err_json(msg: impl std::fmt::Display) -> Vec<u8> {
    serde_json::to_vec(&serde_json::json!({ "error": msg.to_string() }))
        .unwrap_or_else(|_| b"{}".to_vec())
}

fn handle_worker_req(state: &WorkerState, method: &str, path: &str, body: &[u8]) -> (&'static str, Vec<u8>) {
    match (method, path) {
        ("GET", "/health") | ("GET", "/info") => {
            let info = WorkerInfoResponse {
                status: "ok".into(),
                worker_pubkey: state.worker_kp.pubkey().to_string(),
                program_id: state.program_id.to_string(),
                model_id: state.model_id,
                dim_k: state.weights.k_cols,
                dim_n: state.weights.n_cols,
                weight_root_hex: hex_encode(&state.weight_root),
                security_tier: state.security.name().into(),
                fee_per_prompt: state.fee_per_prompt,
                stream_enabled: state.stream.is_some(),
            };
            ("200 OK", serde_json::to_vec(&info).unwrap())
        }
        ("GET", "/stream/params") => match &state.stream {
            Some(srv) => {
                let wire = StreamParamsWire::from_server(state.security, srv);
                ("200 OK", serde_json::to_vec(&wire).unwrap())
            }
            None => ("404 Not Found", err_json("StreamReinsPIRe not enabled on this worker")),
        },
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
            state
                .sessions
                .lock()
                .unwrap()
                .insert(req.session_id.clone(), uploads);
            (
                "200 OK",
                serde_json::to_vec(&serde_json::json!({
                    "ok": true,
                    "session_id": req.session_id,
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
            let b_i40 = match BASE64.decode(&req.b_i40_b64) {
                Ok(b) => b,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let (mut y_q5, z_wrap, b_star) = if let Some(ref sid) = req.session_id {
                let Some(ref srv) = state.stream else {
                    return ("400 Bad Request", err_json("StreamReinsPIRe disabled"));
                };
                let upload = match state.sessions.lock().unwrap().get(sid).cloned() {
                    Some(u) => u,
                    None => return ("404 Not Found", err_json("unknown session_id")),
                };
                match srv.respond_i40(&b_i40, req.m_rows as usize, &upload) {
                    Ok((y, z, bs)) => (y, z, Some(bs)),
                    Err(e) => return ("400 Bad Request", err_json(e)),
                }
            } else {
                match state.weights.eval_q5_with_wrap(&b_i40, req.m_rows as usize) {
                    Ok((y, z)) => (y, z, None),
                    Err(e) => return ("400 Bad Request", err_json(e)),
                }
            };
            if let Some((row, col)) = state.cheat_cell {
                let n = state.weights.n_cols as usize;
                let idx = row * n + col;
                if idx < y_q5.len() {
                    y_q5[idx] = (y_q5[idx] + 1) % (PTJ1_Q5 as u64);
                }
            }
            let fee = req.fee.max(state.fee_per_prompt);
            let mut chans = state.channels.lock().unwrap();
            let ch = chans.entry(channel).or_insert_with(|| {
                WorkerChannel::new(
                    channel,
                    user,
                    state.model_id,
                    req.deposit_cap,
                    state.worker_sk.clone(),
                )
            });
            let attested = match ch.attest(
                req.seq,
                &b_i40,
                y_q5,
                z_wrap,
                state.weights.n_cols as usize,
                fee,
            ) {
                Ok(a) => a,
                Err(e) => return ("409 Conflict", err_json(e)),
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
                b_star_b64: b_star.map(|bs| encode_u64_slice(&bs)),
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
            let Some(ref rpc_url) = state.rpc_url else {
                return ("400 Bad Request", err_json("worker has no Solana RPC configured"));
            };
            let channel = match hex_decode_fixed::<32>(&req.channel_hex) {
                Ok(c) => c,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let user = match hex_decode_fixed::<32>(&req.user_hex) {
                Ok(u) => u,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let owner = match hex_decode_fixed::<32>(&req.owner_hex) {
                Ok(o) => o,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let nonce = match hex_decode_fixed::<32>(&req.nonce_hex) {
                Ok(n) => n,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let latest = match state
                .channels
                .lock()
                .unwrap()
                .get(&channel)
                .and_then(|c| c.latest().copied())
            {
                Some(cs) => cs,
                None => return ("404 Not Found", err_json("no co-signed state for channel")),
            };
            let mut rpc = match RpcChainClient::new(rpc_url) {
                Ok(r) => r,
                Err(e) => return ("500 Internal Server Error", err_json(e)),
            };
            match submit_worker_checkpoint_or_close(
                &mut rpc,
                &state.program_id,
                &state.worker_kp,
                state.model_id,
                &Address::new_from_array(user),
                &Address::new_from_array(owner),
                nonce,
                &latest,
                req.close,
            ) {
                Ok(rep) => ("200 OK", serde_json::to_vec(&rep).unwrap()),
                Err(e) => ("500 Internal Server Error", err_json(e)),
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
        let min_close_slot = nonce_open_slot(&nonce).saturating_add(OPEN_WINDOW_SLOTS + 1);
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
// Real HTTP/TCP Bounty Watcher (`dreggference-node watcher`)
// -----------------------------------------------------------------------------------------------

pub struct WatcherServerConfig {
    pub program_id: Address,
    pub court_id: Address,
    pub model_id: u64,
    pub watcher_keypair: Keypair,
    pub watcher: ColumnWatcher,
    pub rpc_url: Option<String>,
    pub watcher_dregg_ata: Option<Address>,
    pub treasury_dregg_ata: Option<Address>,
}

struct WatcherState {
    program_id: Address,
    court_id: Address,
    model_id: u64,
    watcher_kp: Keypair,
    watcher: ColumnWatcher,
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
        let state = Arc::new(WatcherState {
            program_id: cfg.program_id,
            court_id: cfg.court_id,
            model_id: cfg.model_id,
            watcher_kp: cfg.watcher_keypair,
            watcher: cfg.watcher,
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
            let slots = &crate::connections::HTTP_REQUESTS;
            while !stop_flag.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut stream, peer)) => {
                        let Some(permit) = slots.acquire(peer.ip(), &stream) else {
                            continue;
                        };
                        let st = Arc::clone(&state);
                        thread::spawn(move || {
                            let _permit = permit;
                            let _ = stream.set_nonblocking(false);
                            if let Ok(Some((method, path, body))) = read_http_request(&mut stream) {
                                let (status, resp) = handle_watcher_req(&st, &method, &path, &body);
                                let _ = write_http_json(&mut stream, status, &resp);
                            }
                        });
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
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

fn handle_watcher_req(state: &WatcherState, method: &str, path: &str, body: &[u8]) -> (&'static str, Vec<u8>) {
    match (method, path) {
        ("GET", "/health") => (
            "200 OK",
            serde_json::to_vec(&serde_json::json!({
                "status": "ok",
                "watcher": state.watcher_kp.pubkey().to_string(),
                "model_id": state.model_id,
                "dim_k": state.watcher.dim_k(),
                "dim_n": state.watcher.dim_n(),
                "weight_root_hex": hex_encode(&state.watcher.weight_root()),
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
            let conv = match state.watcher.convict(&worker, &evidence) {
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
                        state.watcher.dim_k(),
                        state.watcher.dim_n(),
                        state.watcher.weight_root(),
                        &conv,
                        state.watcher_dregg_ata,
                        state.treasury_dregg_ata,
                    ) {
                        Ok(out) => return ("200 OK", serde_json::to_vec(&out).unwrap()),
                        Err(e) => return ("500 Internal Server Error", err_json(e)),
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
    for g in 0..groups {
        let off = (LOADER_BUFFER_HEADER + g * conv.column_record_len) as u32;
        let import_ix = ix_col_import_tile(court_id, &cache_kp.pubkey(), &col_buf.pubkey(), off);
        chain.send_and_confirm(
            &[ix_compute_unit_limit(400_000), import_ix],
            watcher_kp,
            &[watcher_kp],
        )?;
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
    let resolve_tx = chain.send_and_confirm(
        &[ix_compute_unit_limit(400_000), resolve_ix],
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
    let _ = chain.close_loader_buffer(watcher_kp, &col_buf.pubkey());
    let _ = chain.close_loader_buffer(watcher_kp, &res_buf.pubkey());
    let close_cache = ix_col_close(court_id, &cache_kp.pubkey(), &watcher_kp.pubkey(), None);
    let close_case = ix_col_close(
        court_id,
        &case_kp.pubkey(),
        &watcher_kp.pubkey(),
        Some(&record_pda),
    );
    let _ = chain.send_and_confirm(
        &[close_cache, close_case],
        watcher_kp,
        &[watcher_kp, &cache_kp, &case_kp],
    );

    Ok(WatcherEvidenceResponse {
        convicted: true,
        row: conv.row,
        col: conv.col,
        claimed: conv.claimed,
        actual: conv.actual,
        dispute_sig: Some(dispute_tx.signature),
        resolve_sig: Some(resolve_tx.signature),
        slash_sig: Some(slash_tx.signature),
        resolve_cu: Some(resolve_tx.compute_units),
        slash_cu: Some(slash_tx.compute_units),
    })
}

// -----------------------------------------------------------------------------------------------
// HTTP Clients (`HttpWorkerClient`, `HttpWatcherClient`)
// -----------------------------------------------------------------------------------------------

pub struct HttpWorkerClient {
    base_url: String,
    agent: ureq::Agent,
}

impl HttpWorkerClient {
    pub fn new(base_url: impl Into<String>) -> Self {
        let base_url = base_url.into().trim_end_matches('/').to_string();
        let agent = ureq::AgentBuilder::new()
            .timeout_connect(Duration::from_secs(10))
            .timeout_read(Duration::from_secs(120))
            .timeout_write(Duration::from_secs(60))
            .build();
        Self { base_url, agent }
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
        self.agent
            .get(&format!("{}/stream/params", self.base_url))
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
            .map_err(|e| NodeError::Http(e.to_string()))?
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
            .timeout_connect(Duration::from_secs(10))
            .timeout_read(Duration::from_secs(180))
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
            .map_err(|e| NodeError::Http(e.to_string()))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }
}
