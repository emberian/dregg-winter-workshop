// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Confidential text generation over `DRGCHN01` payment channels.
//!
//! * **Worker** (`chat-serve`): holds every quantized projection of `SmolLM2-135M-Instruct`
//!   (`30` layers of `QKV`, `O`, `GateUp`, `Down`: `120` matrices), committed under one
//!   `ModelManifest` root, and answers
//!   `StreamReinsPIRe` queries over persistent `DRGBIN01` with `b*` and a root over `Y`.
//! * **Client** (`chat-query`): holds the tokenizer, embeddings, norms, RoPE, the KV cache and a
//!   signed `DRGSKI01` sketch bundle; no projection weight. Every projection answer passes the
//!   direct relation against the client's private probes before a payment voucher is signed and
//!   before anything is decrypted. Decryption uses the local session secret, or the attested shard
//!   quorum ([`QuorumClient`]).
//!
//! The matrices are general `int8` integer matrices (`6`-bit weights), not `PTQ1_0` tiles, so a
//! rejected answer is unpaid and the worker-signed receipt commits it to `y_root`, but the
//! on-chain `PTJ1` column court (ternary tiles, `K` in `{5120, 6144, 10240, 17408}`) does not
//! judge them. `DRGSKI01` is the integer-matrix counterpart of `DRGSKT02`: it carries the same
//! manifest entries and direct sketches, plus the output column scales.

use std::collections::{BTreeMap, VecDeque};
use std::io::{BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::par::par_map;
use dark_pouw::stream_reinspire::{
    pack_bits, unpack_bits, KskUpload, PrestagedMask, SketchBundle, StreamError, StreamMaskPublic,
    DirectStreamSketch, StreamParams, StreamServerLayer, Q_STREAM, STREAM_Q_BITS,
};
use dark_pouw::xof::SeedSource;
use dreggference_wire::channel::{
    manifest_aux_tag, manifest_root, sha256, ManifestEntry, MAX_MANIFEST_MATRICES,
};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use rand_core::{OsRng, RngCore};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer as _;

use crate::binwire::{
    decode_ack_bin_req, encode_cosigned_bin, DrgBinFrame, QueryBinReq, QueryCompactBinResp,
    StageKskBin, DRGBIN_MAGIC, FLAG_COMPACT_BSTAR_ONLY, FLAG_MANIFEST_MATRIX, OP_ACK, OP_INFO,
    OP_ERROR, OP_QUERY_COMPACT, OP_SETTLE, OP_STAGE_KSK,
};
use crate::chain::RpcChainClient;
use crate::channel::{CoSigned, StateSigner, UserChannel, WorkerChannel};
use crate::http_node::{
    submit_worker_checkpoint_or_close, HttpWorkerClient, SettleChannelRequest, STREAM_CRS,
};
use crate::inference::{stream_mask_digest, stream_query_from_bytes, SecurityTier, StreamReinsPireClient};
use crate::quorum_net::{QuorumClient, QuorumSession};
use crate::smollm::{
    argmax, chat_prompt, matrix_index, quantize_projections, Checkpoint, ClearBackend, ClientModel,
    Group, IntBackend, KvCache, LlamaConfig, LlmError, QuantLinear, QuantMatrix, client_tensor_names,
};
use crate::NodeError;

/// `DRGBIN01` opcode: present a passkey delegation bundle for the channel key.
pub const OP_DELEGATE: u8 = 16;

const BUNDLE_MAGIC: [u8; 8] = *b"DRGSKI01";
const BUNDLE_SIGN_DOMAIN: &[u8] = b"DRGSKI01/SIGN/v1";
const MATRIX_ROOT_DOMAIN: &[u8] = b"DRGINT/MATRIX/v1";
const CORE_DOMAIN: &[u8] = b"DRGSKI01/CORE/v1";

pub const CONFIG_FILE: &str = "config.json";
pub const TOKENIZER_FILE: &str = "tokenizer.json";
pub const CORE_FILE: &str = "client_core.safetensors";
pub const SKETCH_FILE: &str = "chat.sketch";
const MODEL_FILE: &str = "model.safetensors";

const MAX_LIVE_SESSIONS: usize = 8;
const MAX_CHAT_CONNS: usize = 32;

fn serialization(m: impl std::fmt::Display) -> NodeError {
    NodeError::Serialization(m.to_string())
}

fn llm(e: LlmError) -> NodeError {
    serialization(e)
}

fn stream_err(e: StreamError) -> NodeError {
    serialization(format!("StreamReinsPIRe: {e:?}"))
}

// ---------------------------------------------------------------------------------------------
// The model's integer matrices
// ---------------------------------------------------------------------------------------------

/// All projections as `dark_pouw::IntWeight`, with their output scales.
pub struct ChatMatrices {
    pub weights: Vec<IntWeight>,
    pub scales: Vec<Vec<f32>>,
    pub entries: Vec<ManifestEntry>,
    pub manifest_root: [u8; 32],
}

fn matrix_root(w: &IntWeight, scales: &[f32]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(MATRIX_ROOT_DOMAIN);
    h.update((w.k as u32).to_le_bytes());
    h.update((w.n as u32).to_le_bytes());
    let bytes: Vec<u8> = w.w.iter().map(|&v| v as u8).collect();
    h.update(&bytes);
    for s in scales {
        h.update(s.to_le_bytes());
    }
    h.finalize().into()
}

impl ChatMatrices {
    pub fn from_quantized(quantized: &[QuantMatrix]) -> Result<Self, NodeError> {
        if quantized.is_empty() || quantized.len() > MAX_MANIFEST_MATRICES as usize {
            return Err(serialization("a manifest holds 1..=512 matrices"));
        }
        let built = par_map(quantized.len(), |i| {
            let q = &quantized[i];
            let w = IntWeight::from_integers(q.inp, q.out, q.input_major())?;
            let entry = ManifestEntry {
                matrix_idx: i as u32,
                dim_k: q.inp as u32,
                dim_n: q.out as u32,
                matrix_ptq1_root: matrix_root(&w, &q.scale),
            };
            Some((w, entry))
        });
        let mut weights = Vec::with_capacity(built.len());
        let mut entries = Vec::with_capacity(built.len());
        for b in built {
            let (w, e) = b.ok_or_else(|| serialization("matrix shape"))?;
            weights.push(w);
            entries.push(e);
        }
        let manifest_root = manifest_root(sha256, &entries).ok_or_else(|| serialization("manifest root"))?;
        Ok(Self { weights, scales: quantized.iter().map(|q| q.scale.clone()).collect(), entries, manifest_root })
    }

    pub fn from_model_dir(dir: &Path) -> Result<(Self, LlamaConfig), NodeError> {
        let cfg = LlamaConfig::from_json(&std::fs::read_to_string(dir.join(CONFIG_FILE))?).map_err(llm)?;
        let ck = Checkpoint::open(&dir.join(MODEL_FILE)).map_err(llm)?;
        let quantized = quantize_projections(&ck, &cfg).map_err(llm)?;
        Ok((Self::from_quantized(&quantized)?, cfg))
    }

    fn setup_layers(&self, params: &StreamParams, max_rows: usize) -> Result<Vec<(StreamServerLayer, StreamMaskPublic)>, NodeError> {
        par_map(self.weights.len(), |i| {
            StreamServerLayer::setup(params, &STREAM_CRS, i as u64, &self.weights[i], max_rows)
        })
        .into_iter()
        .map(|r| r.map_err(stream_err))
        .collect()
    }
}

// ---------------------------------------------------------------------------------------------
// `DRGSKI01` client bundle
// ---------------------------------------------------------------------------------------------

pub struct ChatSketchEntry {
    pub entry: ManifestEntry,
    pub mask: StreamMaskPublic,
    pub sketch: SketchBundle,
}

pub struct ChatSketchBundle {
    pub model_id: u64,
    pub security: SecurityTier,
    pub max_rows: usize,
    pub manifest_root: [u8; 32],
    pub core_digest: [u8; 32],
    pub matrices: Vec<ChatSketchEntry>,
    pub scales: Vec<Vec<f32>>,
}

fn core_digest(dir: &Path) -> Result<[u8; 32], NodeError> {
    let mut h = Sha256::new();
    h.update(CORE_DOMAIN);
    for f in [CONFIG_FILE, TOKENIZER_FILE, CORE_FILE] {
        let bytes = std::fs::read(dir.join(f))?;
        h.update((bytes.len() as u64).to_le_bytes());
        h.update(&bytes);
    }
    Ok(h.finalize().into())
}

/// Build a client directory from a model directory: the tokenizer, config, the non-projection
/// tensors and a signed sketch bundle with fresh private probes. It reads the weights, so it runs
/// where they are trusted to be read; the client that uses the output never sees them.
pub fn export_client(
    model_dir: &Path,
    out_dir: &Path,
    model_id: u64,
    security: SecurityTier,
    max_rows: usize,
    signer: &SigningKey,
) -> Result<([u8; 32], u64), NodeError> {
    let (m, cfg) = ChatMatrices::from_model_dir(model_dir)?;
    std::fs::create_dir_all(out_dir)?;
    for f in [CONFIG_FILE, TOKENIZER_FILE] {
        std::fs::copy(model_dir.join(f), out_dir.join(f))?;
    }
    let ck = Checkpoint::open(&model_dir.join(MODEL_FILE)).map_err(llm)?;
    std::fs::write(out_dir.join(CORE_FILE), ck.subset(&client_tensor_names(cfg.layers)).map_err(llm)?)?;
    let params = security.stream_profile().params();
    let layers = m.setup_layers(&params, max_rows)?;
    let sketches = par_map(layers.len(), |i| {
        DirectStreamSketch::build(&layers[i].0.public, &m.weights[i], &SeedSource::OsEntropy)
            .map(|s| SketchBundle::new(layers[i].0.public, s).encode())
    });

    let mut body = Vec::new();
    body.extend_from_slice(&model_id.to_le_bytes());
    body.extend_from_slice(&security.bits().to_le_bytes());
    body.extend_from_slice(&(max_rows as u32).to_le_bytes());
    body.extend_from_slice(&(layers.len() as u32).to_le_bytes());
    body.extend_from_slice(&m.manifest_root);
    body.extend_from_slice(&core_digest(out_dir)?);
    for (i, ((_, mask), sketch)) in layers.iter().zip(sketches).enumerate() {
        let sketch = sketch.map_err(stream_err)?;
        body.extend_from_slice(&m.entries[i].encode());
        for s in &m.scales[i] {
            body.extend_from_slice(&s.to_le_bytes());
        }
        body.extend_from_slice(&(sketch.len() as u32).to_le_bytes());
        body.extend_from_slice(&sketch);
        let flat: Vec<u64> = mask.a1.iter().chain(&mask.a2).flatten().copied().collect();
        body.extend_from_slice(&pack_bits(&flat, STREAM_Q_BITS));
    }
    let signature = signer.sign(&bundle_digest(&body)).to_bytes();
    let mut f = std::fs::File::create(out_dir.join(SKETCH_FILE))?;
    f.write_all(&BUNDLE_MAGIC)?;
    f.write_all(&signature)?;
    f.write_all(&body)?;
    f.sync_all()?;
    Ok((m.manifest_root, 72 + body.len() as u64))
}

fn bundle_digest(body: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(BUNDLE_SIGN_DOMAIN);
    h.update(body);
    h.finalize().into()
}

fn take<'a>(src: &mut &'a [u8], n: usize) -> Result<&'a [u8], NodeError> {
    if src.len() < n {
        return Err(serialization("DRGSKI01: truncated"));
    }
    let (h, t) = src.split_at(n);
    *src = t;
    Ok(h)
}

fn take_u32(src: &mut &[u8]) -> Result<u32, NodeError> {
    Ok(u32::from_le_bytes(take(src, 4)?.try_into().expect("4")))
}

impl ChatSketchBundle {
    /// Load `dir/chat.sketch`, requiring the signature of `pinned_signer` and the exact client
    /// core files it names.
    pub fn load(dir: &Path, pinned_signer: &[u8; 32]) -> Result<Self, NodeError> {
        let raw = std::fs::read(dir.join(SKETCH_FILE))?;
        if raw.len() < 72 || raw[..8] != BUNDLE_MAGIC {
            return Err(serialization("DRGSKI01: bad magic"));
        }
        let mut b = &raw[72..];
        VerifyingKey::from_bytes(pinned_signer)
            .and_then(|k| k.verify_strict(&bundle_digest(b), &Signature::from_bytes(raw[8..72].try_into().expect("64"))))
            .map_err(|_| NodeError::InvalidSignature("DRGSKI01 not signed by the pinned key".into()))?;
        let model_id = u64::from_le_bytes(take(&mut b, 8)?.try_into().expect("8"));
        let security = SecurityTier::parse_bits(take_u32(&mut b)?)?;
        let max_rows = take_u32(&mut b)? as usize;
        let count = take_u32(&mut b)? as usize;
        let root: [u8; 32] = take(&mut b, 32)?.try_into().expect("32");
        let core: [u8; 32] = take(&mut b, 32)?.try_into().expect("32");
        if core != core_digest(dir)? {
            return Err(serialization("DRGSKI01: client core files differ from the signed ones"));
        }
        if count == 0 || count > MAX_MANIFEST_MATRICES as usize {
            return Err(serialization("DRGSKI01: matrix count"));
        }
        let mut matrices = Vec::with_capacity(count);
        let mut scales = Vec::with_capacity(count);
        for i in 0..count {
            let entry = ManifestEntry::decode(take(&mut b, ManifestEntry::LEN)?)
                .filter(|e| e.matrix_idx == i as u32 && e.dim_n <= 1 << 16)
                .ok_or_else(|| serialization("DRGSKI01: entry"))?;
            scales.push(
                take(&mut b, entry.dim_n as usize * 4)?
                    .chunks_exact(4)
                    .map(|c| f32::from_le_bytes(c.try_into().expect("4")))
                    .collect(),
            );
            let len = take_u32(&mut b)? as usize;
            let sketch = SketchBundle::decode(take(&mut b, len)?).map_err(|e| serialization(format!("DRGSKI01: sketch {e:?}")))?;
            let lp = &sketch.layer;
            if !lp.params.is_production()
                || lp.k != entry.dim_k as usize
                || lp.n_cols != entry.dim_n as usize
                || lp.layer != i as u64
                || lp.seed != STREAM_CRS
                || lp.max_rows != max_rows
            {
                return Err(serialization("DRGSKI01: layer record does not match its entry"));
            }
            let (blocks, n) = (lp.blocks(), lp.params.n);
            let flat = unpack_bits(take(&mut b, (2 * blocks * n * STREAM_Q_BITS as usize).div_ceil(8))?, STREAM_Q_BITS, 2 * blocks * n)
                .filter(|v| v.iter().all(|&x| x < Q_STREAM))
                .ok_or_else(|| serialization("DRGSKI01: mask"))?;
            let part = |from: usize| (0..blocks).map(|j| flat[(from + j) * n..(from + j + 1) * n].to_vec()).collect();
            let mask = StreamMaskPublic { a1: part(0), a2: part(blocks) };
            if stream_mask_digest(&lp.params, &lp.seed, lp.layer, &lp.w_digest, &mask) != lp.mask_digest {
                return Err(serialization("DRGSKI01: mask digest"));
            }
            matrices.push(ChatSketchEntry { entry, mask, sketch });
        }
        let entries: Vec<ManifestEntry> = matrices.iter().map(|m| m.entry).collect();
        if !b.is_empty() || manifest_root(sha256, &entries) != Some(root) {
            return Err(serialization("DRGSKI01: manifest root or trailing bytes"));
        }
        Ok(Self { model_id, security, max_rows, manifest_root: root, core_digest: core, matrices, scales })
    }
}

// ---------------------------------------------------------------------------------------------
// Delegated channel keys
// ---------------------------------------------------------------------------------------------

/// Decides whether a presented delegation bundle authorizes a channel key.
pub trait DelegationPolicy: Send + Sync {
    /// Returns the delegated channel public key, or why the bundle is refused.
    fn authorize(&self, bundle: &[u8]) -> Result<[u8; 32], String>;
    /// Whether this channel key is currently delegated.
    fn admits(&self, pk_chan: &[u8; 32]) -> bool;
}

// ---------------------------------------------------------------------------------------------
// Worker
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ChatInfo {
    pub worker_pubkey: String,
    pub model_id: u64,
    pub security_bits: u32,
    pub max_rows: usize,
    pub num_matrices: usize,
    pub manifest_root_hex: String,
    pub fee_per_projection: u64,
    pub delegation_required: bool,
}

pub struct ChatWorkerConfig {
    pub program_id: Address,
    pub model_dir: PathBuf,
    pub model_id: u64,
    pub worker_keypair: Keypair,
    pub security: SecurityTier,
    pub max_rows: usize,
    pub fee_per_projection: u64,
    pub rpc_url: Option<String>,
    /// Corrupt one `b*` coefficient of every answer for this matrix (fault injection).
    pub cheat_matrix: Option<usize>,
    /// When set, a query is served only for a channel key authorized through [`OP_DELEGATE`].
    pub delegation: Option<Box<dyn DelegationPolicy>>,
}

struct StagedChat {
    uploads: Vec<KskUpload>,
    ready: Mutex<BTreeMap<usize, Result<PrestagedMask, String>>>,
    cv: Condvar,
    consumed: AtomicUsize,
    evicted: AtomicBool,
}

type Job = (Arc<StagedChat>, usize);

/// Drop a session: its queued prestage jobs are skipped and a query waiting on it fails.
fn evict(sessions: &mut BTreeMap<String, Arc<StagedChat>>, id: &str) {
    if let Some(s) = sessions.remove(id) {
        s.evicted.store(true, Ordering::Relaxed);
        s.cv.notify_all();
    }
}

struct ChatState {
    cfg: ChatWorkerConfig,
    signing: SigningKey,
    matrices: ChatMatrices,
    layers: Vec<StreamServerLayer>,
    sessions: Mutex<BTreeMap<String, Arc<StagedChat>>>,
    order: Mutex<VecDeque<String>>,
    jobs: Mutex<VecDeque<Job>>,
    jobs_cv: Condvar,
    channels: Mutex<BTreeMap<[u8; 32], ([u8; 32], WorkerChannel)>>,
    stop: AtomicBool,
    queries: AtomicU64,
}

impl ChatState {
    /// Prestage `H' vec(ksk)` for queued (session, matrix) pairs ahead of the queries.
    fn prestage_loop(&self) {
        loop {
            let job = {
                let mut q = self.jobs.lock().unwrap();
                loop {
                    if self.stop.load(Ordering::Relaxed) {
                        return;
                    }
                    if let Some(j) = q.pop_front() {
                        break j;
                    }
                    q = self.jobs_cv.wait(q).unwrap();
                }
            };
            let (session, i) = job;
            if session.evicted.load(Ordering::Relaxed) {
                continue;
            }
            let res = self.layers[i]
                .prestage_mask(&self.matrices.weights[i], &session.uploads)
                .map_err(|e| format!("{e:?}"));
            session.ready.lock().unwrap().insert(i, res);
            session.cv.notify_all();
        }
    }

    fn stage(&self, payload: &[u8]) -> Result<Vec<u8>, String> {
        let staged = StageKskBin::decode(payload).map_err(|e| e.to_string())?;
        if staged.uploads.len() > self.cfg.max_rows {
            return Err(format!("a session holds at most {} rows", self.cfg.max_rows));
        }
        let session = Arc::new(StagedChat {
            uploads: staged.uploads,
            ready: Mutex::new(BTreeMap::new()),
            cv: Condvar::new(),
            consumed: AtomicUsize::new(0),
            evicted: AtomicBool::new(false),
        });
        {
            let mut sessions = self.sessions.lock().unwrap();
            let mut order = self.order.lock().unwrap();
            if sessions.contains_key(&staged.session_id) {
                return Err("session id already staged".into());
            }
            order.retain(|id| sessions.contains_key(id));
            while sessions.len() >= MAX_LIVE_SESSIONS {
                let Some(old) = order.pop_front() else { break };
                evict(&mut sessions, &old);
            }
            order.push_back(staged.session_id.clone());
            sessions.insert(staged.session_id.clone(), session.clone());
        }
        let mut q = self.jobs.lock().unwrap();
        q.extend((0..self.layers.len()).map(|i| (session.clone(), i)));
        self.jobs_cv.notify_all();
        Ok(staged.session_id.into_bytes())
    }

    fn query(&self, i: usize, payload: &[u8]) -> Result<Vec<u8>, String> {
        let req = QueryBinReq::decode(payload).map_err(|e| e.to_string())?;
        let layer = self.layers.get(i).ok_or("matrix_idx out of range")?;
        if self.cfg.delegation.as_ref().is_some_and(|d| !d.admits(&req.user)) {
            return Err("channel key has no accepted passkey delegation".into());
        }
        let sid = req.session_id.as_deref().ok_or("stream queries need a session")?;
        let session = self.sessions.lock().unwrap().get(sid).cloned().ok_or("unknown session")?;
        let lp = &layer.public;
        let query = stream_query_from_bytes(lp.layer, req.m_rows as usize, lp.k, &req.query)
            .ok_or("malformed stream query")?;
        if query.rows != session.uploads.len() {
            return Err("query rows differ from the session".into());
        }
        let pre = {
            let mut ready = session.ready.lock().unwrap();
            let started = Instant::now();
            loop {
                if let Some(p) = ready.remove(&i) {
                    break p?;
                }
                if session.evicted.load(Ordering::Relaxed) {
                    return Err("session was evicted by newer ones".into());
                }
                if started.elapsed() > Duration::from_secs(900) {
                    return Err("prestage timed out (a session answers each matrix once)".into());
                }
                ready = session.cv.wait_timeout(ready, Duration::from_millis(200)).unwrap().0;
            }
        };
        if session.consumed.fetch_add(1, Ordering::SeqCst) + 1 == self.layers.len() {
            self.sessions.lock().unwrap().remove(sid);
        }
        let (mut resp, _record) = layer
            .apply_prestaged_scan(&self.matrices.weights[i], &query, &pre)
            .ok_or("scan rejected the query")?;
        if self.cfg.cheat_matrix == Some(i) {
            resp.b_star[0] = (resp.b_star[0] + 1) % Q_STREAM;
        }
        let fee = req.fee.max(self.cfg.fee_per_projection);
        let mut channels = self.channels.lock().unwrap();
        let (user, ch) = channels.entry(req.channel).or_insert_with(|| {
            let ch = WorkerChannel::new(req.channel, req.user, self.cfg.model_id, req.deposit_cap, self.signing.clone());
            (req.user, ch)
        });
        if *user != req.user {
            return Err("channel belongs to another user key".into());
        }
        let attested = ch
            .attest_stream(req.seq, &req.query, &resp, fee, manifest_aux_tag(sha256, i as u32))
            .map_err(|e| e.to_string())?;
        self.queries.fetch_add(1, Ordering::Relaxed);
        Ok(QueryCompactBinResp::encode(&attested, &resp))
    }

    fn ack(&self, payload: &[u8]) -> Result<Vec<u8>, String> {
        let (channel, ack) = decode_ack_bin_req(payload).map_err(|e| e.to_string())?;
        let mut channels = self.channels.lock().unwrap();
        let (_, ch) = channels.get_mut(&channel).ok_or("unknown channel")?;
        ch.countersign(&ack).map(|cs| encode_cosigned_bin(&cs)).map_err(|e| e.to_string())
    }

    fn settle(&self, payload: &[u8]) -> Result<Vec<u8>, String> {
        let req: SettleChannelRequest = serde_json::from_slice(payload).map_err(|e| e.to_string())?;
        let url = self.cfg.rpc_url.as_deref().ok_or("worker has no Solana RPC configured")?;
        let hex = crate::channel::hex_decode_fixed::<32>;
        let channel = hex(&req.channel_hex)?;
        let latest = self
            .channels
            .lock()
            .unwrap()
            .get(&channel)
            .and_then(|(_, c)| c.latest().copied())
            .ok_or("no co-signed state for channel")?;
        let mut rpc = RpcChainClient::new(url).map_err(|e| e.to_string())?;
        let rep = submit_worker_checkpoint_or_close(
            &mut rpc,
            &self.cfg.program_id,
            &self.cfg.worker_keypair,
            self.cfg.model_id,
            &Address::new_from_array(hex(&req.user_hex)?),
            &Address::new_from_array(hex(&req.owner_hex)?),
            hex(&req.nonce_hex)?,
            &latest,
            req.close,
        )
        .map_err(|e| e.to_string())?;
        serde_json::to_vec(&rep).map_err(|e| e.to_string())
    }

    fn info(&self) -> ChatInfo {
        ChatInfo {
            worker_pubkey: self.cfg.worker_keypair.pubkey().to_string(),
            model_id: self.cfg.model_id,
            security_bits: self.cfg.security.bits(),
            max_rows: self.cfg.max_rows,
            num_matrices: self.layers.len(),
            manifest_root_hex: crate::channel::hex_encode(&self.matrices.manifest_root),
            fee_per_projection: self.cfg.fee_per_projection,
            delegation_required: self.cfg.delegation.is_some(),
        }
    }

    fn handle(&self, f: DrgBinFrame) -> DrgBinFrame {
        let i = usize::from(f.matrix_idx);
        let (flags, out) = match f.op {
            OP_INFO => (0, serde_json::to_vec(&self.info()).map_err(|e| e.to_string())),
            OP_STAGE_KSK => (0, self.stage(&f.payload)),
            OP_QUERY_COMPACT => (FLAG_COMPACT_BSTAR_ONLY | FLAG_MANIFEST_MATRIX, self.query(i, &f.payload)),
            OP_ACK => (0, self.ack(&f.payload)),
            OP_SETTLE => (0, self.settle(&f.payload)),
            OP_DELEGATE => (0, self.delegate(&f.payload)),
            other => (0, Err(format!("unknown DRGBIN01 opcode {other}"))),
        };
        match out {
            Ok(payload) => DrgBinFrame::response(f.stream_id, f.op, flags, f.matrix_idx, payload),
            Err(e) => DrgBinFrame::error(f.stream_id, e),
        }
    }

    fn delegate(&self, bundle: &[u8]) -> Result<Vec<u8>, String> {
        let policy = self.cfg.delegation.as_ref().ok_or("worker takes no delegation bundles")?;
        Ok(policy.authorize(bundle)?.to_vec())
    }

    fn serve(&self, mut stream: TcpStream) -> std::io::Result<()> {
        stream.set_nonblocking(false)?;
        stream.set_nodelay(true)?;
        stream.set_read_timeout(Some(Duration::from_secs(900)))?;
        stream.set_write_timeout(Some(Duration::from_secs(120)))?;
        let mut magic = [0u8; 8];
        stream.read_exact(&mut magic)?;
        if magic != DRGBIN_MAGIC {
            return Ok(());
        }
        let mut writer = stream.try_clone()?;
        let mut reader = BufReader::new(stream);
        // Sessions live as long as the connection that staged them.
        let mut staged = Vec::new();
        let mut converse = || -> std::io::Result<()> {
            while let Some(frame) = DrgBinFrame::read_from(&mut reader)? {
                let op = frame.op;
                let reply = self.handle(frame);
                if op == OP_STAGE_KSK && reply.op != OP_ERROR {
                    staged.push(String::from_utf8_lossy(&reply.payload).into_owned());
                }
                reply.write_to(&mut writer)?;
            }
            Ok(())
        };
        let result = converse();
        let mut sessions = self.sessions.lock().unwrap();
        for id in &staged {
            evict(&mut sessions, id);
        }
        result
    }
}

pub struct ChatWorkerServer {
    addr: SocketAddr,
    state: Arc<ChatState>,
    threads: Vec<JoinHandle<()>>,
}

impl ChatWorkerServer {
    pub fn start(bind: &str, cfg: ChatWorkerConfig) -> Result<Self, NodeError> {
        let (matrices, _) = ChatMatrices::from_model_dir(&cfg.model_dir)?;
        let params = cfg.security.stream_profile().params();
        let layers: Vec<StreamServerLayer> = matrices.setup_layers(&params, cfg.max_rows)?.into_iter().map(|(l, _)| l).collect();
        let seed: [u8; 32] = cfg.worker_keypair.to_bytes()[..32].try_into().expect("32");
        let listener = TcpListener::bind(bind)?;
        listener.set_nonblocking(true)?;
        let addr = listener.local_addr()?;
        let state = Arc::new(ChatState {
            signing: SigningKey::from_bytes(&seed),
            cfg,
            matrices,
            layers,
            sessions: Mutex::new(BTreeMap::new()),
            order: Mutex::new(VecDeque::new()),
            jobs: Mutex::new(VecDeque::new()),
            jobs_cv: Condvar::new(),
            channels: Mutex::new(BTreeMap::new()),
            stop: AtomicBool::new(false),
            queries: AtomicU64::new(0),
        });
        let workers = thread::available_parallelism().map_or(4, |n| n.get());
        let mut threads: Vec<JoinHandle<()>> = (0..workers)
            .map(|_| {
                let st = state.clone();
                thread::spawn(move || st.prestage_loop())
            })
            .collect();
        let st = state.clone();
        let active = Arc::new(AtomicUsize::new(0));
        threads.push(thread::spawn(move || {
            while !st.stop.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((stream, peer)) => {
                        if active.fetch_add(1, Ordering::SeqCst) >= MAX_CHAT_CONNS {
                            active.fetch_sub(1, Ordering::SeqCst);
                            continue;
                        }
                        let (st, active) = (st.clone(), active.clone());
                        thread::spawn(move || {
                            if let Err(e) = st.serve(stream) {
                                eprintln!("chat worker: connection {peer}: {e}");
                            }
                            active.fetch_sub(1, Ordering::SeqCst);
                        });
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => thread::sleep(Duration::from_millis(2)),
                    Err(_) => break,
                }
            }
        }));
        Ok(Self { addr, state, threads })
    }

    pub fn local_addr(&self) -> SocketAddr {
        self.addr
    }

    pub fn manifest_root(&self) -> [u8; 32] {
        self.state.matrices.manifest_root
    }

    pub fn queries_served(&self) -> u64 {
        self.state.queries.load(Ordering::Relaxed)
    }
}

impl Drop for ChatWorkerServer {
    fn drop(&mut self) {
        {
            let _q = self.state.jobs.lock().unwrap();
            self.state.stop.store(true, Ordering::Relaxed);
            self.state.jobs_cv.notify_all();
        }
        for t in self.threads.drain(..) {
            let _ = t.join();
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Client
// ---------------------------------------------------------------------------------------------

enum RowKey {
    Local(StreamReinsPireClient),
    Quorum(QuorumSession),
}

impl RowKey {
    fn rows(&self) -> usize {
        match self {
            Self::Local(c) => c.upload_bytes() / c.params().upload_bytes_per_row(),
            Self::Quorum(q) => q.rows(),
        }
    }
    fn upload(&self) -> &[KskUpload] {
        match self {
            Self::Local(c) => c.upload(),
            Self::Quorum(q) => q.upload(),
        }
    }
}

struct Staged {
    id: String,
    key: RowKey,
}

/// What a chat run cost and proved.
#[derive(Clone, Debug, Default)]
pub struct ChatStats {
    pub projections: u64,
    pub sessions: u64,
    pub cum_fee: u64,
    pub vouchers: u64,
    pub local_sk_reads: u64,
    pub quorum_unmask_rounds: u64,
    pub uplink_bytes: u64,
    pub downlink_bytes: u64,
}

/// The remote integer backend: one channel-paid, pre-decrypt-verified query per projection.
struct RemoteBackend<'a> {
    worker: &'a HttpWorkerClient,
    bundle: &'a ChatSketchBundle,
    channel: [u8; 32],
    deposit_cap: u64,
    fee: u64,
    user_ch: UserChannel<Box<dyn StateSigner>>,
    user_pk: [u8; 32],
    worker_pk: [u8; 32],
    quorum: Option<&'a mut QuorumClient>,
    current: Option<Staged>,
    last: Option<CoSigned>,
    stats: ChatStats,
}

impl RemoteBackend<'_> {
    /// Draw a session of `rows` secrets and upload its keys, so the worker can prestage.
    fn stage(&mut self, rows: usize) -> Result<Staged, NodeError> {
        let params = self.bundle.security.stream_profile().params();
        let key = match &mut self.quorum {
            Some(q) => RowKey::Quorum(q.new_session(&params, &STREAM_CRS, rows).map_err(serialization)?),
            None => RowKey::Local(StreamReinsPireClient::new(&params, &STREAM_CRS, rows)?),
        };
        let mut id = [0u8; 16];
        OsRng.fill_bytes(&mut id);
        let id = crate::channel::hex_encode(&id);
        self.worker.stage_ksk_bin(0, &id, key.upload())?;
        self.stats.sessions += 1;
        Ok(Staged { id, key })
    }

    fn retire(&mut self) -> Result<(), NodeError> {
        match self.current.take() {
            Some(Staged { key: RowKey::Quorum(s), .. }) => {
                if let Some(q) = &mut self.quorum {
                    q.close_session(s).map_err(serialization)?;
                }
            }
            Some(Staged { key: RowKey::Local(c), .. }) => self.stats.local_sk_reads += c.sk_reads(),
            None => {}
        }
        Ok(())
    }

    fn query(&mut self, i: usize, x: &[i8]) -> Result<Vec<i64>, NodeError> {
        let m = self.bundle.matrices.get(i).ok_or_else(|| serialization("no such matrix"))?;
        let lp = m.sketch.layer;
        let staged = self.current.as_ref().ok_or_else(|| serialization("no staged session"))?;
        let rows = staged.key.rows();
        if x.len() != rows * lp.k {
            return Err(serialization("activation rows differ from the staged session"));
        }
        let (wire, pending) = match &staged.key {
            RowKey::Local(c) => {
                let (wire, _, pending) = c.encrypt(&lp, x)?;
                (wire, pending)
            }
            RowKey::Quorum(s) => {
                let (q, pending) = s.encrypt(&lp, x).map_err(serialization)?;
                (crate::inference::stream_query_bytes(&q), pending)
            }
        };
        let seq = self.user_ch.next_seq();
        let (attested, resp, _) = self.worker.query_compact_bin(
            i as u16,
            &QueryBinReq {
                channel: self.channel,
                user: self.user_pk,
                deposit_cap: self.deposit_cap,
                seq,
                fee: self.fee,
                m_rows: rows as u32,
                session_id: Some(staged.id.clone()),
                query: wire.clone(),
            },
        )?;
        if attested.aux_tag != manifest_aux_tag(sha256, i as u32) {
            return Err(serialization("receipt names another matrix"));
        }
        // Pre-decrypt check, then (only then) the payment signature.
        let ack = self
            .user_ch
            .accept_stream(&pending, &wire, &lp, &m.mask, &m.sketch.sketch, staged.key.upload(), &attested, &resp)
            .map_err(|e| {
                let reads = self.stats.local_sk_reads
                    + match &staged.key {
                        RowKey::Local(c) => c.sk_reads(),
                        RowKey::Quorum(s) => s.local_sk_reads(),
                    };
                let rounds = self.quorum.as_ref().map_or(0, |q| q.unmask_rounds);
                NodeError::Dispute(format!(
                    "REJECTED pre-decrypt at matrix {i} seq {seq}: {e} (vouchers_signed={} sk_reads_total={reads} quorum_unmask_rounds={rounds})",
                    self.stats.vouchers
                ))
            })?;
        self.stats.vouchers += 1;
        let clear = match &staged.key {
            RowKey::Local(c) => c.verify_and_decrypt(pending, &lp, &resp, &m.mask, &m.sketch.sketch)?,
            RowKey::Quorum(s) => self
                .quorum
                .as_mut()
                .ok_or_else(|| serialization("quorum gone"))?
                .verify_and_decrypt(s, pending, &lp, &resp, &m.mask, &m.sketch.sketch)
                .map_err(serialization)?,
        };
        let cosigned = self.worker.ack_bin(&self.channel, &ack)?;
        if cosigned.state != ack.state {
            return Err(serialization("worker countersigned another state"));
        }
        VerifyingKey::from_bytes(&self.worker_pk)
            .and_then(|k| k.verify_strict(&cosigned.state.message(&self.channel), &Signature::from_bytes(&cosigned.worker_signature)))
            .map_err(|_| NodeError::InvalidSignature("worker countersignature".into()))?;
        self.last = Some(cosigned);
        self.stats.projections += 1;
        self.stats.cum_fee = cosigned.state.cum_fee;
        Ok(clear)
    }
}

impl IntBackend for RemoteBackend<'_> {
    fn project(&mut self, layer: usize, which: Group, x: &[i8]) -> Result<Vec<i64>, LlmError> {
        self.query(matrix_index(layer, which), x).map_err(|e| LlmError::Backend(e.to_string()))
    }
}

/// Generation settings.
pub struct ChatRequest<'a> {
    pub prompt: &'a str,
    pub max_new: usize,
}

#[derive(Debug)]
pub struct ChatOutcome {
    pub prompt_tokens: usize,
    pub token_ids: Vec<u32>,
    pub text: String,
}

/// The channel the client pays through.
pub struct ChatChannel {
    pub channel: [u8; 32],
    pub deposit_cap: u64,
    pub max_fee: u64,
    pub signer: Box<dyn StateSigner>,
    /// A passkey delegation bundle to present before the first query.
    pub delegation: Option<Vec<u8>>,
}

/// Greedy generation. `run(chunk_rows, tokens)` performs one causal pass.
fn drive<L: crate::smollm::Linear, S>(
    model: &ClientModel,
    request: &ChatRequest<'_>,
    max_rows: usize,
    lin: &mut L,
    ctx: &mut S,
    mut before_pass: impl FnMut(&mut L, &mut S, usize, bool) -> Result<(), NodeError>,
    mut on_text: impl FnMut(&str),
) -> Result<ChatOutcome, NodeError> {
    let prompt = model.tok.encode(&chat_prompt(request.prompt));
    let stop = model.stop_tokens();
    let mut cache = KvCache::new(&model.core.cfg);
    let mut logits = None;
    let chunks: Vec<&[u32]> = prompt.chunks(max_rows).collect();
    for (c, chunk) in chunks.iter().enumerate() {
        let last = c + 1 == chunks.len();
        before_pass(lin, ctx, chunk.len(), false)?;
        let mut rows = model.core.causal_step_batch(lin, &mut cache, chunk, last).map_err(llm)?;
        logits = rows.pop();
    }
    let mut out = Vec::new();
    let mut printed = 0;
    while out.len() < request.max_new {
        let id = argmax(&logits.take().ok_or_else(|| serialization("no logits"))?);
        if stop.contains(&id) {
            break;
        }
        out.push(id);
        let text = model.tok.decode(&out);
        // Hold back an incomplete UTF-8 sequence until its last byte arrives.
        let complete = text.trim_end_matches('\u{fffd}');
        if complete.len() > printed {
            on_text(&complete[printed..]);
            printed = complete.len();
        }
        if out.len() == request.max_new {
            break;
        }
        before_pass(lin, ctx, 1, out.len() + 1 < request.max_new)?;
        logits = model.core.causal_step_batch(lin, &mut cache, &[id], true).map_err(llm)?.pop();
    }
    Ok(ChatOutcome { prompt_tokens: prompt.len(), text: model.tok.decode(&out), token_ids: out })
}

/// Generate against a remote `chat-serve` worker. `client_dir` is an [`export_client`] output.
pub fn confidential_chat(
    worker_url: &str,
    client_dir: &Path,
    pinned_signer: &[u8; 32],
    channel: ChatChannel,
    quorum: Option<&mut QuorumClient>,
    request: &ChatRequest<'_>,
    on_text: impl FnMut(&str),
) -> Result<(ChatOutcome, ChatStats, Option<CoSigned>), NodeError> {
    let bundle = ChatSketchBundle::load(client_dir, pinned_signer)?;
    let model = ClientModel::load(client_dir, CORE_FILE).map_err(llm)?;
    // The first query of a session waits for its prestage, which is minutes on a busy worker.
    let worker = HttpWorkerClient::new(worker_url).with_bin_read_timeout(Duration::from_secs(900));
    let info: ChatInfo = serde_json::from_slice(&worker.call_bin(OP_INFO, &[])?).map_err(serialization)?;
    if info.manifest_root_hex != crate::channel::hex_encode(&bundle.manifest_root)
        || info.model_id != bundle.model_id
        || info.max_rows != bundle.max_rows
        || info.security_bits != bundle.security.bits()
        || bundle.matrices.len() != model.core.cfg.layers * Group::ALL.len()
    {
        return Err(serialization("worker does not serve the model this sketch bundle commits to"));
    }
    if info.fee_per_projection > channel.max_fee {
        return Err(serialization("worker fee exceeds --max-fee"));
    }
    let worker_pk: Address = info.worker_pubkey.parse().map_err(serialization)?;
    let user_pk = channel.signer.public_key();
    if let Some(d) = &channel.delegation {
        if worker.call_bin(OP_DELEGATE, d)? != user_pk {
            return Err(serialization("worker accepted a delegation for another key"));
        }
    }
    let backend = RemoteBackend {
        worker: &worker,
        bundle: &bundle,
        channel: channel.channel,
        deposit_cap: channel.deposit_cap,
        fee: info.fee_per_projection,
        user_ch: UserChannel::new(channel.channel, worker_pk.to_bytes(), info.model_id, channel.max_fee, channel.signer),
        user_pk,
        worker_pk: worker_pk.to_bytes(),
        quorum,
        current: None,
        last: None,
        stats: ChatStats::default(),
    };
    let mut lin = QuantLinear { scales: &bundle.scales, backend };
    // The next one-row session is staged while the current pass runs, so the worker prestages ahead.
    let mut ahead: Option<Staged> = None;
    let outcome = drive(
        &model,
        request,
        bundle.max_rows,
        &mut lin,
        &mut ahead,
        |lin, ahead, rows, more| {
            lin.backend.retire()?;
            let next = match ahead.take() {
                Some(s) if s.key.rows() == rows => s,
                _ => lin.backend.stage(rows)?,
            };
            lin.backend.current = Some(next);
            if more {
                *ahead = Some(lin.backend.stage(1)?);
            }
            Ok(())
        },
        on_text,
    )?;
    let mut backend = lin.backend;
    backend.retire()?;
    // A session staged ahead of a generation that then stopped was never used.
    if let Some(s) = ahead {
        backend.current = Some(s);
        backend.retire()?;
    }
    let mut stats = backend.stats.clone();
    stats.quorum_unmask_rounds = backend.quorum.as_ref().map_or(0, |q| q.unmask_rounds);
    stats.uplink_bytes = worker.bin_uplink_bytes();
    stats.downlink_bytes = worker.bin_downlink_bytes();
    Ok((outcome, stats, backend.last))
}

/// The same generation with the quantized projections computed in process.
pub fn reference_chat(model_dir: &Path, request: &ChatRequest<'_>, max_rows: usize) -> Result<ChatOutcome, NodeError> {
    let model = ClientModel::load(model_dir, MODEL_FILE).map_err(llm)?;
    let ck = Checkpoint::open(&model_dir.join(MODEL_FILE)).map_err(llm)?;
    let quantized = quantize_projections(&ck, &model.core.cfg).map_err(llm)?;
    let scales: Vec<Vec<f32>> = quantized.iter().map(|q| q.scale.clone()).collect();
    let mut lin = QuantLinear { scales: &scales, backend: ClearBackend { matrices: &quantized } };
    drive(&model, request, max_rows, &mut lin, &mut (), |_, _, _, _| Ok(()), |_| {})
}
