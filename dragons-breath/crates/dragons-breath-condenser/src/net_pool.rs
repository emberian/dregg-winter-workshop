//! Strip workers over TCP, reached directly or through onion relays.
//!
//! ## Direct ([`TcpStripPool`])
//! A `dragon_worker` process holds only its own coded strips, answers a query `q` with `q C_task` and signs every
//! answer. [`TcpStripPool`] connects to a fleet over [`dregg_id::transport`] (`DRGNET01`: X448 + ML-KEM-768 key
//! agreement, Ed448 authentication, ChaCha20-Poly1305 frames) and is a [`StripDevice`] and a [`FleetProvider`]:
//! - [`TcpStripPool::connect_directory`] takes workers from a bonded [`EpochDirectory`] and checks their role and
//!   the diversity of operators and hosting;
//! - [`TcpStripPool::connect_pinned`] and [`TcpStripPool::connect_pinned_operators`] take keys the caller already
//!   knows. No key is trusted on first use.
//!
//! A worker that is slow, dead, or refuses its strip is a missing answer; the strip code decodes without it.
//!
//! ## Through onion relays ([`OnionWorkerPool`])
//! On direct links an observer of the client sees which workers it talks to and how often. [`OnionWorkerPool`]
//! puts every query, with a single-use reply envelope, in a fixed-size cell through three relays
//! ([`LiveTcpConveyor`]), and fills every tick with cover cells. An answer carries about 7.6 KB of signatures, so
//! the pool refuses a cell class that cannot hold one.
//!
//! ### Who reads a droplet
//! Behind `R_3` a dispatcher opens the HORNET end-to-end layer and learns only the target task and
//! its SURB. The droplet itself (`weight_key`, `query_id`, query matrix) is sealed a second time
//! under a key of that task's router alone ([`ROUTER_SEAL_AAD`]), so router `t` opens exactly
//! the droplets addressed to task `t`. Clusters are disjoint and each receives at most one
//! droplet per projection, so no single router ever holds the `k + T` droplets that determine
//! `X`; only the dispatcher sees all cells, and it sees no droplet. In this crate the dispatcher
//! and every router run inside the client's own process (the data owner); the per-task keys are
//! what keep that true when a router is moved out of it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io::{self, BufRead, BufReader};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{sync_channel, Receiver, RecvTimeoutError, SyncSender};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use dragons_breath_core::column_fountain::{
    query_context, strip_digest, ColumnFountain, FraudStatementPqKey, PqAttestation,
    SignedFreivaldsCommitment, SignedResponse, MAX_DROPLET_FREIVALDS_STRIP_LEN,
};
use dragons_breath_core::field::{fadd, Mat, Xof};
use dragons_breath_core::grid::{FleetProvider, StripDevice};
use dregg_id::ed448::{
    Ed448SigningKey, Ed448VerifyingKey, PUBLIC_KEY_LEN, SIGNATURE_LEN,
};
use dregg_id::node::{
    EpochDirectory, ExecutionDomain, NodeDescriptor, OperatorId, ROLE_DROPLET_STRIP,
};
use dregg_id::transport::{
    accept_server, connect_directory as drgnet_connect_directory,
    connect_pinned as drgnet_connect_pinned, AuthenticatedChannel, ClientAuth, ClientVerifyPolicy,
    PROTOCOL_MAGIC,
};
use dregg_id::x448::X448Secret;
use dregg_onion::conveyor::{
    pack_e2e_cover_cell, pack_e2e_data_cell, seal_reply_cell, unpack_e2e_cell, unpack_reply_cell,
    CellClass, CohortSize, ConveyorFaults, EpochLockedPacer, LiveTcpConveyor, TcpConveyorClient,
};
use dregg_onion::hornet::{
    decapsulate_worker_session_key, encapsulate_worker_session_key, generate_worker_keypair,
    ClientCircuit, ForwardPacket, RelayNode, SurbEnvelope, SurbState, SURB_ENVELOPE_LEN,
};

use chacha20poly1305::aead::{Aead, KeyInit, Payload};
use chacha20poly1305::{XChaCha20Poly1305, XNonce};

use crate::wire::{map_id_error, BufferedTcpStream, Channel, Sealer};

/// Wire protocol magic (`DRGNET01`: hybrid PQ `X448 + ML-KEM-768 + Ed448 + ChaCha20Poly1305`).
pub const MAGIC: &[u8; 8] = &PROTOCOL_MAGIC;
/// Maximum wire frame payload size (`16 MiB`), bounding per-frame memory allocation.
pub const MAX_FRAME: usize = 16 * 1024 * 1024;
/// Handshake timeout on worker connections to prevent slow-loris stalls.
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(5);

/// Strips a client uploads at the same time.
const LOAD_FANOUT: usize = 16;

// Encrypted `DRGNET01` application frame tags
const WORKER_READY: u8 = 1;
const LOAD: u8 = 2;
const LOADED: u8 = 3;
const QUERY: u8 = 4;
const ANSWER: u8 = 5;
const ERROR: u8 = 6;

// Inner onion droplet cell kinds
const ONION_QUERY: u8 = 1;
const ONION_ANSWER: u8 = 2;

/// Domain separation (and AAD prefix) of the per-task router layer inside an onion query cell.
pub const ROUTER_SEAL_AAD: &[u8; 8] = b"DRGROUT1";
const ROUTER_NONCE_LEN: usize = 24;
const ROUTER_TAG_LEN: usize = 16;
/// HORNET worker ids of the per-task routers are `ROUTER_ID_BASE + task`.
const ROUTER_ID_BASE: u32 = 0x4452_0000;

/// Alias for [`TcpStripPool`].
pub type WorkerPool = TcpStripPool;
/// Alias for [`OnionWorkerPool`].
pub type OnionDropletPool = OnionWorkerPool;
/// Alias for [`OnionWorkerPool`].
pub type OnionDropletTransport = OnionWorkerPool;

fn bad(msg: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg.to_string())
}

fn os_random_32() -> io::Result<[u8; 32]> {
    let mut b = [0u8; 32];
    getrandom::getrandom(&mut b).map_err(|e| io::Error::new(io::ErrorKind::Other, e.to_string()))?;
    Ok(b)
}

/// Encode an Ed448 [`Ed448VerifyingKey`] as 114 lowercase hexadecimal characters (`57 B`).
pub fn encode_verifying_key_hex(vk: &Ed448VerifyingKey) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(PUBLIC_KEY_LEN * 2);
    for &b in vk.as_bytes() {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Decode a 114-hex-character Ed448 [`Ed448VerifyingKey`], rejecting non-canonical and small-order keys.
pub fn decode_verifying_key_hex(hex_str: &str) -> Result<Ed448VerifyingKey, String> {
    let s = hex_str.trim();
    let want = PUBLIC_KEY_LEN * 2;
    if s.len() != want {
        return Err(format!("verifying key hex must be {want} chars, got {}", s.len()));
    }
    let mut bytes = [0u8; PUBLIC_KEY_LEN];
    let raw = s.as_bytes();
    let nibble = |c: u8| -> Result<u8, String> {
        match c {
            b'0'..=b'9' => Ok(c - b'0'),
            b'a'..=b'f' => Ok(c - b'a' + 10),
            b'A'..=b'F' => Ok(c - b'A' + 10),
            _ => Err(format!("invalid hex byte 0x{c:02x}")),
        }
    };
    for i in 0..PUBLIC_KEY_LEN {
        bytes[i] = (nibble(raw[2 * i])? << 4) | nibble(raw[2 * i + 1])?;
    }
    Ed448VerifyingKey::from_bytes(bytes).map_err(|e| format!("invalid Ed448 verifying key: {e}"))
}

/// Parse a CLI pinned worker endpoint specification `"HOST:PORT@<114-hex-ed448-verifying-key>"`.
pub fn parse_pinned_endpoint(spec: &str) -> Result<(String, Ed448VerifyingKey), String> {
    let (addr, pk_hex) = spec
        .rsplit_once('@')
        .ok_or_else(|| format!("expected pinned worker spec HOST:PORT@<114-hex-vk>, got {spec:?}"))?;
    if addr.is_empty() {
        return Err("empty worker address before '@'".into());
    }
    let vk = decode_verifying_key_hex(pk_hex)?;
    Ok((addr.to_string(), vk))
}

/// Cursor over a payload.
struct Rd<'a>(&'a [u8]);

impl<'a> Rd<'a> {
    fn take(&mut self, n: usize) -> io::Result<&'a [u8]> {
        if self.0.len() < n {
            return Err(bad("short payload"));
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Ok(a)
    }
    fn u8(&mut self) -> io::Result<u8> {
        Ok(self.take(1)?[0])
    }
    fn u32(&mut self) -> io::Result<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn u64(&mut self) -> io::Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn arr<const N: usize>(&mut self) -> io::Result<[u8; N]> {
        Ok(self.take(N)?.try_into().unwrap())
    }
    /// `rows u32, cols u32, values`, rejecting entries outside the field.
    fn mat(&mut self) -> io::Result<Mat> {
        let (r, c) = (self.u32()? as usize, self.u32()? as usize);
        let n = r.checked_mul(c).ok_or_else(|| bad("shape overflow"))?;
        let raw = self.take(n.checked_mul(4).ok_or_else(|| bad("shape overflow"))?)?;
        let d: Vec<u32> = raw
            .chunks_exact(4)
            .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
            .collect();
        if d.iter().any(|&v| v >= dragons_breath_core::field::P) {
            return Err(bad("value outside the field"));
        }
        Ok(Mat::from_vec(r, c, d))
    }
}

fn put_mat(out: &mut Vec<u8>, m: &Mat) {
    out.extend_from_slice(&(m.r as u32).to_le_bytes());
    out.extend_from_slice(&(m.c as u32).to_le_bytes());
    for v in &m.d {
        out.extend_from_slice(&v.to_le_bytes());
    }
}

/// Per-worker monotonic nonce source (`24 B` OS CSPRNG boot salt `|| 8 B` atomic sequence counter),
/// shared across all connections of a worker process so no two responses can ever share a `session_id`.
#[derive(Clone)]
struct WorkerNonceSource {
    boot_salt: [u8; 24],
    seq: Arc<AtomicU64>,
}

impl WorkerNonceSource {
    fn new() -> io::Result<Self> {
        let raw = os_random_32()?;
        let mut boot_salt = [0u8; 24];
        boot_salt.copy_from_slice(&raw[..24]);
        Ok(Self {
            boot_salt,
            seq: Arc::new(AtomicU64::new(0)),
        })
    }

    fn next_nonce(&self) -> [u8; 32] {
        let n = self.seq.fetch_add(1, Ordering::Relaxed);
        let mut out = [0u8; 32];
        out[..24].copy_from_slice(&self.boot_salt);
        out[24..].copy_from_slice(&n.to_le_bytes());
        out
    }
}

fn encode_answer(a: &SignedResponse) -> Vec<u8> {
    let mut out = Vec::with_capacity(a.bytes());
    out.extend_from_slice(&a.task.to_le_bytes());
    out.extend_from_slice(&a.context);
    out.extend_from_slice(&a.strip_digest);
    out.extend_from_slice(&a.rows.to_le_bytes());
    out.extend_from_slice(&a.cols.to_le_bytes());
    for v in &a.values {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out.extend_from_slice(&a.signature);
    out.extend_from_slice(&a.pq.pk);
    out.extend_from_slice(&a.pq.signature);
    out.extend_from_slice(a.signer_pk.as_bytes());
    out.extend_from_slice(&a.epoch.to_le_bytes());
    out.extend_from_slice(&a.session_id);
    out.extend_from_slice(&a.pq_root);
    out.extend_from_slice(&a.worker_nonce);
    match &a.freivalds {
        None => out.push(0u8),
        Some(fc) => {
            out.push(1u8);
            out.extend_from_slice(&fc.session_id);
            out.extend_from_slice(&fc.spark_hint_eval.to_le_bytes());
            out.extend_from_slice(&fc.signature);
            out.extend_from_slice(&fc.pq.pk);
            out.extend_from_slice(&fc.pq.signature);
        }
    }
    out
}

fn decode_answer(payload: &[u8]) -> io::Result<SignedResponse> {
    let mut r = Rd(payload);
    let task = r.u32()?;
    let context = r.arr::<32>()?;
    let strip_digest = r.arr::<32>()?;
    let (rows, cols) = (r.u32()?, r.u32()?);
    let n = (rows as usize)
        .checked_mul(cols as usize)
        .ok_or_else(|| bad("shape overflow"))?;
    let raw = r.take(n.checked_mul(4).ok_or_else(|| bad("shape overflow"))?)?;
    let values: Vec<u32> = raw
        .chunks_exact(4)
        .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
        .collect();
    let signature = r.arr::<SIGNATURE_LEN>()?;
    let pq = PqAttestation::read(r.take(PqAttestation::LEN)?)
        .ok_or_else(|| bad("truncated response ML-DSA-44 attestation"))?;
    let pk_raw = r.arr::<PUBLIC_KEY_LEN>()?;
    let signer_pk = Ed448VerifyingKey::from_bytes(pk_raw)
        .map_err(|_| bad("invalid Ed448 signer public key in answer"))?;
    let epoch = r.u64()?;
    let session_id = r.arr::<32>()?;
    let pq_root = r.arr::<32>()?;
    let worker_nonce = r.arr::<32>()?;
    let freivalds = match r.u8()? {
        0 => None,
        1 => {
            let f_sid = r.arr::<32>()?;
            let spark_hint_eval = r.u32()?;
            let f_sig = r.arr::<SIGNATURE_LEN>()?;
            let f_pq = PqAttestation::read(r.take(PqAttestation::LEN)?)
                .ok_or_else(|| bad("truncated Freivalds ML-DSA-44 attestation"))?;
            Some(SignedFreivaldsCommitment {
                session_id: f_sid,
                spark_hint_eval,
                signature: f_sig,
                pq: f_pq,
            })
        }
        _ => return Err(bad("invalid freivalds commitment tag in answer")),
    };
    Ok(SignedResponse {
        task,
        context,
        strip_digest,
        rows,
        cols,
        values,
        signature,
        pq,
        signer_pk,
        epoch,
        session_id,
        pq_root,
        worker_nonce,
        freivalds,
    })
}

// ---------------------------------------------------------------------------------------------
// Worker (`DRGNET01` Server + Ed448 `DRGSLSH1` Answer Signing)
// ---------------------------------------------------------------------------------------------

/// What one strip worker process is, its authenticated `dregg-id` `NodeDescriptor`, and how it
/// misbehaves (for adversarial tests).
pub struct WorkerConfig {
    pub task: u32,
    pub key: Ed448SigningKey,
    pq_key: FraudStatementPqKey,
    pub descriptor: NodeDescriptor,
    /// Probability of staying silent on a query.
    pub drop_prob: f64,
    /// Probability of signing a corrupted answer matrix.
    pub corrupt_prob: f64,
    /// Probability of signing a corrupted `DROPLET_FREIVALDS` `spark_hint_eval` (for adversarial tests).
    pub corrupt_freivalds_prob: f64,
    /// Sleep before every answer.
    pub delay: Duration,
    /// Store and per-query caps checked before any LOAD is stored or any QUERY is multiplied.
    pub limits: WorkerLimits,
    /// Clients allowed to LOAD strips under [`serve_with_directory`]. Under
    /// [`serve_with_pinned_client`] the pinned client is the operator and may always LOAD.
    pub load_operators: BTreeSet<OperatorId>,
}

/// Resource caps one strip worker enforces. A LOAD that would exceed the store, or a QUERY whose
/// answer would cost more than `max_query_macs`, is refused with an `ERROR` frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkerLimits {
    /// Total bytes of all held strips (4 bytes per element).
    pub max_store_bytes: usize,
    /// Distinct strip keys held at once.
    pub max_strips: usize,
    /// Rows of one query matrix.
    pub max_query_rows: usize,
    /// Multiply-adds of one answer: `query.r * strip.r * strip.c`.
    pub max_query_macs: u64,
    /// Connections served at once, handshakes included. A further one is closed on accept.
    pub max_connections: usize,
}

impl Default for WorkerLimits {
    fn default() -> Self {
        WorkerLimits {
            max_store_bytes: 1 << 30,
            max_strips: 4096,
            max_query_rows: 4096,
            max_query_macs: 1 << 32,
            max_connections: 256,
        }
    }
}

impl Clone for WorkerConfig {
    fn clone(&self) -> Self {
        Self {
            task: self.task,
            key: Ed448SigningKey::from_seed(*self.key.as_seed()),
            pq_key: FraudStatementPqKey::from_ed448(&self.key),
            descriptor: self.descriptor,
            drop_prob: self.drop_prob,
            corrupt_prob: self.corrupt_prob,
            corrupt_freivalds_prob: self.corrupt_freivalds_prob,
            delay: self.delay,
            limits: self.limits,
            load_operators: self.load_operators.clone(),
        }
    }
}

impl fmt::Debug for WorkerConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkerConfig")
            .field("task", &self.task)
            .field("operator_id", &self.descriptor.operator_id)
            .field("drop_prob", &self.drop_prob)
            .field("corrupt_prob", &self.corrupt_prob)
            .field("corrupt_freivalds_prob", &self.corrupt_freivalds_prob)
            .field("delay", &self.delay)
            .finish()
    }
}

impl WorkerConfig {
    /// Build a canonical `ROLE_DROPLET_STRIP` [`NodeDescriptor`] for `(task, key)` with `epoch = 0`,
    /// `pq_root = [0u8; 32]`, and a task-unique bare-metal ASN & operator tag.
    pub fn default_descriptor(task: u32, key: &Ed448SigningKey) -> NodeDescriptor {
        let x448_pk = X448Secret::generate().public_key();
        let mut operator_tag = [0u8; 16];
        operator_tag[..4].copy_from_slice(&task.to_le_bytes());
        NodeDescriptor::sign_descriptor(
            key,
            x448_pk,
            [0u8; 32],
            [0u8; 32],
            ExecutionDomain::BareMetal {
                asn: 64512u32.wrapping_add(task),
                operator_tag,
            },
            ROLE_DROPLET_STRIP,
            0,
        )
    }

    /// Construct an honest worker config with a freshly signed default `ROLE_DROPLET_STRIP` descriptor.
    pub fn new(task: u32, key: Ed448SigningKey) -> Self {
        let descriptor = Self::default_descriptor(task, &key);
        let pq_key = FraudStatementPqKey::from_ed448(&key);
        Self {
            task,
            key,
            pq_key,
            descriptor,
            drop_prob: 0.0,
            corrupt_prob: 0.0,
            corrupt_freivalds_prob: 0.0,
            delay: Duration::ZERO,
            limits: WorkerLimits::default(),
            load_operators: BTreeSet::new(),
        }
    }

    /// Construct a worker config bound to an explicit pre-signed [`NodeDescriptor`] (e.g., for an
    /// [`EpochDirectory`] cohort with custom `epoch`, `pq_root`, ASN, or TEE enclave metadata).
    pub fn with_descriptor(
        task: u32,
        key: Ed448SigningKey,
        descriptor: NodeDescriptor,
    ) -> Self {
        let pq_key = FraudStatementPqKey::from_ed448(&key);
        Self {
            task,
            key,
            pq_key,
            descriptor,
            drop_prob: 0.0,
            corrupt_prob: 0.0,
            corrupt_freivalds_prob: 0.0,
            delay: Duration::ZERO,
            limits: WorkerLimits::default(),
            load_operators: BTreeSet::new(),
        }
    }
}

/// Strips held by one worker process and their total size, bounded by [`WorkerLimits`].
#[derive(Default)]
struct StripStore {
    map: BTreeMap<u64, (Arc<Mat>, [u8; 32])>,
    bytes: usize,
}

type Strips = Arc<Mutex<StripStore>>;

#[derive(Clone)]
enum ServerClientPolicy {
    /// No client authentication; anyone may LOAD. Only for in-process tests and local benches.
    UnauthenticatedDev,
    PinnedClient {
        operator_id: OperatorId,
        ed448_pk: Option<Ed448VerifyingKey>,
    },
    Directory(Arc<EpochDirectory>),
}

fn serve_conn(
    s: TcpStream,
    cfg: WorkerConfig,
    strips: Strips,
    nonces: WorkerNonceSource,
    conn_id: u64,
    policy: ServerClientPolicy,
) -> io::Result<()> {
    s.set_nodelay(true)?;
    s.set_read_timeout(Some(HANDSHAKE_TIMEOUT))?;
    s.set_write_timeout(Some(HANDSHAKE_TIMEOUT))?;

    let client_policy = match &policy {
        ServerClientPolicy::UnauthenticatedDev => ClientVerifyPolicy::ServerAuthOnly,
        ServerClientPolicy::PinnedClient {
            operator_id,
            ed448_pk,
        } => ClientVerifyPolicy::PinnedClient {
            operator_id: *operator_id,
            ed448_pk: *ed448_pk,
        },
        ServerClientPolicy::Directory(dir) => ClientVerifyPolicy::Directory(dir.as_ref()),
    };

    let mut chan: AuthenticatedChannel<TcpStream> =
        accept_server(s, &cfg.key, &cfg.descriptor, client_policy).map_err(map_id_error)?;
    chan.set_max_frame_bytes(MAX_FRAME);
    let may_load = match &policy {
        ServerClientPolicy::UnauthenticatedDev => true,
        // The handshake already pinned the client to the operator's key.
        ServerClientPolicy::PinnedClient { .. } => chan.peer_descriptor().is_some(),
        ServerClientPolicy::Directory(_) => chan
            .peer_descriptor()
            .is_some_and(|d| cfg.load_operators.contains(&d.operator_id)),
    };
    let limits = cfg.limits;
    chan.stream_mut().set_read_timeout(None)?;
    chan.stream_mut().set_write_timeout(None)?;

    // Announce worker task slot inside the encrypted `DRGNET01` channel.
    chan.send_frame(WORKER_READY, &cfg.task.to_le_bytes())
        .map_err(map_id_error)?;

    let mut rng = Xof::new(&[
        b"dragon-worker/faults",
        cfg.key.as_seed(),
        &conn_id.to_le_bytes(),
    ]);
    loop {
        let (kind, payload) = chan.recv_frame().map_err(map_id_error)?;
        let mut r = Rd(&payload);
        match kind {
            LOAD => {
                let key = r.u64()?;
                let refuse = |c: &mut AuthenticatedChannel<TcpStream>, msg: &str| {
                    let mut err = [0u8; 32].to_vec();
                    err[..8].copy_from_slice(&key.to_le_bytes());
                    err.extend_from_slice(msg.as_bytes());
                    c.send_frame(ERROR, &err).map_err(map_id_error)
                };
                if !may_load {
                    refuse(&mut chan, "LOAD requires an authorized operator")?;
                    continue;
                }
                let strip = r.mat()?;
                if strip.d.is_empty() {
                    refuse(&mut chan, "empty strip")?;
                    continue;
                }
                let digest = strip_digest(&strip);
                let strip_bytes = strip.d.len().saturating_mul(4);
                let mut store = strips.lock().unwrap();
                let outcome = match store.map.get(&key) {
                    Some((_, existing)) if *existing == digest => Ok(()),
                    // Immutable write-once key binding: refuse overwriting an existing strip key.
                    Some(_) => Err("strip key already bound to a different digest"),
                    None if store.map.len() >= limits.max_strips
                        || store.bytes.saturating_add(strip_bytes) > limits.max_store_bytes =>
                    {
                        Err("strip store full")
                    }
                    None => {
                        store.bytes += strip_bytes;
                        store.map.insert(key, (Arc::new(strip), digest));
                        Ok(())
                    }
                };
                drop(store);
                match outcome {
                    Ok(()) => chan.send_frame(LOADED, &key.to_le_bytes()).map_err(map_id_error)?,
                    Err(msg) => refuse(&mut chan, msg)?,
                }
            }
            QUERY => {
                let key = r.u64()?;
                let query_id = r.u64()?;
                let q = r.mat()?;
                // Worker-derived context over the exact `q` we will multiply (never client-chosen).
                let context = query_context(query_id, &q);
                let entry = strips.lock().unwrap().map.get(&key).cloned();
                let reply_err = |c: &mut AuthenticatedChannel<TcpStream>, msg: &str| {
                    let mut p = context.to_vec();
                    p.extend_from_slice(msg.as_bytes());
                    c.send_frame(ERROR, &p).map_err(map_id_error)
                };
                let Some((strip, digest)) = entry else {
                    reply_err(&mut chan, "unknown strip key")?;
                    continue;
                };
                if q.c != strip.r {
                    reply_err(&mut chan, "query width does not match the strip")?;
                    continue;
                }
                let macs = (q.r as u64)
                    .saturating_mul(strip.r as u64)
                    .saturating_mul(strip.c as u64);
                if q.r > limits.max_query_rows || macs > limits.max_query_macs {
                    reply_err(&mut chan, "query exceeds worker limits")?;
                    continue;
                }
                if rng.unit_f64() < cfg.drop_prob {
                    continue;
                }
                if !cfg.delay.is_zero() {
                    std::thread::sleep(cfg.delay);
                }
                let mut answer = ColumnFountain::respond(&strip, &q);
                if rng.unit_f64() < cfg.corrupt_prob {
                    for v in answer.d.iter_mut() {
                        *v = fadd(*v, rng.m31_nonzero());
                    }
                }
                let worker_nonce = nonces.next_nonce();
                let freivalds_override = if cfg.corrupt_freivalds_prob > 0.0
                    && answer.d.len() <= MAX_DROPLET_FREIVALDS_STRIP_LEN
                    && rng.unit_f64() < cfg.corrupt_freivalds_prob
                {
                    let honest = SignedFreivaldsCommitment::sign_strip(
                        cfg.task,
                        context,
                        digest,
                        worker_nonce,
                        &answer.d,
                        cfg.descriptor.epoch,
                        cfg.descriptor.pq_root,
                        None,
                        &cfg.pq_key,
                        &cfg.key,
                    );
                    honest.map(|h| fadd(h.spark_hint_eval, rng.m31_nonzero()))
                } else {
                    None
                };
                let signed = SignedResponse::sign_for_epoch_with_freivalds_override(
                    cfg.task,
                    context,
                    digest,
                    &answer,
                    cfg.descriptor.epoch,
                    worker_nonce,
                    cfg.descriptor.pq_root,
                    freivalds_override,
                    &cfg.pq_key,
                    &cfg.key,
                );
                chan.send_frame(ANSWER, &encode_answer(&signed))
                    .map_err(map_id_error)?;
            }
            _ => return Err(bad("unexpected frame kind")),
        }
    }
}

fn serve_inner(
    listener: TcpListener,
    cfg: WorkerConfig,
    policy: ServerClientPolicy,
) -> io::Result<()> {
    let strips: Strips = Arc::new(Mutex::new(StripStore::default()));
    let nonces = WorkerNonceSource::new()?;
    let live = Arc::new(());
    for (conn_id, conn) in listener.incoming().enumerate() {
        let s = match conn {
            Ok(s) => s,
            // Out of descriptors, or a connection that died in the backlog: keep serving.
            Err(_) => {
                std::thread::sleep(Duration::from_millis(20));
                continue;
            }
        };
        // Every connection thread holds one clone of `live`, dropped however the thread ends.
        if Arc::strong_count(&live) > cfg.limits.max_connections {
            continue;
        }
        let (cfg, strips, nonces, policy, slot) =
            (cfg.clone(), strips.clone(), nonces.clone(), policy.clone(), live.clone());
        std::thread::spawn(move || {
            let _slot = slot;
            let _ = serve_conn(s, cfg, strips, nonces, conn_id as u64, policy);
        });
    }
    Ok(())
}

/// Accept `DRGNET01` connections forever with NO client authentication: any peer may LOAD
/// (first writer wins a strip key) and QUERY. For in-process tests and local benches only; a
/// deployed worker uses [`serve_with_pinned_client`] or [`serve_with_directory`].
pub fn serve_unauthenticated_dev(listener: TcpListener, cfg: WorkerConfig) -> io::Result<()> {
    serve_inner(listener, cfg, ServerClientPolicy::UnauthenticatedDev)
}

/// Accept mutually authenticated `DRGNET01` connections requiring every client to be registered
/// and bonded in `directory` (`ClientVerifyPolicy::Directory`). Any bonded client may QUERY; only
/// clients in [`WorkerConfig::load_operators`] may LOAD.
pub fn serve_with_directory(
    listener: TcpListener,
    cfg: WorkerConfig,
    directory: Arc<EpochDirectory>,
) -> io::Result<()> {
    serve_inner(listener, cfg, ServerClientPolicy::Directory(directory))
}

/// Accept mutually authenticated `DRGNET01` connections requiring a specific pinned client
/// (`ClientVerifyPolicy::PinnedClient`): the operator, who alone may LOAD and QUERY.
pub fn serve_with_pinned_client(
    listener: TcpListener,
    cfg: WorkerConfig,
    operator_id: OperatorId,
    ed448_pk: Option<Ed448VerifyingKey>,
) -> io::Result<()> {
    serve_inner(
        listener,
        cfg,
        ServerClientPolicy::PinnedClient {
            operator_id,
            ed448_pk,
        },
    )
}

// ---------------------------------------------------------------------------------------------
// Client Pool (`DRGNET01` Hybrid PQ `X448 + ML-KEM-768 + Ed448` + `EpochDirectory`)
// ---------------------------------------------------------------------------------------------

/// Optional mutual-authentication credentials presented by a client in `DRGNET01`.
pub struct ClientIdentity {
    key: Ed448SigningKey,
    pub descriptor: NodeDescriptor,
}

impl ClientIdentity {
    pub fn new(key: Ed448SigningKey, descriptor: NodeDescriptor) -> Self {
        Self { key, descriptor }
    }

    /// An operator identity with no network role, `pq_root = [0; 32]`, as pinned by
    /// `dragon_worker --operator-pk` ([`serve_with_pinned_client`]).
    pub fn operator(key: Ed448SigningKey) -> Self {
        let descriptor = NodeDescriptor::sign_descriptor(
            &key,
            X448Secret::generate().public_key(),
            [0u8; 32],
            [0u8; 32],
            ExecutionDomain::BareMetal { asn: 0, operator_tag: [0u8; 16] },
            0,
            0,
        );
        Self { key, descriptor }
    }

    /// The `OperatorId` a worker pins for this client.
    pub fn operator_id(&self) -> OperatorId {
        self.descriptor.operator_id
    }

    pub fn verifying_key(&self) -> Ed448VerifyingKey {
        self.key.verifying_key()
    }

    pub fn client_auth(&self) -> ClientAuth<'_> {
        ClientAuth {
            signing_key: &self.key,
            descriptor: &self.descriptor,
        }
    }
}

impl fmt::Debug for ClientIdentity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClientIdentity")
            .field("operator_id", &self.descriptor.operator_id)
            .finish()
    }
}

/// Cohort diversity constraints enforced by [`TcpStripPool::connect_directory`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CohortDiversity {
    pub min_nodes: usize,
    pub max_per_operator: usize,
    pub max_per_domain_bucket: usize,
}

impl CohortDiversity {
    /// Strict diversity: at least `min_nodes` distinct bonded operators, at most 1 per operator
    /// and at most 1 per ASN / TEE vendor bucket.
    pub const fn strict(min_nodes: usize) -> Self {
        Self {
            min_nodes,
            max_per_operator: 1,
            max_per_domain_bucket: 1,
        }
    }
}

#[derive(Clone, Debug)]
pub struct PoolOptions {
    /// Longest a droplet waits for answers.
    pub deadline: Duration,
    /// Once a droplet has `quorum` answers, how much longer to wait for the rest.
    pub grace: Duration,
    /// Longest to wait for strip-load acknowledgements.
    pub load_timeout: Duration,
    pub connect_timeout: Duration,
    /// Optional mutual-auth client credentials for `ClientVerifyPolicy::PinnedClient` / `Directory`.
    pub client_auth: Option<Arc<ClientIdentity>>,
}

impl Default for PoolOptions {
    fn default() -> Self {
        PoolOptions {
            deadline: Duration::from_secs(10),
            grace: Duration::from_millis(40),
            load_timeout: Duration::from_secs(60),
            connect_timeout: Duration::from_secs(5),
            client_auth: None,
        }
    }
}

enum Event {
    Frame { task: u32, kind: u8, payload: Vec<u8> },
    Closed { task: u32 },
}

struct Conn {
    writer: Mutex<Sealer>,
    ctl: TcpStream,
    alive: AtomicBool,
    key: Ed448VerifyingKey,
    descriptor: NodeDescriptor,
}

struct Inner {
    conns: Vec<Conn>,
    rx: Mutex<Receiver<Event>>,
    loaded: Mutex<BTreeSet<u64>>,
    faulty: Mutex<BTreeSet<u32>>,
    /// Workers that had not answered when the previous droplet was released. Once a quorum is in, the
    /// pool does not wait out the grace period for them again.
    suspects: Mutex<BTreeSet<u32>>,
    aead_auth_failures: Arc<AtomicU64>,
    opts: PoolOptions,
}

impl Drop for Inner {
    fn drop(&mut self) {
        for c in &self.conns {
            let _ = c.ctl.shutdown(Shutdown::Both);
        }
    }
}

/// Counters for one pool, summed over all droplets.
#[derive(Clone, Debug, Default)]
pub struct PoolStats {
    pub droplets: usize,
    pub answers: usize,
    /// Droplets that ended at the deadline rather than with all answers or a quorum plus grace.
    pub deadline_hits: usize,
}

/// A fleet of `dragon_worker` processes as one [`StripDevice`]. Every TCP link uses a `DRGNET01`
/// hybrid post-quantum (`X448 + ML-KEM-768 + Ed448`) handshake and directional `ChaCha20Poly1305`
/// frame AEAD. Cloning shares the connections; a clone made by [`FleetProvider::open`] addresses
/// one weight key.
#[derive(Clone)]
pub struct TcpStripPool {
    inner: Arc<Inner>,
    key: u64,
    stats: Arc<Mutex<PoolStats>>,
}

fn handshake_worker_channel(
    mut chan: AuthenticatedChannel<BufferedTcpStream>,
    deadline: Duration,
) -> io::Result<(u32, NodeDescriptor, Channel)> {
    let desc = *chan
        .peer_descriptor()
        .ok_or_else(|| io::Error::new(io::ErrorKind::PermissionDenied, "missing worker NodeDescriptor"))?;
    if (desc.roles_mask & ROLE_DROPLET_STRIP) != ROLE_DROPLET_STRIP {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            "worker NodeDescriptor missing ROLE_DROPLET_STRIP",
        ));
    }
    chan.set_max_frame_bytes(MAX_FRAME);
    let (tag, payload) = chan.recv_frame().map_err(map_id_error)?;
    if tag != WORKER_READY || payload.len() != 4 {
        return Err(bad("expected 4-byte WORKER_READY frame after DRGNET01 handshake"));
    }
    let task = u32::from_le_bytes(payload.try_into().unwrap());
    chan.stream_ref().set_read_timeout(None)?;
    chan.stream_ref().set_write_timeout(Some(deadline))?;
    let duplex = Channel::from_authenticated(chan)?;
    Ok((task, desc, duplex))
}

impl TcpStripPool {
    /// Connect to every worker endpoint and enforce its pre-pinned Ed448
    /// [`Ed448VerifyingKey`] (with default `pq_root = [0u8; 32]`), establishing a `DRGNET01` hybrid
    /// PQ (`X448 + ML-KEM-768 + Ed448`) [`AuthenticatedChannel`] and verifying `ROLE_DROPLET_STRIP`.
    pub fn connect_pinned<A: ToSocketAddrs>(
        endpoints: &[(A, Ed448VerifyingKey)],
        opts: PoolOptions,
    ) -> io::Result<Self> {
        let specs: Vec<(&A, OperatorId, Option<Ed448VerifyingKey>)> = endpoints
            .iter()
            .map(|(addr, vk)| (addr, OperatorId::derive(vk, &[0u8; 32]), Some(*vk)))
            .collect();
        Self::connect_pinned_refs(&specs, opts)
    }

    /// Connect to worker endpoints pinned by full `(OperatorId, Option<Ed448VerifyingKey>)`
    /// (supporting arbitrary non-zero `pq_root`).
    pub fn connect_pinned_operators<A: ToSocketAddrs>(
        endpoints: &[(A, OperatorId, Option<Ed448VerifyingKey>)],
        opts: PoolOptions,
    ) -> io::Result<Self> {
        let specs: Vec<(&A, OperatorId, Option<Ed448VerifyingKey>)> = endpoints
            .iter()
            .map(|(addr, op, vk)| (addr, *op, *vk))
            .collect();
        Self::connect_pinned_refs(&specs, opts)
    }

    fn connect_pinned_refs<A: ToSocketAddrs>(
        endpoints: &[(&A, OperatorId, Option<Ed448VerifyingKey>)],
        opts: PoolOptions,
    ) -> io::Result<Self> {
        let cli_auth = opts.client_auth.as_deref().map(ClientIdentity::client_auth);
        let mut found: BTreeMap<u32, (NodeDescriptor, Channel)> = BTreeMap::new();
        for &(ep, op_id, vk) in endpoints {
            let addr = ep
                .to_socket_addrs()?
                .next()
                .ok_or_else(|| bad("endpoint resolves to nothing"))?;
            let s = TcpStream::connect_timeout(&addr, opts.connect_timeout)?;
            s.set_nodelay(true)?;
            s.set_read_timeout(Some(opts.connect_timeout))?;
            s.set_write_timeout(Some(opts.connect_timeout))?;
            let wrapped = BufferedTcpStream::new(s)?;
            let chan = drgnet_connect_pinned(wrapped, op_id, vk, cli_auth).map_err(map_id_error)?;
            let (task, desc, duplex) = handshake_worker_channel(chan, opts.deadline)?;
            if found.insert(task, (desc, duplex)).is_some() {
                return Err(bad("two endpoints claim the same task"));
            }
        }
        Self::finish_connect(found, opts)
    }

    /// Connect to every worker endpoint over `DRGNET01`
    /// (`dregg_id::transport::connect_directory`), verifying every worker is registered & bonded
    /// in `directory`, advertises `ROLE_DROPLET_STRIP`, and that the connected cohort satisfies
    /// `diversity` (distinct operators + ASN / TEE-vendor bucket limits).
    pub fn connect_directory<A: ToSocketAddrs>(
        endpoints: &[(A, Option<OperatorId>)],
        directory: &EpochDirectory,
        diversity: CohortDiversity,
        opts: PoolOptions,
    ) -> io::Result<Self> {
        let cli_auth = opts.client_auth.as_deref().map(ClientIdentity::client_auth);
        let mut found: BTreeMap<u32, (NodeDescriptor, Channel)> = BTreeMap::new();
        let mut selected_ops: Vec<OperatorId> = Vec::with_capacity(endpoints.len());
        for (ep, expected_op) in endpoints {
            let addr = ep
                .to_socket_addrs()?
                .next()
                .ok_or_else(|| bad("endpoint resolves to nothing"))?;
            let s = TcpStream::connect_timeout(&addr, opts.connect_timeout)?;
            s.set_nodelay(true)?;
            s.set_read_timeout(Some(opts.connect_timeout))?;
            s.set_write_timeout(Some(opts.connect_timeout))?;
            let wrapped = BufferedTcpStream::new(s)?;
            let chan = drgnet_connect_directory(wrapped, directory, *expected_op, cli_auth)
                .map_err(map_id_error)?;
            let (task, desc, duplex) = handshake_worker_channel(chan, opts.deadline)?;
            selected_ops.push(desc.operator_id);
            if found.insert(task, (desc, duplex)).is_some() {
                return Err(bad("two endpoints claim the same task"));
            }
        }
        directory
            .verify_cohort_diversity(
                &selected_ops,
                ROLE_DROPLET_STRIP,
                diversity.min_nodes,
                diversity.max_per_operator,
                diversity.max_per_domain_bucket,
            )
            .map_err(map_id_error)?;
        Self::finish_connect(found, opts)
    }

    fn finish_connect(
        found: BTreeMap<u32, (NodeDescriptor, Channel)>,
        opts: PoolOptions,
    ) -> io::Result<Self> {
        if found.keys().copied().ne(0..found.len() as u32) {
            return Err(bad("endpoint tasks are not exactly 0..N"));
        }
        let event_cap = found.len().saturating_mul(4).clamp(64, 4096);
        let (tx, rx) = sync_channel::<Event>(event_cap);
        let aead_auth_failures = Arc::new(AtomicU64::new(0));
        let mut conns = Vec::with_capacity(found.len());
        for (task, (descriptor, channel)) in found {
            let ctl = channel.tx.try_clone_stream()?;
            let key = descriptor.ed448_pk;
            let mut opener = channel.rx;
            conns.push(Conn {
                writer: Mutex::new(channel.tx),
                ctl,
                alive: AtomicBool::new(true),
                key,
                descriptor,
            });
            let tx: SyncSender<Event> = tx.clone();
            let auth_ctr = aead_auth_failures.clone();
            std::thread::spawn(move || loop {
                match opener.recv_tagged() {
                    Ok((kind, payload)) => {
                        if tx.send(Event::Frame { task, kind, payload }).is_err() {
                            return;
                        }
                    }
                    Err(e) => {
                        if e.kind() == io::ErrorKind::InvalidData && e.to_string().contains("AEAD") {
                            auth_ctr.fetch_add(1, Ordering::Relaxed);
                        }
                        let _ = tx.send(Event::Closed { task });
                        return;
                    }
                }
            });
        }
        let inner = Inner {
            conns,
            rx: Mutex::new(rx),
            loaded: Mutex::new(BTreeSet::new()),
            faulty: Mutex::new(BTreeSet::new()),
            suspects: Mutex::new(BTreeSet::new()),
            aead_auth_failures,
            opts,
        };
        Ok(TcpStripPool {
            inner: Arc::new(inner),
            key: 0,
            stats: Arc::new(Mutex::new(PoolStats::default())),
        })
    }

    pub fn len(&self) -> usize {
        self.inner.conns.len()
    }

    pub fn is_empty(&self) -> bool {
        self.inner.conns.is_empty()
    }

    /// Authenticated [`NodeDescriptor`] for every connected worker task `0..N`.
    pub fn descriptors(&self) -> BTreeMap<u32, NodeDescriptor> {
        self.inner
            .conns
            .iter()
            .enumerate()
            .map(|(t, c)| (t as u32, c.descriptor))
            .collect()
    }

    /// Tasks whose authenticated `DRGNET01` connection is still open.
    pub fn alive(&self) -> BTreeSet<u32> {
        (0..self.len() as u32)
            .filter(|&t| self.inner.conns[t as usize].alive.load(Ordering::Relaxed))
            .collect()
    }

    /// Count of post-handshake `ChaCha20Poly1305` frame authentication failures observed on worker links.
    pub fn aead_auth_failures(&self) -> u64 {
        self.inner.aead_auth_failures.load(Ordering::Relaxed)
    }

    pub fn stats(&self) -> PoolStats {
        self.stats.lock().unwrap().clone()
    }

    /// Declare the tasks a test or benchmark made faulty, so the engine can tell honest blames from earned ones.
    pub fn set_known_faulty(&self, faulty: BTreeSet<u32>) {
        *self.inner.faulty.lock().unwrap() = faulty;
    }

    /// Tasks whose workers share an authenticated `OperatorId` (groups of two or more).
    pub fn operator_domains(&self) -> Vec<Vec<u32>> {
        let mut by_op: BTreeMap<OperatorId, Vec<u32>> = BTreeMap::new();
        for (t, c) in self.inner.conns.iter().enumerate() {
            by_op.entry(c.descriptor.operator_id).or_default().push(t as u32);
        }
        by_op.into_values().filter(|g| g.len() > 1).collect()
    }

    fn send(&self, task: u32, kind: u8, payload: &[u8]) -> bool {
        let c = &self.inner.conns[task as usize];
        if !c.alive.load(Ordering::Relaxed) {
            return false;
        }
        let ok = {
            let mut w = c.writer.lock().unwrap();
            w.send_tagged(kind, payload).is_ok()
        };
        if !ok {
            c.alive.store(false, Ordering::Relaxed);
            let _ = c.ctl.shutdown(Shutdown::Both);
        }
        ok
    }

    /// Hand every live worker its strip for weight `key` and wait for the acknowledgements. Strips go out
    /// [`LOAD_FANOUT`] at a time, so a worker that stops reading delays only its own thread.
    ///
    /// A worker that refuses its strip is a missing worker, like one that died: it answers later queries with an
    /// error, and the strip code decodes without it. The load fails when some worker refused and none accepted.
    fn load(&self, key: u64, strips: &[Mat]) -> Result<(), String> {
        if strips.len() != self.len() {
            return Err(format!("{} strips for {} workers", strips.len(), self.len()));
        }
        let suspects = self.inner.suspects.lock().unwrap().clone();
        let next = AtomicU64::new(0);
        let sent = Mutex::new(BTreeSet::new());
        std::thread::scope(|scope| {
            for _ in 0..LOAD_FANOUT.min(strips.len()) {
                scope.spawn(|| loop {
                    let task = next.fetch_add(1, Ordering::Relaxed) as usize;
                    let Some(strip) = strips.get(task) else { return };
                    let mut p = Vec::with_capacity(16 + 4 * strip.d.len());
                    p.extend_from_slice(&key.to_le_bytes());
                    put_mat(&mut p, strip);
                    if self.send(task as u32, LOAD, &p) {
                        sent.lock().unwrap().insert(task as u32);
                    }
                });
            }
        });
        let mut waiting: BTreeSet<u32> = sent.into_inner().unwrap();
        waiting.retain(|t| !suspects.contains(t));
        let mut accepted = 0usize;
        let mut refusal: Option<String> = None;
        let end = Instant::now() + self.inner.opts.load_timeout;
        let rx = self.inner.rx.lock().unwrap();
        while !waiting.is_empty() {
            let left = end.saturating_duration_since(Instant::now());
            match rx.recv_timeout(left) {
                Ok(Event::Frame { task, kind: LOADED, payload }) if payload == key.to_le_bytes() => {
                    accepted += waiting.remove(&task) as usize;
                }
                Ok(Event::Frame { task, kind: ERROR, payload })
                    if payload.len() >= 32 && payload[..8] == key.to_le_bytes() =>
                {
                    waiting.remove(&task);
                    let msg = String::from_utf8_lossy(&payload[32..]);
                    refusal.get_or_insert_with(|| format!("worker {task} refused LOAD for key {key}: {msg}"));
                }
                Ok(Event::Closed { task }) => {
                    self.inner.conns[task as usize].alive.store(false, Ordering::Relaxed);
                    waiting.remove(&task);
                }
                Ok(_) => {}
                Err(_) => break,
            }
        }
        match refusal {
            Some(msg) if accepted == 0 => Err(msg),
            _ => Ok(()),
        }
    }

    /// Dispatch a heterogeneous batch of `(task, weight_key, query_id, query)` requests concurrently
    /// over `DRGNET01` worker connections (used by [`OnionWorkerPool::over_tcp_pool`] behind `R_3`).
    fn query_requests(
        &self,
        reqs: &[(u32, u64, u64, Mat)],
        quorum: usize,
    ) -> BTreeMap<(u32, [u8; 32]), SignedResponse> {
        let mut pending: BTreeSet<(u32, [u8; 32])> = BTreeSet::new();
        let mut queried_tasks: Vec<u32> = Vec::with_capacity(reqs.len());
        for (task, wkey, query_id, query) in reqs {
            if (*task as usize) >= self.len() {
                continue;
            }
            let expected_ctx = query_context(*query_id, query);
            let mut payload = wkey.to_le_bytes().to_vec();
            payload.extend_from_slice(&query_id.to_le_bytes());
            put_mat(&mut payload, query);
            if self.send(*task, QUERY, &payload) {
                pending.insert((*task, expected_ctx));
                queried_tasks.push(*task);
            }
        }
        let opts = &self.inner.opts;
        let end = Instant::now() + opts.deadline;
        let mut quorum_at: Option<Instant> = None;
        let mut answers: BTreeMap<(u32, [u8; 32]), SignedResponse> = BTreeMap::new();
        let rx = self.inner.rx.lock().unwrap();
        let mut hit_deadline = false;
        let suspects = self.inner.suspects.lock().unwrap().clone();
        while !pending.is_empty() {
            if quorum_at.is_some() && pending.iter().all(|(t, _)| suspects.contains(t)) {
                break;
            }
            let now = Instant::now();
            let stop = match quorum_at {
                Some(t) => end.min(t + opts.grace),
                None => end,
            };
            if now >= stop {
                hit_deadline = quorum_at.is_none();
                break;
            }
            match rx.recv_timeout(stop - now) {
                Ok(Event::Frame { task, kind: ANSWER, payload }) => {
                    let Ok(a) = decode_answer(&payload) else { continue };
                    if a.task != task || !pending.remove(&(task, a.context)) {
                        continue;
                    }
                    answers.insert((task, a.context), a);
                    if quorum_at.is_none() && quorum > 0 && answers.len() >= quorum {
                        quorum_at = Some(Instant::now());
                    }
                }
                Ok(Event::Frame { task, kind: ERROR, payload }) => {
                    if let Some(ctx_slice) = payload.get(..32) {
                        let ctx: [u8; 32] = ctx_slice.try_into().unwrap();
                        pending.remove(&(task, ctx));
                    }
                }
                Ok(Event::Closed { task }) => {
                    self.inner.conns[task as usize].alive.store(false, Ordering::Relaxed);
                    pending.retain(|(t, _)| *t != task);
                }
                Ok(_) => {}
                Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => break,
            }
        }
        drop(rx);
        {
            let pending_tasks: BTreeSet<u32> = pending.iter().map(|(t, _)| *t).collect();
            let mut susp = self.inner.suspects.lock().unwrap();
            for &t in &queried_tasks {
                if pending_tasks.contains(&t) {
                    susp.insert(t);
                } else {
                    susp.remove(&t);
                }
            }
        }
        let mut st = self.stats.lock().unwrap();
        st.droplets += 1;
        st.answers += answers.len();
        st.deadline_hits += hit_deadline as usize;
        answers
    }

    /// Send one query to `tasks` at once and collect answers until all have replied or died, the
    /// deadline passes, or `quorum` answers are in and the grace period has run out.
    fn fan_out(&self, tasks: &[u32], query_id: u64, query: &Mat, quorum: usize) -> Vec<SignedResponse> {
        let context = query_context(query_id, query);
        let mut payload = self.key.to_le_bytes().to_vec();
        payload.extend_from_slice(&query_id.to_le_bytes());
        put_mat(&mut payload, query);
        let mut pending: BTreeSet<u32> = tasks.iter().copied().filter(|&t| self.send(t, QUERY, &payload)).collect();
        let opts = &self.inner.opts;
        let end = Instant::now() + opts.deadline;
        let mut quorum_at: Option<Instant> = None;
        let mut answers: BTreeMap<u32, SignedResponse> = BTreeMap::new();
        let rx = self.inner.rx.lock().unwrap();
        let mut hit_deadline = false;
        let suspects = self.inner.suspects.lock().unwrap().clone();
        while !pending.is_empty() {
            if quorum_at.is_some() && pending.is_subset(&suspects) {
                break;
            }
            let now = Instant::now();
            let stop = match quorum_at {
                Some(t) => end.min(t + opts.grace),
                None => end,
            };
            if now >= stop {
                hit_deadline = quorum_at.is_none();
                break;
            }
            match rx.recv_timeout(stop - now) {
                Ok(Event::Frame { task, kind: ANSWER, payload }) => {
                    let Ok(a) = decode_answer(&payload) else { continue };
                    if a.context != context || a.task != task || !pending.remove(&task) {
                        continue;
                    }
                    answers.insert(task, a);
                    if quorum_at.is_none() && answers.len() >= quorum {
                        quorum_at = Some(Instant::now());
                    }
                }
                Ok(Event::Frame { task, kind: ERROR, payload }) => {
                    if payload.get(..32) == Some(&context[..]) {
                        pending.remove(&task);
                    }
                }
                Ok(Event::Closed { task }) => {
                    self.inner.conns[task as usize].alive.store(false, Ordering::Relaxed);
                    pending.remove(&task);
                }
                Ok(_) => {}
                Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => break,
            }
        }
        drop(rx);
        {
            let mut susp = self.inner.suspects.lock().unwrap();
            for &t in tasks {
                if pending.contains(&t) {
                    susp.insert(t);
                } else {
                    susp.remove(&t);
                }
            }
        }
        let mut st = self.stats.lock().unwrap();
        st.droplets += 1;
        st.answers += answers.len();
        st.deadline_hits += hit_deadline as usize;
        answers.into_values().collect()
    }
}

impl StripDevice for TcpStripPool {
    fn answer(&mut self, task: u32, query_id: u64, query: &Mat) -> Option<SignedResponse> {
        if task as usize >= self.len() {
            return None;
        }
        self.fan_out(&[task], query_id, query, 1).pop()
    }

    fn answer_subset(
        &mut self,
        tasks: &[u32],
        query_id: u64,
        query: &Mat,
        quorum: usize,
    ) -> Vec<SignedResponse> {
        let valid: Vec<u32> = tasks.iter().copied().filter(|&t| (t as usize) < self.len()).collect();
        self.fan_out(&valid, query_id, query, quorum)
    }

    fn answer_all(&mut self, n: u32, query_id: u64, query: &Mat, quorum: usize) -> Vec<SignedResponse> {
        let tasks: Vec<u32> = (0..n.min(self.len() as u32)).collect();
        self.fan_out(&tasks, query_id, query, quorum)
    }
}

impl FleetProvider for TcpStripPool {
    fn size(&self) -> usize {
        self.len()
    }

    fn keys(&self) -> BTreeMap<u32, Ed448VerifyingKey> {
        self.inner.conns.iter().enumerate().map(|(t, c)| (t as u32, c.key)).collect()
    }

    fn open(&mut self, key: u64, strips: &dyn Fn() -> Vec<Mat>) -> Result<Box<dyn StripDevice>, String> {
        if !self.inner.loaded.lock().unwrap().contains(&key) {
            self.load(key, &strips())?;
            self.inner.loaded.lock().unwrap().insert(key);
        }
        Ok(Box::new(TcpStripPool { inner: self.inner.clone(), key, stats: self.stats.clone() }))
    }

    fn known_faulty(&self) -> BTreeSet<u32> {
        self.inner.faulty.lock().unwrap().clone()
    }

    /// Each task's droplet travels on its own pinned `DRGNET01` channel, so only that worker reads
    /// it; tasks run by one operator form one observer.
    fn observer_domains(&self) -> Option<Vec<Vec<u32>>> {
        Some(self.operator_domains())
    }
}

// ---------------------------------------------------------------------------------------------
// OnionWorkerPool / OnionDropletTransport over dregg-onion::conveyor::LiveTcpConveyor (Decaf448)
// ---------------------------------------------------------------------------------------------

/// Client-to-R1 cell schedule. EpochLocked sends exactly one real-or-cover cell per tick;
/// CohortBatch retains the original full-cohort fan-out mode.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum OnionUplinkMode {
    #[default]
    CohortBatch,
    EpochLocked,
}

/// Configuration for [`OnionWorkerPool`] / [`OnionDropletTransport`].
#[derive(Clone, Debug)]
pub struct OnionPoolConfig {
    /// Fixed conveyor cell class (`Small4KiB`, `Stream40KiB`, or `Large64KiB`).
    pub class: CellClass,
    /// Constant cohort size per tick (`>= CohortSize::B32` recommended).
    pub batch_size: usize,
    /// Cohort identifier bound into every HORNET header and `SURB-AHDR`.
    pub cohort_id: u32,
    /// Conveyor epoch start tick (inclusive).
    pub t_start: u32,
    /// Conveyor epoch end tick (exclusive).
    pub t_end: u32,
    /// Adversarial relay fault-injection hooks for active-tagging / cover-injection testing.
    pub faults: ConveyorFaults,
    /// Select full-cohort batches or the one-cell-per-tick epoch-locked uplink.
    pub uplink_mode: OnionUplinkMode,
}

impl Default for OnionPoolConfig {
    fn default() -> Self {
        OnionPoolConfig {
            class: CellClass::Stream40KiB,
            batch_size: CohortSize::B32.as_usize(),
            cohort_id: 1,
            t_start: 0,
            t_end: 1_000_000,
            faults: ConveyorFaults::default(),
            uplink_mode: OnionUplinkMode::CohortBatch,
        }
    }
}

/// Wire-level privacy and throughput telemetry for [`OnionWorkerPool`].
#[derive(Clone, Debug, Default)]
pub struct OnionPoolStats {
    pub droplets: usize,
    pub ticks: u64,
    pub real_cells_sent: u64,
    pub cover_cells_sent: u64,
    pub forward_wire_bytes_per_tick: Vec<usize>,
    pub backward_wire_bytes_per_tick: Vec<usize>,
    pub answers_recovered: usize,
    pub r2_tamper_rejected: u64,
    pub r2_cover_injected: u64,
    /// Queries not sent because their answers would not fit one reply cell of the pool's class.
    pub oversized_queries: u64,
}

/// Bytes of the reply message that carries an answer of `rows x cols`.
fn onion_answer_bytes(rows: usize, cols: usize) -> usize {
    let values = rows.saturating_mul(cols);
    1 + SignedResponse::encoded_bytes(values, values <= MAX_DROPLET_FREIVALDS_STRIP_LEN)
}

type MultiWorkerStrips = Arc<Mutex<BTreeMap<(u32, u64), (Arc<Mat>, [u8; 32])>>>;

enum OnionBackend {
    PinnedTcp(TcpStripPool),
    InProcess { strips: MultiWorkerStrips, loaded: Mutex<BTreeSet<u64>> },
}

struct OnionInner {
    conveyor: Mutex<Option<LiveTcpConveyor>>,
    entry_addr: SocketAddr,
    client: Mutex<Option<TcpConveyorClient>>,
    circuits: Vec<ClientCircuit>,
    pacer: Mutex<Option<EpochLockedPacer>>,
    next_tick: AtomicU64,
    /// Widest strip of every opened weight key, which fixes the size of its answers.
    strip_cols: Mutex<BTreeMap<u64, usize>>,
    cfg: OnionPoolConfig,
    fleet_size: usize,
    pinned_keys: BTreeMap<u32, Ed448VerifyingKey>,
    faulty: Mutex<BTreeSet<u32>>,
    backend: OnionBackend,
    /// Per-task router keys the client seals droplets under (index = task).
    router_keys: Vec<[u8; 32]>,
    routers: Arc<Vec<TaskRouter>>,
    r2_tamper_count: Arc<AtomicU64>,
    r2_cover_injected_count: Arc<AtomicU64>,
    stats: Mutex<OnionPoolStats>,
}

impl Drop for OnionInner {
    fn drop(&mut self) {
        if let Ok(mut c) = self.client.lock() {
            *c = None;
        }
        if let Ok(mut conv) = self.conveyor.lock() {
            if let Some(live) = conv.take() {
                live.shutdown();
            }
        }
    }
}

/// First-class 3-relay Decaf448 `HORNET` onion droplet transport wrapping [`LiveTcpConveyor`] as a
/// [`StripDevice`] + [`FleetProvider`] for [`dragons_breath_core::engine::SprayEngine`] and
/// [`dragons_breath_core::grid::Grid2D`].
#[derive(Clone)]
pub struct OnionWorkerPool {
    inner: Arc<OnionInner>,
    key: u64,
}

fn router_aad(task: u32, tick_id: u64, cohort_id: u32) -> [u8; 24] {
    let mut aad = [0u8; 24];
    aad[..8].copy_from_slice(ROUTER_SEAL_AAD);
    aad[8..12].copy_from_slice(&task.to_le_bytes());
    aad[12..20].copy_from_slice(&tick_id.to_le_bytes());
    aad[20..24].copy_from_slice(&cohort_id.to_le_bytes());
    aad
}

/// Seal a droplet for the router of `task` only: `nonce(24) ‖ XChaCha20-Poly1305(inner)`, with
/// the task, tick and cohort in the AAD so a dispatcher cannot re-address it.
fn seal_for_router(
    key: &[u8; 32],
    task: u32,
    tick_id: u64,
    cohort_id: u32,
    inner: &[u8],
) -> io::Result<Vec<u8>> {
    let nonce = os_random_32()?;
    let nonce = &nonce[..ROUTER_NONCE_LEN];
    let aad = router_aad(task, tick_id, cohort_id);
    let ct = XChaCha20Poly1305::new(key.into())
        .encrypt(XNonce::from_slice(nonce), Payload { msg: inner, aad: &aad })
        .map_err(|_| bad("router seal failed"))?;
    let mut out = Vec::with_capacity(ROUTER_NONCE_LEN + ct.len());
    out.extend_from_slice(nonce);
    out.extend_from_slice(&ct);
    Ok(out)
}

/// The router of one strip task: the only holder of the key its droplets are sealed under.
struct TaskRouter {
    task: u32,
    key: [u8; 32],
    /// Droplet cells this router has opened.
    opened: AtomicU64,
}

impl TaskRouter {
    fn open(&self, tick_id: u64, cohort_id: u32, sealed: &[u8]) -> io::Result<Vec<u8>> {
        if sealed.len() < ROUTER_NONCE_LEN + ROUTER_TAG_LEN {
            return Err(bad("short router payload"));
        }
        let (nonce, ct) = sealed.split_at(ROUTER_NONCE_LEN);
        let aad = router_aad(self.task, tick_id, cohort_id);
        let pt = XChaCha20Poly1305::new((&self.key).into())
            .decrypt(XNonce::from_slice(nonce), Payload { msg: ct, aad: &aad })
            .map_err(|_| bad("router payload authentication failed"))?;
        self.opened.fetch_add(1, Ordering::Relaxed);
        Ok(pt)
    }
}

/// Establish one independent HORNET worker session key per task (`ROUTER_ID_BASE + task`):
/// the client keeps the encapsulated keys, each router the key it decapsulated.
fn establish_task_routers(n: usize) -> Result<(Vec<[u8; 32]>, Arc<Vec<TaskRouter>>), String> {
    let mut client_keys = Vec::with_capacity(n);
    let mut routers = Vec::with_capacity(n);
    for task in 0..n as u32 {
        let router_id = ROUTER_ID_BASE + task;
        let kp = generate_worker_keypair();
        let (cap, client_key) = encapsulate_worker_session_key(&kp.public, router_id)
            .map_err(|e| format!("router {task} PQ KEM failed: {e}"))?;
        let key = decapsulate_worker_session_key(&kp, &cap, router_id)
            .map_err(|e| format!("router {task} PQ KEM failed: {e}"))?;
        client_keys.push(client_key);
        routers.push(TaskRouter { task, key, opened: AtomicU64::new(0) });
    }
    Ok((client_keys, Arc::new(routers)))
}

/// `ONION_QUERY ‖ task ‖ seal_task(weight_key ‖ quorum ‖ query_id ‖ query)`.
#[allow(clippy::too_many_arguments)]
fn encode_onion_query_payload(
    task: u32,
    router_key: &[u8; 32],
    tick_id: u64,
    cohort_id: u32,
    weight_key: u64,
    quorum: u32,
    query_id: u64,
    query: &Mat,
) -> io::Result<Vec<u8>> {
    let mut inner = Vec::with_capacity(8 + 4 + 8 + 8 + 4 * query.d.len());
    inner.extend_from_slice(&weight_key.to_le_bytes());
    inner.extend_from_slice(&quorum.to_le_bytes());
    inner.extend_from_slice(&query_id.to_le_bytes());
    put_mat(&mut inner, query);
    let sealed = seal_for_router(router_key, task, tick_id, cohort_id, &inner)?;
    let mut body = Vec::with_capacity(1 + 4 + sealed.len());
    body.push(ONION_QUERY);
    body.extend_from_slice(&task.to_le_bytes());
    body.extend_from_slice(&sealed);
    Ok(body)
}

/// `surb ‖ ONION_QUERY ‖ task ‖ seal_task(weight_key ‖ quorum ‖ query_id ‖ query)`.
#[allow(clippy::too_many_arguments)]
fn encode_onion_query_body(
    surb: &SurbEnvelope,
    task: u32,
    router_key: &[u8; 32],
    tick_id: u64,
    cohort_id: u32,
    weight_key: u64,
    quorum: u32,
    query_id: u64,
    query: &Mat,
) -> io::Result<Vec<u8>> {
    let payload = encode_onion_query_payload(
        task,
        router_key,
        tick_id,
        cohort_id,
        weight_key,
        quorum,
        query_id,
        query,
    )?;
    let mut body = Vec::with_capacity(SURB_ENVELOPE_LEN + payload.len());
    body.extend_from_slice(&surb.to_bytes());
    body.extend_from_slice(&payload);
    Ok(body)
}

struct DecodedOnionQuery {
    surb: SurbEnvelope,
    task: u32,
    weight_key: u64,
    quorum: u32,
    query_id: u64,
    query: Mat,
}

/// Dispatcher step (SURB and task) followed by the router step of task `task` alone.
fn decode_onion_query_body(
    msg: &[u8],
    routers: &[TaskRouter],
    tick_id: u64,
    cohort_id: u32,
) -> io::Result<DecodedOnionQuery> {
    if msg.len() < SURB_ENVELOPE_LEN + 1 + 4 {
        return Err(bad("short onion query cell"));
    }
    let surb = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN])
        .map_err(|e| bad(&format!("bad SURB envelope: {e}")))?;
    let mut r = Rd(&msg[SURB_ENVELOPE_LEN..]);
    let kind = r.u8()?;
    if kind != ONION_QUERY {
        return Err(bad("unexpected onion message kind"));
    }
    let task = r.u32()?;
    let router = routers.get(task as usize).ok_or_else(|| bad("no router for task"))?;
    let inner = router.open(tick_id, cohort_id, r.0)?;
    let mut r = Rd(&inner);
    let weight_key = r.u64()?;
    let quorum = r.u32()?;
    let query_id = r.u64()?;
    let query = r.mat()?;
    if !r.0.is_empty() {
        return Err(bad("trailing bytes in router payload"));
    }
    Ok(DecodedOnionQuery { surb, task, weight_key, quorum, query_id, query })
}

impl OnionWorkerPool {
    /// Start a live 3-relay post-quantum `DRGHOR03` [`LiveTcpConveyor`] in front of an existing
    /// `DRGNET01` [`TcpStripPool`] (e.g. real `dragon_worker` child processes).
    pub fn over_tcp_pool(backend: TcpStripPool, cfg: OnionPoolConfig) -> Result<Self, String> {
        if backend.is_empty() {
            return Err("cannot start OnionWorkerPool over an empty TcpStripPool".into());
        }
        if cfg.batch_size == 0 {
            return Err("OnionPoolConfig::batch_size must be >= 1".into());
        }
        let relays = [RelayNode::new(101), RelayNode::new(102), RelayNode::new(103)];
        let worker_router_id = 9001u32;
        let worker_kp = generate_worker_keypair();
        let (cap, client_worker_key) =
            encapsulate_worker_session_key(&worker_kp.public, worker_router_id)
                .map_err(|e| format!("HORNET E2E worker PQ KEM failed: {e}"))?;
        let worker_key = decapsulate_worker_session_key(&worker_kp, &cap, worker_router_id)
            .map_err(|e| format!("HORNET E2E worker PQ KEM failed: {e}"))?;
        let circuits: Vec<ClientCircuit> = (0..cfg.batch_size)
            .map(|_| {
                ClientCircuit::setup_with_worker_key(
                    &relays,
                    worker_router_id,
                    cfg.cohort_id,
                    cfg.t_start,
                    cfg.t_end,
                    client_worker_key,
                )
                .map_err(|e| format!("HORNET 3-hop setup failed: {e}"))
            })
            .collect::<Result<Vec<_>, _>>()?;

        let fleet_size = backend.len();
        let (router_keys, routers) = establish_task_routers(fleet_size)?;
        let exit_routers = routers.clone();
        let pinned_keys = backend.keys();
        let known_faulty = backend.known_faulty();
        let exit_pool = backend.clone();
        let class = cfg.class;
        let cohort_id = cfg.cohort_id;

        let conveyor = LiveTcpConveyor::start(
            relays,
            cohort_id,
            cfg.t_start,
            cfg.t_end,
            worker_router_id,
            cfg.batch_size,
            class,
            cfg.faults,
            move |tick_id, cells| {
                let mut parsed = Vec::new();
                let mut dispatch = Vec::new();
                let mut min_quorum = usize::MAX;
                for cell in cells {
                    let Ok(Some(msg)) =
                        unpack_e2e_cell(&worker_key, tick_id, cohort_id, class, &cell)
                    else {
                        continue;
                    };
                    let Ok(req) = decode_onion_query_body(&msg, &exit_routers, tick_id, cohort_id)
                    else {
                        continue;
                    };
                    let expected_ctx = query_context(req.query_id, &req.query);
                    min_quorum = min_quorum.min(req.quorum as usize);
                    dispatch.push((req.task, req.weight_key, req.query_id, req.query));
                    parsed.push((req.task, expected_ctx, req.surb));
                }
                if dispatch.is_empty() {
                    return Vec::new();
                }
                let effective_quorum = if min_quorum == usize::MAX { 1 } else { min_quorum };
                let answered = exit_pool.query_requests(&dispatch, effective_quorum);
                let mut replies = Vec::with_capacity(answered.len());
                for (task, context, surb) in parsed {
                    if let Some(signed) = answered.get(&(task, context)) {
                        let mut body = Vec::with_capacity(1 + signed.bytes());
                        body.push(ONION_ANSWER);
                        body.extend_from_slice(&encode_answer(signed));
                        if let Ok(bpkt) = seal_reply_cell(surb, tick_id, cohort_id, class, &body) {
                            replies.push(bpkt);
                        }
                    }
                }
                replies
            },
        )
        .map_err(|e| format!("starting LiveTcpConveyor: {e}"))?;

        let entry_addr = conveyor.entry_addr;
        let r2_tamper_count = conveyor.r2_tamper_count.clone();
        let r2_cover_injected_count = conveyor.r2_cover_injected_count.clone();
        let client = conveyor
            .connect()
            .map_err(|e| format!("connecting to R_1 entry relay: {e}"))?;

        let pacer = (cfg.uplink_mode == OnionUplinkMode::EpochLocked)
            .then(|| EpochLockedPacer::new(circuits[0].clone(), class));
        let inner = OnionInner {
            conveyor: Mutex::new(Some(conveyor)),
            entry_addr,
            client: Mutex::new(Some(client)),
            circuits,
            pacer: Mutex::new(pacer),
            next_tick: AtomicU64::new(cfg.t_start as u64),
            strip_cols: Mutex::new(BTreeMap::new()),
            cfg,
            fleet_size,
            pinned_keys,
            faulty: Mutex::new(known_faulty),
            backend: OnionBackend::PinnedTcp(backend),
            router_keys,
            routers,
            r2_tamper_count,
            r2_cover_injected_count,
            stats: Mutex::new(OnionPoolStats::default()),
        };
        Ok(OnionWorkerPool { inner: Arc::new(inner), key: 0 })
    }

    /// Start a live 3-relay Decaf448 [`LiveTcpConveyor`] backed directly by in-process
    /// [`WorkerConfig`] strip workers behind exit relay `R_3` (each holding its own Ed448 key).
    pub fn with_workers(workers: Vec<WorkerConfig>, cfg: OnionPoolConfig) -> Result<Self, String> {
        if workers.is_empty() {
            return Err("cannot start OnionWorkerPool with zero workers".into());
        }
        if cfg.batch_size == 0 {
            return Err("OnionPoolConfig::batch_size must be >= 1".into());
        }
        let mut by_task: BTreeMap<u32, WorkerConfig> = BTreeMap::new();
        for w in workers {
            if by_task.insert(w.task, w).is_some() {
                return Err("duplicate worker task in OnionWorkerPool::with_workers".into());
            }
        }
        if by_task.keys().copied().ne(0..by_task.len() as u32) {
            return Err("worker tasks must be exactly 0..N".into());
        }
        let ordered: Vec<WorkerConfig> = by_task.into_values().collect();
        let fleet_size = ordered.len();
        let (router_keys, routers) = establish_task_routers(fleet_size)?;
        let exit_routers = routers.clone();
        let pinned_keys: BTreeMap<u32, Ed448VerifyingKey> = ordered
            .iter()
            .map(|w| (w.task, w.key.verifying_key()))
            .collect();
        let known_faulty: BTreeSet<u32> = ordered
            .iter()
            .filter(|w| {
                w.corrupt_prob > 0.0
                    || w.corrupt_freivalds_prob > 0.0
                    || w.drop_prob > 0.0
                    || !w.delay.is_zero()
            })
            .map(|w| w.task)
            .collect();

        let relays = [RelayNode::new(201), RelayNode::new(202), RelayNode::new(203)];
        let worker_router_id = 9002u32;
        let worker_kp = generate_worker_keypair();
        let (cap, client_worker_key) =
            encapsulate_worker_session_key(&worker_kp.public, worker_router_id)
                .map_err(|e| format!("HORNET E2E worker PQ KEM failed: {e}"))?;
        let worker_key = decapsulate_worker_session_key(&worker_kp, &cap, worker_router_id)
            .map_err(|e| format!("HORNET E2E worker PQ KEM failed: {e}"))?;
        let circuits: Vec<ClientCircuit> = (0..cfg.batch_size)
            .map(|_| {
                ClientCircuit::setup_with_worker_key(
                    &relays,
                    worker_router_id,
                    cfg.cohort_id,
                    cfg.t_start,
                    cfg.t_end,
                    client_worker_key,
                )
                .map_err(|e| format!("HORNET 3-hop setup failed: {e}"))
            })
            .collect::<Result<Vec<_>, _>>()?;

        let strips: MultiWorkerStrips = Arc::new(Mutex::new(BTreeMap::new()));
        let exit_strips = strips.clone();
        let worker_nonces: Vec<WorkerNonceSource> = (0..ordered.len())
            .map(|_| WorkerNonceSource::new().map_err(|e| format!("worker CSPRNG nonce init: {e}")))
            .collect::<Result<Vec<_>, _>>()?;
        let rngs: Mutex<Vec<Xof>> = Mutex::new(
            ordered
                .iter()
                .map(|w| Xof::new(&[b"onion-worker/faults", w.key.as_seed()]))
                .collect(),
        );
        let class = cfg.class;
        let cohort_id = cfg.cohort_id;

        let conveyor = LiveTcpConveyor::start(
            relays,
            cohort_id,
            cfg.t_start,
            cfg.t_end,
            worker_router_id,
            cfg.batch_size,
            class,
            cfg.faults,
            move |tick_id, cells| {
                let mut replies = Vec::new();
                for cell in cells {
                    let Ok(Some(msg)) =
                        unpack_e2e_cell(&worker_key, tick_id, cohort_id, class, &cell)
                    else {
                        continue;
                    };
                    let Ok(req) = decode_onion_query_body(&msg, &exit_routers, tick_id, cohort_id)
                    else {
                        continue;
                    };
                    let Some(wcfg) = ordered.get(req.task as usize) else { continue };
                    let entry = exit_strips.lock().unwrap().get(&(req.task, req.weight_key)).cloned();
                    let Some((strip, digest)) = entry else { continue };
                    if req.query.c != strip.r {
                        continue;
                    }
                    // Worker-derived context over the exact `req.query` we multiply.
                    let context = query_context(req.query_id, &req.query);
                    let (drop_it, corrupt_it, corrupt_f, delta_seed) = {
                        let mut guard = rngs.lock().unwrap();
                        let rng = &mut guard[req.task as usize];
                        let d = rng.unit_f64() < wcfg.drop_prob;
                        let c = rng.unit_f64() < wcfg.corrupt_prob;
                        let cf = wcfg.corrupt_freivalds_prob > 0.0
                            && rng.unit_f64() < wcfg.corrupt_freivalds_prob;
                        let s = rng.m31_nonzero();
                        (d, c, cf, s)
                    };
                    if drop_it {
                        continue;
                    }
                    if !wcfg.delay.is_zero() {
                        std::thread::sleep(wcfg.delay);
                    }
                    let mut answer = ColumnFountain::respond(&strip, &req.query);
                    if corrupt_it {
                        let mut crng = Xof::new(&[
                            b"onion-worker/corrupt",
                            &context,
                            &delta_seed.to_le_bytes(),
                        ]);
                        for v in answer.d.iter_mut() {
                            *v = fadd(*v, crng.m31_nonzero());
                        }
                    }
                    let worker_nonce = worker_nonces[req.task as usize].next_nonce();
                    let freivalds_override = if corrupt_f
                        && answer.d.len() <= MAX_DROPLET_FREIVALDS_STRIP_LEN
                    {
                        let honest = SignedFreivaldsCommitment::sign_strip(
                            wcfg.task,
                            context,
                            digest,
                            worker_nonce,
                            &answer.d,
                            wcfg.descriptor.epoch,
                            wcfg.descriptor.pq_root,
                            None,
                            &wcfg.pq_key,
                            &wcfg.key,
                        );
                        honest.map(|h| fadd(h.spark_hint_eval, delta_seed))
                    } else {
                        None
                    };
                    let signed = SignedResponse::sign_for_epoch_with_freivalds_override(
                        wcfg.task,
                        context,
                        digest,
                        &answer,
                        wcfg.descriptor.epoch,
                        worker_nonce,
                        wcfg.descriptor.pq_root,
                        freivalds_override,
                        &wcfg.pq_key,
                        &wcfg.key,
                    );
                    let mut body = Vec::with_capacity(1 + signed.bytes());
                    body.push(ONION_ANSWER);
                    body.extend_from_slice(&encode_answer(&signed));
                    if let Ok(bpkt) = seal_reply_cell(req.surb, tick_id, cohort_id, class, &body) {
                        replies.push(bpkt);
                    }
                }
                replies
            },
        )
        .map_err(|e| format!("starting LiveTcpConveyor: {e}"))?;

        let entry_addr = conveyor.entry_addr;
        let r2_tamper_count = conveyor.r2_tamper_count.clone();
        let r2_cover_injected_count = conveyor.r2_cover_injected_count.clone();
        let client = conveyor
            .connect()
            .map_err(|e| format!("connecting to R_1 entry relay: {e}"))?;

        let pacer = (cfg.uplink_mode == OnionUplinkMode::EpochLocked)
            .then(|| EpochLockedPacer::new(circuits[0].clone(), class));
        let inner = OnionInner {
            conveyor: Mutex::new(Some(conveyor)),
            entry_addr,
            client: Mutex::new(Some(client)),
            circuits,
            pacer: Mutex::new(pacer),
            next_tick: AtomicU64::new(cfg.t_start as u64),
            strip_cols: Mutex::new(BTreeMap::new()),
            cfg,
            fleet_size,
            pinned_keys,
            faulty: Mutex::new(known_faulty),
            backend: OnionBackend::InProcess { strips, loaded: Mutex::new(BTreeSet::new()) },
            router_keys,
            routers,
            r2_tamper_count,
            r2_cover_injected_count,
            stats: Mutex::new(OnionPoolStats::default()),
        };
        Ok(OnionWorkerPool { inner: Arc::new(inner), key: 0 })
    }

    pub fn len(&self) -> usize {
        self.inner.fleet_size
    }

    pub fn is_empty(&self) -> bool {
        self.inner.fleet_size == 0
    }

    /// Loopback TCP address of entry relay `R_1` (the only destination visible on the client uplink).
    pub fn conveyor_entry_addr(&self) -> SocketAddr {
        self.inner.entry_addr
    }

    pub fn set_known_faulty(&self, faulty: BTreeSet<u32>) {
        *self.inner.faulty.lock().unwrap() = faulty;
    }

    /// Droplet cells each task's router has opened (index = task). Each router opens only the
    /// droplets addressed to its own task.
    pub fn router_exposure(&self) -> Vec<u64> {
        self.inner.routers.iter().map(|r| r.opened.load(Ordering::Relaxed)).collect()
    }

    pub fn r2_tamper_count(&self) -> u64 {
        self.inner.r2_tamper_count.load(Ordering::Relaxed)
    }

    pub fn r2_cover_injected_count(&self) -> u64 {
        self.inner.r2_cover_injected_count.load(Ordering::Relaxed)
    }

    pub fn stats(&self) -> OnionPoolStats {
        let mut st = self.inner.stats.lock().unwrap().clone();
        st.r2_tamper_rejected = self.r2_tamper_count();
        st.r2_cover_injected = self.r2_cover_injected_count();
        st
    }

    /// Emit one authenticated cover cell for the next epoch-locked tick. The epoch scheduler calls
    /// this whenever no query is submitted so the client uplink remains one cell per tick.
    pub fn send_idle_tick(&self) -> io::Result<u64> {
        if self.inner.cfg.uplink_mode != OnionUplinkMode::EpochLocked {
            return Err(bad("send_idle_tick requires OnionUplinkMode::EpochLocked"));
        }
        let mut client_guard = self.inner.client.lock().unwrap();
        let client = client_guard.as_mut().ok_or_else(|| bad("onion client is closed"))?;
        let mut pacer_guard = self.inner.pacer.lock().unwrap();
        let pacer = pacer_guard.as_mut().ok_or_else(|| bad("epoch-locked pacer is missing"))?;
        let tick = pacer.next_tick();
        if let Some(conveyor) = self.inner.conveyor.lock().unwrap().as_ref() {
            conveyor.advance_tick(tick);
        }
        let (sent, _replies, _) = client
            .send_paced_tick(pacer, None, false)
            .map_err(|e| bad(&format!("paced idle tick failed: {e}")))?;
        debug_assert_eq!(sent, tick);
        drop(pacer_guard);
        drop(client_guard);
        let class = self.inner.cfg.class;
        let mut st = self.inner.stats.lock().unwrap();
        st.ticks += 1;
        st.cover_cells_sent += 1;
        st.forward_wire_bytes_per_tick.push(class.forward_wire_bytes());
        st.backward_wire_bytes_per_tick.push(
            // R_1 returns one reply cell per forwarded cell: one paced cell, one reply cell.
            4 + (4 + class.backward_wire_bytes()),
        );
        Ok(tick)
    }

    fn fan_out_epoch_locked(
        &self,
        client: &mut TcpConveyorClient,
        tasks: &[u32],
        query_id: u64,
        query: &Mat,
        quorum: usize,
    ) -> Vec<SignedResponse> {
        let context = query_context(query_id, query);
        let class = self.inner.cfg.class;
        let mut answers = BTreeMap::new();
        let mut pacer_guard = self.inner.pacer.lock().unwrap();
        let Some(pacer) = pacer_guard.as_mut() else {
            return Vec::new();
        };
        for &task in tasks {
            let tick_id = pacer.next_tick();
            let Ok(payload) = encode_onion_query_payload(
                task,
                &self.inner.router_keys[task as usize],
                tick_id,
                self.inner.cfg.cohort_id,
                self.key,
                quorum as u32,
                query_id,
                query,
            ) else {
                break;
            };
            if let Some(conveyor) = self.inner.conveyor.lock().unwrap().as_ref() {
                conveyor.advance_tick(tick_id);
            }
            let Ok((_, replies, Some(state))) =
                client.send_paced_tick(pacer, Some(&payload), true)
            else {
                break;
            };
            for bwd in &replies {
                let Ok(raw) = pacer.circuit().open_surb_reply(&state, bwd) else {
                    continue;
                };
                let Ok(Some(msg)) = unpack_reply_cell(class, &raw) else {
                    break;
                };
                if msg.first() == Some(&ONION_ANSWER) {
                    if let Ok(ans) = decode_answer(&msg[1..]) {
                        if ans.task == task && ans.context == context {
                            answers.insert(task, ans);
                        }
                    }
                }
                break;
            }
            let mut st = self.inner.stats.lock().unwrap();
            st.ticks += 1;
            st.real_cells_sent += 1;
            st.forward_wire_bytes_per_tick.push(class.forward_wire_bytes());
            st.backward_wire_bytes_per_tick.push(
                // R_1 returns one reply cell per forwarded cell: one paced cell, one reply cell.
                4 + (4 + class.backward_wire_bytes()),
            );
        }
        drop(pacer_guard);
        let out: Vec<SignedResponse> = answers.into_values().collect();
        let mut st = self.inner.stats.lock().unwrap();
        st.droplets += 1;
        st.answers_recovered += out.len();
        out
    }

    fn fan_out_onion(
        &self,
        tasks: &[u32],
        query_id: u64,
        query: &Mat,
        quorum: usize,
    ) -> Vec<SignedResponse> {
        let context = query_context(query_id, query);
        let class = self.inner.cfg.class;
        let batch_size = self.inner.cfg.batch_size;
        let valid: Vec<u32> = tasks
            .iter()
            .copied()
            .filter(|&t| (t as usize) < self.inner.fleet_size)
            .collect();
        if valid.is_empty() {
            return Vec::new();
        }

        let cols = self.inner.strip_cols.lock().unwrap().get(&self.key).copied().unwrap_or(0);
        if onion_answer_bytes(query.r, cols) > class.max_reply_message_bytes() {
            self.inner.stats.lock().unwrap().oversized_queries += 1;
            return Vec::new();
        }

        let mut answers: BTreeMap<u32, SignedResponse> = BTreeMap::new();
        let mut client_guard = self.inner.client.lock().unwrap();
        let Some(client) = client_guard.as_mut() else {
            return Vec::new();
        };
        if self.inner.cfg.uplink_mode == OnionUplinkMode::EpochLocked {
            return self.fan_out_epoch_locked(client, &valid, query_id, query, quorum);
        }

        // The order of the cells hides which worker is asked what. Without randomness everybody could work it out, so nobody is asked.
        let Ok(random) = os_random_32() else { return Vec::new() };
        let mut perm_rng = Xof::new(&[b"onion-uplink-shuffle", &context, &random]);

        for chunk in valid.chunks(batch_size) {
            let tick_id = self.inner.next_tick.fetch_add(1, Ordering::Relaxed);
            if tick_id >= self.inner.cfg.t_end as u64 {
                break;
            }
            let mut frames: Vec<ForwardPacket> = Vec::with_capacity(batch_size);
            let mut pending_surbs: Vec<(usize, u32, SurbState)> = Vec::with_capacity(chunk.len());

            for (slot, &task) in chunk.iter().enumerate() {
                let circuit = &self.inner.circuits[slot];
                let (surb, state) = circuit.build_surb_envelope(tick_id, class.payload_bytes());
                let Ok(body) = encode_onion_query_body(
                    &surb,
                    task,
                    &self.inner.router_keys[task as usize],
                    tick_id,
                    self.inner.cfg.cohort_id,
                    self.key,
                    quorum as u32,
                    query_id,
                    query,
                ) else {
                    return Vec::new();
                };
                let Ok(cell) = pack_e2e_data_cell(
                    circuit.worker_key(),
                    tick_id,
                    self.inner.cfg.cohort_id,
                    class,
                    &body,
                ) else {
                    return Vec::new();
                };
                frames.push(circuit.build_forward(tick_id, &cell));
                pending_surbs.push((slot, task, state));
            }

            let cover_slots = batch_size.saturating_sub(chunk.len());
            for slot in chunk.len()..batch_size {
                let circuit = &self.inner.circuits[slot];
                let Ok(cover) = pack_e2e_cover_cell(
                    circuit.worker_key(),
                    tick_id,
                    self.inner.cfg.cohort_id,
                    class,
                ) else {
                    return Vec::new();
                };
                frames.push(circuit.build_forward(tick_id, &cover));
            }

            for i in (1..frames.len()).rev() {
                let j = perm_rng.below(i as u64 + 1) as usize;
                frames.swap(i, j);
            }

            // Relays refuse a tick more than one ahead of the conveyor's own clock.
            if let Some(conveyor) = self.inner.conveyor.lock().unwrap().as_ref() {
                conveyor.advance_tick(tick_id);
            }
            let fwd_wire_bytes = frames.len() * class.forward_wire_bytes();
            let Ok((bwd_replies, bwd_wire_bytes)) = client.send_tick_measured(tick_id, &frames)
            else {
                break;
            };

            let mut used = vec![false; bwd_replies.len()];
            for (slot, task, state) in &pending_surbs {
                let circuit = &self.inner.circuits[*slot];
                for (bi, bwd) in bwd_replies.iter().enumerate() {
                    if used[bi] {
                        continue;
                    }
                    let Ok(raw_reply) = circuit.open_surb_reply(state, bwd) else {
                        continue;
                    };
                    let Ok(Some(msg)) = unpack_reply_cell(class, &raw_reply) else {
                        used[bi] = true;
                        break;
                    };
                    if msg.first() != Some(&ONION_ANSWER) {
                        used[bi] = true;
                        break;
                    }
                    if let Ok(ans) = decode_answer(&msg[1..]) {
                        if ans.task == *task && ans.context == context {
                            answers.insert(*task, ans);
                        }
                    }
                    used[bi] = true;
                    break;
                }
            }

            let mut st = self.inner.stats.lock().unwrap();
            st.ticks += 1;
            st.real_cells_sent += chunk.len() as u64;
            st.cover_cells_sent += cover_slots as u64;
            st.forward_wire_bytes_per_tick.push(fwd_wire_bytes);
            st.backward_wire_bytes_per_tick.push(bwd_wire_bytes);
        }

        let out: Vec<SignedResponse> = answers.into_values().collect();
        let mut st = self.inner.stats.lock().unwrap();
        st.droplets += 1;
        st.answers_recovered += out.len();
        out
    }
}

impl StripDevice for OnionWorkerPool {
    fn answer(&mut self, task: u32, query_id: u64, query: &Mat) -> Option<SignedResponse> {
        if (task as usize) >= self.len() {
            return None;
        }
        self.fan_out_onion(&[task], query_id, query, 1).pop()
    }

    fn answer_subset(
        &mut self,
        tasks: &[u32],
        query_id: u64,
        query: &Mat,
        quorum: usize,
    ) -> Vec<SignedResponse> {
        self.fan_out_onion(tasks, query_id, query, quorum)
    }

    fn answer_all(&mut self, n: u32, query_id: u64, query: &Mat, quorum: usize) -> Vec<SignedResponse> {
        let tasks: Vec<u32> = (0..n.min(self.len() as u32)).collect();
        self.fan_out_onion(&tasks, query_id, query, quorum)
    }
}

impl FleetProvider for OnionWorkerPool {
    fn size(&self) -> usize {
        self.len()
    }

    fn keys(&self) -> BTreeMap<u32, Ed448VerifyingKey> {
        self.inner.pinned_keys.clone()
    }

    fn open(&mut self, key: u64, strips: &dyn Fn() -> Vec<Mat>) -> Result<Box<dyn StripDevice>, String> {
        let strips = &|| {
            let made = strips();
            let cols = made.iter().map(|m| m.c).max().unwrap_or(0);
            self.inner.strip_cols.lock().unwrap().insert(key, cols);
            made
        };
        match &self.inner.backend {
            OnionBackend::PinnedTcp(tcp) => {
                let mut pool_clone = tcp.clone();
                let _ = pool_clone.open(key, strips)?;
            }
            OnionBackend::InProcess { strips: store, loaded } => {
                let mut lguard = loaded.lock().unwrap();
                if !lguard.contains(&key) {
                    let s_vec = strips();
                    if s_vec.len() != self.len() {
                        return Err(format!("{} strips for {} workers", s_vec.len(), self.len()));
                    }
                    let mut map = store.lock().unwrap();
                    for (task, mat) in s_vec.into_iter().enumerate() {
                        let digest = strip_digest(&mat);
                        match map.get(&(task as u32, key)) {
                            Some((_, existing)) if *existing == digest => {}
                            Some(_) => {
                                return Err(format!(
                                    "worker {task} strip key {key} already bound to a different digest"
                                ));
                            }
                            None => {
                                map.insert((task as u32, key), (Arc::new(mat), digest));
                            }
                        }
                    }
                    lguard.insert(key);
                }
            }
        }
        let (class, cols) = (self.inner.cfg.class, self.inner.strip_cols.lock().unwrap().get(&key).copied());
        if let Some(cols) = cols {
            let (have, max) = (onion_answer_bytes(1, cols), class.max_reply_message_bytes());
            if have > max {
                return Err(format!(
                    "a one-row answer over {cols} columns is {have} bytes; a {class:?} reply cell holds {max}"
                ));
            }
        }
        Ok(Box::new(OnionWorkerPool { inner: self.inner.clone(), key }))
    }

    fn known_faulty(&self) -> BTreeSet<u32> {
        self.inner.faulty.lock().unwrap().clone()
    }

    /// Relays and the dispatcher read no droplet, and router `t` opens only task `t`'s droplets
    /// (see "Who reads a droplet" above), so the observers are the workers themselves:
    /// in-process workers live in the client, and remote workers sharing an operator form one.
    fn observer_domains(&self) -> Option<Vec<Vec<u32>>> {
        match &self.inner.backend {
            OnionBackend::PinnedTcp(tcp) => Some(tcp.operator_domains()),
            OnionBackend::InProcess { .. } => Some(Vec::new()),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Local worker processes
// ---------------------------------------------------------------------------------------------

/// Fault injection for one spawned worker.
#[derive(Clone, Copy, Debug, Default)]
pub struct WorkerFaults {
    pub drop_prob: f64,
    pub corrupt_prob: f64,
    pub delay_ms: u64,
}

impl WorkerFaults {
    pub fn is_faulty(&self) -> bool {
        self.drop_prob > 0.0 || self.corrupt_prob > 0.0 || self.delay_ms > 0
    }
}

/// Child `dragon_worker` processes on loopback with their OS-pipe-delivered pinned Ed448
/// [`Ed448VerifyingKey`]s. Dropping kills and reaps every child.
pub struct LocalWorkers {
    children: Vec<Child>,
    pub addrs: Vec<String>,
    pub keys: Vec<Ed448VerifyingKey>,
    /// The operator every child pins (`--operator-pk`); only it may LOAD or QUERY.
    pub operator: Arc<ClientIdentity>,
}

/// The `dragon_worker` binary next to the running executable.
pub fn sibling_worker_exe() -> io::Result<PathBuf> {
    let exe = std::env::current_exe()?;
    let p = exe
        .parent()
        .ok_or_else(|| bad("executable has no directory"))?
        .join("dragon_worker");
    if p.exists() {
        Ok(p)
    } else {
        Err(io::Error::new(
            io::ErrorKind::NotFound,
            format!("{} not found; build the dragon_worker binary", p.display()),
        ))
    }
}

impl LocalWorkers {
    /// Start one worker per entry of `faults`, task `i` for entry `i`, each on an ephemeral loopback
    /// port, capturing both its bound socket address and its pinned Ed448 verifying key over stdout.
    pub fn spawn(exe: &Path, faults: &[WorkerFaults]) -> io::Result<Self> {
        let operator = Arc::new(ClientIdentity::operator(Ed448SigningKey::generate()));
        let operator_hex = encode_verifying_key_hex(&operator.verifying_key());
        let mut me = LocalWorkers {
            children: Vec::new(),
            addrs: Vec::new(),
            keys: Vec::new(),
            operator,
        };
        for (task, f) in faults.iter().enumerate() {
            let mut child = Command::new(exe)
                .args(["--listen", "127.0.0.1:0", "--task", &task.to_string(), "--exit-on-stdin-eof"])
                .args(["--operator-pk", &operator_hex])
                .args(["--drop-prob", &f.drop_prob.to_string()])
                .args(["--corrupt-prob", &f.corrupt_prob.to_string()])
                .args(["--delay-ms", &f.delay_ms.to_string()])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::inherit())
                .spawn()?;
            let stdout = child.stdout.take().ok_or_else(|| bad("no worker stdout"))?;
            me.children.push(child);
            let mut line = String::new();
            BufReader::new(stdout).read_line(&mut line)?;
            let rest = line
                .trim()
                .strip_prefix("LISTENING ")
                .ok_or_else(|| bad("worker did not report its address"))?;
            let mut parts = rest.split_whitespace();
            let addr = parts.next().ok_or_else(|| bad("worker missing listen address"))?;
            let vk_hex = parts.next().ok_or_else(|| bad("worker missing verifying key hex"))?;
            let vk = decode_verifying_key_hex(vk_hex).map_err(|e| bad(&e))?;
            me.addrs.push(addr.to_string());
            me.keys.push(vk);
        }
        Ok(me)
    }

    /// `base` with this fleet's operator identity as the client credential.
    pub fn pool_options(&self, base: PoolOptions) -> PoolOptions {
        PoolOptions { client_auth: Some(self.operator.clone()), ..base }
    }

    /// Return the pinned `(addr, Ed448VerifyingKey)` roster for [`TcpStripPool::connect_pinned`].
    pub fn pinned(&self) -> Vec<(String, Ed448VerifyingKey)> {
        self.addrs
            .iter()
            .cloned()
            .zip(self.keys.iter().copied())
            .collect()
    }

    pub fn len(&self) -> usize {
        self.children.len()
    }

    pub fn is_empty(&self) -> bool {
        self.children.is_empty()
    }

    /// Kill worker `task` and reap it.
    pub fn kill(&mut self, task: usize) {
        let _ = self.children[task].kill();
        let _ = self.children[task].wait();
    }

    pub fn pids(&self) -> Vec<u32> {
        self.children.iter().map(Child::id).collect()
    }
}

impl Drop for LocalWorkers {
    fn drop(&mut self) {
        for c in &mut self.children {
            let _ = c.kill();
            let _ = c.wait();
        }
    }
}

/// Spawn `faults.len()` local workers and connect a pinned `DRGNET01` [`TcpStripPool`] to them.
pub fn spawn_local_pool(
    faults: &[WorkerFaults],
    opts: PoolOptions,
) -> Result<(LocalWorkers, TcpStripPool), String> {
    let exe = sibling_worker_exe().map_err(|e| e.to_string())?;
    let workers = LocalWorkers::spawn(&exe, faults).map_err(|e| format!("spawning workers: {e}"))?;
    let pool = TcpStripPool::connect_pinned(&workers.pinned(), workers.pool_options(opts))
        .map_err(|e| format!("connecting to pinned workers: {e}"))?;
    pool.set_known_faulty(
        faults
            .iter()
            .enumerate()
            .filter(|(_, f)| f.is_faulty())
            .map(|(t, _)| t as u32)
            .collect(),
    );
    Ok((workers, pool))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{Read, Write};

    use dragons_breath_core::column_fountain::{query_context, SlashCert};
    use dregg_id::ed448::SECRET_KEY_LEN;
    use dregg_id::mlkem768::{CT_BYTES, EK_BYTES};
    use dregg_id::node::{DirectoryEntry, ROLE_ONION_RELAY};
    use dregg_id::slash::{verify_accused_signed_statement, FraudKind};
    use dregg_id::x448::X448_LEN;

    const CLIENT_HELLO_NO_AUTH_LEN: usize = 8 + X448_LEN + EK_BYTES + 32 + 1;
    const SERVER_HELLO_LEN: usize =
        NodeDescriptor::WIRE_LEN + X448_LEN + CT_BYTES + 32 + SIGNATURE_LEN;
    const CONFIRM_TAG_LEN: usize = 32;

    fn read_drgnet_frame_raw(r: &mut impl Read) -> io::Result<(u32, Vec<u8>)> {
        let mut len_buf = [0u8; 4];
        r.read_exact(&mut len_buf)?;
        let body_len = u32::from_le_bytes(len_buf);
        let mut ct = vec![0u8; body_len as usize + 16];
        r.read_exact(&mut ct)?;
        Ok((body_len, ct))
    }

    fn write_drgnet_frame_raw(w: &mut impl Write, body_len: u32, ct: &[u8]) -> io::Result<()> {
        w.write_all(&body_len.to_le_bytes())?;
        w.write_all(ct)?;
        w.flush()
    }

    fn spawn_single_worker(cfg: WorkerConfig) -> SocketAddr {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        std::thread::spawn(move || {
            let _ = serve_unauthenticated_dev(listener, cfg);
        });
        addr
    }

    #[test]
    fn write_once_load_refuses_overwrite_and_binds_strip_digest_over_drgnet01() {
        let sk = Ed448SigningKey::from_seed([0x55u8; SECRET_KEY_LEN]);
        let vk = sk.verifying_key();
        let cfg = WorkerConfig::new(0, sk);
        let op = cfg.descriptor.operator_id;
        let addr = spawn_single_worker(cfg);

        let mut xof = Xof::new(&[b"net-pool-write-once"]);
        let s1 = Mat::rand(4, 4, &mut xof);
        let s2 = Mat::rand(4, 4, &mut xof);
        assert_ne!(s1, s2);
        let q = Mat::rand(2, 4, &mut xof);
        let key = 42u64;

        // Client 1 completes pinned DRGNET01 handshake and loads `s1` under `key = 42`.
        let s = TcpStream::connect(addr).unwrap();
        let mut ch1 = drgnet_connect_pinned(s, op, Some(vk), None).unwrap();
        let (rk, rp) = ch1.recv_frame().unwrap();
        assert_eq!((rk, rp.as_slice()), (WORKER_READY, &0u32.to_le_bytes()[..]));

        let mut load1 = key.to_le_bytes().to_vec();
        put_mat(&mut load1, &s1);
        ch1.send_frame(LOAD, &load1).unwrap();
        let (k1, p1) = ch1.recv_frame().unwrap();
        assert_eq!(k1, LOADED);
        assert_eq!(p1, key.to_le_bytes());

        // Idempotent reload of identical `s1` succeeds.
        ch1.send_frame(LOAD, &load1).unwrap();
        let (k1b, _) = ch1.recv_frame().unwrap();
        assert_eq!(k1b, LOADED);

        // Attacker on Client 2 tries to overwrite `key = 42` with garbage `s2`: must be refused.
        let s_att = TcpStream::connect(addr).unwrap();
        let mut ch2 = drgnet_connect_pinned(s_att, op, Some(vk), None).unwrap();
        let _ = ch2.recv_frame().unwrap(); // WORKER_READY
        let mut load2 = key.to_le_bytes().to_vec();
        put_mat(&mut load2, &s2);
        ch2.send_frame(LOAD, &load2).unwrap();
        let (k2, p2) = ch2.recv_frame().unwrap();
        assert_eq!(k2, ERROR, "overwrite of existing key with different strip must return ERROR");
        assert!(String::from_utf8_lossy(&p2[32..]).contains("already bound"));

        // Client 1 queries `key = 42`: worker derives `query_context(7, &q)` itself and signs `strip_digest(&s1)`.
        let ctx = query_context(7, &q);
        let mut qpay = key.to_le_bytes().to_vec();
        qpay.extend_from_slice(&7u64.to_le_bytes());
        put_mat(&mut qpay, &q);
        ch1.send_frame(QUERY, &qpay).unwrap();
        let (ka, pa) = ch1.recv_frame().unwrap();
        assert_eq!(ka, ANSWER);
        let ans = decode_answer(&pa).unwrap();
        ans.verify(&vk).unwrap();
        assert_eq!(ans.context, ctx);
        assert_eq!(ans.strip_digest, strip_digest(&s1));
        assert_eq!(ans.to_mat(), ColumnFountain::respond(&s1, &q));
    }

    fn raw_client(
        addr: SocketAddr,
        op: OperatorId,
        vk: Ed448VerifyingKey,
        me: Option<&ClientIdentity>,
    ) -> io::Result<AuthenticatedChannel<TcpStream>> {
        let s = TcpStream::connect(addr)?;
        let mut ch = drgnet_connect_pinned(s, op, Some(vk), me.map(ClientIdentity::client_auth))
            .map_err(map_id_error)?;
        let (kind, _) = ch.recv_frame().map_err(map_id_error)?;
        if kind != WORKER_READY {
            return Err(bad("no WORKER_READY"));
        }
        Ok(ch)
    }

    fn load_frame(key: u64, strip: &Mat) -> Vec<u8> {
        let mut p = key.to_le_bytes().to_vec();
        put_mat(&mut p, strip);
        p
    }

    fn query_frame(key: u64, query_id: u64, q: &Mat) -> Vec<u8> {
        let mut p = key.to_le_bytes().to_vec();
        p.extend_from_slice(&query_id.to_le_bytes());
        put_mat(&mut p, q);
        p
    }

    /// A pinned worker refuses strangers outright; a directory worker lets any bonded client
    /// QUERY but only `load_operators` LOAD, so a squatter cannot bind the operator's strip key;
    /// the strip store and query cost are capped.
    #[test]
    fn worker_load_is_operator_only_and_store_and_query_are_capped() {
        let sk = Ed448SigningKey::from_seed([0x61u8; SECRET_KEY_LEN]);
        let vk = sk.verifying_key();
        let operator = ClientIdentity::operator(Ed448SigningKey::from_seed([0x62u8; SECRET_KEY_LEN]));
        let stranger = ClientIdentity::operator(Ed448SigningKey::from_seed([0x63u8; SECRET_KEY_LEN]));
        let mut xof = Xof::new(&[b"wp1-worker-auth"]);
        let strip = Mat::rand(4, 4, &mut xof);
        let garbage = Mat::rand(4, 4, &mut xof);

        // (a) Pinned operator mode: no handshake for anyone else; the operator loads and queries.
        let mut cfg = WorkerConfig::new(0, Ed448SigningKey::from_seed(*sk.as_seed()));
        cfg.limits = WorkerLimits {
            max_store_bytes: 2 * 4 * 16,
            max_strips: 8,
            max_query_rows: 3,
            max_query_macs: 1 << 20,
            ..WorkerLimits::default()
        };
        let op = cfg.descriptor.operator_id;
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = l.local_addr().unwrap();
        let (pin_op, pin_vk) = (operator.operator_id(), operator.verifying_key());
        std::thread::spawn(move || {
            let _ = serve_with_pinned_client(l, cfg, pin_op, Some(pin_vk));
        });
        assert!(raw_client(addr, op, vk, None).is_err(), "unauthenticated client got a session");
        assert!(raw_client(addr, op, vk, Some(&stranger)).is_err(), "unpinned client got a session");
        let mut ch = raw_client(addr, op, vk, Some(&operator)).unwrap();
        for key in [1u64, 2] {
            ch.send_frame(LOAD, &load_frame(key, &strip)).unwrap();
            assert_eq!(ch.recv_frame().unwrap().0, LOADED);
        }
        // Third 64-byte strip exceeds the 128-byte store.
        ch.send_frame(LOAD, &load_frame(3, &garbage)).unwrap();
        let (k, p) = ch.recv_frame().unwrap();
        assert_eq!(k, ERROR);
        assert_eq!(&p[32..], b"strip store full");
        // A 4-row query exceeds `max_query_rows = 3`; a 3-row query is answered.
        ch.send_frame(QUERY, &query_frame(1, 5, &Mat::rand(4, 4, &mut xof))).unwrap();
        let (k, p) = ch.recv_frame().unwrap();
        assert_eq!(k, ERROR);
        assert_eq!(&p[32..], b"query exceeds worker limits");
        ch.send_frame(QUERY, &query_frame(1, 6, &Mat::rand(3, 4, &mut xof))).unwrap();
        assert_eq!(ch.recv_frame().unwrap().0, ANSWER);

        // (b) Directory mode: both clients are bonded, only `operator` is a load operator.
        let epoch = 0u64;
        let mut cfg = WorkerConfig::new(0, Ed448SigningKey::from_seed(*sk.as_seed()));
        cfg.load_operators.insert(operator.operator_id());
        let entry = |d: NodeDescriptor| DirectoryEntry { descriptor: d, bonded_dregg: 1_000, mlkem768_ek: None };
        let dir = Arc::new(
            EpochDirectory::new(
                epoch,
                vec![entry(cfg.descriptor), entry(operator.descriptor), entry(stranger.descriptor)],
            )
            .unwrap(),
        );
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = l.local_addr().unwrap();
        std::thread::spawn(move || {
            let _ = serve_with_directory(l, cfg, dir);
        });
        let mut squatter = raw_client(addr, op, vk, Some(&stranger)).unwrap();
        squatter.send_frame(LOAD, &load_frame(9, &garbage)).unwrap();
        let (k, p) = squatter.recv_frame().unwrap();
        assert_eq!(k, ERROR);
        assert_eq!(&p[..8], &9u64.to_le_bytes());
        assert_eq!(&p[32..], b"LOAD requires an authorized operator");
        // The squatter's attempt bound nothing: the operator's LOAD of key 9 succeeds.
        let mut ch = raw_client(addr, op, vk, Some(&operator)).unwrap();
        ch.send_frame(LOAD, &load_frame(9, &strip)).unwrap();
        assert_eq!(ch.recv_frame().unwrap().0, LOADED);
        // A bonded non-operator may still QUERY what the operator loaded.
        let q = Mat::rand(2, 4, &mut xof);
        squatter.send_frame(QUERY, &query_frame(9, 1, &q)).unwrap();
        let (k, p) = squatter.recv_frame().unwrap();
        assert_eq!(k, ANSWER);
        assert_eq!(decode_answer(&p).unwrap().to_mat(), ColumnFountain::respond(&strip, &q));
    }

    /// One worker that refuses its strip is one missing answer, not a failed load; a load nobody accepts fails.
    #[test]
    fn a_worker_that_refuses_its_strip_does_not_stop_the_fleet() {
        let fleet = |full: &[u32]| {
            let endpoints: Vec<(SocketAddr, Ed448VerifyingKey)> = (0..3u32)
                .map(|task| {
                    let sk = Ed448SigningKey::from_seed([0x71 + task as u8; SECRET_KEY_LEN]);
                    let vk = sk.verifying_key();
                    let mut cfg = WorkerConfig::new(task, sk);
                    if full.contains(&task) {
                        cfg.limits.max_strips = 0;
                    }
                    (spawn_single_worker(cfg), vk)
                })
                .collect();
            TcpStripPool::connect_pinned(&endpoints, PoolOptions::default()).unwrap()
        };
        let mut xof = Xof::new(&[b"refused-load"]);
        let strips: Vec<Mat> = (0..3).map(|_| Mat::rand(4, 4, &mut xof)).collect();
        let q = Mat::rand(2, 4, &mut xof);

        let mut pool = fleet(&[1]);
        let mut device = pool.open(5, &|| strips.clone()).unwrap();
        let answers = device.answer_all(3, 1, &q, 3);
        let mut tasks: Vec<u32> = answers.iter().map(|a| a.task).collect();
        tasks.sort_unstable();
        assert_eq!(tasks, [0, 2]);
        for a in &answers {
            assert_eq!(a.to_mat(), ColumnFountain::respond(&strips[a.task as usize], &q));
        }

        let Err(err) = fleet(&[0, 1, 2]).open(5, &|| strips.clone()) else { panic!("no worker holds a strip") };
        assert!(err.contains("strip store full"), "{err}");
    }

    /// Connections above the cap are closed; a freed slot serves again.
    #[test]
    fn connections_above_the_cap_are_closed_until_one_ends() {
        let sk = Ed448SigningKey::from_seed([0x7a; SECRET_KEY_LEN]);
        let vk = sk.verifying_key();
        let mut cfg = WorkerConfig::new(0, sk);
        cfg.limits.max_connections = 1;
        let op = cfg.descriptor.operator_id;
        let addr = spawn_single_worker(cfg);
        let first = raw_client(addr, op, vk, None).unwrap();
        assert!(raw_client(addr, op, vk, None).is_err());
        drop(first);
        let end = Instant::now() + Duration::from_secs(10);
        while raw_client(addr, op, vk, None).is_err() {
            assert!(Instant::now() < end, "the slot was never freed");
            std::thread::sleep(Duration::from_millis(20));
        }
    }

    /// A droplet sealed for task `a` opens only under router `a`, and cannot be re-addressed
    /// by the dispatcher (task, tick and cohort are AAD).
    #[test]
    fn router_seal_is_task_scoped_and_not_readdressable() {
        let (keys, routers) = establish_task_routers(3).unwrap();
        let inner = b"droplet-for-task-1";
        let sealed = seal_for_router(&keys[1], 1, 40, 7, inner).unwrap();
        assert_eq!(routers[1].open(40, 7, &sealed).unwrap(), inner);
        assert!(routers[0].open(40, 7, &sealed).is_err(), "router 0 opened task 1's droplet");
        assert!(routers[2].open(40, 7, &sealed).is_err(), "router 2 opened task 1's droplet");
        assert!(routers[1].open(41, 7, &sealed).is_err(), "droplet replayed into another tick");
        assert!(routers[1].open(40, 8, &sealed).is_err(), "droplet replayed into another cohort");
        // Same key reused under another task id in the AAD is refused too.
        let forged = TaskRouter { task: 2, key: routers[1].key, opened: AtomicU64::new(0) };
        assert!(forged.open(40, 7, &sealed).is_err());
        assert_eq!(routers.iter().map(|r| r.opened.load(Ordering::Relaxed)).collect::<Vec<_>>(), [0, 1, 0]);
    }

    /// Signatures alone overflow the smallest cell class: opening a weight says so, instead of every query going
    /// unanswered. A class that holds one row still counts the queries whose answers would not fit.
    #[test]
    fn onion_pool_refuses_answers_larger_than_its_reply_cell() {
        let pool = |class| {
            let workers = vec![WorkerConfig::new(0, Ed448SigningKey::from_seed([0x7b; SECRET_KEY_LEN]))];
            let cfg = OnionPoolConfig { class, batch_size: 1, t_end: 100, ..OnionPoolConfig::default() };
            OnionWorkerPool::with_workers(workers, cfg).unwrap()
        };
        let mut xof = Xof::new(&[b"onion-oversized"]);
        let strips = vec![Mat::rand(2, 64, &mut xof)];
        let Err(err) = pool(CellClass::Small4KiB).open(1, &|| strips.clone()) else { panic!("4 KiB cannot hold it") };
        assert!(err.contains("Small4KiB"), "{err}");

        let mut onion = pool(CellClass::Stream40KiB);
        let mut dev = onion.open(1, &|| strips.clone()).unwrap();
        let answers = dev.answer_all(1, 1, &Mat::rand(1, 2, &mut xof), 1);
        assert_eq!(answers.len(), 1);
        assert_eq!(1 + encode_answer(&answers[0]).len(), onion_answer_bytes(1, 64));
        assert!(dev.answer_all(1, 2, &Mat::rand(400, 2, &mut xof), 1).is_empty());
        assert_eq!((onion.stats().oversized_queries, onion.stats().real_cells_sent), (1, 1));
    }

    /// `k + T = 3` droplets sprayed over three disjoint clusters of two workers through the
    /// live conveyor. Every task router opens exactly one droplet; none sees the three that
    /// determine `X` (the old single router opened all six cells).
    #[test]
    fn onion_pool_routers_each_see_one_droplet_never_k_plus_t() {
        let workers: Vec<WorkerConfig> = (0..6u32)
            .map(|t| WorkerConfig::new(t, Ed448SigningKey::from_seed([0x70 + t as u8; SECRET_KEY_LEN])))
            .collect();
        let keys: BTreeMap<u32, Ed448VerifyingKey> =
            workers.iter().map(|w| (w.task, w.key.verifying_key())).collect();
        let cfg = OnionPoolConfig {
            class: CellClass::Stream40KiB,
            batch_size: 4,
            cohort_id: 23,
            t_start: 0,
            t_end: 1000,
            faults: ConveyorFaults::default(),
            uplink_mode: OnionUplinkMode::CohortBatch,
        };
        let mut onion = OnionWorkerPool::with_workers(workers, cfg).unwrap();
        let mut xof = Xof::new(&[b"wp5-router-exposure"]);
        let w = Mat::rand(4, 6, &mut xof);
        let f = ColumnFountain::new(4, 6, 1).unwrap();
        let strips: Vec<Mat> = (0..6u32).map(|t| f.strip_for(&w, t)).collect();
        let mut dev = onion.open(5, &|| strips.clone()).unwrap();
        let clusters = [[0u32, 1], [2, 3], [4, 5]];
        for (i, cluster) in clusters.iter().enumerate() {
            let q = Mat::rand(2, 4, &mut xof);
            let qid = 100 + i as u64;
            let answers = dev.answer_subset(cluster, qid, &q, 2);
            assert_eq!(answers.len(), 2, "cluster {i} not answered");
            for a in &answers {
                a.verify(&keys[&a.task]).unwrap();
                assert_eq!(a.context, query_context(qid, &q));
                assert_eq!(a.to_mat(), ColumnFountain::respond(&strips[a.task as usize], &q));
            }
        }
        let exposure = onion.router_exposure();
        assert_eq!(exposure, vec![1; 6]);
        assert!(exposure.iter().all(|&e| e < clusters.len() as u64));
        // What the engine's weightless-ramp gate reads: no observer beyond the workers themselves.
        let domains = onion.observer_domains().expect("onion pool declares its observers");
        assert!(domains.is_empty());
        let clusters: Vec<Vec<u32>> = clusters.iter().map(|c| c.to_vec()).collect();
        assert_eq!(
            dragons_breath_core::grid::max_droplets_per_observer(&clusters, 3, Some(&domains)),
            1
        );
        assert_eq!(dragons_breath_core::grid::max_droplets_per_observer(&clusters, 3, None), 3);
    }

    #[test]
    fn epoch_locked_onion_pool_sends_one_cell_per_idle_or_active_tick() {
        let sk = Ed448SigningKey::from_seed([0x91u8; SECRET_KEY_LEN]);
        let vk = sk.verifying_key();
        let class = CellClass::Stream40KiB;
        let cfg = OnionPoolConfig {
            class,
            batch_size: 4,
            cohort_id: 24,
            t_start: 0,
            t_end: 1000,
            faults: ConveyorFaults::default(),
            uplink_mode: OnionUplinkMode::EpochLocked,
        };
        let mut onion = OnionWorkerPool::with_workers(vec![WorkerConfig::new(0, sk)], cfg).unwrap();
        let mut xof = Xof::new(&[b"epoch-locked-uplink"]);
        let w = Mat::rand(4, 6, &mut xof);
        let fountain = ColumnFountain::new(4, 6, 1).unwrap();
        let strip = fountain.strip_for(&w, 0);
        let mut device = onion.open(5, &|| vec![strip.clone()]).unwrap();

        assert_eq!(onion.send_idle_tick().unwrap(), 0);
        let query = Mat::rand(2, 4, &mut xof);
        let answer = device.answer(0, 77, &query).unwrap();
        answer.verify(&vk).unwrap();
        assert_eq!(answer.to_mat(), ColumnFountain::respond(&strip, &query));
        assert_eq!(onion.send_idle_tick().unwrap(), 2);

        let stats = onion.stats();
        assert_eq!(stats.ticks, 3);
        assert_eq!(stats.real_cells_sent, 1);
        assert_eq!(stats.cover_cells_sent, 2);
        assert_eq!(
            stats.forward_wire_bytes_per_tick,
            vec![class.forward_wire_bytes(); 3],
            "idle and active ticks must each carry exactly one uplink cell"
        );
    }

    #[test]
    fn drgnet01_pinned_handshake_rejects_wrong_key_bad_signature_and_mitm_tamper() {
        let sk_honest = Ed448SigningKey::from_seed([0x11u8; SECRET_KEY_LEN]);
        let vk_honest = sk_honest.verifying_key();
        let vk_other = Ed448SigningKey::from_seed([0x22u8; SECRET_KEY_LEN]).verifying_key();
        let cfg = WorkerConfig::new(0, sk_honest);
        let op_honest = cfg.descriptor.operator_id;
        let addr = spawn_single_worker(cfg);

        // 1. Wrong pinned verifying key must fail closed with PermissionDenied.
        let err = TcpStripPool::connect_pinned(&[(addr, vk_other)], PoolOptions::default())
            .err()
            .expect("mismatched pinned key must fail");
        assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);

        // 2. MITM proxy that flips 1 bit in DRGNET01 SERVER_HELLO Ed448 signature must fail closed.
        let bad_sig_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let bad_sig_addr = bad_sig_listener.local_addr().unwrap();
        std::thread::spawn(move || {
            let (mut cli, _) = bad_sig_listener.accept().unwrap();
            let mut srv = TcpStream::connect(addr).unwrap();
            let mut chello = vec![0u8; CLIENT_HELLO_NO_AUTH_LEN];
            cli.read_exact(&mut chello).unwrap();
            srv.write_all(&chello).unwrap();
            let mut shello = vec![0u8; SERVER_HELLO_LEN];
            srv.read_exact(&mut shello).unwrap();
            let last = shello.len() - 1;
            shello[last] ^= 0x01; // flip 1 bit in worker's Ed448 handshake signature
            let _ = cli.write_all(&shello);
        });
        let err = TcpStripPool::connect_pinned(&[(bad_sig_addr, vk_honest)], PoolOptions::default())
            .err()
            .expect("corrupted Ed448 handshake signature must fail");
        assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);

        // 3. Post-handshake MITM bit-flip on an encrypted DRGNET01 frame must fail AEAD.
        let mitm_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mitm_addr = mitm_listener.local_addr().unwrap();
        std::thread::spawn(move || {
            let (mut cli, _) = mitm_listener.accept().unwrap();
            let mut srv = TcpStream::connect(addr).unwrap();
            let mut chello = vec![0u8; CLIENT_HELLO_NO_AUTH_LEN];
            cli.read_exact(&mut chello).unwrap();
            srv.write_all(&chello).unwrap();
            let mut shello = vec![0u8; SERVER_HELLO_LEN];
            srv.read_exact(&mut shello).unwrap();
            cli.write_all(&shello).unwrap();
            let mut confirm = [0u8; CONFIRM_TAG_LEN];
            cli.read_exact(&mut confirm).unwrap();
            srv.write_all(&confirm).unwrap();
            // Forward WORKER_READY cleanly.
            let (l0, ct0) = read_drgnet_frame_raw(&mut srv).unwrap();
            write_drgnet_frame_raw(&mut cli, l0, &ct0).unwrap();
            // Forward LOAD cleanly, then flip 1 bit in worker's encrypted LOADED frame.
            let (l1, ct1) = read_drgnet_frame_raw(&mut cli).unwrap();
            write_drgnet_frame_raw(&mut srv, l1, &ct1).unwrap();
            let (l2, mut ct2) = read_drgnet_frame_raw(&mut srv).unwrap();
            ct2[0] ^= 0x80;
            let _ = write_drgnet_frame_raw(&mut cli, l2, &ct2);
        });
        let s = TcpStream::connect(mitm_addr).unwrap();
        let mut ch = drgnet_connect_pinned(s, op_honest, Some(vk_honest), None).unwrap();
        let _ = ch.recv_frame().unwrap(); // WORKER_READY
        let mut load = 1u64.to_le_bytes().to_vec();
        put_mat(&mut load, &Mat::zeros(2, 2));
        ch.send_frame(LOAD, &load).unwrap();
        let err = ch.recv_frame().map_err(map_id_error).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);
        assert!(err.to_string().contains("AEAD"));
    }

    #[test]
    fn wiretap_sees_only_drgnet01_ciphertext_and_no_raw_query_matrix_words() {
        let sk = Ed448SigningKey::from_seed([0x33u8; SECRET_KEY_LEN]);
        let vk = sk.verifying_key();
        let cfg = WorkerConfig::new(0, sk);
        let op = cfg.descriptor.operator_id;
        let real_addr = spawn_single_worker(cfg);

        let tap_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let tap_addr = tap_listener.local_addr().unwrap();
        let captured = Arc::new(Mutex::new(Vec::<Vec<u8>>::new()));
        let cap_clone = captured.clone();
        std::thread::spawn(move || {
            let (mut cli, _) = tap_listener.accept().unwrap();
            let mut srv = TcpStream::connect(real_addr).unwrap();
            // Relay DRGNET01 handshake
            let mut chello = vec![0u8; CLIENT_HELLO_NO_AUTH_LEN];
            cli.read_exact(&mut chello).unwrap();
            srv.write_all(&chello).unwrap();
            let mut shello = vec![0u8; SERVER_HELLO_LEN];
            srv.read_exact(&mut shello).unwrap();
            cli.write_all(&shello).unwrap();
            let mut confirm = [0u8; CONFIRM_TAG_LEN];
            cli.read_exact(&mut confirm).unwrap();
            srv.write_all(&confirm).unwrap();
            // Relay WORKER_READY
            let (lr, ctr) = read_drgnet_frame_raw(&mut srv).unwrap();
            write_drgnet_frame_raw(&mut cli, lr, &ctr).unwrap();
            // Relay LOAD + QUERY, recording ciphertext payloads
            for _ in 0..2 {
                let (l, ct) = read_drgnet_frame_raw(&mut cli).unwrap();
                cap_clone.lock().unwrap().push(ct.clone());
                write_drgnet_frame_raw(&mut srv, l, &ct).unwrap();
                let (rl, rct) = read_drgnet_frame_raw(&mut srv).unwrap();
                write_drgnet_frame_raw(&mut cli, rl, &rct).unwrap();
            }
        });

        let s = TcpStream::connect(tap_addr).unwrap();
        let mut ch = drgnet_connect_pinned(s, op, Some(vk), None).unwrap();
        let _ = ch.recv_frame().unwrap(); // WORKER_READY

        let strip = Mat::from_vec(8, 2, vec![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]);
        let mut load = 99u64.to_le_bytes().to_vec();
        put_mat(&mut load, &strip);
        ch.send_frame(LOAD, &load).unwrap();
        let (lk, _) = ch.recv_frame().unwrap();
        assert_eq!(lk, LOADED);

        let q = Mat::from_vec(2, 8, vec![
            0x11223344, 0x22334455, 0x33445566, 0x44556677,
            0x55667788, 0x66778899, 0x0708090A, 0x0B0C0D0E,
            0x12345678, 0x23456789, 0x3456789A, 0x456789AB,
            0x56789ABC, 0x6789ABCD, 0x01020304, 0x05060708,
        ]);
        let ctx = query_context(123, &q);
        let mut qpay = 99u64.to_le_bytes().to_vec();
        qpay.extend_from_slice(&123u64.to_le_bytes());
        put_mat(&mut qpay, &q);
        ch.send_frame(QUERY, &qpay).unwrap();
        let (ak, ap) = ch.recv_frame().unwrap();
        assert_eq!(ak, ANSWER);
        let ans = decode_answer(&ap).unwrap();
        assert_eq!(ans.context, ctx);
        assert_eq!(ans.to_mat(), ColumnFountain::respond(&strip, &q));

        let frames = captured.lock().unwrap();
        assert_eq!(frames.len(), 2);
        let mut raw_q_bytes = Vec::new();
        for &w in &q.d {
            raw_q_bytes.extend_from_slice(&w.to_le_bytes());
        }
        assert!(
            !frames[1].windows(raw_q_bytes.len()).any(|w| w == raw_q_bytes.as_slice()),
            "raw query matrix bytes must NEVER appear on the wire"
        );
        assert!(
            !frames[1].windows(ctx.len()).any(|w| w == ctx.as_slice()),
            "raw query context must NEVER appear in cleartext on the wire"
        );
    }

    #[test]
    fn connect_directory_enforces_role_asn_diversity_mutual_auth_and_fraud_proof() {
        let epoch = 7u64;
        let pq_root = [0x9Au8; 32];

        // Build 3 bonded ROLE_DROPLET_STRIP workers in distinct ASNs + 1 client identity.
        let mut w_cfgs = Vec::new();
        let mut entries = Vec::new();
        for task in 0..3u32 {
            let mut seed = [0xA0u8; SECRET_KEY_LEN];
            seed[0] = task as u8 + 1;
            let sk = Ed448SigningKey::from_seed(seed);
            let mut tag = [0u8; 16];
            tag[0] = task as u8 + 1;
            let desc = NodeDescriptor::sign_descriptor(
                &sk,
                X448Secret::generate().public_key(),
                [0u8; 32],
                pq_root,
                ExecutionDomain::BareMetal {
                    asn: 64600 + task,
                    operator_tag: tag,
                },
                ROLE_DROPLET_STRIP,
                epoch,
            );
            entries.push(DirectoryEntry {
                descriptor: desc,
                bonded_dregg: 5_000,
                mlkem768_ek: None,
            });
            let mut wc = WorkerConfig::with_descriptor(task, sk, desc);
            if task == 2 {
                wc.corrupt_prob = 1.0; // task 2 will corrupt answers for fraud proof test
            }
            w_cfgs.push(wc);
        }

        // Add a client entry in the directory for mutual authentication.
        let cli_sk = Ed448SigningKey::from_seed([0xCCu8; SECRET_KEY_LEN]);
        let cli_desc = NodeDescriptor::sign_descriptor(
            &cli_sk,
            X448Secret::generate().public_key(),
            [0u8; 32],
            [0x11u8; 32],
            ExecutionDomain::BareMetal {
                asn: 65001,
                operator_tag: [0xCCu8; 16],
            },
            ROLE_DROPLET_STRIP,
            epoch,
        );
        entries.push(DirectoryEntry {
            descriptor: cli_desc,
            bonded_dregg: 1_000,
            mlkem768_ek: None,
        });

        // Add a wrong-role worker (ROLE_ONION_RELAY only, missing ROLE_DROPLET_STRIP).
        let wrong_role_sk = Ed448SigningKey::from_seed([0xDDu8; SECRET_KEY_LEN]);
        let wrong_role_desc = NodeDescriptor::sign_descriptor(
            &wrong_role_sk,
            X448Secret::generate().public_key(),
            [0u8; 32],
            pq_root,
            ExecutionDomain::BareMetal {
                asn: 65002,
                operator_tag: [0xDDu8; 16],
            },
            ROLE_ONION_RELAY,
            epoch,
        );
        entries.push(DirectoryEntry {
            descriptor: wrong_role_desc,
            bonded_dregg: 5_000,
            mlkem768_ek: None,
        });

        // Add a same-ASN worker colliding with task 0's ASN (64600) to test diversity rejection.
        let dup_asn_sk = Ed448SigningKey::from_seed([0xEEu8; SECRET_KEY_LEN]);
        let dup_asn_desc = NodeDescriptor::sign_descriptor(
            &dup_asn_sk,
            X448Secret::generate().public_key(),
            [0u8; 32],
            pq_root,
            ExecutionDomain::BareMetal {
                asn: 64600,
                operator_tag: [0xEEu8; 16],
            },
            ROLE_DROPLET_STRIP,
            epoch,
        );
        entries.push(DirectoryEntry {
            descriptor: dup_asn_desc,
            bonded_dregg: 5_000,
            mlkem768_ek: None,
        });

        let dir = Arc::new(EpochDirectory::new(epoch, entries).unwrap());

        let mut addrs = Vec::new();
        for mut wc in w_cfgs {
            // The bonded client is also this fleet's operator, so it may LOAD.
            wc.load_operators.insert(cli_desc.operator_id);
            let l = TcpListener::bind("127.0.0.1:0").unwrap();
            addrs.push((l.local_addr().unwrap(), Some(wc.descriptor.operator_id)));
            let d = dir.clone();
            std::thread::spawn(move || {
                let _ = serve_with_directory(l, wc, d);
            });
        }

        // 1. Unauthenticated client must be rejected by server `ClientVerifyPolicy::Directory`.
        assert!(
            TcpStripPool::connect_directory(&addrs, &dir, CohortDiversity::strict(3), PoolOptions::default())
                .is_err(),
            "unauthenticated client must be rejected under ClientVerifyPolicy::Directory"
        );

        // 2. Authenticated client in directory succeeds with strict ASN/operator diversity.
        let opts = PoolOptions {
            client_auth: Some(Arc::new(ClientIdentity::new(cli_sk, cli_desc))),
            ..PoolOptions::default()
        };
        let mut pool =
            TcpStripPool::connect_directory(&addrs, &dir, CohortDiversity::strict(3), opts.clone())
                .expect("directory-verified mutual-auth pool must connect");
        assert_eq!(pool.len(), 3);
        let descs = pool.descriptors();
        assert_eq!(descs[&2].epoch, epoch);
        assert_eq!(descs[&2].pq_root, pq_root);

        // 3. Query the fleet, catch corrupt worker 2, and verify its on-chain DRGSLSH1 FraudProofEnvelope.
        let mut xof = Xof::new(&[b"dir-fraud-test"]);
        let w = Mat::rand(4, 4, &mut xof);
        let f = ColumnFountain::new(4, 4, 1).unwrap();
        let strips: Vec<Mat> = (0..3u32).map(|t| f.strip_for(&w, t)).collect();
        let mut dev = pool.open(1, &|| strips.clone()).unwrap();
        let q = Mat::rand(2, 4, &mut xof);
        let ctx = query_context(11, &q);
        let answers = dev.answer_all(3, 11, &q, 3);
        assert_eq!(answers.len(), 3);
        let cert = SlashCert::new(1, 1, ctx, 0, 2, answers);
        cert.verify(&pool.keys()).unwrap();
        cert.verify_against_strip(11, &q, &strips[2], &pool.keys()).unwrap();
        let env = cert.to_accused_fraud_envelope().unwrap();
        assert_eq!(env.stmt_a.kind, FraudKind::CorruptDropletStrip);
        assert_eq!(env.stmt_a.accused_operator, descs[&2].operator_id);
        env.verify().expect("on-chain DRGSLSH1 FraudProofEnvelope from live worker must verify");
        verify_accused_signed_statement(
            &env.accused_pk,
            &env.pq_root,
            &env.stmt_a,
            &env.sig_a,
            &cert.accused_response().unwrap().pq,
        )
        .unwrap();

        // 4. Worker missing ROLE_DROPLET_STRIP must be rejected by `connect_directory`.
        let l_wrong = TcpListener::bind("127.0.0.1:0").unwrap();
        let wrong_addr = l_wrong.local_addr().unwrap();
        let d_clone = dir.clone();
        std::thread::spawn(move || {
            let _ = serve_with_directory(
                l_wrong,
                WorkerConfig::with_descriptor(0, wrong_role_sk, wrong_role_desc),
                d_clone,
            );
        });
        let err = TcpStripPool::connect_directory(
            &[(wrong_addr, Some(wrong_role_desc.operator_id))],
            &dir,
            CohortDiversity::strict(1),
            opts.clone(),
        )
        .err()
        .expect("wrong-role node must fail closed");
        assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);

        // 5. Same-ASN cohort violating `max_per_domain_bucket = 1` must fail closed.
        let l_dup = TcpListener::bind("127.0.0.1:0").unwrap();
        let dup_addr = l_dup.local_addr().unwrap();
        let d_clone = dir.clone();
        std::thread::spawn(move || {
            let _ = serve_with_directory(
                l_dup,
                WorkerConfig::with_descriptor(1, dup_asn_sk, dup_asn_desc),
                d_clone,
            );
        });
        let err = TcpStripPool::connect_directory(
            &[addrs[0], (dup_addr, Some(dup_asn_desc.operator_id))],
            &dir,
            CohortDiversity::strict(2),
            opts,
        )
        .err()
        .expect("same-ASN cohort must fail diversity policy");
        assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);
    }

    #[test]
    fn hex_verifying_key_roundtrip_and_pinned_endpoint_parser() {
        let sk = Ed448SigningKey::from_seed([0x77u8; SECRET_KEY_LEN]);
        let vk = sk.verifying_key();
        let hex = encode_verifying_key_hex(&vk);
        assert_eq!(hex.len(), PUBLIC_KEY_LEN * 2);
        assert_eq!(decode_verifying_key_hex(&hex).unwrap(), vk);
        let spec = format!("127.0.0.1:9000@{hex}");
        let (addr, parsed) = parse_pinned_endpoint(&spec).unwrap();
        assert_eq!(addr, "127.0.0.1:9000");
        assert_eq!(parsed, vk);
        assert!(parse_pinned_endpoint("127.0.0.1:9000").is_err());
    }

    #[test]
    fn adversarial_client_cannot_induce_equivocation_or_context_substitution_on_honest_worker() {
        use dragons_breath_core::column_fountain::CertError;
        use dregg_id::slash::{check_equivocation_pair, verify_equivocation};

        let sk = Ed448SigningKey::from_seed([0x61u8; SECRET_KEY_LEN]);
        let vk = sk.verifying_key();
        let pq_root = [0x88u8; 32];
        let desc = NodeDescriptor::sign_descriptor(
            &sk,
            X448Secret::generate().public_key(),
            [0u8; 32],
            pq_root,
            ExecutionDomain::BareMetal {
                asn: 64700,
                operator_tag: [0x61; 16],
            },
            ROLE_DROPLET_STRIP,
            5,
        );
        let op = desc.operator_id;
        let cfg = WorkerConfig::with_descriptor(0, sk, desc);
        let addr = spawn_single_worker(cfg);

        let mut xof = Xof::new(&[b"adversarial-c1-h1"]);
        let s1 = Mat::rand(4, 4, &mut xof);
        let s2 = Mat::rand(4, 4, &mut xof);
        let q1 = Mat::rand(2, 4, &mut xof);
        let q2 = Mat::rand(2, 4, &mut xof);
        assert_ne!(s1, s2);
        assert_ne!(q1, q2);

        let connect = || {
            let s = TcpStream::connect(addr).unwrap();
            let mut ch = drgnet_connect_pinned(s, op, Some(vk), None).unwrap();
            let (rk, _) = ch.recv_frame().unwrap();
            assert_eq!(rk, WORKER_READY);
            ch
        };
        let mut ch1 = connect();
        let mut ch2 = connect();

        // Load two distinct strips under keys 1 and 2.
        for (k, strip) in [(1u64, &s1), (2u64, &s2)] {
            let mut load = k.to_le_bytes().to_vec();
            put_mat(&mut load, strip);
            ch1.send_frame(LOAD, &load).unwrap();
            assert_eq!(ch1.recv_frame().unwrap().0, LOADED);
        }

        let send_query = |ch: &mut AuthenticatedChannel<TcpStream>, key: u64, qid: u64, q: &Mat| {
            let mut p = key.to_le_bytes().to_vec();
            p.extend_from_slice(&qid.to_le_bytes());
            put_mat(&mut p, q);
            ch.send_frame(QUERY, &p).unwrap();
            let (k, body) = ch.recv_frame().unwrap();
            assert_eq!(k, ANSWER);
            let ans = decode_answer(&body).unwrap();
            ans.verify(&vk).unwrap();
            ans
        };

        // 1. C1 attempt (a): same query_id = 7, Q1 != Q2 on same strip key 1.
        let a1 = send_query(&mut ch1, 1, 7, &q1);
        let a2 = send_query(&mut ch1, 1, 7, &q2);
        assert_ne!(a1.worker_nonce, a2.worker_nonce);
        assert_ne!(a1.context, a2.context);
        assert_ne!(a1.session_id, a2.session_id);
        let stmt1 = a1.fraud_statement(a1.epoch, a1.session_id, &vk, a1.pq_root);
        let stmt2 = a2.fraud_statement(a2.epoch, a2.session_id, &vk, a2.pq_root);
        assert!(check_equivocation_pair(&stmt1, &stmt2).is_err());
        assert!(verify_equivocation(
            &vk,
            &pq_root,
            &stmt1,
            &dregg_id::ed448::Ed448Signature(a1.signature),
            &stmt2,
            &dregg_id::ed448::Ed448Signature(a2.signature),
        )
        .is_err());

        // 2. C1 attempt (b): same query_id = 7 AND identical Q1 across two connections & two strips S1 != S2.
        let a3 = send_query(&mut ch2, 2, 7, &q1);
        assert_eq!(a1.context, a3.context, "same (query_id, Q1) yields same query_context");
        assert_ne!(a1.worker_nonce, a3.worker_nonce, "worker monotonic nonce must differ across connections");
        assert_ne!(a1.session_id, a3.session_id, "session_id must differ despite identical (query_id, Q1)");
        let stmt3 = a3.fraud_statement(a3.epoch, a3.session_id, &vk, a3.pq_root);
        assert!(check_equivocation_pair(&stmt1, &stmt3).is_err());
        assert!(verify_equivocation(
            &vk,
            &pq_root,
            &stmt1,
            &dregg_id::ed448::Ed448Signature(a1.signature),
            &stmt3,
            &dregg_id::ed448::Ed448Signature(a3.signature),
        )
        .is_err());

        // 3. H1 attempt: try to frame honest answer `a1` (computed over Q1) against substituted query Q2 != Q1.
        let keys = BTreeMap::from([(0u32, vk)]);
        let fake_cert_q2 = SlashCert::new(1, 0, query_context(7, &q2), 0, 0, vec![a1.clone()]);
        assert_eq!(
            fake_cert_q2.verify_against_strip(7, &q2, &s1, &keys),
            Err(CertError::Context)
        );
        assert_eq!(
            fake_cert_q2.to_onchain_comp_fault_witness(7, &q2, &s1),
            Err(CertError::Context)
        );
        let real_cert_q1 = SlashCert::new(1, 0, query_context(7, &q1), 0, 0, vec![a1.clone()]);
        assert_eq!(
            real_cert_q1.verify_against_strip(7, &q1, &s1, &keys),
            Err(CertError::NotBlamed)
        );
        assert_eq!(
            real_cert_q1.to_onchain_comp_fault_witness(7, &q1, &s1),
            Err(CertError::NotBlamed)
        );
        assert_eq!(a1.to_onchain_freivalds_fault_witness(), Err(CertError::NotBlamed));

        // 4. H1 + C1 on OnionWorkerPool exit path too.
        let onion_sk = Ed448SigningKey::from_seed([0x62u8; SECRET_KEY_LEN]);
        let onion_vk = onion_sk.verifying_key();
        let onion_cfg = OnionPoolConfig {
            class: CellClass::Stream40KiB,
            batch_size: 4,
            cohort_id: 19,
            t_start: 0,
            t_end: 1000,
            faults: ConveyorFaults::default(),
            uplink_mode: OnionUplinkMode::CohortBatch,
        };
        let mut onion = OnionWorkerPool::with_workers(
            vec![WorkerConfig::new(0, onion_sk)],
            onion_cfg,
        )
        .unwrap();
        let mut dev1 = onion.open(1, &|| vec![s1.clone()]).unwrap();
        let mut dev2 = onion.open(2, &|| vec![s2.clone()]).unwrap();
        let o1 = dev1.answer(0, 7, &q1).unwrap();
        let o2 = dev2.answer(0, 7, &q1).unwrap();
        o1.verify(&onion_vk).unwrap();
        o2.verify(&onion_vk).unwrap();
        assert_eq!(o1.context, query_context(7, &q1));
        assert_ne!(o1.worker_nonce, o2.worker_nonce);
        assert_ne!(o1.session_id, o2.session_id);
        let oc = SlashCert::new(1, 0, query_context(7, &q2), 0, 0, vec![o1.clone()]);
        assert_eq!(oc.to_onchain_comp_fault_witness(7, &q2, &s1), Err(CertError::Context));
        let oc_ok = SlashCert::new(1, 0, query_context(7, &q1), 0, 0, vec![o1]);
        assert_eq!(oc_ok.to_onchain_comp_fault_witness(7, &q1, &s1), Err(CertError::NotBlamed));
    }
}
