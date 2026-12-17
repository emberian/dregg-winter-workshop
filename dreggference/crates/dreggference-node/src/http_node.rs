// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real HTTP/1.1 `Keep-Alive` + Persistent Multiplexed Binary (`DRGBIN01`) transport for `dreggference-node`:
//! - [`WorkerHttpServer`] (`dreggference-node serve`): bounded thread pool (`0` per-request thread spawns),
//!   persistent HTTP/1.1 `Keep-Alive` (`application/json` & `application/octet-stream` `DRGBIN01`) AND raw
//!   multiplexed `DRGBIN01` TCP framing, wavefront background `ksk` pre-staging (`H' * vec(ksk)` off the
//!   critical path), `b*`-only compact downlink (`0 B` of `Y`), multi-row packed `StreamReinsPIRe` with
//!   `Ed448` receipts and `Dispute58` open signatures, post-quantum `PayWord` tick verification, multi-matrix
//!   `ModelManifest` serving, per-escrow credit accounting, and `CLAIM_PQ_TAB_TICKS` settlement.
//! - [`HttpWorkerClient`]: pooled `TCP_NODELAY` `DRGBIN01` + HTTP/1.1 Keep-Alive driver.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{
    default_packed_block_cols, derive_epoch_stream_crs, ksk_upload_dispute58_root, pack_bits,
    packed_h_matrix_roots_ntt, unpack_bits, BsgsPrestagedMasks, BsgsPublicMask,
    BsgsSubringBatchQuery, BsgsSubringConfig, BsgsSubringKskUpload, BsgsSubringLayerParams,
    BsgsSubringServerLayer, KskUpload, PackedPrestagedMask,
    PackedStreamServerLayer, PrestagedMask, StreamLayerParams, StreamMaskPublic, StreamParams,
    StreamResponse, StreamServerLayer, STREAM_Q_BITS, STREAM_RING_N_MAX,
};
#[cfg(any(test, feature = "fault-injection"))]
use dark_pouw::stream_reinspire::Q_STREAM;
use dregg_id::ed448::{
    Ed448Signature, Ed448VerifyingKey, PUBLIC_KEY_LEN as ED448_PUBLIC_KEY_LEN,
    SIGNATURE_LEN as ED448_SIGNATURE_LEN,
};
use dreggference_sdk::pool_tab::pool_payword_chain;
use dreggference_sdk::pq_tab::{
    ix_claim_pq_tab_ticks, pq_tab_claim_checkpoints, pq_tab_pda, TabPayees, TabToken,
};
use dreggference_sdk::{anon_pool_pda, anon_pool_vault_pda, pool_nullifier_pda};
use dreggference_wire::anon_pool::{spend_ticket_nonce, AnonPoolState, PoolNullifierRecord};
use dreggference_wire::pool_spend::POOL_QUAD_DEPTH;
use dreggference_wire::receipt::{manifest_root, sha256, ManifestEntry};
use dreggference_wire::protocol::MAX_RECEIPT_FUTURE_SKEW_SLOTS;
use dreggference_wire::tab_escrow::{
    OpenPqTabArgs, PoolTabTerms, TabEscrow, TabEscrowStatus,
};
use dreggference_wire::col_dispute::dispute58::host::{
    build_w_mat_tree_from_ptq1_tiles, build_y58_tree,
};
use dreggference_wire::col_dispute::dispute58::{
    encode_packed_m_rows, off, CaseASubringShift, ScaleMode, DISPUTE58_STATE_LEN,
};
use dreggference_wire::tab_voucher::{
    AllowanceId, TabId, TabTickFrame, TabTickVerifier, TabTickVoucher,
};
use ed25519_dalek::{Signature, VerifyingKey};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use solana_address::Address;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_keypair::Keypair;
use solana_signer::Signer;

use crate::binwire::{
    decode_pay_tab_tick_req, encode_pay_tab_tick_req, DrgBinFrame, PackedEd448ReceiptBundle,
    PayTabTickBinResp, QueryBinReq, QueryCompactBinResp, QueryPackedCompactBinReq,
    QueryPackedCompactBinResp, SessionBind, SessionProof, StageKskBin, StagePackedKskBin,
    session_bind_message, DRGBIN_MAGIC,
    FLAG_COMPACT_BSTAR_ONLY, FLAG_HAS_D58_OPEN_SIGS, FLAG_HAS_ED448_RECEIPT, FLAG_MANIFEST_MATRIX,
    FLAG_PACKED_MULTI_ROW, OP_CLAIM_TAB, OP_ERROR, OP_INFO, OP_PAY_CHANNEL_VOUCHER, OP_PAY_TAB_TICK,
    OP_QUERY_COMPACT, OP_QUERY_PACKED_COMPACT, OP_RESP_BIT, OP_STAGE_KSK, OP_STAGE_PACKED_KSK, OP_STREAM_PARAMS,
};
use crate::chain::{
    derive_ata, missing_ata_ixs, AccountInfoSummary, ChainClient, RpcChainClient, ATA_CREATE_COMPUTE_UNITS,
};
use crate::channel::{
    decode_baggy_pk, hex_decode_fixed, hex_encode, AnonPoolLedger,
    AnonPoolPolicyConfig, PqTabWorker, MAX_POOL_BUNDLE_BYTES, MAX_POOL_PQ_SIG_BYTES,
};
use crate::connections::Permit;
use crate::worker_discovery::{
    HostedLayers, SignedWorkerAdvert, SignedWorkerAdvertJson, WorkerAdvertPayload,
};
use crate::defense_journal::DefenseJournal;
use crate::tab_journal::{TabJournal, TabRecord};
use crate::inference::{
    stream_query_from_bytes, Ptq1MatrixWorker, SecurityTier, StreamReinsPireServer,
};
use crate::court_watcher::{CaseDefenseSource, CourtWatcher, CourtWatcherConfig};
use crate::stream_dispute::{
    build_bsgs_stream_defense, build_stream_receipt_and_defense, packed_batch_defense,
    produce_packed_row_d58_sigs_and_defenses, PackedModelCommitments, SignedStreamReceipt,
    StreamModelCommitments, StreamWorkerDefense,
};
use crate::worker_ed448::{WorkerQueryAuth, WorkerSignerError, WorkerStreamReceipt};
pub use crate::worker_signer::WorkerEd448PersistentConfig;
use crate::worker_signer::{LocalWorkerSigner, WorkerSigner};
use crate::paychannel::{
    settle_due_channels, ChannelEntry, ChannelVoucherResponse,
    PayChannelRegistry, DEFAULT_CHANNEL_SETTLE_THRESHOLD,
};
use crate::NodeError;

const MAX_HTTP_BODY: usize = 32 * 1024 * 1024;
const WORKER_POOL_THREADS: usize = 16;
/// Default number of answered queries whose `Dispute58` defenses remain openable, matching the
/// native worker's per-session Y-ring quota. Smaller configured rings are refused at startup.
pub const DEFAULT_DEFENSE_CACHE_CAPACITY: usize = 4096;
const MIN_DEFENSE_CACHE_CAPACITY: usize = 4096;
/// Maximum base64 length of a `DRGDEL02` anonymous-pool bundle (`768 KiB` decoded).
const MAX_POOL_BUNDLE_B64_LEN: usize = MAX_POOL_BUNDLE_BYTES.div_ceil(3) * 4 + 4;
const MAX_POOL_PQ_SIG_B64_LEN: usize = MAX_POOL_PQ_SIG_BYTES.div_ceil(3) * 4 + 4;
/// Maximum concurrent background wavefront prestage threads per worker process.
const MAX_PRESTAGE_THREADS: usize = 8;
/// Maximum cached sessions / escrows per worker before refusing new entries (memory cap).
const MAX_SESSIONS: usize = 4096;
const MAX_TABS: usize = 4096;
/// How often the automatic PayChannel close watcher scans registered channels. At `400 ms` slots
/// this is far inside the `4,320`-slot close grace.
const CHANNEL_WATCH_POLL: Duration = Duration::from_secs(10);
/// Staged sessions one escrow may hold; staging past it drops that escrow's least recently used.
const MAX_SESSIONS_PER_TAB: usize = 256;
/// Staged sessions are bounded by their resident upload plus worst-case prestaged-mask bytes,
/// not merely by attacker-sized item counts.
const MAX_SESSION_BYTES_PER_TAB: usize = 32 << 20;
const MAX_SESSION_BYTES_TOTAL: usize = 512 << 20;
const MAX_DEFENSE_BYTES: usize = 512 << 20;
const MAX_PACKED_GEOMETRIES: usize = 4;
const MAX_CHAIN_RPC_CALLS: usize = 2;
/// Chain-RPC calls reserved for claims, which nothing a client sends can occupy: a flood of
/// registrations or pool opens cannot hold off the claim sweeper until an escrow expires.
const MAX_CLAIM_RPC_CALLS: usize = 2;
const CHAIN_SLOT_CACHE_TTL: Duration = Duration::from_secs(4);
const INITIAL_READ_TIMEOUT: Duration = Duration::from_secs(5);
const FRAME_READ_TIMEOUT: Duration = Duration::from_secs(30);
/// A persistent connection gets five seconds to begin its next request after the previous answer.
const KEEPALIVE_NEXT_REQ_TIMEOUT: Duration = Duration::from_secs(5);
/// Even a continuously active client must eventually release its pool thread and re-admit.
const MAX_CONNECTION_LIFETIME: Duration = Duration::from_secs(300);
/// Sessions an escrow may stage since its last verified tick: prestage compute is extended on
/// this much credit and no more.
const STAGE_CREDIT_SESSIONS: u32 = 16;
/// Queries one escrow may have executing at once, whatever addresses they arrive from.
const MAX_INFLIGHT_PER_TAB: u32 = 4;
/// Owner of the sessions staged without an escrow, which only a worker charging nothing admits.
const UNBILLED_TAB: TabId = [0u8; 32];
/// Unpaid queries a worker extends to a direct on-chain `TabEscrow`: one query of verify-before-pay
/// credit so `TcpDarkPouwWorkerBackend` releases `TabTickFrame`s strictly after `PreDecryptSketch`
/// passes (`0` ticks paid on a forged worker reply; opening a `TabEscrow` on-chain already costs a
/// 5,000-lamport tx fee + locked rent).
pub const TAB_CREDIT_QUERIES: u64 = 1;
/// Unpaid queries a worker extends to an escrow funded from an anonymous pool: none. The worker
/// paid to open it for an identity it cannot refuse again, so a verified tick covers every
/// answer, the first included, before the answer is computed.
pub const POOL_TAB_CREDIT_QUERIES: u64 = 0;
/// Slots after `expiry_slot + claim_grace_slots` before the payer can close an escrow
/// (`FINALIZE_TAB_EXPIRY` follows `INITIATE_TAB_EXPIRY` by this much). Past them the escrow may
/// be gone and the worker drops its verifier when the table is full.
const TAB_EXPIRY_FINALIZE_SLOTS: u64 = 150;
/// Slots before an escrow's last claim slot at which the worker stops serving it: an answer given
/// later could not be claimed before the payer refunds the escrow. Matches the claim sweeper's
/// default expiry margin, so every answer served is one the sweeper still claims.
const TAB_SERVE_MARGIN_SLOTS: u64 = 1_500;
/// How far one query's `seq` may jump past the escrow's last answered `seq`. Sequence numbers are
/// dense on an honest client; the bound stops one query from parking `last_seq` near `u64::MAX`.
const MAX_SEQ_ADVANCE: u64 = 1 << 20;
/// Timeout waiting for background wavefront prestage so a stalled/failed prestage never deadlocks.
const PRESTAGE_WAIT_TIMEOUT: Duration = Duration::from_secs(60);
/// Pool threads that may sleep on an unfinished prestage at once, one per escrow at most (every
/// unbilled session counts as one escrow). A query past the budget is refused with `503` and
/// `Retry-After` instead of holding a thread, so `WORKER_POOL_THREADS - MAX_PRESTAGE_WAITERS`
/// threads always remain for queries whose prestage is ready and for `/health`.
const MAX_PRESTAGE_WAITERS: usize = 4;
const _: () = assert!(MAX_PRESTAGE_WAITERS + 12 <= WORKER_POOL_THREADS);
/// Seconds a refused query is told to wait (`Retry-After`).
const PRESTAGE_RETRY_AFTER_SECS: u64 = 1;
const STATUS_UNAVAILABLE: &str = "503 Service Unavailable";
/// Error text of a query refused because its prestage is not ready and no waiter slot is free
/// (HTTP `503`; an `OP_ERROR` frame with exactly this payload on `DRGBIN01`). The query was not
/// charged and its sequence number is free: send it again.
pub const PRESTAGE_BUSY: &str = "prestage pending, retry after 1 s";
pub const STREAM_CRS: [u8; 32] = *b"dreggference/stream-reinspire/v1";

/// One refresh per worker. A cache miss during a refresh fails closed
/// immediately, so slow RPC cannot occupy the entire connection pool.
#[derive(Default)]
struct ChainSlotCache {
    value: Mutex<Option<(Instant, Option<u64>)>>,
    refresh: Mutex<()>,
}

impl ChainSlotCache {
    fn fresh(&self) -> Option<Option<u64>> {
        let (at, slot) = (*self.value.lock().unwrap_or_else(|e| e.into_inner()))?;
        let ttl = if slot.is_some() { CHAIN_SLOT_CACHE_TTL } else { Duration::from_millis(500) };
        (at.elapsed() < ttl).then_some(slot)
    }

    fn get(&self, read: impl FnOnce() -> Option<u64>) -> Option<u64> {
        if let Some(slot) = self.fresh() {
            return slot;
        }
        let _permit = match self.refresh.try_lock() {
            Ok(permit) => permit,
            Err(std::sync::TryLockError::WouldBlock) => return None,
            Err(std::sync::TryLockError::Poisoned(e)) => e.into_inner(),
        };
        // Another caller might have completed between the miss and admission.
        if let Some(slot) = self.fresh() {
            return slot;
        }
        let slot = read();
        *self.value.lock().unwrap_or_else(|e| e.into_inner()) = Some((Instant::now(), slot));
        slot
    }
}

/// Throttle disposal reads independently of serving. A successful observation
/// belongs to one journal operation. Never replay it during the cooldown.
#[derive(Default)]
struct DefenseClock(Mutex<Option<Instant>>);

impl DefenseClock {
    fn observe(&self, rpc: Option<&RpcChainClient>, program: &Address) -> u64 {
        let Some(rpc) = rpc else { return 0 };
        let Ok(mut last) = self.0.try_lock() else { return 0 };
        if last.is_some_and(|t| t.elapsed() < Duration::from_secs(60)) {
            return 0;
        }
        let slot = rpc.defense_retention_slot(program).unwrap_or(0);
        *last = Some(Instant::now());
        slot
    }
}

fn receipt_slot_at(current: u64, min_slot: u64) -> Result<u64, String> {
    let oldest = current.saturating_sub(MAX_RECEIPT_FUTURE_SKEW_SLOTS);
    let newest = current.saturating_add(MAX_RECEIPT_FUTURE_SKEW_SLOTS);
    if !(oldest..=newest).contains(&min_slot) {
        return Err(format!(
            "QAUTH min_slot {min_slot} outside worker slot window [{oldest}, {newest}]"
        ));
    }
    Ok(current.max(min_slot))
}

static ACTIVE_PRESTAGE_THREADS: AtomicUsize = AtomicUsize::new(0);
static ACTIVE_CHAIN_RPC_CALLS: AtomicUsize = AtomicUsize::new(0);
static ACTIVE_CLAIM_RPC_CALLS: AtomicUsize = AtomicUsize::new(0);

/// RAII counter slot for bounding background thread concurrency.
struct ThreadSlot(&'static AtomicUsize);

impl ThreadSlot {
    fn try_acquire(counter: &'static AtomicUsize, max: usize) -> Option<Self> {
        let mut cur = counter.load(Ordering::Acquire);
        loop {
            if cur >= max {
                return None;
            }
            match counter.compare_exchange_weak(cur, cur + 1, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => return Some(Self(counter)),
                Err(next) => cur = next,
            }
        }
    }
}

impl Drop for ThreadSlot {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Why a query did not get its prestaged mask.
enum PrestageWaitError {
    /// Not ready, and no waiter slot (or the wait ran out): retry.
    Busy,
    /// The prestage itself failed.
    Failed(String),
}

impl PrestageWaitError {
    fn into_http(self) -> (&'static str, String) {
        match self {
            Self::Busy => (STATUS_UNAVAILABLE, PRESTAGE_BUSY.to_string()),
            Self::Failed(msg) => ("400 Bad Request", msg),
        }
    }

    fn into_message(self) -> String {
        self.into_http().1
    }
}

/// One of the [`MAX_PRESTAGE_WAITERS`] slots, held by a pool thread while it sleeps on a prestage.
struct PrestageWaiter<'a> {
    waiting: &'a Mutex<BTreeSet<TabId>>,
    tab: TabId,
}

impl<'a> PrestageWaiter<'a> {
    fn try_acquire(waiting: &'a Mutex<BTreeSet<TabId>>, tab: TabId) -> Option<Self> {
        let mut set = waiting.lock().unwrap_or_else(|e| e.into_inner());
        if set.len() >= MAX_PRESTAGE_WAITERS || !set.insert(tab) {
            return None;
        }
        Some(Self { waiting, tab })
    }
}

impl Drop for PrestageWaiter<'_> {
    fn drop(&mut self) {
        self.waiting.lock().unwrap_or_else(|e| e.into_inner()).remove(&self.tab);
    }
}

/// The result of prestaging `matrix_idx`: at once when it is there, else after sleeping on it in
/// one of the waiter slots, else [`PrestageWaitError::Busy`].
fn wait_prestage_result<T: Clone>(
    waiting: &Mutex<BTreeSet<TabId>>,
    tab: TabId,
    prestaged: &(Mutex<BTreeMap<usize, Result<T, String>>>, Condvar),
    matrix_idx: usize,
) -> Result<T, PrestageWaitError> {
    let (lock, cv) = prestaged;
    let mut map = lock.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(res) = map.get(&matrix_idx) {
        return res.clone().map_err(PrestageWaitError::Failed);
    }
    let Some(_waiter) = PrestageWaiter::try_acquire(waiting, tab) else {
        return Err(PrestageWaitError::Busy);
    };
    let deadline = Instant::now() + PRESTAGE_WAIT_TIMEOUT;
    loop {
        let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
            return Err(PrestageWaitError::Busy);
        };
        let (next_map, _) = cv.wait_timeout(map, remaining).unwrap_or_else(|e| e.into_inner());
        map = next_map;
        if let Some(res) = map.get(&matrix_idx) {
            return res.clone().map_err(PrestageWaitError::Failed);
        }
    }
}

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
                    let mut guard = lock.lock().unwrap_or_else(|e| e.into_inner());
                    while guard.is_empty() && !cl.load(Ordering::Relaxed) {
                        guard = cv.wait(guard).unwrap_or_else(|e| e.into_inner());
                    }
                    guard.pop_front()
                };
                match item {
                    Some(job) => {
                        if std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| h(job))).is_err() {
                            eprintln!("[worker] connection handler panicked; pool thread remains live");
                        }
                    }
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
        let mut guard = lock.lock().unwrap_or_else(|e| e.into_inner());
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
    #[serde(default)]
    pub ed448_pubkey_hex: Option<String>,
}

fn default_one_u32() -> u32 {
    1
}

fn default_zero_digest_hex() -> String {
    hex_encode(&[0u8; 32])
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct StreamParamsWire {
    pub security_bits: u32,
    pub ring_n: usize,
    pub q_bits: u32,
    pub z_bits: u32,
    pub ell: usize,
    pub seed_hex: String,
    /// Genesis hash whose CRS domain this record belongs to (zero is the legacy local domain).
    #[serde(default = "default_zero_digest_hex")]
    pub cluster_genesis_hex: String,
    /// Rotation number of the CRS; clients must pin it along with the genesis.
    #[serde(default)]
    pub crs_epoch: u64,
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
        Self::from_server_at_epoch(tier, srv, &[0u8; 32], 0)
    }

    pub fn from_server_at_epoch(
        tier: SecurityTier,
        srv: &StreamReinsPireServer,
        cluster_genesis: &[u8; 32],
        crs_epoch: u64,
    ) -> Self {
        let lp = &srv.layer.public;
        Self {
            security_bits: tier.bits(),
            ring_n: lp.params.n,
            q_bits: lp.params.q_bits,
            z_bits: lp.params.z_bits,
            ell: lp.params.ell,
            seed_hex: hex_encode(&lp.seed),
            cluster_genesis_hex: hex_encode(cluster_genesis),
            crs_epoch,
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

    /// Decode the worker's record and check it as untrusted input: the ring profile, every range
    /// of the layer record (`delta_bits` in `4..=54`, shape caps, window, noise bound), a mask of
    /// exactly `blocks` ring elements of `ring_n` residues below `q`, and the mask digest.
    ///
    /// The result is self-consistent, not authentic: the worker wrote the mask and its digest. A
    /// caller must compare it with a record it derived or pinned itself
    /// ([`Self::to_layer_and_mask_from_weight`], or a `DRGSKT04` entry of its own build).
    ///
    /// `allow_insecure_test` admits a non-production ring only in a build with fault injection
    /// compiled in; a release build refuses it whatever the caller passes.
    pub fn to_layer_and_mask(
        &self,
        allow_insecure_test: bool,
    ) -> Result<(StreamLayerParams, StreamMaskPublic), NodeError> {
        let bad = |what: &str| NodeError::Serialization(format!("StreamReinsPIRe wire record: {what}"));
        let params = if self.ring_n == 2048 && self.security_bits == 80 {
            SecurityTier::Everyday80.stream_profile().params()
        } else if self.ring_n == 4096 && self.security_bits == 128 {
            SecurityTier::Standard128.stream_profile().params()
        } else if allow_insecure_test
            && cfg!(any(test, feature = "fault-injection"))
            && self.ring_n.is_power_of_two()
            && (4..=STREAM_RING_N_MAX).contains(&self.ring_n)
        {
            StreamParams::insecure_test(self.ring_n)
        } else {
            return Err(NodeError::Serialization(format!(
                "refusing non-production StreamReinsPIRe ring_n={}",
                self.ring_n
            )));
        };
        if (params.q_bits, params.z_bits, params.ell) != (self.q_bits, self.z_bits, self.ell) {
            return Err(bad("gadget parameters differ from the ring profile"));
        }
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
        lp.check_ranges()
            .map_err(|_| bad("layer field out of range"))?;
        if self.a1_b64.len() != lp.blocks() || self.a2_b64.len() != lp.blocks() {
            return Err(bad("mask block count"));
        }
        let a2 = self
            .a2_b64
            .iter()
            .map(|s| decode_u64_slice(s))
            .collect::<Result<Vec<_>, _>>()?;
        let mask = StreamMaskPublic { a1, a2 };
        if !mask.is_canonical(lp.params.n, lp.blocks()) {
            return Err(bad("mask ring length or residue >= q"));
        }
        if mask.digest(&lp.params, &lp.seed, lp.layer, &lp.w_digest) != lp.mask_digest {
            return Err(bad("mask digest"));
        }
        Ok((lp, mask))
    }

    /// The layer record and mask for a client that holds the weight `w`: both are derived locally
    /// with [`StreamServerLayer::setup`] under the pinned `crs` and `layer`, and the worker's wire
    /// record must equal them field for field and residue for residue. The returned pair is the
    /// local one. A worker that sends `A_1 + Delta * G` with a digest to match is refused here: the
    /// sketch binds `b*` only, and the decryption mask is otherwise the worker's to choose.
    pub fn to_layer_and_mask_from_weight(
        &self,
        allow_insecure_test: bool,
        crs: &[u8; 32],
        layer: u64,
        w: &IntWeight,
    ) -> Result<(StreamLayerParams, StreamMaskPublic), NodeError> {
        let (wire_lp, wire_mask) = self.to_layer_and_mask(allow_insecure_test)?;
        let differs = |what: &str| {
            NodeError::Serialization(format!(
                "worker StreamReinsPIRe record differs from the one derived from local weights: {what}"
            ))
        };
        if wire_lp.seed != *crs || wire_lp.layer != layer {
            return Err(differs("CRS or layer id"));
        }
        let (local, local_mask) =
            StreamServerLayer::setup(&wire_lp.params, crs, layer, w, wire_lp.max_rows)
                .map_err(|e| differs(&format!("local setup failed: {e:?}")))?;
        if local.public != wire_lp {
            return Err(differs("layer record"));
        }
        if local_mask != wire_mask {
            return Err(differs("mask A_1, A_2"));
        }
        Ok((local.public, local_mask))
    }

    /// Verify the deployment metadata as well as the derived matrix. A record from another epoch or
    /// cluster is refused before its `H'_W` or sketch is reused in this domain.
    pub fn to_layer_and_mask_from_weight_at_epoch(
        &self,
        allow_insecure_test: bool,
        base_crs: &[u8; 32],
        cluster_genesis: &[u8; 32],
        crs_epoch: u64,
        layer: u64,
        w: &IntWeight,
    ) -> Result<(StreamLayerParams, StreamMaskPublic), NodeError> {
        let wire_genesis = hex_decode_fixed::<32>(&self.cluster_genesis_hex)
            .map_err(NodeError::Serialization)?;
        if self.crs_epoch != crs_epoch || wire_genesis != *cluster_genesis {
            return Err(NodeError::Serialization(
                "worker StreamReinsPIRe record has a foreign cluster genesis or CRS epoch".into(),
            ));
        }
        let crs = derive_epoch_stream_crs(base_crs, cluster_genesis, crs_epoch);
        self.to_layer_and_mask_from_weight(allow_insecure_test, &crs, layer, w)
    }
}

/// Request payload for `POST /v1/tab/register`: ask the worker to read the `DRGTAB01` escrow at
/// `tab_hex` from the chain and start verifying its ticks.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TabRegisterRequest {
    pub tab_hex: String,
    /// Payer's Ed448 query key and Ed25519 authorization. Required for paid network escrows.
    #[serde(default)]
    pub qauth_ed448_pk_hex: Option<String>,
    #[serde(default)]
    pub qauth_payer_sig_hex: Option<String>,
}

/// Request payload for `POST /v1/channel/register`: read the `UserVault` at `vault_hex` and its
/// `PayChannel` `channel_id_hex` from the chain, validate both program-owned PDAs, and serve that
/// channel's cold Merkle PayWord vouchers.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ChannelRegisterRequest {
    pub vault_hex: String,
    pub channel_id_hex: String,
}

/// Request payload for `POST /v1/channel/voucher`: one wire-encoded cold Merkle PayWord voucher
/// (`DVCH0002`; the Merkle `PayChannel` voucher format).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ChannelVoucherRequest {
    pub voucher_hex: String,
}

/// Request payload for `POST /v1/tab/qauth-key`: the escrow's payer binds the Ed448 key whose
/// `WorkerQueryAuth` alone may spend the escrow.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TabQauthKeyRequest {
    pub tab_hex: String,
    /// `57 B` Ed448 public key.
    pub ed448_pk_hex: String,
    /// Ed25519 signature of the escrow's payer over [`qauth_key_bind_message`].
    pub payer_sig_hex: String,
}

/// What an escrow's payer signs to bind the Ed448 key of its query authorizations.
pub fn qauth_key_bind_message(tab: &TabId, ed448_pk: &[u8; ED448_PUBLIC_KEY_LEN]) -> [u8; 32] {
    sha256(&[b"DRGTAB/QAUTHKEY/v1", tab, ed448_pk])
}

/// Request payload for `POST /v1/tab/tick`: one `108 B` `DTIK0001` frame.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TabTickRequest {
    pub tick_hex: String,
}

/// Response payload for `POST /v1/tab/register` and `POST /v1/tab/tick`: the escrow's highest
/// verified tick and what it pays, both as the escrow numbers them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TabTickResponse {
    pub delta_ticks: u32,
    pub highest_tick: u32,
    pub accrued_payout: u64,
}

/// Request payload for `POST /v1/tab/claim`: land the worker's highest verified voucher of
/// `tab_hex` on chain.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TabClaimRequest {
    pub tab_hex: String,
    /// The operator token set with [`WorkerHttpServer::set_admin_token`]. A claim costs the
    /// worker transaction fees, so a worker without a token refuses every on-demand claim and
    /// claims only through its own sweeper ([`WorkerHttpServer::sweep_tab_claims`]).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub admin_token: Option<String>,
}

/// Shortest operator token [`WorkerHttpServer::set_admin_token`] accepts.
pub const MIN_ADMIN_TOKEN_LEN: usize = 32;

/// When the claim sweeper lands an escrow's verified ticks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabSweepPolicy {
    /// Claim once the unclaimed payout reaches this many atoms of the escrow's mint.
    pub min_claim_payout: u64,
    /// Claim any non-zero payout once the chain is this close to the escrow's last claim slot,
    /// after which the payer can refund it.
    pub expiry_margin_slots: u64,
}

/// What one escrow owes this worker beyond its last landed claim.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TabBacklog {
    pub tab_hex: String,
    pub address: String,
    /// The local payout estimate awaits a chain read after recovery or an
    /// interrupted submission. Automatic collection waits for reconciliation.
    #[serde(default)]
    pub reconciliation_pending: bool,
    /// Highest tick observed settled by this worker, including other submitters.
    pub claimed_tick: u32,
    pub highest_tick: u32,
    pub unit_price: u64,
    /// `(highest_tick - claimed_tick) * unit_price`, before the royalty / treasury split.
    pub unclaimed_payout: u64,
    pub last_claim_slot: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SweepDecision {
    Nothing,
    Defer,
    Claim,
}

/// Claim when the backlog reaches the policy threshold, or when any backlog is about to become
/// refundable to the payer (`slot` within `expiry_margin_slots` of the last claim slot).
fn sweep_due(b: &TabBacklog, slot: Option<u64>, policy: &TabSweepPolicy) -> SweepDecision {
    if b.reconciliation_pending {
        return SweepDecision::Defer;
    }
    if b.unclaimed_payout == 0 {
        return SweepDecision::Nothing;
    }
    let near_expiry = matches!(
        (slot, b.last_claim_slot),
        (Some(now), Some(last)) if now.saturating_add(policy.expiry_margin_slots) >= last
    );
    if b.unclaimed_payout >= policy.min_claim_payout || near_expiry {
        SweepDecision::Claim
    } else {
        SweepDecision::Defer
    }
}

/// Result of one [`WorkerHttpServer::sweep_tab_claims`] pass.
#[derive(Clone, Debug, Default)]
pub struct TabSweepReport {
    pub claimed: Vec<([u8; 32], TabClaimResponse)>,
    /// Escrows awaiting reconciliation or below threshold and far from expiry.
    pub deferred: usize,
    pub errors: Vec<([u8; 32], String)>,
}

/// Response payload for `POST /v1/tab/claim`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TabClaimResponse {
    /// The escrow's `settled_tick` after the claim.
    pub settled_tick: u32,
    /// Ticks this claim settled (`0` if the voucher was already settled).
    pub claimed_ticks: u32,
    /// Gross atomic units those ticks pay, before the royalty / treasury split.
    pub payout: u64,
    /// One `CLAIM_PQ_TAB_TICKS` checkpoint transaction per signature, in order.
    pub signatures: Vec<String>,
    pub compute_units: u64,
}

fn default_direct_funding_mode() -> String {
    "direct".into()
}

/// Request payload for `POST /v1/pool/deposit`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolDepositRequest {
    pub pool_id_hex: String,
    pub id_leaf_hex: String,
    pub amount: u64,
    #[serde(default = "default_direct_funding_mode")]
    pub funding_mode: String,
    #[serde(default)]
    pub qsag_spend_ix_b64: Option<String>,
    #[serde(default)]
    pub qsag_profile: Option<u8>,
}

/// Response payload for `POST /v1/pool/deposit`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolDepositResponse {
    pub pool_id_hex: String,
    pub pool_pda: String,
    pub pool_vault_pda: String,
    pub depth: u8,
    pub denomination: u64,
    pub leaf_index: u32,
    pub pool_root_hex: String,
    pub next_leaf_index: u32,
    /// `false` is a two-phase preparation response: submit the instruction, then repeat the request
    /// after confirmation. An unconfirmed response never changes the worker's tree or liability.
    pub confirmed: bool,
    pub deposit_ix_data_b64: String,
    /// On-chain 4-ary `TurboSHAKE256` `DRGPOOL4` root matching `INIT_ANON_POOL`/`DEPOSIT_ANON_POOL_LEAF`.
    #[serde(default)]
    pub quad_pool_root_hex: Option<String>,
}

/// One level of a 4-ary `TurboSHAKE256` `DRGPOOL4` Merkle inclusion path (`QuadStep`).
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct QuadStepWire {
    pub position: u8,
    pub siblings_hex: [String; 3],
}

/// Optional JSON request payload for `POST /v1/pool/merkle-proof`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolMerkleProofRequest {
    pub pool_id_hex: String,
    pub leaf_index: u32,
}

/// Response payload for `GET|POST /v1/pool/merkle-proof`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolMerkleProofResponse {
    pub pool_id_hex: String,
    pub depth: u8,
    pub denomination: u64,
    pub leaf_index: u32,
    /// Root matched by `merkle_sibs_hex`/`merkle_dirs`: automatically
    /// `checkpoint_root_covering(leaf_index)` once available (`4,096`-deposit eviction resistance),
    /// otherwise the fast-ring `current_root`.
    pub pool_root_hex: String,
    pub spend_ticket_nonce_hex: String,
    pub merkle_sibs_hex: Vec<String>,
    pub merkle_dirs: Vec<bool>,
    /// `true` when `pool_root_hex` is a checkpoint root (`4,096`-deposit lifetime).
    #[serde(default)]
    pub is_checkpoint_root: bool,
    /// Newest checkpoint root covering `leaf_index`, if one has been reached.
    #[serde(default)]
    pub checkpoint_root_hex: Option<String>,
    /// Live head root of the pool at response time.
    #[serde(default)]
    pub current_root_hex: Option<String>,
    /// On-chain 4-ary `TurboSHAKE256` `DRGPOOL4` root matched by `quad_path`.
    #[serde(default)]
    pub quad_pool_root_hex: Option<String>,
    #[serde(default)]
    pub quad_is_checkpoint_root: bool,
    #[serde(default)]
    pub quad_checkpoint_root_hex: Option<String>,
    #[serde(default)]
    pub quad_current_root_hex: Option<String>,
    /// 4-ary `TurboSHAKE256` `DRGPOOL4` inclusion path (`POOL_QUAD_DEPTH` steps) for on-chain `op 19`.
    #[serde(default)]
    pub quad_path: Option<Vec<QuadStepWire>>,
}

/// The `92 B` `PoolTabTerms` of an anonymous-pool open, as JSON.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolTabTermsWire {
    pub pay_root_hex: String,
    pub payer_pq_root_hex: String,
    pub max_ticks: u32,
    pub expiry_slot: u64,
    pub claim_grace_slots: u64,
    pub model_id: u64,
}

impl PoolTabTermsWire {
    pub fn from_terms(terms: &PoolTabTerms) -> Self {
        Self {
            pay_root_hex: hex_encode(&terms.pay_root),
            payer_pq_root_hex: hex_encode(&terms.payer_pq_root),
            max_ticks: terms.max_ticks,
            expiry_slot: terms.expiry_slot,
            claim_grace_slots: terms.claim_grace_slots,
            model_id: terms.model_id,
        }
    }

    pub fn to_terms(&self) -> Result<PoolTabTerms, String> {
        Ok(PoolTabTerms {
            pay_root: hex_decode_fixed::<32>(&self.pay_root_hex)?,
            payer_pq_root: hex_decode_fixed::<32>(&self.payer_pq_root_hex)?,
            max_ticks: self.max_ticks,
            expiry_slot: self.expiry_slot,
            claim_grace_slots: self.claim_grace_slots,
            model_id: self.model_id,
        })
    }
}

/// Request payload for `POST /v1/pool/open-tab`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolOpenTabRequest {
    pub pool_id_hex: String,
    /// Base64-encoded canonical `DRGDEL02` v4 `PoolDelegationBundle`, whose statement commits the
    /// escrow address of `terms` and binds per-deposit `Baggy` `pq_key_id` inside `id_leaf`.
    pub bundle_b64: String,
    /// Hex-encoded 64-byte per-deposit `Baggy` (`SHA3_128F`) public key (`pk_seed || pk_root`).
    /// Omitting it is refused fail-closed with `403 PqLegMissing`.
    #[serde(default)]
    pub pq_key_hex: Option<String>,
    /// Base64-encoded conjunctive `Baggy` (`SHA3_128F`) signature over
    /// `"DRGPOOL/ANON-PQ-LEG/v1" || pool_id || pq_key_id || nullifier || challenge`.
    /// Omitting it is refused fail-closed with `403 PqLegMissing`.
    #[serde(default)]
    pub pq_signature_b64: Option<String>,
    /// Escrow terms; the deposit is the pool denomination and `payer_pq_root` must equal `pq_key_id`.
    pub terms: PoolTabTermsWire,
    /// Fresh unlinkable refund owner pubkey (32-byte hex; defaults to `pk_chan` if omitted).
    #[serde(default)]
    pub refund_owner_hex: Option<String>,
    /// Slot the open is made at: the escrow must expire after it, and the off-chain
    /// `PoolNullifierRecord` is stamped with it.
    pub current_slot: u64,
    /// If this node has an RPC URL configured, submit `OPEN_ANON_POOL_TAB` on Solana, consuming
    /// the verified spend-proof stage `zk_stage_hex`.
    #[serde(default)]
    pub submit_onchain: bool,
    /// The spend-proof stage account (32-byte hex) in the pool's pinned verifier program: written
    /// by this worker's fee payer and cranked to verified for this open's claim. Required with
    /// `submit_onchain`; the chain refuses the open for any other stage.
    #[serde(default)]
    pub zk_stage_hex: Option<String>,
    /// Optional 4-ary `TurboSHAKE256` `DRGPOOL4` root proven by `zk_stage_hex` when submitting
    /// `OPEN_ANON_POOL_TAB` on-chain (`op 19`).
    #[serde(default)]
    pub quad_pool_root_hex: Option<String>,
}

impl PoolOpenTabRequest {
    /// Retain this address and the payer's QAUTH binding before submission.
    /// The delegation names the escrow even if no reply arrives. The
    /// address alone does not establish that the escrow exists.
    pub fn recovery_tab(&self) -> Result<TabId, String> {
        if self.bundle_b64.len() > MAX_POOL_BUNDLE_B64_LEN {
            return Err("oversized pool delegation".into());
        }
        let bytes = BASE64.decode(&self.bundle_b64).map_err(|e| e.to_string())?;
        let bundle = panzk_passkey::delegation::PoolDelegationBundle::from_bytes(&bytes)
            .map_err(|e| format!("decode pool delegation: {e:?}"))?;
        if bundle.pool.pool_id != hex_decode_fixed::<32>(&self.pool_id_hex)?
            || bundle.scope.channel_id != bundle.pool.channel_pda
        {
            return Err("pool or channel mismatch in delegation".into());
        }
        Ok(bundle.pool.channel_pda)
    }
}

/// Response payload for `POST /v1/pool/open-tab`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolOpenTabResponse {
    pub pool_id_hex: String,
    pub pool_pda: String,
    pub pool_vault_pda: String,
    pub nullifier_pda: String,
    /// The opened `DRGTAB01` escrow (base58) and the same address as hex.
    pub tab: String,
    pub tab_hex: String,
    /// The full `197 B` `OPEN_PQ_TAB` terms the escrow was opened with.
    pub open_args_hex: String,
    pub refund_owner_hex: String,
    pub chan_nym_hex: String,
    pub nullifier_hex: String,
    pub pool_root_hex: String,
    pub denomination: u64,
    pub spent_slot: u64,
    pub open_tab_ix_data_b64: String,
    /// The 32-byte statements root the pinned verifier's receipt must carry for this open (hex):
    /// what a spend proof for this claim is staged under.
    pub spend_statements_root_hex: String,
    #[serde(default)]
    pub tx_signature: Option<String>,
}

fn default_true() -> bool {
    true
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

// -----------------------------------------------------------------------------------------------
// Persistent HTTP/1.1 `Keep-Alive` Framing (`application/json` & `application/octet-stream`)
// -----------------------------------------------------------------------------------------------

#[derive(Debug)]
pub(crate) struct HttpReq {
    pub(crate) method: String,
    pub(crate) path: String,
    pub(crate) content_type: String,
    pub(crate) keep_alive: bool,
    pub(crate) body: Vec<u8>,
}

pub(crate) fn write_http_response(
    stream: &mut TcpStream,
    status: &str,
    content_type: &str,
    body: &[u8],
    keep_alive: bool,
) -> std::io::Result<()> {
    let conn = if keep_alive { "keep-alive" } else { "close" };
    let retry = if status == STATUS_UNAVAILABLE {
        format!("Retry-After: {PRESTAGE_RETRY_AFTER_SECS}\r\n")
    } else {
        String::new()
    };
    let header = format!(
        "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\n{retry}Connection: {conn}\r\n\r\n",
        body.len()
    );
    stream.write_all(header.as_bytes())?;
    stream.write_all(body)?;
    stream.flush()
}

pub(crate) fn read_http_request_keepalive<R: Read>(
    reader: &mut BufReader<R>,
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
    let mut content_len: Option<usize> = None;
    let mut content_type = String::new();
    let mut header_bytes = n;
    let mut header_count = 0usize;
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
        header_count += 1;
        if header_bytes > 32 * 1024 || header_count > 128 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "HTTP headers too large",
            ));
        }
        if let Some((k, v)) = line.split_once(':') {
            let k = k.trim();
            let v = v.trim();
            if k.eq_ignore_ascii_case("transfer-encoding") {
                // Fail closed on Transfer-Encoding (chunked/etc.) to prevent HTTP request smuggling.
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "Transfer-Encoding is not supported",
                ));
            } else if k.eq_ignore_ascii_case("content-length") {
                let len = v.parse::<usize>().map_err(|_| {
                    std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        "malformed Content-Length header",
                    )
                })?;
                if let Some(prev) = content_len {
                    if prev != len {
                        return Err(std::io::Error::new(
                            std::io::ErrorKind::InvalidData,
                            "conflicting duplicate Content-Length headers",
                        ));
                    }
                }
                content_len = Some(len);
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
    let content_len = content_len.unwrap_or(0);
    if content_len > MAX_HTTP_BODY {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "body exceeds 32 MiB limit",
        ));
    }
    // Read incrementally (never pre-allocate 32 MiB up front before receiving bytes, preventing
    // single-packet OOM DoS from stalled clients advertising a huge Content-Length).
    let mut body = Vec::with_capacity(content_len.min(64 * 1024));
    if content_len > 0 {
        let mut remaining = content_len;
        let mut chunk = [0u8; 16 * 1024];
        while remaining > 0 {
            let want = remaining.min(chunk.len());
            let got = reader.read(&mut chunk[..want])?;
            if got == 0 {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::UnexpectedEof,
                    "truncated HTTP request body",
                ));
            }
            body.extend_from_slice(&chunk[..got]);
            remaining -= got;
        }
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

/// A worker that holds its own keys: [`WorkerHttpServer::start`] opens them as a
/// [`LocalWorkerSigner`].
pub struct WorkerServerConfig {
    pub program_id: Address,
    pub model_id: u64,
    pub worker_keypair: Keypair,
    pub weights: Ptq1MatrixWorker,
    /// Optional additional matrices for multi-matrix `ModelManifest` serving (index `1..num_layers`).
    pub extra_matrices: Vec<Ptq1MatrixWorker>,
    pub security: SecurityTier,
    pub stream_params_override: Option<StreamParams>,
    /// Cluster genesis and rotation epoch of the public `A` matrices served by this worker.
    pub cluster_genesis: [u8; 32],
    pub crs_epoch: u64,
    pub fee_per_prompt: u64,
    pub rpc_url: Option<String>,
    /// Bounded FIFO ring of answered `Dispute58` defenses; must be at least `4,096`.
    pub defense_cache_capacity: usize,
    /// Optional crash-persistent Ed448 anti-equivocation signer opened via
    /// [`crate::worker_ed448::WorkerEd448Signer::open_persistent`]. Its journal path is also the
    /// base of the worker's `.defenses`, `.tabs` and `.channels` journals.
    pub ed448_signer: Option<WorkerEd448PersistentConfig>,
}

/// Everything a [`WorkerHttpServer`] needs except its keys, which
/// [`WorkerHttpServer::start_with_signer`] takes as a [`WorkerSigner`].
pub struct WorkerServeConfig {
    pub program_id: Address,
    pub model_id: u64,
    pub weights: Ptq1MatrixWorker,
    pub extra_matrices: Vec<Ptq1MatrixWorker>,
    pub security: SecurityTier,
    pub stream_params_override: Option<StreamParams>,
    pub cluster_genesis: [u8; 32],
    pub crs_epoch: u64,
    pub fee_per_prompt: u64,
    pub rpc_url: Option<String>,
    pub defense_cache_capacity: usize,
    /// Base path of the `.defenses`, `.tabs` and `.channels` journals (`None`: memory only). The
    /// worker holds `<base>.worker-lock` exclusively while it runs.
    pub journal_base: Option<PathBuf>,
}

/// Adversarial fault injection mode for packed multi-row `OP_QUERY_PACKED_COMPACT` testing.
#[cfg(any(test, feature = "fault-injection"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PackedCheatMode {
    /// Follow [`WorkerHttpServer::set_cheat_cell`] if configured, otherwise honest.
    None,
    /// Force honest packed execution on all matrices (overrides the cheat cell).
    Honest,
    /// Case A packing fault: corrupts `b*[row, col] += delta mod Q_STREAM` while keeping `Y` honest.
    CorruptBStar {
        matrix_idx: Option<usize>,
        row: usize,
        col: usize,
        delta: u64,
    },
    /// Case B matmul fault: corrupts BOTH `Y[row, col] += delta` AND `b*[row, col] += delta mod Q_STREAM`.
    CorruptYAndBStar {
        matrix_idx: Option<usize>,
        row: usize,
        col: usize,
        delta: u64,
    },
}

struct PackedMatrixServer {
    layer: PackedStreamServerLayer,
    w_mat_root: [u8; 32],
    h_mat_roots_per_row: Vec<[u8; 32]>,
    case_a_len: u32,
}

type PackedGeometryKey = (usize, usize);

struct PackedGeometry<V> {
    value: V,
    used: u64,
}

/// Four recently used shapes plus an operator-pinned subset. Client traffic can evict only an
/// unpinned shape; in-flight users keep their `Arc` alive if their shape leaves the cache.
struct PackedGeometryCache<V> {
    entries: BTreeMap<PackedGeometryKey, PackedGeometry<V>>,
    order: BTreeMap<u64, PackedGeometryKey>,
    pinned: BTreeSet<PackedGeometryKey>,
    clock: u64,
}

impl<V: Clone> PackedGeometryCache<V> {
    fn new() -> Self {
        Self {
            entries: BTreeMap::new(),
            order: BTreeMap::new(),
            pinned: BTreeSet::new(),
            clock: 0,
        }
    }

    fn get(&mut self, key: PackedGeometryKey) -> Option<V> {
        let entry = self.entries.get_mut(&key)?;
        self.order.remove(&entry.used);
        self.clock += 1;
        entry.used = self.clock;
        self.order.insert(self.clock, key);
        Some(entry.value.clone())
    }

    fn can_build(&self, key: PackedGeometryKey) -> bool {
        self.entries.contains_key(&key)
            || self.entries.len() < MAX_PACKED_GEOMETRIES
            || self.order.values().any(|key| !self.pinned.contains(key))
    }

    fn keys(&self) -> Vec<PackedGeometryKey> {
        self.entries.keys().copied().collect()
    }

    fn pin(&mut self, key: PackedGeometryKey, value: V) -> Result<(), String> {
        self.insert(key, value)?;
        self.pinned.insert(key);
        Ok(())
    }

    fn insert(&mut self, key: PackedGeometryKey, value: V) -> Result<(), String> {
        if self.entries.contains_key(&key) {
            self.get(key);
            return Ok(());
        }
        if self.entries.len() >= MAX_PACKED_GEOMETRIES {
            let victim = self
                .order
                .iter()
                .find(|(_, candidate)| !self.pinned.contains(candidate))
                .map(|(used, key)| (*used, *key))
                .ok_or_else(|| "all packed geometries are pinned by the operator".to_string())?;
            self.entries.remove(&victim.1);
            self.order.remove(&victim.0);
        }
        self.clock += 1;
        self.entries.insert(key, PackedGeometry { value, used: self.clock });
        self.order.insert(self.clock, key);
        Ok(())
    }
}

/// Wire payload for `POST /v1/stream/bsgs_session`: stage one acyclic `8x4` BSGS subring
/// session (`BsgsSubringKskUpload`) packing up to `T = 64` (`n = 2048`) or `T = 128` (`n = 4096`)
/// time-slots under one upload (`50.5x–101.1x` fewer key-switch digit NTTs).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BsgsSessionStageRequest {
    pub session_id: String,
    #[serde(default)]
    pub matrix_idx: usize,
    /// Base64 of `BsgsSubringKskUpload::to_bytes(&bsgs_config)`.
    pub ksk_b64: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tab_hex: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min_slot: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub payer_sig_hex: Option<String>,
}

/// Response payload for `POST /v1/stream/bsgs_session`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BsgsSessionStageResponse {
    pub session_id: String,
    pub matrix_idx: usize,
    pub ring_n: usize,
    pub d_feat: usize,
    pub b1: usize,
    pub b2: usize,
    pub t_slots: usize,
    pub k: usize,
    pub n_cols: usize,
    pub delta_bits: u32,
    pub msg_abs_max: i64,
    pub col_l1_max: u64,
    pub col_l2sq_max: u64,
    pub noise_bound: u64,
    pub w_digest_hex: String,
    pub mask_digest_hex: String,
    pub w_mat_root_hex: String,
    /// Single row-0 `H'_0` Dispute58 matrix root authenticating ALL `T` time-slots (`0` extra Merkle path bytes!).
    pub h0_mat_root_hex: String,
    pub ksk_root_hex: String,
    pub case_a_len: u32,
    /// Base64 of 58-bit packed single public decryption mask `A_pub`.
    pub a_pub_b64: String,
    pub digit_ntt_speedup_vs_s4_r8: f64,
}

impl BsgsSessionStageResponse {
    /// Reconstruct `(BsgsSubringLayerParams, BsgsPublicMask)` verified against the expected
    /// `(config, crs, layer_id)` on the client.
    pub fn to_layer_and_mask(
        &self,
        expected_cfg: &BsgsSubringConfig,
        expected_crs: &[u8; 32],
        expected_layer: u64,
    ) -> Result<(BsgsSubringLayerParams, BsgsPublicMask), NodeError> {
        if self.ring_n != expected_cfg.n
            || self.d_feat != expected_cfg.d_feat
            || self.b1 != expected_cfg.b1
            || self.b2 != expected_cfg.b2
            || self.t_slots != expected_cfg.t_slots()
        {
            return Err(NodeError::Serialization(
                "worker BSGS config disagrees with client config".into(),
            ));
        }
        let w_digest = hex_decode_fixed::<32>(&self.w_digest_hex).map_err(NodeError::Serialization)?;
        let mask_digest =
            hex_decode_fixed::<32>(&self.mask_digest_hex).map_err(NodeError::Serialization)?;
        let out_blocks = self.n_cols.div_ceil(expected_cfg.d_feat);
        let lp = BsgsSubringLayerParams {
            config: *expected_cfg,
            seed: *expected_crs,
            layer: expected_layer,
            k: self.k,
            n_cols: self.n_cols,
            k_tiles: self.k.div_ceil(expected_cfg.d_feat),
            out_blocks,
            delta_bits: self.delta_bits,
            msg_abs_max: self.msg_abs_max,
            col_l1_max: self.col_l1_max,
            col_l2sq_max: self.col_l2sq_max,
            noise_bound: self.noise_bound,
            w_digest,
            mask_digest,
        };
        lp.check_ranges()
            .map_err(|e| NodeError::Serialization(format!("invalid BSGS layer params: {e:?}")))?;
        let raw_mask = BASE64
            .decode(&self.a_pub_b64)
            .map_err(|e| NodeError::Serialization(format!("a_pub_b64 decode: {e}")))?;
        let flat = unpack_bits(&raw_mask, STREAM_Q_BITS, out_blocks * expected_cfg.n)
            .ok_or_else(|| NodeError::Serialization("truncated BSGS A_pub mask".into()))?;
        let a_pub: Vec<Vec<u64>> = flat.chunks_exact(expected_cfg.n).map(|c| c.to_vec()).collect();
        let mask = BsgsPublicMask { a_pub };
        if !mask.is_canonical(expected_cfg.n, out_blocks)
            || mask.digest(expected_cfg, expected_crs, expected_layer, &w_digest) != mask_digest
        {
            return Err(NodeError::Serialization(
                "worker BSGS A_pub mask does not match mask_digest".into(),
            ));
        }
        Ok((lp, mask))
    }
}

/// Request payload for `POST /v1/stream/bsgs_query`: execute slice `[row_offset .. row_offset + active_rows)`
/// against a prestaged BSGS subring session.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BsgsQueryRequest {
    pub session_id: String,
    #[serde(default)]
    pub matrix_idx: usize,
    pub row_offset: usize,
    pub active_rows: usize,
    pub b_packed: Vec<i64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tab_hex: Option<String>,
    #[serde(default)]
    pub seq: u64,
    #[serde(default)]
    pub fee: u64,
    #[serde(default)]
    pub min_slot: u64,
    /// Mandatory Ed448 `WorkerQueryAuth` hex (`WORKER_QAUTH_WIRE_BYTES`) binding
    /// `(tab, seq, query_root, ksk_root, min_slot, fee)` before BSGS execution or receipt signing.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub qauth_hex: Option<String>,
}

/// Response payload for `POST /v1/stream/bsgs_query`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BsgsQueryResponse {
    pub session_id: String,
    pub matrix_idx: usize,
    pub row_offset: usize,
    pub active_rows: usize,
    pub n_cols: usize,
    pub b_star: Vec<u64>,
    pub y_root_hex: String,
    pub b_star_root_hex: String,
    pub h0_mat_root_hex: String,
    pub ksk_root_hex: String,
    pub worker_ed25519_hex: String,
    /// Base64 of canonical signed `SignedStreamReceipt::to_bytes()` (Ed25519 + ML-DSA-44).
    pub signed_receipt_b64: String,
}

/// Pre-committed single-use server VRF seed commitment returned by `GET /v1/chat/vrf_commit`
/// strictly before client prompts (`F1.1c`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ChatVrfCommitResponse {
    pub vrf_seq: u64,
    pub model: String,
    pub model_commitment_hex: String,
    pub vrf_server_commit_hex: String,
    pub prove_modes: Vec<String>,
}

/// OpenAI-compatible chat message for `POST /v1/chat/completions`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ChatMessage {
    pub role: String,
    pub content: String,
}

/// OpenAI-compatible chat completions request (`POST /v1/chat/completions`) with `--prove=stapled`
/// (`prove_mode: "stapled"`) support for Four-Russians ternary sumcheck + 1-uniform VRF proofs.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ChatCompletionsRequest {
    pub model: String,
    pub messages: Vec<ChatMessage>,
    #[serde(default)]
    pub max_tokens: Option<usize>,
    #[serde(default)]
    pub temperature_q16: Option<u32>,
    /// Proof mode: `"none"` (default) or `"stapled"` (attaches self-verifying `DRGSTPL1` bundle).
    #[serde(default)]
    pub prove_mode: Option<String>,
    /// Single-use VRF commitment sequence number returned by `GET /v1/chat/vrf_commit`
    /// (REQUIRED when `prove_mode == "stapled"`).
    #[serde(default)]
    pub vrf_seq: Option<u64>,
    /// Client 32-byte VRF nonce (hex) bound into the 1-uniform `TurboSHAKE256` inverse-CDF draw
    /// (REQUIRED and non-zero when `prove_mode == "stapled"`).
    #[serde(default)]
    pub client_nonce_hex: Option<String>,
    #[serde(default)]
    pub step_index: Option<u64>,
    #[serde(default)]
    pub include_ziv_bf16_cert: Option<bool>,
    /// Ship every projection's `PTQ1_0` group-scale table inside the stapled bundle. Off by
    /// default: a whole-pass verifier holds the model and resolves the tables by `scale_commit`.
    #[serde(default)]
    pub include_scale_tables: Option<bool>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ChatCompletionChoice {
    pub index: usize,
    pub message: ChatMessage,
    pub finish_reason: String,
}

/// Response payload for `POST /v1/chat/completions` carrying optional stapled `DRGSTPL1` proof.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ChatCompletionsResponse {
    pub id: String,
    pub object: String,
    pub model: String,
    pub prove_mode: String,
    pub selected_token: u32,
    pub choices: Vec<ChatCompletionChoice>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub model_commitment_hex: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vrf_server_commit_hex: Option<String>,
    /// Base64 of canonical `b"DRGSTPL1"` [`crate::verifiable_math::StapledInferenceBundle`] for step 0.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stapled_bundle_b64: Option<String>,
    /// Base64 `b"DRGSTPL1"` bundles for all generated steps when `max_tokens > 1`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub step_bundles_b64: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ziv_bf16_cert: Option<crate::verifiable_math::ZivFreivaldsRoundingCert>,
}

/// Startup-cached stapled model weights + `Standard128` `OuterLab71` commitments (`0` per-request weight re-hashing).
struct CachedStapledModel {
    model_name: String,
    model: Arc<crate::bonsai_engine::BonsaiGgufModel>,
    shared_cache: crate::bonsai_engine::SharedStapledWeightCache,
    model_commitment: [u8; 32],
}

/// Lazily-cached matrix-0 fallback `PackedFourRussiansTernary` + `OuterLab71` commitment.
struct CachedStapledMatrix0 {
    packed: Arc<bonsai_model::four_russians_sumcheck::PackedFourRussiansTernary>,
    weight_commit: bonsai_model::four_russians_sumcheck::WeightCommitment,
    model_commitment: [u8; 32],
}

/// A verified call chooses a private, per-invocation delivery ID. A new
/// invocation has a new ID even if it reuses every public request field.
#[derive(Serialize, Deserialize)]
struct ChatOperation<T> {
    #[serde(flatten)]
    request: T,
    #[serde(default)]
    delivery_id: Option<[u8; 32]>,
}

struct ChatReply {
    at: Instant,
    digest: blake3::Hash,
    bytes: Vec<u8>,
}

const MAX_CHAT_REDELIVERY_BYTES: usize = 32 << 20;
const CHAT_REDELIVERY_TTL: Duration = Duration::from_secs(30);

const MAX_PENDING_VRF_COMMITS: usize = 4096;

fn derive_ephemeral_vrf_nonce(master_seed: &[u8; 32], vrf_seq: u64) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key("dreggference/http/vrf-ephemeral-nonce/v1");
    h.update(master_seed);
    h.update(&vrf_seq.to_le_bytes());
    h.finalize().into()
}

pub(crate) fn derive_substep_vrf_nonce(ephemeral_nonce: &[u8; 32], sub_step: usize) -> [u8; 32] {
    if sub_step == 0 {
        return *ephemeral_nonce;
    }
    let mut h = blake3::Hasher::new_derive_key("dreggference/http/vrf-substep-nonce/v1");
    h.update(ephemeral_nonce);
    h.update(&(sub_step as u64).to_le_bytes());
    h.finalize().into()
}

struct BsgsMatrixServer {
    layer: BsgsSubringServerLayer,
    mask: BsgsPublicMask,
    w_mat_root: [u8; 32],
    h0_mat_root: [u8; 32],
    case_a_len: u32,
}

struct StagedBsgsSession {
    config: BsgsSubringConfig,
    ksk: BsgsSubringKskUpload,
    ksk_root: [u8; 32],
    prestaged: Mutex<BTreeMap<usize, Arc<BsgsPrestagedMasks>>>,
    prestage_lock: Mutex<()>,
    used_slots: Mutex<BTreeMap<usize, Vec<bool>>>,
}

struct MatrixSlot {
    weights: Ptq1MatrixWorker,
    stream: Option<Arc<StreamReinsPireServer>>,
    int_weight: Option<Arc<IntWeight>>,
    w_mat_root: Option<[u8; 32]>,
    packed: Mutex<PackedGeometryCache<Arc<PackedMatrixServer>>>,
    /// Serializes expensive geometry construction and rechecks the cache after waiting.
    packed_build: Mutex<()>,
    bsgs: Mutex<Option<Arc<BsgsMatrixServer>>>,
    bsgs_build: Mutex<()>,
}

struct StagedSession {
    uploads: Vec<KskUpload>,
    prestaged: Arc<(Mutex<BTreeMap<usize, Result<Arc<PrestagedMask>, String>>>, Condvar)>,
    started: Mutex<BTreeSet<usize>>,
}

struct StagedPackedSession {
    packed_rows: usize,
    explicit_block_cols: usize,
    upload: KskUpload,
    prestaged: Arc<(Mutex<BTreeMap<usize, Result<Arc<PackedPrestagedMask>, String>>>, Condvar)>,
    started: Mutex<BTreeSet<usize>>,
}

struct SessionSlot<S> {
    session: Arc<S>,
    /// `Dispute58` root of the staged key material.
    ksk_root: [u8; 32],
    /// Reserved resident bytes: uploads plus every mask this session may prestage.
    bytes: usize,
    /// Stamp of the last staging or query of this session.
    used: u64,
}

/// Staged sessions by `(escrow, session_id)`. A session can only be replaced through its own
/// escrow, and the table sheds the least recently used: unbilled sessions before any escrow's.
struct SessionTable<S> {
    slots: BTreeMap<(TabId, String), SessionSlot<S>>,
    /// Use order: stamp -> session.
    order: BTreeMap<u64, (TabId, String)>,
    clock: u64,
    bytes: usize,
}

impl<S> SessionTable<S> {
    fn new() -> Self {
        Self {
            slots: BTreeMap::new(),
            order: BTreeMap::new(),
            clock: 0,
            bytes: 0,
        }
    }

    /// The session `tab` staged as `session_id`, marked as used now.
    fn get(&mut self, tab: &TabId, session_id: &str) -> Option<Arc<S>> {
        let key = (*tab, session_id.to_string());
        let slot = self.slots.get_mut(&key)?;
        self.order.remove(&slot.used);
        self.clock += 1;
        slot.used = self.clock;
        let session = Arc::clone(&slot.session);
        self.order.insert(self.clock, key);
        Some(session)
    }

    /// Whether `tab` already staged exactly this key material as `session_id`.
    fn holds(&self, tab: &TabId, session_id: &str, ksk_root: &[u8; 32]) -> bool {
        self.slots
            .get(&(*tab, session_id.to_string()))
            .is_some_and(|slot| slot.ksk_root == *ksk_root)
    }

    fn of_tab(&self, tab: &TabId) -> impl Iterator<Item = (&(TabId, String), &SessionSlot<S>)> {
        let tab = *tab;
        self.slots
            .range((tab, String::new())..)
            .take_while(move |(key, _)| key.0 == tab)
    }

    fn least_recent_of_tab(&self, tab: &TabId) -> Option<(TabId, String)> {
        self.of_tab(tab)
            .min_by_key(|(_, slot)| slot.used)
            .map(|(key, _)| key.clone())
    }

    fn remove(&mut self, key: &(TabId, String)) {
        if let Some(slot) = self.slots.remove(key) {
            self.order.remove(&slot.used);
            self.bytes = self.bytes.saturating_sub(slot.bytes);
        }
    }

    fn bytes_of_tab(&self, tab: &TabId) -> usize {
        self.of_tab(tab).map(|(_, slot)| slot.bytes).sum()
    }

    fn insert(
        &mut self,
        tab: TabId,
        session_id: String,
        ksk_root: [u8; 32],
        session: Arc<S>,
        bytes: usize,
    ) -> Result<(), String> {
        if bytes > MAX_SESSION_BYTES_PER_TAB || bytes > MAX_SESSION_BYTES_TOTAL {
            return Err(format!("staged session reserves {bytes} bytes, above its byte budget"));
        }
        let key = (tab, session_id);
        if tab == UNBILLED_TAB
            && self
                .slots
                .get(&key)
                .is_some_and(|occupied| occupied.ksk_root != ksk_root)
        {
            return Err(
                "unbilled session_id is already occupied by different key material; choose a fresh name"
                    .into(),
            );
        }
        self.remove(&key);
        while (tab != UNBILLED_TAB && self.of_tab(&tab).count() >= MAX_SESSIONS_PER_TAB)
            || self.bytes_of_tab(&tab).saturating_add(bytes) > MAX_SESSION_BYTES_PER_TAB
        {
            match self.least_recent_of_tab(&tab) {
                Some(old) => self.remove(&old),
                None => break,
            }
        }
        while self.slots.len() >= MAX_SESSIONS
            || self.bytes.saturating_add(bytes) > MAX_SESSION_BYTES_TOTAL
        {
            let victim = self
                .least_recent_of_tab(&UNBILLED_TAB)
                .or_else(|| self.order.values().next().cloned());
            match victim {
                Some(old) => self.remove(&old),
                None => break,
            }
        }
        if self.bytes.saturating_add(bytes) > MAX_SESSION_BYTES_TOTAL {
            return Err("global staged-session byte budget exhausted".into());
        }
        self.clock += 1;
        self.order.insert(self.clock, key.clone());
        self.bytes += bytes;
        self.slots.insert(
            key,
            SessionSlot {
                session,
                ksk_root,
                bytes,
                used: self.clock,
            },
        );
        Ok(())
    }

    /// Charge `extra_bytes` of lazily prestaged matrix masks to an existing staged session,
    /// enforcing both per-tab (`MAX_SESSION_BYTES_PER_TAB`) and global (`MAX_SESSION_BYTES_TOTAL`)
    /// byte quotas and shedding other LRU victims (never evicting `key` itself).
    fn charge_extra_bytes(
        &mut self,
        tab: &TabId,
        session_id: &str,
        extra_bytes: usize,
    ) -> Result<(), String> {
        let key = (*tab, session_id.to_string());
        let Some(cur_slot_bytes) = self.slots.get(&key).map(|s| s.bytes) else {
            return Err("unknown staged session_id".into());
        };
        if cur_slot_bytes.saturating_add(extra_bytes) > MAX_SESSION_BYTES_PER_TAB
            || cur_slot_bytes.saturating_add(extra_bytes) > MAX_SESSION_BYTES_TOTAL
        {
            return Err(format!(
                "staged session would reserve {} bytes, above per-tab/global byte budget",
                cur_slot_bytes.saturating_add(extra_bytes)
            ));
        }
        while self.bytes_of_tab(tab).saturating_add(extra_bytes) > MAX_SESSION_BYTES_PER_TAB {
            let victim = self
                .of_tab(tab)
                .filter(|(k, _)| *k != &key)
                .min_by_key(|(_, slot)| slot.used)
                .map(|(k, _)| k.clone());
            match victim {
                Some(old) => self.remove(&old),
                None => {
                    return Err("per-tab staged-session byte budget exhausted".into());
                }
            }
        }
        while self.bytes.saturating_add(extra_bytes) > MAX_SESSION_BYTES_TOTAL {
            let victim = self
                .of_tab(&UNBILLED_TAB)
                .filter(|(k, _)| *k != &key)
                .min_by_key(|(_, slot)| slot.used)
                .map(|(k, _)| k.clone())
                .or_else(|| {
                    self.order
                        .values()
                        .find(|k| *k != &key)
                        .cloned()
                });
            match victim {
                Some(old) => self.remove(&old),
                None => {
                    return Err("global staged-session byte budget exhausted".into());
                }
            }
        }
        if let Some(slot) = self.slots.get_mut(&key) {
            slot.bytes = slot.bytes.saturating_add(extra_bytes);
            self.bytes = self.bytes.saturating_add(extra_bytes);
            Ok(())
        } else {
            Err("staged session disappeared while charging quota".into())
        }
    }
}

/// One registered `DRGTAB01` escrow: its tick verifier and what the worker has billed to it.
struct TabAccount {
    /// Verifies absolute ticks starting at the escrow's checkpoint at registration.
    verifier: TabTickVerifier,
    /// Highest tick landed on chain, initially the verifier's base tick.
    claimed_tick: u32,
    /// Reconcile a replayed voucher or interrupted submission before deciding
    /// how much remains worth collecting. Never change the billing baseline.
    refresh_claim: bool,
    /// The escrow account claims land on. The table is keyed by the escrow's `payword_id`, which
    /// is this address unless the escrow is pool-funded.
    address: Address,
    /// Fees of every query answered on this escrow since registration.
    answered_fee: u64,
    /// Sequence number of the latest query answered (`0` before the first).
    last_seq: u64,
    /// Ed25519 key of the escrow's payer, which signs the escrow's session binds.
    payer: Option<[u8; 32]>,
    /// Queries of this escrow executing now.
    in_flight: u32,
    /// Sessions staged since the escrow's last verified tick.
    staged_unpaid: u32,
    /// Unpaid queries this escrow is extended: [`TAB_CREDIT_QUERIES`], or
    /// [`POOL_TAB_CREDIT_QUERIES`] for a pool-funded escrow.
    credit_queries: u64,
    /// Last slot at which the escrow can still be claimed from (`None` for a verifier registered
    /// without its escrow account).
    last_claim_slot: Option<u64>,
    /// Ed448 key the escrow's payer bound with [`qauth_key_bind_message`]. Once set, every query
    /// billed to the escrow must carry a `WorkerQueryAuth` under this key.
    qauth_key: Option<[u8; ED448_PUBLIC_KEY_LEN]>,
    /// Escrow-account registrations are network-facing and must bind a key before any charge.
    qauth_required: bool,
    /// Serializes competing claims of this escrow so only one voucher submission path runs.
    claim_lock: Arc<Mutex<()>>,
}

/// Drop every idle escrow that can no longer be claimed from at `slot`. Returns how many went.
fn evict_expired_tabs(map: &mut BTreeMap<(TabId, AllowanceId), TabAccount>, slot: u64) -> usize {
    let before = map.len();
    map.retain(|_, acct| acct.in_flight > 0 || acct.last_claim_slot.is_none_or(|last| slot <= last));
    before - map.len()
}

/// Find the registered `DRGTAB01` escrow whose canonical on-chain PDA (`acct.address`) is `tab_pda`.
///
/// `tab_verifiers` stays keyed by `(escrow.payword_id, escrow.allowance_id)` so `DTIK0001` PayWord
/// ticks resolve in `O(log N)` while queries, `SessionBind`, `QAUTH`, and `StreamReceipt.tab`
/// bind to `tab_pda` (enabling `TabPayerProof` 10% slash recovery for pool-funded tabs too).
fn find_tab_by_address<'a>(
    map: &'a BTreeMap<(TabId, AllowanceId), TabAccount>,
    tab_pda: &[u8; 32],
) -> Option<(&'a (TabId, AllowanceId), &'a TabAccount)> {
    if let Some((k, a)) = map.range((*tab_pda, [0u8; 32])..=(*tab_pda, [0xFFu8; 32])).next() {
        if a.address.as_array() == tab_pda {
            return Some((k, a));
        }
    }
    map.iter().find(|(_, a)| a.address.as_array() == tab_pda)
}

fn find_tab_by_address_mut<'a>(
    map: &'a mut BTreeMap<(TabId, AllowanceId), TabAccount>,
    tab_pda: &[u8; 32],
) -> Option<((TabId, AllowanceId), &'a mut TabAccount)> {
    let key = find_tab_by_address(map, tab_pda).map(|(k, _)| *k)?;
    map.get_mut(&key).map(|a| (key, a))
}

impl TabAccount {
    /// The escrow's bill after one more query of `fee`, if its deposit and its credit bound
    /// (`credit_queries`) allow that query.
    fn billable(&self, fee: u64) -> Result<u64, (&'static str, String)> {
        let accrued = self
            .verifier
            .accrued_payout()
            .map_err(|e| ("500 Internal Server Error", e.to_string()))?;
        // The bill and accrued payout both start at registration. Claims during this
        // session advance claimed_tick but leave that billing baseline unchanged.
        let ticks = self.verifier.max_ticks() - self.verifier.base_tick();
        let deposit = u64::from(ticks).saturating_mul(self.verifier.unit_price());
        let billed = self.answered_fee.saturating_add(fee);
        if billed > deposit {
            return Err((
                "402 Payment Required",
                format!("escrow deposit {deposit} cannot cover {billed} billed"),
            ));
        }
        if billed > accrued.saturating_add(self.credit_queries.saturating_mul(fee)) {
            return Err((
                "402 Payment Required",
                format!(
                    "answered_fee {} exceeds accrued_payout {accrued}: pay the outstanding answer first",
                    self.answered_fee
                ),
            ));
        }
        Ok(billed)
    }

    /// Refuse an escrow the chain at `now` has carried inside the serving cutoff: an answer
    /// served now could not be claimed before the payer refunds the deposit.
    fn check_serving(&self, now: Option<u64>) -> Result<(), (&'static str, String)> {
        match (now, self.last_claim_slot) {
            (Some(now), Some(last)) if !serve_window_open(now, last) => Err((
                "410 Gone",
                format!("escrow can be claimed only until slot {last}; the chain is at {now}"),
            )),
            _ => Ok(()),
        }
    }

    fn highest_tick(&self) -> u32 {
        self.verifier.highest_tick()
    }

    /// What the escrow's highest verified tick pays in total, as the escrow numbers it.
    fn total_payout(&self) -> u64 {
        u64::from(self.highest_tick()).saturating_mul(self.verifier.unit_price())
    }
}

/// A refusal as an HTTP status line and message.
type HttpRefusal = (&'static str, String);

/// Where one payer's account lives: a registered `DRGTAB01` escrow, keyed as `tab_verifiers` is,
/// or a registered `PayChannel`, by its account address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PayerKey {
    Tab((TabId, AllowanceId)),
    Channel([u8; 32]),
}

/// The billing state of one payer, borrowed out of its account.
struct PayerBill<'a> {
    answered_fee: &'a mut u64,
    last_seq: &'a mut u64,
    in_flight: &'a mut u32,
    staged_unpaid: &'a mut u32,
}

/// An account queries and staged sessions are billed to: a `DRGTAB01` escrow ([`TabAccount`],
/// paid in arrears by `DTIK0001` ticks inside a credit bound) or a `PayChannel`
/// ([`ChannelEntry`], prepaid by `DVCH0002` Merkle vouchers). [`WorkerState::charge_tab`],
/// [`WorkerState::admit_session`] and the query-key binding run one set of sequence, in-flight,
/// authorization and coverage rules over either; only what pays differs.
trait PayerAccount {
    /// Refuse a payer this worker must not serve at chain slot `now`.
    fn check_serving(&self, now: Option<u64>) -> Result<(), HttpRefusal>;
    /// The payer's bill after one more charge of `fee`, if what it paid (and any credit) covers it.
    fn billable(&self, fee: u64) -> Result<u64, HttpRefusal>;
    fn bill(&mut self) -> PayerBill<'_>;
    /// Ed25519 key that signs the payer's session binds and its query-key binding.
    fn payer_key(&self) -> Option<[u8; 32]>;
    /// Whether every charge needs a bound query key.
    fn qauth_required(&self) -> bool;
    fn qauth_key(&self) -> Option<&[u8; ED448_PUBLIC_KEY_LEN]>;
    /// Bind (or with `None`, unbind) the query key and the payer's signature over it.
    fn set_qauth(&mut self, qauth: Option<([u8; ED448_PUBLIC_KEY_LEN], [u8; 64])>);
    /// Accept a standalone or session-bound `DTIK0001` frame and reset the staging allowance.
    fn accept_tab_tick(&mut self, tick: &TabTickFrame) -> Result<u32, String>;
}

impl PayerAccount for TabAccount {
    fn check_serving(&self, now: Option<u64>) -> Result<(), HttpRefusal> {
        TabAccount::check_serving(self, now)
    }

    fn billable(&self, fee: u64) -> Result<u64, HttpRefusal> {
        TabAccount::billable(self, fee)
    }

    fn bill(&mut self) -> PayerBill<'_> {
        PayerBill {
            answered_fee: &mut self.answered_fee,
            last_seq: &mut self.last_seq,
            in_flight: &mut self.in_flight,
            staged_unpaid: &mut self.staged_unpaid,
        }
    }

    fn payer_key(&self) -> Option<[u8; 32]> {
        self.payer
    }

    fn qauth_required(&self) -> bool {
        self.qauth_required
    }

    fn qauth_key(&self) -> Option<&[u8; ED448_PUBLIC_KEY_LEN]> {
        self.qauth_key.as_ref()
    }

    /// The escrow's binding signature lives in its `QAuthKey` journal record.
    fn set_qauth(&mut self, qauth: Option<([u8; ED448_PUBLIC_KEY_LEN], [u8; 64])>) {
        self.qauth_key = qauth.map(|(pk, _)| pk);
    }

    fn accept_tab_tick(&mut self, tick: &TabTickFrame) -> Result<u32, String> {
        let delta = self.verifier
            .verify_tick(tick)
            .map_err(|e| format!("TabTickVerifier rejected tick: {e}"))?;
        self.staged_unpaid = 0;
        Ok(delta)
    }
}

impl PayerAccount for ChannelEntry {
    /// A channel has no serving cutoff of its own: it is served until its owner requests close.
    fn check_serving(&self, _now: Option<u64>) -> Result<(), HttpRefusal> {
        match self.serving_refusal() {
            Some(why) => Err(("410 Gone", why)),
            None => Ok(()),
        }
    }

    fn billable(&self, fee: u64) -> Result<u64, HttpRefusal> {
        ChannelEntry::billable(self, fee).map_err(|e| ("402 Payment Required", e))
    }

    fn bill(&mut self) -> PayerBill<'_> {
        PayerBill {
            answered_fee: &mut self.answered_fee,
            last_seq: &mut self.last_seq,
            in_flight: &mut self.in_flight,
            staged_unpaid: &mut self.staged_unpaid,
        }
    }

    fn payer_key(&self) -> Option<[u8; 32]> {
        Some(self.owner())
    }

    /// Anyone who knows a channel's address could otherwise spend what its owner prepaid.
    fn qauth_required(&self) -> bool {
        true
    }

    fn qauth_key(&self) -> Option<&[u8; ED448_PUBLIC_KEY_LEN]> {
        ChannelEntry::qauth_key(self)
    }

    fn set_qauth(&mut self, qauth: Option<([u8; ED448_PUBLIC_KEY_LEN], [u8; 64])>) {
        ChannelEntry::set_qauth(self, qauth);
    }

    fn accept_tab_tick(&mut self, _tick: &TabTickFrame) -> Result<u32, String> {
        Err("a PayChannel is paid by DVCH0002 vouchers (OP_PAY_CHANNEL_VOUCHER), not session ticks".into())
    }
}

/// A query fee charged to a payer (an escrow or a `PayChannel`) before the query runs. Dropped
/// without [`Self::keep`] (the query failed), the charge and its sequence number are returned.
/// Dropping it either way frees the payer's execution slot.
struct TabCharge<'a> {
    state: &'a WorkerState,
    key: PayerKey,
    fee: u64,
    seq: u64,
    prev_seq: u64,
    kept: bool,
    /// The bill with this charge in it reached the payer's journal.
    persisted: bool,
}

impl TabCharge<'_> {
    fn keep(mut self) {
        self.kept = true;
    }

    /// Durably record the payer's bill with this charge in it. Runs before the answer leaves,
    /// so a restarted worker neither re-extends this credit nor accepts this `seq` again.
    fn persist(&mut self) -> Result<(), String> {
        if self.state.persist_bill(self.key)? {
            self.persisted = true;
        }
        Ok(())
    }
}

impl Drop for TabCharge<'_> {
    fn drop(&mut self) {
        let (kept, fee, seq, prev_seq) = (self.kept, self.fee, self.seq, self.prev_seq);
        let present = self
            .state
            .with_payer_key(self.key, |acct| {
                let bill = acct.bill();
                *bill.in_flight = bill.in_flight.saturating_sub(1);
                if !kept {
                    *bill.answered_fee = bill.answered_fee.saturating_sub(fee);
                    if *bill.last_seq == seq {
                        *bill.last_seq = prev_seq;
                    }
                }
            })
            .is_some();
        // A persisted bill that is refunded is superseded by the refunded one. If this write
        // fails too, a restart bills one unanswered query and skips its seq: the payer loses at
        // most one fee of credit, never a claimable tick.
        if present && self.persisted && !kept {
            if let Err(e) = self.state.persist_bill(self.key) {
                eprintln!("[worker] refunded bill not persisted: {e}");
            }
        }
    }
}

/// Where a retained defense sits in the answer it defends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DefenseSlot {
    /// Row `slot` of an answer of `rows` packed rows; `rows == 1` for an unpacked answer, whose
    /// one defense covers all of its `m_rows`.
    Row { rows: usize, slot: usize },
    /// The batch receipt of an answer of `rows > 1` packed rows.
    Batch { rows: usize },
}

/// The defense among `defs` (one answer's retained bundle) for a case naming `y_root` and the
/// shape `(m_rows, dim_k, dim_n)`. A packed answer of `R > 1` rows retains its `R` single-row
/// defenses in row order followed by its batch defense (`m_rows = R`).
fn locate_defense(
    defs: &[StreamWorkerDefense],
    y_root: &[u8; 32],
    m_rows: usize,
    dim_k: usize,
    dim_n: usize,
) -> Option<(DefenseSlot, StreamWorkerDefense)> {
    let i = defs.iter().position(|d| {
        d.m_rows == m_rows && d.dim_k == dim_k && d.dim_n == dim_n && d.y_tree.root() == *y_root
    })?;
    let batch_rows = defs
        .last()
        .map(|d| d.m_rows)
        .filter(|&r| r > 1 && defs.len() == r + 1 && defs[..r].iter().all(|d| d.m_rows == 1));
    let place = match batch_rows {
        Some(rows) if i == rows => DefenseSlot::Batch { rows },
        Some(rows) => DefenseSlot::Row { rows, slot: i },
        None => DefenseSlot::Row { rows: defs.len(), slot: i },
    };
    Some((place, defs[i].clone()))
}

struct DefenseCache {
    capacity: usize,
    entries: BTreeMap<([u8; 32], u64), Vec<StreamWorkerDefense>>,
    fifo: VecDeque<([u8; 32], u64)>,
    bytes: usize,
    max_bytes: usize,
}

impl DefenseCache {
    fn new(capacity: usize) -> Self {
        Self { capacity, entries: BTreeMap::new(), fifo: VecDeque::new(), bytes: 0, max_bytes: MAX_DEFENSE_BYTES }
    }

    fn defenses_bytes(defenses: &[StreamWorkerDefense]) -> Result<usize, String> {
        defenses.iter().try_fold(0usize, |total, d| {
            let mut bytes = total.checked_add(std::mem::size_of::<StreamWorkerDefense>())?;
            bytes = bytes.checked_add(d.ksk_rows.capacity().checked_mul(24)?)?;
            bytes = bytes.checked_add(d.y_tree.layers.capacity().checked_mul(24)?)?;
            bytes = bytes.checked_add(d.query_b.capacity().checked_mul(8)?)?;
            bytes = bytes.checked_add(d.y_row_major.capacity().checked_mul(8)?)?;
            for row in &d.ksk_rows {
                bytes = bytes.checked_add(24)?.checked_add(row.capacity().checked_mul(8)?)?;
            }
            for layer in &d.y_tree.layers {
                bytes = bytes.checked_add(24)?.checked_add(layer.capacity().checked_mul(32)?)?;
            }
            Some(bytes)
        }).ok_or_else(|| "defense byte geometry overflows".into())
    }

    fn insert(
        &mut self,
        key: ([u8; 32], u64),
        defenses: Vec<StreamWorkerDefense>,
    ) -> Result<(), String> {
        self.insert_with_eviction(key, defenses, true)
    }

    fn insert_retaining(
        &mut self,
        key: ([u8; 32], u64),
        defenses: Vec<StreamWorkerDefense>,
    ) -> Result<(), String> {
        self.insert_with_eviction(key, defenses, false)
    }

    fn insert_with_eviction(
        &mut self,
        key: ([u8; 32], u64),
        defenses: Vec<StreamWorkerDefense>,
        allow_evict: bool,
    ) -> Result<(), String> {
        let bytes = Self::defenses_bytes(&defenses)?;
        if bytes > self.max_bytes {
            return Err(format!("defense bundle reserves {bytes} bytes, above its byte budget"));
        }
        if let Some(old) = self.entries.get(&key) {
            let new_total = self
                .bytes
                .saturating_sub(Self::defenses_bytes(old)?)
                .saturating_add(bytes);
            if new_total > self.max_bytes {
                return Err("replacement defense would exceed the resident byte budget".into());
            }
            self.bytes = new_total;
            self.entries.insert(key, defenses);
            return Ok(());
        }
        while self.entries.len() >= self.capacity
            || self.bytes.saturating_add(bytes) > self.max_bytes
        {
            if !allow_evict {
                return Err(
                    "no durable defense journal: refusing to evict a still-defensible receipt"
                        .into(),
                );
            }
            let Some(oldest) = self.fifo.pop_front() else {
                return Err("defense cache eviction index is inconsistent".into());
            };
            if let Some(old) = self.entries.remove(&oldest) {
                self.bytes = self.bytes.saturating_sub(Self::defenses_bytes(&old)?);
            }
        }
        self.fifo.push_back(key);
        self.bytes += bytes;
        self.entries.insert(key, defenses);
        Ok(())
    }

    fn get(&self, key: &([u8; 32], u64)) -> Option<&Vec<StreamWorkerDefense>> {
        self.entries.get(key)
    }
}

struct WorkerState {
    program_id: Address,
    model_id: u64,
    /// Every key the worker signs with, in this process or behind a `signer-daemon` socket.
    signer: Arc<dyn WorkerSigner>,
    /// The operator's Solana address (its Ed25519 key).
    worker_address: Address,
    /// Exclusive lock over the companion journals of `journal_base`.
    _journal_lock: Option<std::fs::File>,
    stream_params: StreamParams,
    stream_crs: [u8; 32],
    cluster_genesis: [u8; 32],
    crs_epoch: u64,
    matrices: Vec<MatrixSlot>,
    manifest_root: [u8; 32],
    security: SecurityTier,
    fee_per_prompt: u64,
    rpc_url: Option<String>,
    /// One shared client/agent: clones reuse its connection pool instead of doing a TLS handshake
    /// for every chain read.
    rpc_client: Option<RpcChainClient>,
    chain_slot_cache: ChainSlotCache,
    defense_clock: DefenseClock,
    /// Serve pool opens that are not submitted on chain ([`WorkerHttpServer::set_offline_pool_open`]).
    #[cfg(any(test, feature = "fault-injection"))]
    offline_pool_open: AtomicBool,
    #[cfg(any(test, feature = "fault-injection"))]
    cheat_cell: Mutex<Option<(usize, usize)>>,
    #[cfg(any(test, feature = "fault-injection"))]
    bsgs_cheat_cell: Mutex<Option<(usize, usize)>>,
    #[cfg(any(test, feature = "fault-injection"))]
    packed_cheat: Mutex<PackedCheatMode>,
    bsgs_config: BsgsSubringConfig,
    sessions: Mutex<SessionTable<StagedSession>>,
    packed_sessions: Mutex<SessionTable<StagedPackedSession>>,
    bsgs_sessions: Mutex<SessionTable<StagedBsgsSession>>,
    // A per-worker, non-blocking permit. One chat generation at a time,
    // with at most one recent response retained for exact redelivery.
    chat_slot: Mutex<Option<ChatReply>>,
    unbilled_chat: AtomicBool,
    #[cfg(test)]
    drop_chat_reply: AtomicBool,
    #[cfg(test)]
    fail_next_tab_record: AtomicBool,
    stapled_model: Mutex<Option<Arc<CachedStapledModel>>>,
    stapled_matrix0_cache: Mutex<Option<Arc<CachedStapledMatrix0>>>,
    /// OS-seeded master VRF secret used only to derive single-use per-request nonces (`H(seed || seq)`).
    vrf_master_seed: Mutex<[u8; 32]>,
    vrf_next_seq: AtomicU64,
    vrf_issued_commits: Mutex<BTreeMap<u64, ([u8; 32], bonsai_model::four_russians_sumcheck::VrfServerCommitment)>>,
    /// `Dispute58` defenses of answered queries, in a bounded FIFO by `(tab, seq)`.
    packed_defense_cache: Mutex<DefenseCache>,
    defense_journal: Option<Mutex<DefenseJournal>>,
    /// Registrations, verified ticks and bills of the escrows served, replayed at start so a
    /// crash loses no claimable tick and resets no `last_seq` (installed after replay).
    tab_journal: Mutex<Option<TabJournal>>,
    /// Registered `UserVault`/`PayChannel` rails and their highest persisted cold Merkle vouchers.
    pay_channels: Mutex<PayChannelRegistry>,
    /// RAA PIR sketch databases the operator enabled ([`WorkerHttpServer::enable_raa_pir`]), by
    /// `(matrix_idx, packed_rows)`. Nothing is built on request: an unenabled pair is a 404.
    raa_pir: Mutex<BTreeMap<(usize, usize), Arc<crate::sketch_pir::RaaPirService>>>,
    tab_verifiers: Mutex<BTreeMap<(TabId, AllowanceId), TabAccount>>,
    anon_pools: Mutex<BTreeMap<[u8; 32], Arc<Mutex<AnonPoolLedger>>>>,
    /// Escrows with a pool thread asleep on a prestage ([`MAX_PRESTAGE_WAITERS`]).
    prestage_waiters: Mutex<BTreeSet<TabId>>,
    prestaged_hits: AtomicU64,
    packed_queries_served: AtomicU64,
    total_tab_ticks_verified: AtomicU64,
    /// Smallest escrow `unit_price` this worker serves (`0`: no floor).
    min_unit_price: AtomicU64,
    /// Endpoint URL placed into live signed discovery adverts (`None` until the listener address is known).
    advertised_endpoint: Mutex<Option<String>>,
    /// Optional `(shard_index, shard_count)` served by this worker in a column-sharded deployment.
    col_shard_assignment: Mutex<Option<(u16, u16)>>,
    /// BLAKE3 of the operator token that authorizes on-demand claims (`None`: all refused).
    admin_token_digest: Mutex<Option<[u8; 32]>>,
}

impl WorkerState {
    fn matrix(&self, idx: usize) -> Result<&MatrixSlot, String> {
        self.matrices
            .get(idx)
            .ok_or_else(|| format!("matrix_idx {idx} out of range (num_layers={})", self.matrices.len()))
    }

    /// Spawn off-critical-path wavefront `prestage_mask` (`H' * vec(ksk)`) for `matrix_idx`
    /// (and next matrix in a multi-matrix manifest!) as soon as `ksk` is staged.
    /// `inline_fallback` says what happens when every prestage thread is taken: run the work on
    /// the calling thread (a staging request, which is that work), or leave it unstarted and
    /// return `false` (a query, which must not hold its pool thread).
    fn trigger_wavefront_prestage(
        &self,
        session: &Arc<StagedSession>,
        start_matrix: usize,
        inline_fallback: bool,
    ) -> bool {
        let mut to_run = Vec::new();
        {
            let mut started = session.started.lock().unwrap_or_else(|e| e.into_inner());
            for m_idx in start_matrix..self.matrices.len() {
                if started.insert(m_idx) {
                    if let Some(ref srv) = self.matrices[m_idx].stream {
                        to_run.push((m_idx, Arc::clone(srv)));
                    }
                }
            }
        }
        if to_run.is_empty() {
            return true;
        }
        let Some(slot) = ThreadSlot::try_acquire(&ACTIVE_PRESTAGE_THREADS, MAX_PRESTAGE_THREADS) else {
            if !inline_fallback {
                let mut started = session.started.lock().unwrap_or_else(|e| e.into_inner());
                for (m_idx, _) in &to_run {
                    started.remove(m_idx);
                }
                return false;
            }
            Self::run_prestage(&session.uploads, &session.prestaged, to_run);
            return true;
        };
        let uploads = session.uploads.clone();
        let prestaged = Arc::clone(&session.prestaged);
        thread::spawn(move || {
            let _slot = slot;
            Self::run_prestage(&uploads, &prestaged, to_run);
        });
        true
    }

    #[allow(clippy::type_complexity)]
    fn run_prestage(
        uploads: &[KskUpload],
        prestaged: &(Mutex<BTreeMap<usize, Result<Arc<PrestagedMask>, String>>>, Condvar),
        to_run: Vec<(usize, Arc<StreamReinsPireServer>)>,
    ) {
        for (m_idx, srv) in to_run {
            let res = srv.prestage(uploads).map(Arc::new).map_err(|e| e.to_string());
            let (lock, cv) = prestaged;
            let mut map = lock.lock().unwrap_or_else(|e| e.into_inner());
            map.insert(m_idx, res);
            cv.notify_all();
        }
    }

    /// The escrow a staging request claims, refused before any hashing if the request cannot
    /// be admitted at all: no bind on a worker that bills, or a bind to an unknown escrow.
    fn claimed_session_tab(&self, bind: Option<&SessionBind>) -> Result<TabId, String> {
        match bind {
            None if self.fee_per_prompt == 0 => Ok(UNBILLED_TAB),
            None => Err(
                "this worker stages key material only for a DRGTAB01 escrow: bind the session to one"
                    .into(),
            ),
            Some(bind) if bind.tab == UNBILLED_TAB => Err("session bind names no escrow".into()),
            Some(bind) if !self.payer_registered(&bind.tab) => {
                Err("no tick verifier is registered for this escrow".into())
            }
            Some(bind) => Ok(bind.tab),
        }
    }

    /// Admit new key material for `session_id` under the payer `bind` names: a registered escrow
    /// or `PayChannel` (whose vault owner signs). Every proof form is a payer signature over
    /// `(tab, session_id, ksk_root, min_slot)`; an escrow tick additionally pays for staging, and
    /// a channel stages only while its vouchers cover one more query. Runs before any prestage
    /// work.
    fn admit_session(
        &self,
        session_id: &str,
        ksk_root: &[u8; 32],
        bind: &SessionBind,
    ) -> Result<(), String> {
        let mut paid_ticks = 0u32;
        let now = self.serve_clock().map_err(|(_, msg)| msg)?;
        if let Some(now) = now {
            receipt_slot_at(now, bind.min_slot).map_err(|e| format!("stale session bind: {e}"))?;
        }
        let fee = self.fee_per_prompt;
        self.with_payer(&bind.tab, |_, acct| -> Result<(), String> {
            acct.check_serving(now).map_err(|(_, msg)| msg)?;
            let payer = acct
                .payer_key()
                .and_then(|pk| VerifyingKey::from_bytes(&pk).ok())
                .ok_or_else(|| "escrow has no Ed25519 payer key for session authentication".to_string())?;
            let bind_msg = session_bind_message(&bind.tab, session_id, ksk_root, bind.min_slot);
            match &bind.proof {
                SessionProof::Payer(sig) => {
                    payer
                        .verify_strict(&bind_msg, &Signature::from_bytes(sig))
                        .map_err(|_| "session bind is not signed by the escrow's payer".to_string())?;
                }
                SessionProof::Tick { tick, payer_sig } => {
                    payer
                        .verify_strict(&bind_msg, &Signature::from_bytes(payer_sig))
                        .map_err(|_| "tick session bind is not signed by the escrow's payer".to_string())?;
                    paid_ticks = acct.accept_tab_tick(tick)?;
                }
            }
            acct.billable(fee).map_err(|(_, msg)| msg)?;
            let bill = acct.bill();
            if *bill.staged_unpaid >= STAGE_CREDIT_SESSIONS {
                return Err(format!(
                    "payer staged {} sessions since its last payment: pay before staging more",
                    bill.staged_unpaid
                ));
            }
            *bill.staged_unpaid += 1;
            Ok(())
        })
        .unwrap_or_else(|| Err("no tick verifier is registered for this escrow".into()))?;
        if let SessionProof::Tick { tick, .. } = &bind.proof {
            self.record_verified_tick(tick, paid_ticks)?;
        }
        Ok(())
    }

    fn staged_session_bytes(&self, uploads: &[KskUpload]) -> Result<usize, String> {
        let mut bytes = uploads.iter().try_fold(0usize, |acc, upload| {
            upload.b.iter().try_fold(acc, |acc, poly| {
                acc.checked_add(poly.capacity().checked_mul(8)?)
                    .and_then(|v| v.checked_add(24))
            })
        });
        for slot in &self.matrices {
            if let Some(srv) = &slot.stream {
                let lp = &srv.layer.public;
                let public = lp.blocks().checked_mul(self.stream_params.n);
                let mask = public.and_then(|v| {
                    v.checked_mul(uploads.len().saturating_add(2))
                        .and_then(|v| v.checked_mul(8))
                });
                bytes = match (bytes, mask) {
                    (Some(a), Some(b)) => a.checked_add(b),
                    _ => None,
                };
            }
        }
        bytes.ok_or_else(|| "staged-session byte geometry overflows".into())
    }

    fn staged_packed_session_bytes(
        &self,
        packed_rows: usize,
        upload: &KskUpload,
    ) -> Result<usize, String> {
        let mut bytes = upload.b.iter().try_fold(0usize, |acc, poly| {
            acc.checked_add(poly.len().checked_mul(8)?)
                .and_then(|v| v.checked_add(24))
        });
        for slot in &self.matrices {
            if slot.int_weight.is_some() {
                let out_blocks = packed_rows
                    .checked_mul(slot.weights.n_cols as usize)
                    .map(|entries| entries.div_ceil(self.stream_params.n));
                let mask = out_blocks
                    .and_then(|v| v.checked_mul(self.stream_params.n))
                    .and_then(|v| v.checked_mul(3 * 8));
                bytes = match (bytes, mask) {
                    (Some(a), Some(b)) => a.checked_add(b),
                    _ => None,
                };
            }
        }
        bytes.ok_or_else(|| "packed staged-session byte geometry overflows".into())
    }

    /// Stage the key material of one session and start its prestage. The session belongs to the
    /// escrow `bind` proves, or to nobody on a worker that charges nothing, and only its owner
    /// can replace it. Staging the same material again changes nothing.
    fn stage_session_ksk(
        &self,
        session_id: String,
        uploads: Vec<KskUpload>,
        matrix_idx: usize,
        bind: Option<&SessionBind>,
    ) -> Result<(), String> {
        let tab = self.claimed_session_tab(bind)?;
        let max_rows = self
            .matrix(matrix_idx)?
            .stream
            .as_ref()
            .ok_or_else(|| "StreamReinsPIRe disabled for this matrix".to_string())?
            .layer
            .public
            .max_rows;
        if uploads.is_empty() || uploads.len() > max_rows {
            return Err(format!(
                "staged KSK row count {} exceeds max_rows {max_rows}",
                uploads.len()
            ));
        }
        let byte_charge = self.staged_session_bytes(&uploads)?;
        let ksk_root = ksk_upload_dispute58_root(&uploads)
            .ok_or_else(|| "non-canonical KSK residues".to_string())?;
        if self.sessions.lock().unwrap_or_else(|e| e.into_inner()).holds(&tab, &session_id, &ksk_root) {
            return Ok(());
        }
        if let Some(bind) = bind {
            self.admit_session(&session_id, &ksk_root, bind)?;
        }
        let staged = Arc::new(StagedSession {
            uploads,
            prestaged: Arc::new((Mutex::new(BTreeMap::new()), Condvar::new())),
            started: Mutex::new(BTreeSet::new()),
        });
        self.sessions
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(tab, session_id, ksk_root, Arc::clone(&staged), byte_charge)?;
        self.trigger_wavefront_prestage(
            &staged,
            matrix_idx.min(self.matrices.len().saturating_sub(1)),
            true,
        );
        Ok(())
    }

    fn wait_prestaged(
        &self,
        tab: TabId,
        session: &Arc<StagedSession>,
        matrix_idx: usize,
    ) -> Result<Arc<PrestagedMask>, PrestageWaitError> {
        let started = self.trigger_wavefront_prestage(session, matrix_idx, false);
        let ready = session
            .prestaged
            .0
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .contains_key(&matrix_idx);
        if !started && !ready {
            return Err(PrestageWaitError::Busy);
        }
        wait_prestage_result(&self.prestage_waiters, tab, &*session.prestaged, matrix_idx)
    }

    /// Live load exported in discovery adverts. This is deliberately a cheap local pressure
    /// gauge, not a billing value: staged state, prestage waiters, and registered escrows raise it
    /// immediately while remaining bounded to `0..=1000` permille.
    fn live_load_permille(&self) -> u16 {
        let sessions = self.sessions.lock().unwrap_or_else(|e| e.into_inner()).slots.len();
        let packed = self.packed_sessions.lock().unwrap_or_else(|e| e.into_inner()).slots.len();
        let waiters = self.prestage_waiters.lock().unwrap_or_else(|e| e.into_inner()).len();
        let tabs = self.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner()).len();
        (sessions.saturating_mul(50).saturating_add(packed.saturating_mul(70)).saturating_add(waiters.saturating_mul(100)).saturating_add(tabs.saturating_mul(2)).min(1000)) as u16
    }

    /// Build and dual-sign this worker's live `DRGWADV1` discovery advert. The Ed448 secret never
    /// leaves the signer: it signs only the canonical domain-separated advert.
    fn signed_worker_advert(&self) -> Result<SignedWorkerAdvert, String> {
        if self.signer.public_keys().ed448.is_none() {
            return Err("worker discovery requires a persistent Ed448 operator identity signer".into());
        }
        let endpoint = self.advertised_endpoint.lock().unwrap_or_else(|e| e.into_inner()).clone()
            .ok_or_else(|| "worker discovery endpoint is not initialized".to_string())?;
        let payload = WorkerAdvertPayload {
            cluster_genesis: self.cluster_genesis,
            program_id: self.program_id.to_bytes(),
            operator_pubkey: self.worker_address.to_bytes(),
            endpoint_url: endpoint,
            model_id: self.model_id,
            manifest_root: self.manifest_root,
            hosted_layers: HostedLayers::full_range(self.matrices.len().min(u16::MAX as usize) as u16),
            col_shard_assignment: *self.col_shard_assignment.lock().unwrap_or_else(|e| e.into_inner()),
            min_unit_price: self.min_unit_price.load(Ordering::Relaxed),
            max_packed_rows: self.stream_params.n.min(u32::MAX as usize) as u32,
            load_permille: self.live_load_permille(),
            announced_slot: self.chain_slot().unwrap_or(0),
        };
        self.signer
            .sign_worker_advert(payload)
            .map_err(|e| format!("worker advert signing failed: {e}"))
    }

    /// Whether a pool open that is not submitted on chain is served. Never in a production build.
    fn offline_pool_open(&self) -> bool {
        #[cfg(any(test, feature = "fault-injection"))]
        {
            self.offline_pool_open.load(Ordering::Relaxed)
        }
        #[cfg(not(any(test, feature = "fault-injection")))]
        {
            false
        }
    }

    /// The chain's current slot, cached for four seconds and refreshed by one caller at a time.
    fn chain_slot(&self) -> Option<u64> {
        let rpc = self.rpc_client.as_ref()?;
        self.chain_slot_cache.get(|| rpc.get_slot().ok())
    }

    /// The slot escrow serving is gated on: `None` for a worker without an RPC (tests and
    /// offline operation, which also sign receipts at the client's `min_slot`), and an error when
    /// an RPC is configured but its clock is down, so expiry is never silently unenforced.
    fn serve_clock(&self) -> Result<Option<u64>, (&'static str, String)> {
        if self.rpc_url.is_none() {
            return Ok(None);
        }
        self.chain_slot().map(Some).ok_or((
            "503 Service Unavailable",
            "worker slot clock unavailable; refusing to serve an escrow it cannot date".into(),
        ))
    }

    /// Bind a signed receipt to the worker's clock, not the client's chosen challenge window.
    /// With an RPC configured, clock failure is fatal rather than silently disabling enforcement.
    fn checked_receipt_slot(&self, min_slot: u64) -> Result<u64, String> {
        if self.rpc_url.is_none() {
            return Ok(min_slot);
        }
        let current = self
            .chain_slot()
            .ok_or_else(|| "worker slot clock unavailable; refusing to sign a receipt".to_string())?;
        receipt_slot_at(current, min_slot)
    }

    /// Whether the escrow table has room for one more, after dropping the escrows that expired
    /// before `slot` if it is full.
    fn tab_capacity_at(&self, slot: Option<u64>) -> bool {
        let mut map = self.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
        if map.len() >= MAX_TABS {
            if let Some(slot) = slot {
                evict_expired_tabs(&mut map, slot);
            }
        }
        map.len() < MAX_TABS
    }

    /// Start verifying the ticks of one escrow. Refuses a second registration of the same escrow
    /// (it would forget the ticks and the bill of the first) and a table still full once its
    /// expired escrows are dropped.
    fn register_tab(
        &self,
        verifier: TabTickVerifier,
        address: Address,
        payer: Option<[u8; 32]>,
        credit_queries: u64,
        last_claim_slot: Option<u64>,
        registration: Option<&TabRecord>,
    ) -> Result<(), String> {
        let tab = verifier.tab_id();
        let addr_bytes = address.to_bytes();
        // One 32-byte id names one payer: an escrow cannot shadow a registered channel.
        {
            let channels = self.pay_channels.lock().unwrap_or_else(|e| e.into_inner());
            if channels.contains_channel(&tab) || channels.contains_channel(&addr_bytes) {
                return Err("this id is a registered PayChannel on this worker".into());
            }
        }
        if self.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner()).len() >= MAX_TABS {
            self.tab_capacity_at(self.chain_slot());
        }
        let mut map = self.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
        if map.range((tab, [0u8; 32])..=(tab, [0xFFu8; 32])).next().is_some()
            || find_tab_by_address(&map, &addr_bytes).is_some()
        {
            return Err("escrow is already registered on this worker".into());
        }
        if map.len() >= MAX_TABS {
            return Err("tab_verifiers capacity exceeded".into());
        }
        // Publish only after durability and QAUTH policy are established.
        if let Some(record) = registration {
            self.journal_tab(record)?;
        }
        map.insert(
            (tab, verifier.allowance_id()),
            TabAccount {
                verifier,
                claimed_tick: verifier.base_tick(),
                refresh_claim: false,
                address,
                answered_fee: 0,
                last_seq: 0,
                payer,
                in_flight: 0,
                staged_unpaid: 0,
                credit_queries,
                last_claim_slot,
                qauth_key: None,
                qauth_required: registration.is_some(),
                claim_lock: Arc::new(Mutex::new(())),
            },
        );
        Ok(())
    }

    /// Whether this worker holds a verifier for escrow PDA `tab_pda`.
    fn tab_registered(&self, tab_pda: &TabId) -> bool {
        let map = self.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
        find_tab_by_address(&map, tab_pda).is_some()
    }

    /// Whether `payer` names a registered escrow PDA or a registered `PayChannel`.
    fn payer_registered(&self, payer: &[u8; 32]) -> bool {
        self.tab_registered(payer)
            || self.pay_channels.lock().unwrap_or_else(|e| e.into_inner()).contains_channel(payer)
    }

    /// Run `f` on the account `payer` names, under its table's lock: the registered escrow whose
    /// canonical on-chain PDA (`acct.address`) it is, else the registered `PayChannel` at that
    /// address. `None` if neither.
    fn with_payer<R>(
        &self,
        payer: &[u8; 32],
        f: impl FnOnce(PayerKey, &mut dyn PayerAccount) -> R,
    ) -> Option<R> {
        {
            let mut map = self.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
            if let Some((key, acct)) = find_tab_by_address_mut(&mut map, payer) {
                return Some(f(PayerKey::Tab(key), acct));
            }
        }
        let mut channels = self.pay_channels.lock().unwrap_or_else(|e| e.into_inner());
        let entry = channels.entry_by_channel_mut(payer)?;
        Some(f(PayerKey::Channel(*payer), entry))
    }

    /// Run `f` on the account at `key`, if it is still registered.
    fn with_payer_key<R>(&self, key: PayerKey, f: impl FnOnce(&mut dyn PayerAccount) -> R) -> Option<R> {
        match key {
            PayerKey::Tab(k) => {
                let mut map = self.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
                map.get_mut(&k).map(|acct| f(acct))
            }
            PayerKey::Channel(c) => {
                let mut channels = self.pay_channels.lock().unwrap_or_else(|e| e.into_inner());
                channels.entry_by_channel_mut(&c).map(|entry| f(entry))
            }
        }
    }

    /// Durably record the current bill of the payer at `key`: a `Bill` record in the tab journal,
    /// or the channel's bill in the `.channels` snapshot. `false` if the payer is gone.
    fn persist_bill(&self, key: PayerKey) -> Result<bool, String> {
        match key {
            PayerKey::Tab(k) => {
                let bill = self
                    .tab_verifiers
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .get(&k)
                    .map(|acct| TabRecord::Bill {
                        tab: acct.address.to_bytes(),
                        last_seq: acct.last_seq,
                        answered_fee: acct.answered_fee,
                    });
                match bill {
                    Some(bill) => self.journal_tab(&bill).map(|()| true),
                    None => Ok(false),
                }
            }
            PayerKey::Channel(c) => {
                let mut channels = self.pay_channels.lock().unwrap_or_else(|e| e.into_inner());
                if !channels.contains_channel(&c) {
                    return Ok(false);
                }
                channels.persist_bill(&c).map(|()| true)
            }
        }
    }

    /// Durably record one billing event; a no-op without a journal.
    fn journal_tab(&self, record: &TabRecord) -> Result<(), String> {
        #[cfg(test)]
        if self.fail_next_tab_record.swap(false, Ordering::SeqCst) {
            return Err("injected tab journal append failure".into());
        }
        match self.tab_journal.lock().unwrap_or_else(|e| e.into_inner()).as_mut() {
            Some(journal) => journal.append(record),
            None => Ok(()),
        }
    }

    /// Rebuild the escrow table from the tab journal: registrations, then the verified ticks
    /// (each re-verified against its escrow), then the latest bill of each escrow. A record that
    /// no longer applies (a registration this worker now refuses, a tick below the checkpoint) is
    /// reported and skipped.
    fn replay_tab_journal(&self, records: Vec<TabRecord>) {
        for record in records {
            let applied = match record {
                TabRecord::Register { address, escrow } => {
                    self.register_tab_escrow(Address::new_from_array(address), &escrow[..])
                }
                TabRecord::Tick { frame } => self.replay_compacted_voucher(&frame),
                TabRecord::QAuthKey { tab, ed448_pk, payer_sig } => self
                    .bind_qauth_key_inner(&tab, &ed448_pk, &payer_sig, false)
                    .map_err(|(_, msg)| msg),
                TabRecord::Bill { tab, last_seq, answered_fee } => {
                    let mut map = self.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
                    let key = find_tab_by_address(&map, &tab)
                        .or_else(|| map.range((tab, [0u8; 32])..=(tab, [0xFFu8; 32])).next())
                        .map(|(k, _)| *k);
                    match key.and_then(|k| map.get_mut(&k)) {
                        Some(acct) => {
                            // The latest bill is authoritative: a refund lowers it again.
                            acct.last_seq = last_seq;
                            acct.answered_fee = answered_fee;
                            Ok(())
                        }
                        None => Err("bill of an escrow that is not registered".into()),
                    }
                }
            };
            if let Err(e) = applied {
                eprintln!("[worker] tab journal replay skipped a record: {e}");
            }
        }
    }

    /// The journal retains one highest frame per allowance. Its distance from
    /// registration can span many live ticks. Recover the same bounded steps
    /// a worker would use for settlement, preserving the original billing base.
    /// Only startup can take this path. Network frames have the usual step cap.
    fn replay_compacted_voucher(&self, frame: &[u8]) -> Result<(), String> {
        let tick = decode_pay_tab_tick_req(frame).map_err(|e| e.to_string())?;
        let mut map = self.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
        let acct = map
            .get_mut(&(tick.tab_id, tick.allowance_id))
            .ok_or_else(|| "tick of an escrow that is not registered".to_string())?;
        let mut next = acct.verifier;
        let base = next.highest_tick();
        if tick.tick <= base || tick.tick > next.max_ticks() {
            return Err("journal tick outside the remaining escrow".into());
        }
        let voucher = TabTickVoucher {
            tab_id: tick.tab_id,
            allowance_id: tick.allowance_id,
            tick: tick.tick,
            preimage: tick.preimage,
        };
        for step in pq_tab_claim_checkpoints(&next.chain_id(), base, &voucher) {
            next.verify_tick(&TabTickFrame { tick: step.tick, preimage: step.preimage, ..tick })
                .map_err(|e| format!("compacted voucher verification failed: {e}"))?;
        }
        acct.verifier = next;
        acct.refresh_claim = true;
        self.total_tab_ticks_verified.fetch_add(u64::from(tick.tick - base), Ordering::Relaxed);
        Ok(())
    }

    /// Bind the Ed448 key `ed448_pk` as the only key whose `WorkerQueryAuth` may spend payer
    /// `tab` (an escrow, or a `PayChannel` by its address), on the Ed25519 signature `payer_sig`
    /// of its payer (the escrow's payer, the channel's vault owner) over
    /// [`qauth_key_bind_message`]. A binding is final: rebinding the same key is a no-op, a
    /// different key is refused (a replayed older binding cannot swap the key back).
    fn bind_qauth_key(
        &self,
        tab: &TabId,
        ed448_pk: &[u8; ED448_PUBLIC_KEY_LEN],
        payer_sig: &[u8; 64],
    ) -> Result<(), (&'static str, String)> {
        self.bind_qauth_key_inner(tab, ed448_pk, payer_sig, true)
    }

    fn bind_qauth_key_inner(
        &self,
        tab: &TabId,
        ed448_pk: &[u8; ED448_PUBLIC_KEY_LEN],
        payer_sig: &[u8; 64],
        persist: bool,
    ) -> Result<(), (&'static str, String)> {
        let (key, newly_bound) = self
            .with_payer(tab, |key, acct| -> Result<(PayerKey, bool), HttpRefusal> {
                let payer = acct
                    .payer_key()
                    .and_then(|pk| VerifyingKey::from_bytes(&pk).ok())
                    .ok_or(("400 Bad Request", "escrow has no Ed25519 payer key on this worker".to_string()))?;
                payer
                    .verify_strict(&qauth_key_bind_message(tab, ed448_pk), &Signature::from_bytes(payer_sig))
                    .map_err(|_| ("401 Unauthorized", "query-key binding is not signed by the escrow's payer".to_string()))?;
                if acct.qauth_key().is_some_and(|bound| bound != ed448_pk) {
                    return Err(("409 Conflict", "the escrow's payer already bound a different query key".into()));
                }
                let newly_bound = acct.qauth_key().is_none();
                acct.set_qauth(Some((*ed448_pk, *payer_sig)));
                Ok((key, newly_bound))
            })
            .unwrap_or_else(|| Err(("404 Not Found", "no tick verifier is registered for this escrow".into())))?;
        if persist && (newly_bound || matches!(key, PayerKey::Tab(_))) {
            let persisted = match key {
                PayerKey::Tab(_) => self.journal_tab(&TabRecord::QAuthKey {
                    tab: *tab,
                    ed448_pk: *ed448_pk,
                    payer_sig: *payer_sig,
                }),
                PayerKey::Channel(_) => self.pay_channels.lock().unwrap_or_else(|e| e.into_inner()).persist(),
            };
            if let Err(e) = persisted {
                if newly_bound {
                    self.with_payer_key(key, |acct| {
                        if acct.qauth_key() == Some(ed448_pk) {
                            acct.set_qauth(None);
                        }
                    });
                }
                return Err(("500 Internal Server Error", e));
            }
        }
        Ok(())
    }

    /// Read the escrow at `tab` from the chain and register a verifier pinned to it.
    fn register_tab_from_chain(&self, tab: &TabId) -> Result<(), (&'static str, String)> {
        if self.rpc_url.is_none() {
            return Err(("400 Bad Request", "worker has no Solana RPC configured".into()));
        };
        let rpc = self
            .rpc_client
            .as_ref()
            .ok_or(("500 Internal Server Error", "worker RPC client unavailable".into()))?;
        let address = Address::new_from_array(*tab);
        let info = rpc
            .get_account_info(&address)
            .map_err(|e| ("502 Bad Gateway", e.to_string()))?
            .ok_or_else(|| ("404 Not Found", format!("no account at {address}")))?;
        check_escrow_account(&self.program_id, &address, &info)
            .map_err(|e| ("400 Bad Request", e))?;
        let now = self
            .chain_slot()
            .ok_or(("503 Service Unavailable", "worker slot clock unavailable".to_string()))?;
        self.register_tab_escrow_at(address, &info.data, Some(now))
            .map_err(|e| ("400 Bad Request", e))
    }

    /// Register a verifier pinned to the `DRGTAB01` account bytes `data` at `tab`: the escrow
    /// must pay this worker for the model it serves.
    fn register_tab_escrow(&self, tab: Address, data: &[u8]) -> Result<(), String> {
        self.register_tab_escrow_at(tab, data, None)
    }

    /// [`Self::register_tab_escrow`], refusing an escrow that is no longer open or that the
    /// chain at slot `now` (when known) has carried inside its serving cutoff.
    ///
    /// Every escrow registration reaches the worker's table through here (the chain read, the
    /// public [`WorkerHttpServer::register_tab_escrow`], and tab-journal replay), so here `tab`
    /// must be the canonical address of the bytes' own payer and nonce ([`check_escrow_address`]).
    fn register_tab_escrow_at(&self, tab: Address, data: &[u8], now: Option<u64>) -> Result<(), String> {
        check_escrow_address(&self.program_id, &tab, data)?;
        let session = PqTabWorker::from_escrow(self.program_id, tab, self.worker_address, data)
            .map_err(|e| e.to_string())?;
        let terms = session.escrow();
        if terms.status != TabEscrowStatus::Open as u8 || terms.expiry_initiated_slot != 0 {
            return Err("escrow is expiring or closed".into());
        }
        let last = last_claim_slot(terms.expiry_slot, terms.claim_grace_slots);
        if now.is_some_and(|now| !serve_window_open(now, last)) {
            return Err(format!(
                "escrow can be claimed until slot {last}, inside this worker's {TAB_SERVE_MARGIN_SLOTS}-slot serving cutoff"
            ));
        }
        if session.escrow().model_id != self.model_id {
            return Err(format!(
                "escrow pays for model {} but this worker serves model {}",
                session.escrow().model_id,
                self.model_id
            ));
        }
        let escrow = session.escrow();
        self.check_unit_price(escrow.unit_price)?;
        // An escrow whose ticks are not named by its own address was funded from a pool.
        let credit_queries = if escrow.payword_id == tab.to_bytes() {
            TAB_CREDIT_QUERIES
        } else {
            POOL_TAB_CREDIT_QUERIES
        };
        let record = TabRecord::Register {
            address: tab.to_bytes(),
            escrow: Box::new(
                data.try_into()
                    .map_err(|_| "escrow account bytes are not one DRGTAB01 record".to_string())?,
            ),
        };
        self.register_tab(
            *session.verifier(),
            tab,
            Some(escrow.payer),
            credit_queries,
            Some(last),
            Some(&record),
        )
    }

    /// Charge `fee` for query `seq` to payer `tab` before running it. `tab` names a registered
    /// `DRGTAB01` escrow (by `payword_id`) or a registered `PayChannel` (by account address); both
    /// run the one rule set of [`PayerAccount`]. The worker serves a payer only if it holds its
    /// account, only in increasing `seq` (at most [`MAX_SEQ_ADVANCE`] ahead), only while
    /// [`PayerAccount::billable`] covers the bill (an escrow: inside its deposit and the credit
    /// bound [`TAB_CREDIT_QUERIES`]; a channel: inside the vouchers it has prepaid), and only
    /// [`MAX_INFLIGHT_PER_TAB`] at a time. An all-zero `tab` is an unbilled query, which only a
    /// worker charging nothing serves.
    ///
    /// `qauth_key` is the key of the query's `WorkerQueryAuth` (`None` without one). A payer
    /// whose payer bound a query key is served only queries authorized under it; the caller then
    /// verifies the signature, and the charge is refunded if it fails.
    fn charge_tab(
        &self,
        tab: &TabId,
        seq: u64,
        fee: u64,
        qauth_key: Option<&[u8; ED448_PUBLIC_KEY_LEN]>,
    ) -> Result<Option<TabCharge<'_>>, (&'static str, String)> {
        if *tab == [0u8; 32] {
            return if self.fee_per_prompt == 0 {
                Ok(None)
            } else {
                Err((
                    "402 Payment Required",
                    "this worker bills every query to a DRGTAB01 escrow or a PayChannel".into(),
                ))
            };
        }
        let now = self.serve_clock()?;
        let (key, prev_seq) = self
            .with_payer(tab, |key, acct| -> Result<(PayerKey, u64), HttpRefusal> {
                acct.check_serving(now)?;
                if acct.qauth_required() && acct.qauth_key().is_none() {
                    return Err((
                        "401 Unauthorized",
                        "the escrow has no durable payer-bound query key".into(),
                    ));
                }
                if let Some(bound) = acct.qauth_key() {
                    if qauth_key != Some(bound) {
                        return Err((
                            "401 Unauthorized",
                            "the escrow's payer bound a query key: authorize the query with it".into(),
                        ));
                    }
                }
                let (last_seq, in_flight) = {
                    let bill = acct.bill();
                    (*bill.last_seq, *bill.in_flight)
                };
                if seq <= last_seq {
                    return Err((
                        "409 Conflict",
                        format!("seq {seq} is not above the last answered seq {last_seq}"),
                    ));
                }
                if seq > last_seq.saturating_add(MAX_SEQ_ADVANCE) {
                    return Err((
                        "409 Conflict",
                        format!("seq {seq} jumps more than {MAX_SEQ_ADVANCE} past the last answered seq {last_seq}"),
                    ));
                }
                if in_flight >= MAX_INFLIGHT_PER_TAB {
                    return Err((
                        "429 Too Many Requests",
                        format!("escrow already has {in_flight} queries executing"),
                    ));
                }
                let billed = acct.billable(fee)?;
                let bill = acct.bill();
                *bill.answered_fee = billed;
                *bill.last_seq = seq;
                *bill.in_flight += 1;
                Ok((key, last_seq))
            })
            .unwrap_or_else(|| {
                Err((
                    "404 Not Found",
                    "no tick verifier is registered for this escrow".into(),
                ))
            })?;
        Ok(Some(TabCharge {
            state: self,
            key,
            fee,
            seq,
            prev_seq,
            kept: false,
            persisted: false,
        }))
    }

    fn check_unit_price(&self, unit_price: u64) -> Result<(), String> {
        let floor = self.min_unit_price.load(Ordering::Relaxed);
        if unit_price < floor {
            return Err(format!(
                "escrow unit_price {unit_price} is below this worker's floor {floor}: a claim of its ticks could cost more in fees than it pays"
            ));
        }
        Ok(())
    }

    fn authorize_admin(&self, token: Option<&str>) -> Result<(), String> {
        let Some(expected) = *self.admin_token_digest.lock().unwrap_or_else(|e| e.into_inner()) else {
            return Err("on-demand tab claims are disabled: this worker claims its escrows itself".into());
        };
        let got = token.ok_or("missing admin_token")?;
        if *blake3::hash(got.as_bytes()).as_bytes() != expected {
            return Err("admin_token mismatch".into());
        }
        Ok(())
    }

    fn tab_backlog(&self) -> Vec<(TabId, TabBacklog)> {
        let map = self.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
        map.iter()
            .map(|(_, a)| {
                let highest = a.highest_tick();
                let unit_price = a.verifier.unit_price();
                let tab_pda = a.address.to_bytes();
                (
                    tab_pda,
                    TabBacklog {
                        tab_hex: hex_encode(&tab_pda),
                        address: a.address.to_string(),
                        claimed_tick: a.claimed_tick,
                        reconciliation_pending: a.refresh_claim,
                        highest_tick: highest,
                        unit_price,
                        unclaimed_payout: u64::from(highest.saturating_sub(a.claimed_tick))
                            .saturating_mul(unit_price),
                        last_claim_slot: a.last_claim_slot,
                    },
                )
            })
            .collect()
    }

    /// The journal remembers earned ticks, not claims that may have landed
    /// while the worker was offline. Batch these reads without holding the
    /// account lock across RPC. On failure keep the voucher and retry later.
    fn reconcile_tab_claims(
        &self,
        mut fetch: impl FnMut(&[Address]) -> Result<Vec<Option<AccountInfoSummary>>, String>,
        report: &mut TabSweepReport,
    ) {
        let pending: Vec<_> = self.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner())
            .iter().filter(|(_, a)| a.refresh_claim).map(|(k, a)| (*k, a.address)).collect();
        for group in pending.chunks(100) {
            let tabs: Vec<_> = group.iter().map(|(_, addr)| *addr).collect();
            let replies = match fetch(&tabs) {
                Ok(replies) => replies,
                Err(e) => {
                    report.errors.push((tabs[0].to_bytes(), format!("escrow batch refresh: {e}")));
                    // A node outage must not block all remaining claims behind repeated timeouts.
                    break;
                }
            };
            let mut map = self.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
            for ((key, addr), info) in group.iter().zip(replies) {
                let Some(a) = map.get_mut(key) else { continue };
                if !a.refresh_claim || a.address != *addr {
                    continue;
                }
                let result = info.ok_or_else(|| format!("escrow {addr} missing"))
                    .and_then(|info| check_escrow_account(&self.program_id, addr, &info));
                match result {
                    Ok(e) if (e.payword_id, e.allowance_id) == *key
                        && e.chain_id == a.verifier.chain_id()
                        && e.pay_root == a.verifier.pay_root()
                        && Some(last_claim_slot(e.expiry_slot, e.claim_grace_slots)) == a.last_claim_slot
                        && e.worker == self.worker_address.to_bytes()
                        && e.model_id == self.model_id
                        && e.unit_price == a.verifier.unit_price()
                        && e.max_ticks == a.verifier.max_ticks()
                        && e.settled_tick <= e.max_ticks => {
                            a.claimed_tick = a.claimed_tick.max(e.settled_tick);
                            a.refresh_claim = false;
                        }
                    Ok(_) => report.errors.push((addr.to_bytes(), "restored escrow terms changed".into())),
                    Err(e) => report.errors.push((addr.to_bytes(), e)),
                }
            }
        }
    }

    fn sweep_tab_claims(&self, policy: &TabSweepPolicy) -> TabSweepReport {
        let mut report = TabSweepReport::default();
        if let Some(rpc) = &self.rpc_client {
            self.reconcile_tab_claims(|tabs| rpc.escrow_snapshots(tabs).map_err(|e| e.to_string()), &mut report);
        }
        let slot = self.chain_slot();
        for (tab, b) in self.tab_backlog() {
            match sweep_due(&b, slot, policy) {
                SweepDecision::Nothing => continue,
                SweepDecision::Defer => {
                    report.deferred += 1;
                    continue;
                }
                SweepDecision::Claim => {}
            }
            match claim_tab_now(self, &tab) {
                Ok(rep) => report.claimed.push((tab, rep)),
                Err((_, e)) => report.errors.push((tab, e)),
            }
        }
        report
    }

    /// The retained defense whose `Y` root is `y_root`, and where it sits in its answer. The
    /// in-memory cache is searched first, then the journal, which keeps every defense the cache
    /// has evicted: flushing the cache with cheap queries cannot strip a receipt of its defense.
    fn find_defense_by_y_root(
        &self,
        y_root: &[u8; 32],
        m_rows: usize,
        dim_k: usize,
        dim_n: usize,
    ) -> Result<Option<(DefenseSlot, StreamWorkerDefense)>, String> {
        {
            let cache = self.packed_defense_cache.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(found) =
                cache.entries.values().find_map(|defs| locate_defense(defs, y_root, m_rows, dim_k, dim_n))
            {
                return Ok(Some(found));
            }
        }
        let Some(journal) = &self.defense_journal else {
            return Ok(None);
        };
        let record = journal
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .find_by_y_root(y_root)?;
        Ok(record.and_then(|(_, defs)| locate_defense(&defs, y_root, m_rows, dim_k, dim_n)))
    }

    /// Row `row_slot` of the packed geometry (`packed_rows`, some block width) of matrix `idx`
    /// that commits to `h_root`. Geometries already built are tried first, then the default
    /// block width, which is all a restarted worker can recover.
    fn packed_row_commitments(
        &self,
        idx: usize,
        packed_rows: usize,
        row_slot: usize,
        h_root: &[u8; 32],
    ) -> Result<Option<StreamModelCommitments>, String> {
        let slot = self.matrix(idx)?;
        let Some(iw) = slot.int_weight.as_ref() else {
            return Ok(None);
        };
        let mut widths: Vec<usize> = slot
            .packed
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .keys()
            .into_iter()
            .filter(|(pr, _)| *pr == packed_rows)
            .map(|(_, bc)| bc)
            .collect();
        if let Ok(bc) = self.resolve_packed_block_cols(idx, packed_rows, 0) {
            if !widths.contains(&bc) {
                widths.push(bc);
            }
        }
        for bc in widths {
            let Ok((psrv, _)) = self.get_or_build_packed_server(idx, packed_rows, bc) else {
                continue;
            };
            if psrv.h_mat_roots_per_row.get(row_slot) != Some(h_root) {
                continue;
            }
            let packed = PackedModelCommitments::from_ptq1_packed(
                slot.weights.weight_tiles(),
                slot.weights.k_cols as usize,
                slot.weights.n_cols as usize,
                iw,
                &self.stream_params,
                &self.stream_crs,
                idx as u64,
                packed_rows,
                bc,
            )?;
            return Ok(packed.row_model_commitments(row_slot));
        }
        Ok(None)
    }

    /// Defense material for the `Dispute58` case whose state is `st`: the retained defense the
    /// case's `Y` root names, and the commitments of the matrix its `W` / `H'_W` roots name.
    fn dispute58_defense_for_case(
        &self,
        st: &[u8],
    ) -> Result<Option<(StreamWorkerDefense, StreamModelCommitments)>, String> {
        if st.len() != DISPUTE58_STATE_LEN {
            return Err("not a Dispute58 case state".into());
        }
        let r32 = |o: usize| -> [u8; 32] { st[o..o + 32].try_into().expect("32-byte field") };
        let r_usize = |o: usize| u32::from_le_bytes(st[o..o + 4].try_into().expect("u32 field")) as usize;
        let (y_root, w_root, h_root) = (r32(off::Y_ROOT), r32(off::W_MAT_ROOT), r32(off::H_MAT_ROOT));
        let (m_rows, dim_k, dim_n) = (r_usize(off::M_ROWS), r_usize(off::DIM_K), r_usize(off::DIM_N));
        let Some((place, defense)) = self.find_defense_by_y_root(&y_root, m_rows, dim_k, dim_n)? else {
            return Ok(None);
        };
        let (bundle_rows, row_slots) = match place {
            DefenseSlot::Row { rows, slot } => (rows, slot..slot + 1),
            // A batch case names one `H'_W` root for every row; it is the root of whichever
            // packed row slot the registered model commits to.
            DefenseSlot::Batch { rows } => (rows, 0..rows),
        };
        for (idx, slot) in self.matrices.iter().enumerate() {
            if slot.w_mat_root != Some(w_root)
                || slot.weights.k_cols as usize != dim_k
                || slot.weights.n_cols as usize != dim_n
            {
                continue;
            }
            for row_slot in row_slots.clone() {
                if let Some(model) = self.packed_row_commitments(idx, bundle_rows, row_slot, &h_root)? {
                    if model.h_mat_root() == h_root {
                        return Ok(Some((defense, model)));
                    }
                }
            }
            if let Some(bsgs_srv) = slot.bsgs.lock().unwrap_or_else(|e| e.into_inner()).clone() {
                if bsgs_srv.h0_mat_root == h_root {
                    let mut h0_cols = Vec::with_capacity(dim_n);
                    for j in 0..dim_n {
                        h0_cols.push(
                            bsgs_srv
                                .layer
                                .extract_h0_col(j)
                                .map_err(|e| format!("BSGS extract_h0_col({j}): {e:?}"))?,
                        );
                    }
                    let model = StreamModelCommitments::from_ptq1_and_h_cols(
                        slot.weights.weight_tiles(),
                        dim_k,
                        dim_n,
                        h0_cols,
                    )?;
                    if model.h_mat_root() == h_root {
                        return Ok(Some((defense, model)));
                    }
                }
            }
            let unpacked_model_fits = bundle_rows == 1 || matches!(place, DefenseSlot::Batch { .. });
            if let (true, Some(srv)) = (unpacked_model_fits, slot.stream.as_ref()) {
                let h_cols = StreamModelCommitments::extract_all_h_prime_rows_ntt(
                    &self.stream_params,
                    &self.stream_crs,
                    idx as u64,
                    &srv.weight,
                )?;
                let model = StreamModelCommitments::from_ptq1_and_h_cols(
                    slot.weights.weight_tiles(),
                    dim_k,
                    dim_n,
                    h_cols,
                )?;
                if model.h_mat_root() == h_root {
                    return Ok(Some((defense, model)));
                }
            }
        }
        Err("a defense for this case is retained, but no served matrix commits to its W / H'_W roots".into())
    }

    fn cache_defenses(
        &self,
        tab: [u8; 32],
        seq: u64,
        issued_slot: u64,
        defenses: Vec<StreamWorkerDefense>,
    ) -> Result<(), String> {
        // Read the clock before taking the journal lock. Recovery and
        // unrelated defense appends must not queue behind a slow RPC.
        if let Some(journal) = &self.defense_journal {
            // A missing refresh permits rotation but cannot authorize pruning.
            // The receipt's issue time can come from an offline client's min_slot.
            let observed_slot = self.defense_clock.observe(self.rpc_client.as_ref(), &self.program_id);
            journal
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .append_at(
                    (tab, seq),
                    issued_slot,
                    observed_slot,
                    &defenses,
                )?;
        }
        let mut cache = self.packed_defense_cache.lock().unwrap_or_else(|e| e.into_inner());
        if self.defense_journal.is_some() {
            cache.insert((tab, seq), defenses)
        } else {
            cache.insert_retaining((tab, seq), defenses)
        }
    }

    /// Shared commit order for direct and BSGS stream answers. On a
    /// persistence failure no signing request has been issued. TabCharge
    /// refunds the bill on drop, and a retry can replace the same defense.
    fn sign_retained_answer(
        &self,
        unsigned: dreggference_wire::receipt::StreamReceipt,
        defense: StreamWorkerDefense,
        mut charge: Option<TabCharge<'_>>,
    ) -> Result<SignedStreamReceipt, String> {
        self.cache_defenses(unsigned.tab, unsigned.seq, unsigned.issued_slot, vec![defense])?;
        if let Some(c) = &mut charge {
            c.persist()?;
        }
        let receipt = self.signer.sign_stream_receipt(unsigned)
            .map_err(|e| format!("worker signer refused the stream receipt: {e}"))?;
        if let Some(c) = charge {
            c.keep();
        }
        Ok(receipt)
    }

    #[allow(clippy::too_many_arguments)]
    fn execute_query(
        &self,
        matrix_idx: usize,
        tab: [u8; 32],
        seq: u64,
        req_fee: u64,
        min_slot: u64,
        m_rows: u32,
        qauth: Option<&WorkerQueryAuth>,
        query: &[u8],
        session_id: &str,
    ) -> Result<(SignedStreamReceipt, StreamResponse), (&'static str, String)> {
        let issued_slot = self
            .checked_receipt_slot(min_slot)
            .map_err(|e| ("400 Bad Request", e))?;
        let slot = self
            .matrix(matrix_idx)
            .map_err(|e| ("400 Bad Request", e))?;
        let minimum_fee = self
            .fee_per_prompt
            .saturating_mul(u64::from(m_rows.max(1)));
        let fee = req_fee.max(minimum_fee);
        let Some(ref srv) = slot.stream else {
            return Err(("400 Bad Request", "StreamReinsPIRe disabled".into()));
        };
        let staged = self
            .sessions
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(&tab, session_id)
            .ok_or_else(|| ("404 Not Found", "unknown session_id for this escrow".into()))?;
        let lp = &srv.layer.public;
        let stream_query = stream_query_from_bytes(lp.layer, m_rows as usize, lp.k, query).ok_or((
            "400 Bad Request",
            "malformed stream query".to_string(),
        ))?;
        let query_root = stream_query
            .dispute58_query_root()
            .ok_or(("400 Bad Request", "non-canonical stream query residues".into()))?;
        let ksk_root = ksk_upload_dispute58_root(&staged.uploads)
            .ok_or(("400 Bad Request", "non-canonical staged KSK residues".into()))?;
        if let Some(auth) = qauth {
            if !auth.verify() {
                return Err(("401 Unauthorized", "invalid Ed448 WorkerQueryAuth signature".into()));
            }
            if auth.channel != tab
                || auth.seq != seq
                || auth.query_root != query_root
                || auth.ksk_root != ksk_root
                || auth.min_slot != min_slot
                || auth.fee != fee
            {
                return Err((
                    "401 Unauthorized",
                    "WorkerQueryAuth metadata mismatch against stream query".into(),
                ));
            }
        }
        let charge = self.charge_tab(&tab, seq, fee, qauth.map(|a| &a.client_pubkey.0))?;
        let prestaged = self
            .wait_prestaged(tab, &staged, matrix_idx)
            .map_err(PrestageWaitError::into_http)?;
        self.prestaged_hits.fetch_add(1, Ordering::Relaxed);
        // `Y` stays unopened: the signed receipt commits the worker to its `y_root`.
        let (resp, scan) = srv
            .respond(&stream_query, &prestaged)
            .map_err(|e| ("400 Bad Request", e.to_string()))?;
        #[cfg(any(test, feature = "fault-injection"))]
        let resp = self.with_stream_fault(resp);
        let (unsigned, defense) = build_stream_receipt_and_defense(
            tab,
            self.model_id,
            matrix_idx as u32,
            seq,
            issued_slot,
            fee,
            &stream_query,
            &staged.uploads,
            &resp,
            scan.y(),
            self.signer.public_keys().ed25519,
        )
        .map_err(|e| ("400 Bad Request", e))?;
        let receipt = self.sign_retained_answer(unsigned, defense, charge)
            .map_err(|e| ("500 Internal Server Error", e))?;
        Ok((receipt, resp))
    }

    /// A stream answer with the configured cheat cell of `b*` corrupted.
    #[cfg(any(test, feature = "fault-injection"))]
    fn with_stream_fault(&self, mut resp: StreamResponse) -> StreamResponse {
        use dark_pouw::stream_reinspire::Q_STREAM;
        if let Some((row, col)) = *self.cheat_cell.lock().unwrap_or_else(|e| e.into_inner()) {
            let idx = row * resp.n_cols + col;
            if idx < resp.b_star.len() {
                resp.b_star[idx] = (resp.b_star[idx] + 1) % Q_STREAM;
            }
        }
        resp
    }

    /// Apply the configured [`PackedCheatMode`] (or the cheat cell) to a packed answer; returns
    /// the possibly corrupted `Y`.
    #[cfg(any(test, feature = "fault-injection"))]
    fn with_packed_fault(
        &self,
        matrix_idx: usize,
        resp: &mut dark_pouw::stream_reinspire::PackedStreamResponse,
        mut y_row_major: Vec<u64>,
    ) -> Vec<u64> {
        use dark_pouw::stream_reinspire::Q_STREAM;
        let active_cheat = *self.packed_cheat.lock().unwrap_or_else(|e| e.into_inner());
        match active_cheat {
            PackedCheatMode::CorruptBStar {
                matrix_idx: target_m,
                row,
                col,
                delta,
            } => {
                if target_m.is_none_or(|m| m == matrix_idx) {
                    let idx = row * resp.n_cols + col;
                    if idx < resp.b_star.len() {
                        resp.b_star[idx] = (resp.b_star[idx] + (delta % Q_STREAM)) % Q_STREAM;
                    }
                }
            }
            PackedCheatMode::CorruptYAndBStar {
                matrix_idx: target_m,
                row,
                col,
                delta,
            } => {
                if target_m.is_none_or(|m| m == matrix_idx) {
                    let idx = row * resp.n_cols + col;
                    if idx < resp.b_star.len() {
                        let d = delta % Q_STREAM;
                        y_row_major[idx] = (y_row_major[idx] + d) % Q_STREAM;
                        resp.b_star[idx] = (resp.b_star[idx] + d) % Q_STREAM;
                    }
                }
            }
            PackedCheatMode::Honest => {}
            PackedCheatMode::None => {
                if let Some((row, col)) = *self.cheat_cell.lock().unwrap_or_else(|e| e.into_inner()) {
                    let idx = row * resp.n_cols + col;
                    if idx < resp.b_star.len() {
                        resp.b_star[idx] = (resp.b_star[idx] + 1) % Q_STREAM;
                    }
                }
            }
        }
        y_row_major
    }

    fn resolve_packed_block_cols(
        &self,
        matrix_idx: usize,
        packed_rows: usize,
        explicit_block_cols: usize,
    ) -> Result<usize, String> {
        let slot = self.matrix(matrix_idx)?;
        let k = slot.weights.k_cols as usize;
        if explicit_block_cols > 0 {
            if packed_rows
                .checked_mul(explicit_block_cols)
                .is_none_or(|v| v > self.stream_params.n)
            {
                return Err(format!(
                    "packed_rows ({packed_rows}) * block_cols ({explicit_block_cols}) exceeds ring_n {}",
                    self.stream_params.n
                ));
            }
            Ok(explicit_block_cols)
        } else {
            default_packed_block_cols(self.stream_params.n, k, packed_rows).ok_or_else(|| {
                format!(
                    "invalid packed_rows={packed_rows} for ring_n={} k={k}",
                    self.stream_params.n
                )
            })
        }
    }

    fn get_or_build_packed_server(
        &self,
        matrix_idx: usize,
        packed_rows: usize,
        block_cols: usize,
    ) -> Result<(Arc<PackedMatrixServer>, Arc<IntWeight>), String> {
        let slot = self.matrix(matrix_idx)?;
        let iw = slot
            .int_weight
            .as_ref()
            .cloned()
            .ok_or_else(|| format!("matrix {matrix_idx} has no IntWeight for packed stream"))?;
        let w_mat_root = slot
            .w_mat_root
            .ok_or_else(|| format!("matrix {matrix_idx} has no Dispute58 W root"))?;
        let key = (packed_rows, block_cols);
        if let Some(existing) = slot.packed.lock().unwrap_or_else(|e| e.into_inner()).get(key) {
            return Ok((existing, iw));
        }
        let _build = slot.packed_build.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(existing) = slot.packed.lock().unwrap_or_else(|e| e.into_inner()).get(key) {
            return Ok((existing, iw));
        }
        if !slot.packed.lock().unwrap_or_else(|e| e.into_inner()).can_build(key) {
            return Err(format!(
                "matrix {matrix_idx} caches only operator-pinned packed geometries"
            ));
        }
        let (layer, _mask_pub) = PackedStreamServerLayer::setup(
            &self.stream_params,
            &self.stream_crs,
            matrix_idx as u64,
            &iw,
            packed_rows,
            block_cols,
        )
        .map_err(|e| format!("PackedStreamServerLayer::setup(m={matrix_idx}): {e:?}"))?;
        let h_mat_roots_per_row = packed_h_matrix_roots_ntt(
            &self.stream_params,
            &self.stream_crs,
            matrix_idx as u64,
            &iw,
            packed_rows,
            block_cols,
        )
        .map_err(|e| format!("packed_h_matrix_roots_ntt(m={matrix_idx}): {e:?}"))?;
        let case_a_len = (self.stream_params.ell * self.stream_params.n) as u32;
        let built = Arc::new(PackedMatrixServer {
            layer,
            w_mat_root,
            h_mat_roots_per_row,
            case_a_len,
        });
        let mut map = slot.packed.lock().unwrap_or_else(|e| e.into_inner());
        map.insert(key, Arc::clone(&built))?;
        Ok((built, iw))
    }

    /// See [`Self::trigger_wavefront_prestage`] for `inline_fallback` and the result.
    fn trigger_wavefront_packed_prestage(
        self: &Arc<Self>,
        session: &Arc<StagedPackedSession>,
        start_matrix: usize,
        inline_fallback: bool,
    ) -> bool {
        let mut indices = Vec::new();
        {
            let mut started = session.started.lock().unwrap_or_else(|e| e.into_inner());
            for m_idx in start_matrix..self.matrices.len() {
                if started.insert(m_idx) && self.matrices[m_idx].int_weight.is_some() {
                    indices.push(m_idx);
                }
            }
        }
        if indices.is_empty() {
            return true;
        }
        let slot = ThreadSlot::try_acquire(&ACTIVE_PRESTAGE_THREADS, MAX_PRESTAGE_THREADS);
        if slot.is_none() && !inline_fallback {
            let mut started = session.started.lock().unwrap_or_else(|e| e.into_inner());
            for m_idx in &indices {
                started.remove(m_idx);
            }
            return false;
        }
        let st = Arc::clone(self);
        let sess = Arc::clone(session);
        let run_work = move || {
            for m_idx in indices {
                let res = (|| -> Result<Arc<PackedPrestagedMask>, String> {
                    let bc = st.resolve_packed_block_cols(
                        m_idx,
                        sess.packed_rows,
                        sess.explicit_block_cols,
                    )?;
                    let (psrv, iw) = st.get_or_build_packed_server(m_idx, sess.packed_rows, bc)?;
                    let pre = psrv
                        .layer
                        .prestage_mask(&iw, &sess.upload)
                        .map_err(|e| format!("PackedStreamServerLayer::prestage_mask: {e:?}"))?;
                    Ok(Arc::new(pre))
                })();
                let (lock, cv) = &*sess.prestaged;
                let mut map = lock.lock().unwrap_or_else(|e| e.into_inner());
                map.insert(m_idx, res);
                cv.notify_all();
            }
        };
        if let Some(slot) = slot {
            thread::spawn(move || {
                let _slot = slot;
                run_work();
            });
        } else {
            run_work();
        }
        true
    }

    fn stage_packed_session_ksk(
        self: &Arc<Self>,
        session_id: String,
        packed_rows: usize,
        explicit_block_cols: usize,
        upload: KskUpload,
        matrix_idx: usize,
        bind: Option<&SessionBind>,
    ) -> Result<(), String> {
        let tab = self.claimed_session_tab(bind)?;
        let _ = self
            .matrix(matrix_idx)?
            .stream
            .as_ref()
            .ok_or_else(|| "StreamReinsPIRe disabled for this matrix".to_string())?;
        let max_rows = hfhss_wire::col_dispute::dispute58::MAX_STREAM_ROWS.min(self.stream_params.n);
        if packed_rows == 0 || packed_rows > max_rows {
            return Err(format!(
                "packed_rows {packed_rows} exceeds max_rows {max_rows}"
            ));
        }
        let _ = self.resolve_packed_block_cols(matrix_idx, packed_rows, explicit_block_cols)?;
        let byte_charge = self.staged_packed_session_bytes(packed_rows, &upload)?;
        let ksk_root = ksk_upload_dispute58_root(std::slice::from_ref(&upload))
            .ok_or_else(|| "non-canonical packed KSK residues".to_string())?;
        if self.packed_sessions.lock().unwrap_or_else(|e| e.into_inner()).holds(&tab, &session_id, &ksk_root) {
            return Ok(());
        }
        if let Some(bind) = bind {
            self.admit_session(&session_id, &ksk_root, bind)?;
        }
        let staged = Arc::new(StagedPackedSession {
            packed_rows,
            explicit_block_cols,
            upload,
            prestaged: Arc::new((Mutex::new(BTreeMap::new()), Condvar::new())),
            started: Mutex::new(BTreeSet::new()),
        });
        self.packed_sessions
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(tab, session_id, ksk_root, Arc::clone(&staged), byte_charge)?;
        self.trigger_wavefront_packed_prestage(
            &staged,
            matrix_idx.min(self.matrices.len().saturating_sub(1)),
            true,
        );
        Ok(())
    }

    fn wait_packed_prestaged(
        self: &Arc<Self>,
        tab: TabId,
        session: &Arc<StagedPackedSession>,
        matrix_idx: usize,
    ) -> Result<Arc<PackedPrestagedMask>, PrestageWaitError> {
        let started = self.trigger_wavefront_packed_prestage(session, matrix_idx, false);
        let ready = session
            .prestaged
            .0
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .contains_key(&matrix_idx);
        if !started && !ready {
            return Err(PrestageWaitError::Busy);
        }
        wait_prestage_result(&self.prestage_waiters, tab, &*session.prestaged, matrix_idx)
    }

    fn execute_packed_query(
        self: &Arc<Self>,
        matrix_idx: usize,
        req: QueryPackedCompactBinReq,
    ) -> Result<QueryPackedCompactBinResp, String> {
        if req.query.ring_n != self.stream_params.n {
            return Err(format!(
                "packed query ring_n {} != server ring_n {}",
                req.query.ring_n, self.stream_params.n
            ));
        }
        let staged = self
            .packed_sessions
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(&req.tab, &req.session_id)
            .ok_or_else(|| "unknown packed session_id for this escrow".to_string())?;
        if staged.packed_rows != req.query.packed_rows {
            return Err(format!(
                "packed query rows {} != staged packed_rows {}",
                req.query.packed_rows, staged.packed_rows
            ));
        }
        let minimum_fee = self
            .fee_per_prompt
            .saturating_mul(req.query.packed_rows.max(1) as u64);
        if req.fee < minimum_fee {
            return Err(format!(
                "packed query fee {} below worker minimum {minimum_fee} for {} rows",
                req.fee, req.query.packed_rows
            ));
        }
        let query_root = req
            .query
            .dispute58_query_root()
            .ok_or_else(|| "non-canonical packed query residues".to_string())?;
        let ksk_root = ksk_upload_dispute58_root(std::slice::from_ref(&staged.upload))
            .ok_or_else(|| "non-canonical packed KSK residues".to_string())?;
        if let Some(ref auth) = req.qauth {
            if !auth.verify() {
                return Err("invalid Ed448 WorkerQueryAuth signature".into());
            }
            if auth.channel != req.tab
                || auth.seq != req.seq
                || auth.query_root != query_root
                || auth.ksk_root != ksk_root
                || auth.min_slot != req.min_slot
                || auth.fee != req.fee
            {
                return Err("WorkerQueryAuth metadata mismatch against packed query".into());
            }
        }
        // Authentication precedes charging; payment, sequence and in-flight admission precede
        // every expensive packed geometry or mask operation. `TabCharge` refunds later failures.
        let charge = self
            .charge_tab(
                &req.tab,
                req.seq,
                req.fee,
                req.qauth.as_ref().map(|a| &a.client_pubkey.0),
            )
            .map_err(|(_, msg)| msg)?;
        let expected_bc =
            self.resolve_packed_block_cols(matrix_idx, staged.packed_rows, staged.explicit_block_cols)?;
        if req.query.block_cols != expected_bc {
            return Err(format!(
                "packed block_cols {} != staged geometry {expected_bc}; on-demand masks are disabled",
                req.query.block_cols
            ));
        }
        let (psrv, iw) = self.get_or_build_packed_server(
            matrix_idx,
            req.query.packed_rows,
            req.query.block_cols,
        )?;
        let pre = self
            .wait_packed_prestaged(req.tab, &staged, matrix_idx)
            .map_err(PrestageWaitError::into_message)?;
        self.prestaged_hits.fetch_add(1, Ordering::Relaxed);

        let ed448_identity = self.signer.public_keys().ed448;
        let issued_slot = if ed448_identity.is_some() {
            Some(self.checked_receipt_slot(req.min_slot)?)
        } else {
            None
        };
        let (mut resp, scan) = psrv
            .layer
            .apply_prestaged_scan(&iw, &req.query, &pre)
            .ok_or_else(|| "PackedStreamServerLayer refused query".to_string())?;
        let y_row_major = scan.y().to_vec();
        #[cfg(any(test, feature = "fault-injection"))]
        let y_row_major = self.with_packed_fault(matrix_idx, &mut resp, y_row_major);

        let y_batch_tree = build_y58_tree(&y_row_major)
            .ok_or_else(|| "non-canonical packed Y residues".to_string())?;
        let y_batch_root = y_batch_tree.root();
        let b_batch_root = resp
            .dispute58_b_star_root()
            .ok_or_else(|| "non-canonical packed b* residues".to_string())?;
        resp.y_root = y_batch_root;

        // Every fallible step runs before the signer burns its `(channel, matrix_idx, seq)`
        // slot: a failure after signing would refund the charge yet leave the slot spent, and a
        // retry of the same seq could then never be signed.
        let fee = req.fee;
        let rc_unsigned = match ed448_identity {
            Some(id) => {
                let rc = self.signer.public_keys().bind_receipt_keys(WorkerStreamReceipt {
                    channel: req.tab,
                    worker: id.verifying_key,
                    model_id: self.model_id,
                    matrix_idx: matrix_idx as u32,
                    m_rows: req.query.packed_rows as u32,
                    seq: req.seq,
                    issued_slot: issued_slot.expect("checked before signing a packed receipt"),
                    query_root,
                    ksk_root,
                    y_root: y_batch_root,
                    b_star_root: b_batch_root,
                    fee,
                    signature: Ed448Signature([0u8; ED448_SIGNATURE_LEN]),
                    pq: dreggference_wire::pq_receipt::PqAttestation::UNSIGNED,
                })
                .map_err(|e| e.to_string())?;
                Some(rc)
            }
            None => None,
        };
        let receipt_digest = match rc_unsigned.as_ref() {
            Some(rc) => rc.digest(),
            None => sha256(&[
                b"DRGPACK/RCPT/v1",
                &req.tab,
                &req.seq.to_le_bytes(),
                &y_batch_root,
                &b_batch_root,
            ]),
        };

        // A signed receipt is slashable, so its defense is retained whether or not the client
        // named a court: the bond-direct court opens cases on the receipt alone.
        let needs_defenses = req.court_id != [0u8; 32]
            || self.defense_journal.is_some()
            || rc_unsigned.is_some();
        let (per_row_y_roots, per_row_d58_open_sigs) = if needs_defenses {
            let court_addr = Address::new_from_array(req.court_id);
            let (y_roots, open_sigs, mut defenses) = produce_packed_row_d58_sigs_and_defenses(
                &court_addr,
                ScaleMode::ColMaxNorm7Int,
                0,
                &receipt_digest,
                &psrv.w_mat_root,
                &psrv.h_mat_roots_per_row,
                psrv.case_a_len,
                &req.query,
                &staged.upload,
                &resp,
                &y_row_major,
                &self.signer.public_keys().ed25519,
                |court, bodies| {
                    self.signer
                        .sign_packed_row_opens(court, bodies)
                        .map_err(|e| format!("worker signer refused DRGD58OP1 opens: {e}"))
                },
            )?;
            // The batch receipt names `m_rows = packed_rows` and the `Y` root over every row; a
            // case opened on it is answered from this defense, not from the per-row ones.
            if req.query.packed_rows > 1 {
                defenses.push(packed_batch_defense(
                    &req.query,
                    &staged.upload,
                    resp.n_cols,
                    y_row_major,
                    y_batch_tree,
                )?);
            }
            let defense_slot = issued_slot.unwrap_or_else(|| self.chain_slot().unwrap_or(req.min_slot));
            self.cache_defenses(req.tab, req.seq, defense_slot, defenses)?;
            if req.court_id == [0u8; 32] {
                (Vec::new(), Vec::new())
            } else {
                (y_roots, open_sigs)
            }
        } else {
            (Vec::new(), Vec::new())
        };

        let mut charge = charge;
        if let Some(c) = charge.as_mut() {
            c.persist()?;
        }

        let ed448_bundle = match (ed448_identity, rc_unsigned) {
            (Some(id), Some(rc)) => {
                let (signed_rc, commit_sig, commitment_pq) = self
                    .signer
                    .sign_receipt_and_commitment(rc)
                    .map_err(|e| format!("WorkerEd448Signer refused packed receipt: {e}"))?;
                debug_assert_eq!(signed_rc.digest(), receipt_digest);
                if commitment_pq.pk != signed_rc.pq.pk {
                    return Err("worker receipt and fraud-statement ML-DSA-44 keys diverged".into());
                }
                Some(PackedEd448ReceiptBundle {
                    receipt: signed_rc,
                    commitment_sig: commit_sig.0,
                    commitment_pq_sig: commitment_pq.signature,
                    epoch: id.epoch,
                    pq_root: id.pq_root,
                })
            }
            _ => None,
        };

        if let Some(charge) = charge {
            charge.keep();
        }
        self.packed_queries_served.fetch_add(1, Ordering::Relaxed);
        Ok(QueryPackedCompactBinResp {
            resp,
            ed448_bundle,
            per_row_y_roots,
            per_row_d58_open_sigs,
        })
    }

    /// Called after releasing the payer lock for either way a worker receives a tick.
    fn record_verified_tick(&self, tick: &TabTickFrame, delta: u32) -> Result<(), String> {
        self.journal_tab(&TabRecord::Tick { frame: tick.to_wire_bytes() })
            .map_err(|e| format!("tick verified but not persisted: {e}"))?;
        self.total_tab_ticks_verified.fetch_add(u64::from(delta), Ordering::Relaxed);
        Ok(())
    }

    /// Verify one `DTIK0001` frame against the verifier of its escrow. The reply reports the
    /// escrow's highest verified tick and total payout as the escrow numbers them.
    fn verify_tab_tick_wire(&self, wire: &[u8]) -> Result<PayTabTickBinResp, String> {
        let tick = decode_pay_tab_tick_req(wire).map_err(|e| e.to_string())?;
        let mut map = self.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
        let acct = map
            .get_mut(&(tick.tab_id, tick.allowance_id))
            .ok_or_else(|| "unknown (tab_id, allowance_id) PayWord verifier".to_string())?;
        let delta = acct.accept_tab_tick(&tick)?;
        let reply = PayTabTickBinResp {
            delta_ticks: delta,
            highest_tick: acct.highest_tick(),
            accrued_payout: acct.total_payout(),
        };
        drop(map);
        self.record_verified_tick(&tick, delta)?;
        Ok(reply)
    }

    /// Admit one cold Merkle PayWord voucher of a registered channel, after the registry has
    /// persisted it. The acknowledgement has the same shape as a tab tick acknowledgement.
    fn verify_channel_voucher_wire(&self, wire: &[u8]) -> Result<PayTabTickBinResp, String> {
        let reply = self
            .pay_channels
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .admit_voucher_wire(wire)?;
        Ok(PayTabTickBinResp {
            delta_ticks: reply.delta_ticks,
            highest_tick: reply.highest_tick,
            accrued_payout: reply.accrued_payout,
        })
    }

    /// One watcher pass over every registered channel. A channel is settled when its owner has
    /// started the close clock or when its unsettled payout reaches `threshold`.
    fn scan_registered_pay_channels<C: ChainClient>(&self, chain: &mut C, threshold: u64) -> usize {
        settle_due_channels(&self.pay_channels, chain, &self.program_id, &*self.signer.solana_signer(), threshold)
    }
}

fn check_defense_cache_capacity(capacity: usize) -> Result<(), NodeError> {
    if capacity < MIN_DEFENSE_CACHE_CAPACITY {
        return Err(NodeError::Http(format!(
            "defense_cache_capacity {capacity} is below the {MIN_DEFENSE_CACHE_CAPACITY}-entry dispute-retention floor"
        )));
    }
    Ok(())
}

/// Hold `<base>.worker-lock` exclusively: two workers on one set of `.defenses` / `.tabs` /
/// `.channels` journals would interleave their appends.
fn lock_worker_journals(base: &std::path::Path) -> Result<std::fs::File, NodeError> {
    let path = base.with_extension("worker-lock");
    let mut opts = std::fs::OpenOptions::new();
    opts.read(true).write(true).create(true).truncate(false);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let file = opts
        .open(&path)
        .map_err(|e| NodeError::Http(format!("open worker journal lock {}: {e}", path.display())))?;
    #[cfg(unix)]
    {
        use std::os::unix::io::AsRawFd;
        // SAFETY: `file` is an open descriptor for the duration of the call.
        if unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } != 0 {
            return Err(NodeError::Http(format!(
                "worker journals at {} are locked by another worker: {}",
                base.display(),
                std::io::Error::last_os_error()
            )));
        }
    }
    Ok(file)
}

pub struct WorkerHttpServer {
    addr: SocketAddr,
    stop: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
    channel_watcher: Option<JoinHandle<()>>,
    state: Arc<WorkerState>,
}

impl WorkerHttpServer {
    /// Start a worker holding its own keys ([`LocalWorkerSigner`]).
    pub fn start(bind_addr: &str, cfg: WorkerServerConfig) -> Result<Self, NodeError> {
        check_defense_cache_capacity(cfg.defense_cache_capacity)?;
        let journal_base = cfg.ed448_signer.as_ref().map(|edcfg| edcfg.journal_path.clone());
        // The Ed448 journal lock is taken first; the companion journals open only after it.
        let signer = LocalWorkerSigner::open(cfg.worker_keypair, cfg.ed448_signer)
            .map_err(|e| NodeError::Io(std::io::Error::other(e)))?;
        Self::start_with_signer(
            bind_addr,
            WorkerServeConfig {
                program_id: cfg.program_id,
                model_id: cfg.model_id,
                weights: cfg.weights,
                extra_matrices: cfg.extra_matrices,
                security: cfg.security,
                stream_params_override: cfg.stream_params_override,
                cluster_genesis: cfg.cluster_genesis,
                crs_epoch: cfg.crs_epoch,
                fee_per_prompt: cfg.fee_per_prompt,
                rpc_url: cfg.rpc_url,
                defense_cache_capacity: cfg.defense_cache_capacity,
                journal_base,
            },
            Arc::new(signer),
        )
    }

    /// Start a worker that signs through `signer` (for example a
    /// [`crate::signer_daemon::RemoteUnixWorkerSigner`], in which case this process holds no
    /// private key).
    pub fn start_with_signer(
        bind_addr: &str,
        cfg: WorkerServeConfig,
        signer: Arc<dyn WorkerSigner>,
    ) -> Result<Self, NodeError> {
        check_defense_cache_capacity(cfg.defense_cache_capacity)?;
        let journal_lock = cfg.journal_base.as_deref().map(lock_worker_journals).transpose()?;
        let defense_journal_path = cfg.journal_base.as_ref().map(|base| base.with_extension("defenses"));
        let tab_journal_path = cfg.journal_base.as_ref().map(|base| base.with_extension("tabs"));
        let channel_journal_path = cfg.journal_base.as_ref().map(|base| base.with_extension("channels"));
        let rpc_client = cfg
            .rpc_url
            .as_deref()
            .map(RpcChainClient::new)
            .transpose()
            .map_err(|e| NodeError::Http(e.to_string()))?;
        let defense_clock = DefenseClock::default();
        let (defense_journal, recovered_defenses) = match defense_journal_path {
            Some(path) => {
                let defense_observed_slot = defense_clock.observe(rpc_client.as_ref(), &cfg.program_id);
                let (journal, records) = DefenseJournal::open_at(path, defense_observed_slot)
                    .map_err(NodeError::Http)?;
                (Some(Mutex::new(journal)), records)
            }
            None => (None, Vec::new()),
        };
        let tab_journal = match tab_journal_path {
            Some(path) => Some(TabJournal::open(path).map_err(NodeError::Http)?),
            None => None,
        };
        let mut packed_defense_cache = DefenseCache::new(cfg.defense_cache_capacity);
        // Replay is in original append order (duplicates already collapsed to their latest value),
        // so count and byte FIFO eviction retain the newest answers when recovery exceeds a budget.
        for (key, defenses) in recovered_defenses {
            packed_defense_cache.insert(key, defenses).map_err(NodeError::Http)?;
        }
        let stream_params = cfg
            .stream_params_override
            .unwrap_or_else(|| cfg.security.stream_profile().params());
        if cfg.crs_epoch != 0 && cfg.cluster_genesis == [0u8; 32] {
            return Err(NodeError::Serialization(
                "a nonzero CRS epoch requires a nonzero cluster genesis".into(),
            ));
        }
        let stream_crs = derive_epoch_stream_crs(&STREAM_CRS, &cfg.cluster_genesis, cfg.crs_epoch);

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
            let int_weight = w.to_int_weight(&format!("ptq1-layer-{idx}")).ok().map(Arc::new);
            let w_mat_root = build_w_mat_tree_from_ptq1_tiles(
                w.weight_tiles(),
                w.k_cols as usize,
                w.n_cols as usize,
                true,
            )
            .map(|(t, _, _)| t.root());
            let stream = StreamReinsPireServer::setup(
                &stream_params,
                &stream_crs,
                idx as u64,
                &w,
                w.m_rows.max(1) as usize,
            )
            .ok()
            .map(Arc::new);
            matrices.push(MatrixSlot {
                weights: w,
                stream,
                int_weight,
                w_mat_root,
                packed: Mutex::new(PackedGeometryCache::new()),
                packed_build: Mutex::new(()),
                bsgs: Mutex::new(None),
                bsgs_build: Mutex::new(()),
            });
        }
        let mroot = manifest_root(sha256, &manifest_entries)
            .ok_or_else(|| NodeError::Serialization("invalid ModelManifest entries".into()))?;

        let pay_channels = match channel_journal_path {
            Some(path) => PayChannelRegistry::open(path).map_err(NodeError::Http)?,
            None => PayChannelRegistry::new(),
        };
        let bsgs_config = if stream_params.n >= 4096 {
            BsgsSubringConfig::standard128()
        } else if stream_params.n == 2048 {
            BsgsSubringConfig::everyday80()
        } else {
            let d_feat = if stream_params.n >= 64 { 32 } else { 16 };
            let (b1, b2) = if d_feat == 32 { (8, 4) } else { (4, 4) };
            BsgsSubringConfig::insecure_test(stream_params.n, d_feat, b1, b2)
                .unwrap_or_else(|_| BsgsSubringConfig::everyday80())
        };
        let vrf_master_seed = dark_pouw::xof::SeedSource::OsEntropy.draw(b"dreggference/http/vrf-master-seed");
        let state = Arc::new(WorkerState {
            program_id: cfg.program_id,
            model_id: cfg.model_id,
            worker_address: signer.public_keys().address(),
            signer,
            _journal_lock: journal_lock,
            stream_params,
            stream_crs,
            cluster_genesis: cfg.cluster_genesis,
            crs_epoch: cfg.crs_epoch,
            matrices,
            manifest_root: mroot,
            security: cfg.security,
            fee_per_prompt: cfg.fee_per_prompt,
            rpc_url: cfg.rpc_url,
            rpc_client,
            chain_slot_cache: ChainSlotCache::default(),
            defense_clock,
            #[cfg(any(test, feature = "fault-injection"))]
            offline_pool_open: AtomicBool::new(false),
            #[cfg(any(test, feature = "fault-injection"))]
            cheat_cell: Mutex::new(None),
            #[cfg(any(test, feature = "fault-injection"))]
            bsgs_cheat_cell: Mutex::new(None),
            #[cfg(any(test, feature = "fault-injection"))]
            packed_cheat: Mutex::new(PackedCheatMode::None),
            bsgs_config,
            sessions: Mutex::new(SessionTable::new()),
            packed_sessions: Mutex::new(SessionTable::new()),
            bsgs_sessions: Mutex::new(SessionTable::new()),
            chat_slot: Mutex::new(None),
            unbilled_chat: AtomicBool::new(cfg.fee_per_prompt == 0),
            #[cfg(test)]
            drop_chat_reply: AtomicBool::new(false),
            #[cfg(test)]
            fail_next_tab_record: AtomicBool::new(false),
            stapled_model: Mutex::new(None),
            stapled_matrix0_cache: Mutex::new(None),
            vrf_master_seed: Mutex::new(vrf_master_seed),
            vrf_next_seq: AtomicU64::new(1),
            vrf_issued_commits: Mutex::new(BTreeMap::new()),
            packed_defense_cache: Mutex::new(packed_defense_cache),
            defense_journal,
            tab_journal: Mutex::new(None),
            pay_channels: Mutex::new(pay_channels),
            raa_pir: Mutex::new(BTreeMap::new()),
            tab_verifiers: Mutex::new(BTreeMap::new()),
            anon_pools: Mutex::new(BTreeMap::new()),
            prestage_waiters: Mutex::new(BTreeSet::new()),
            prestaged_hits: AtomicU64::new(0),
            packed_queries_served: AtomicU64::new(0),
            total_tab_ticks_verified: AtomicU64::new(0),
            min_unit_price: AtomicU64::new(0),
            advertised_endpoint: Mutex::new(None),
            col_shard_assignment: Mutex::new(None),
            admin_token_digest: Mutex::new(None),
        });
        if let Some((journal, records)) = tab_journal {
            state.replay_tab_journal(records);
            *state.tab_journal.lock().unwrap_or_else(|e| e.into_inner()) = Some(journal);
        }
        let listener = TcpListener::bind(bind_addr)?;
        listener.set_nonblocking(true)?;
        let addr = listener.local_addr()?;
        *state.advertised_endpoint.lock().unwrap_or_else(|e| e.into_inner()) =
            Some(format!("http://{addr}"));
        let stop = Arc::new(AtomicBool::new(false));
        let stop_flag = Arc::clone(&stop);
        let st = Arc::clone(&state);

        let handle = thread::spawn(move || {
            let pool_state = Arc::clone(&st);
            let pool: ConnPool<(TcpStream, Permit)> =
                ConnPool::new(WORKER_POOL_THREADS, move |(stream, permit)| {
                    serve_worker_connection(&pool_state, stream, &permit);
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
                    Err(e) => {
                        eprintln!("[worker] accept failed: {e}; retrying");
                        thread::sleep(Duration::from_millis(50));
                        continue;
                    }
                }
            }
            pool.shutdown();
        });

        let channel_watcher = state.rpc_url.as_ref().map(|rpc_url| {
            let rpc_url = rpc_url.clone();
            let watcher_state = Arc::clone(&state);
            let watcher_stop = Arc::clone(&stop);
            thread::spawn(move || {
                let mut last_scan = Instant::now()
                    .checked_sub(CHANNEL_WATCH_POLL)
                    .unwrap_or_else(Instant::now);
                while !watcher_stop.load(Ordering::Relaxed) {
                    if last_scan.elapsed() >= CHANNEL_WATCH_POLL {
                        match RpcChainClient::new(&rpc_url) {
                            Ok(mut rpc) => {
                                watcher_state.scan_registered_pay_channels(
                                    &mut rpc,
                                    DEFAULT_CHANNEL_SETTLE_THRESHOLD,
                                );
                            }
                            Err(e) => eprintln!("[worker] PayChannel watcher RPC setup failed: {e}"),
                        }
                        last_scan = Instant::now();
                    }
                    thread::sleep(Duration::from_millis(100));
                }
            })
        });

        Ok(Self {
            addr,
            stop,
            handle: Some(handle),
            channel_watcher,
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

    pub fn packed_queries_served(&self) -> u64 {
        self.state.packed_queries_served.load(Ordering::Relaxed)
    }

    pub fn total_tab_ticks_verified(&self) -> u64 {
        self.state.total_tab_ticks_verified.load(Ordering::Relaxed)
    }

    pub fn worker_ed25519_pubkey(&self) -> [u8; 32] {
        self.state.signer.public_keys().ed25519
    }

    /// Public halves of the keys this worker signs with.
    pub fn worker_public_keys(&self) -> &crate::worker_signer::WorkerPublicKeys {
        self.state.signer.public_keys()
    }

    /// The operator's Solana signer (a `signer-daemon` client when the worker holds no keys).
    pub fn worker_solana_signer(&self) -> Arc<dyn Signer + Send + Sync> {
        self.state.signer.solana_signer()
    }

    /// Eagerly pre-setup `PackedStreamServerLayer` and per-row `Dispute58` `H'_W` roots across
    /// all hosted matrices in parallel for `packed_rows`-way negacyclic ring-slot packing.
    /// Build and serve matrix `matrix_idx`'s RAA PIR sketch database at `packed_rows` on
    /// `/v1/pir/raa/*`, returning its RAA sketch root (what the model registrar attests).
    pub fn enable_raa_pir(&self, matrix_idx: usize, packed_rows: usize) -> Result<[u8; 32], NodeError> {
        let st = &self.state;
        let iw = st
            .matrix(matrix_idx)
            .map_err(NodeError::Serialization)?
            .int_weight
            .as_ref()
            .cloned()
            .ok_or_else(|| NodeError::Serialization(format!("matrix {matrix_idx} has no IntWeight")))?;
        let svc = crate::sketch_pir::RaaPirService::build(&st.stream_params, &st.stream_crs, matrix_idx as u64, &iw, packed_rows)
            .map_err(|e| NodeError::Serialization(e.to_string()))?;
        let root = svc.raa_root;
        st.raa_pir.lock().unwrap_or_else(|e| e.into_inner()).insert((matrix_idx, packed_rows), Arc::new(svc));
        Ok(root)
    }

    pub fn prepare_packed_layers(&self, packed_rows: usize) -> Result<(), NodeError> {
        let st = Arc::clone(&self.state);
        let n = st.matrices.len();
        let res: Result<Vec<()>, String> = (0..n)
            .into_par_iter()
            .map(|m_idx| {
                let bc = st.resolve_packed_block_cols(m_idx, packed_rows, 0)?;
                let (server, _) = st.get_or_build_packed_server(m_idx, packed_rows, bc)?;
                st.matrices[m_idx]
                    .packed
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .pin((packed_rows, bc), server)?;
                Ok(())
            })
            .collect();
        res.map(|_| ()).map_err(NodeError::Serialization)
    }

    /// Register a post-quantum `PayWord` [`TabTickVerifier`] on this worker server so incoming
    /// `OP_PAY_TAB_TICK` (`108 B` `DTIK0001`) frames are verified in `~114 ns` and queries billed
    /// to its escrow are served. The verifier may resume at an on-chain checkpoint. The
    /// escrow account is taken to be at the verifier's `tab_id`. `payer` is the Ed25519 key that
    /// signs the escrow's session binds; without one its sessions are bound by tick only.
    pub fn register_tab_verifier(
        &self,
        verifier: TabTickVerifier,
        payer: Option<[u8; 32]>,
    ) -> Result<(), NodeError> {
        let address = Address::new_from_array(verifier.tab_id());
        self.state
            .register_tab(verifier, address, payer, TAB_CREDIT_QUERIES, None, None)
            .map_err(NodeError::Http)
    }

    /// Serve pool opens that this worker does not submit on chain (`submit_onchain == false`, or
    /// no RPC configured), taking the opener's `current_slot`. Such an escrow does not exist and
    /// its ticks pay nothing: this is for tests of bundle verification and of the open's wire.
    #[cfg(any(test, feature = "fault-injection"))]
    pub fn set_offline_pool_open(&self, on: bool) {
        self.state.offline_pool_open.store(on, Ordering::Relaxed);
    }

    /// Exempt `relay` from the per-address connection cap: it is an onion exit or a proxy that
    /// carries many clients on one source address. Loopback peers are exempt already. Clients
    /// behind it are still bounded per escrow.
    pub fn trust_relay(&self, relay: std::net::IpAddr) {
        crate::connections::HTTP_REQUESTS.trust_relay(relay);
    }

    /// Refuse escrows (direct or pool-funded) whose `unit_price` is below `floor` atoms.
    pub fn set_min_unit_price(&self, floor: u64) {
        self.state.min_unit_price.store(floor, Ordering::Relaxed);
    }

    /// Authorize on-demand claims (`POST /v1/tab/claim`, `OP_CLAIM_TAB`) carrying `token`;
    /// `None` refuses them all. The token must be at least [`MIN_ADMIN_TOKEN_LEN`] bytes.
    pub fn set_admin_token(&self, token: Option<&str>) -> Result<(), NodeError> {
        let digest = match token {
            Some(t) if t.len() < MIN_ADMIN_TOKEN_LEN => {
                return Err(NodeError::Http(format!(
                    "admin token is {} bytes; at least {MIN_ADMIN_TOKEN_LEN} required",
                    t.len()
                )))
            }
            Some(t) => Some(*blake3::hash(t.as_bytes()).as_bytes()),
            None => None,
        };
        *self.state.admin_token_digest.lock().unwrap_or_else(|e| e.into_inner()) = digest;
        Ok(())
    }

    /// What every registered escrow owes this worker beyond its last landed claim.
    pub fn tab_backlog(&self) -> Vec<TabBacklog> {
        self.state.tab_backlog().into_iter().map(|(_, b)| b).collect()
    }

    /// Land the verified ticks of every escrow that `policy` says is due.
    pub fn sweep_tab_claims(&self, policy: &TabSweepPolicy) -> TabSweepReport {
        self.state.sweep_tab_claims(policy)
    }

    /// Defense material for the `Dispute58` case whose account data is `case_state`.
    pub fn defense_for_case(
        &self,
        case_state: &[u8],
    ) -> Result<Option<(StreamWorkerDefense, StreamModelCommitments)>, String> {
        self.state.dispute58_defense_for_case(case_state)
    }

    /// This worker's retained defenses as a [`CaseDefenseSource`] for a court watcher.
    pub fn case_defense_source(&self) -> Arc<dyn CaseDefenseSource> {
        Arc::clone(&self.state) as Arc<dyn CaseDefenseSource>
    }

    /// Watch `cfg.court_id` for cases against this worker and answer them from its defenses.
    pub fn spawn_court_watcher(&self, cfg: CourtWatcherConfig) -> Result<CourtWatcher, NodeError> {
        CourtWatcher::spawn(cfg, self.state.signer.solana_signer(), self.case_defense_source())
        .map_err(NodeError::Http)
    }

    /// Register a verifier pinned to the `DRGTAB01` escrow account bytes `account_data` at `tab`.
    pub fn register_tab_escrow(&self, tab: Address, account_data: &[u8]) -> Result<(), NodeError> {
        self.state
            .register_tab_escrow(tab, account_data)
            .map_err(NodeError::Http)
    }

    /// Snapshot the highest verified [`TabTickVoucher`] for `(tab_id, allowance_id)`, numbered as
    /// the escrow numbers its ticks.
    pub fn tab_verifier_voucher(
        &self,
        tab_id: &TabId,
        allowance_id: &AllowanceId,
    ) -> Option<TabTickVoucher> {
        self.state
            .tab_verifiers
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(&(*tab_id, *allowance_id))
            .map(|a| a.verifier.current_voucher())
    }

    /// Current `(highest_tick, accrued_payout)` for `(tab_id, allowance_id)`.
    pub fn tab_verifier_stats(
        &self,
        tab_id: &TabId,
        allowance_id: &AllowanceId,
    ) -> Option<(u32, u64)> {
        let map = self.state.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
        let a = map.get(&(*tab_id, *allowance_id))?;
        Some((a.highest_tick(), a.total_payout()))
    }

    /// Fees of every query this worker answered on `(tab_id, allowance_id)` since it registered
    /// the escrow.
    pub fn tab_answered_fee(&self, tab_id: &TabId, allowance_id: &AllowanceId) -> Option<u64> {
        let map = self.state.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
        map.get(&(*tab_id, *allowance_id)).map(|a| a.answered_fee)
    }

    /// Corrupt `b*[row, col]` by `+1 mod Q_STREAM` in every answer (`None`: answer honestly).
    #[cfg(any(test, feature = "fault-injection"))]
    pub fn set_cheat_cell(&self, cell: Option<(usize, usize)>) {
        *self.state.cheat_cell.lock().unwrap_or_else(|e| e.into_inner()) = cell;
    }

    /// Corrupt `b*[dr, col]` by `+1 mod Q_STREAM` in `/v1/stream/bsgs_query` replies (`None`: honest).
    #[cfg(any(test, feature = "fault-injection"))]
    pub fn set_bsgs_cheat_cell(&self, cell: Option<(usize, usize)>) {
        *self.state.bsgs_cheat_cell.lock().unwrap_or_else(|e| e.into_inner()) = cell;
    }

    /// Active `BSGS-Epoch-StreamReinsPIRe` configuration hosted on `/v1/stream/bsgs_{session,query}`.
    pub fn bsgs_config(&self) -> BsgsSubringConfig {
        self.state.bsgs_config
    }

    #[cfg(test)]
    pub fn dispute58_defense_for_case_state(
        &self,
        st: &[u8],
    ) -> Result<Option<(StreamWorkerDefense, StreamModelCommitments)>, String> {
        self.state.dispute58_defense_for_case(st)
    }

    #[cfg(test)]
    pub fn bsgs_session_bytes(&self) -> usize {
        self.state
            .bsgs_sessions
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .bytes
    }

    /// Attach a [`crate::bonsai_engine::BonsaiGgufModel`] for `/v1/chat/completions` (`prove_mode: "stapled"`),
    /// pre-packing and `Standard128` `OuterLab71`-committing every `PTQ1_0` projection (including `lm_head`)
    /// ONCE at attach/startup time so HTTP requests incur `0` per-request weight re-hashing!
    pub fn attach_stapled_model(
        &self,
        model_name: impl Into<String>,
        model: Arc<crate::bonsai_engine::BonsaiGgufModel>,
    ) -> Result<[u8; 32], NodeError> {
        let all_weights = model.worker_weights(false, true);
        let (shared_cache, model_commitment, _proj_count) =
            crate::bonsai_engine::precommit_stapled_model_weights(&all_weights)
                .map_err(NodeError::Inference)?;
        *self.state.stapled_model.lock().unwrap_or_else(|e| e.into_inner()) =
            Some(Arc::new(CachedStapledModel {
                model_name: model_name.into(),
                model,
                shared_cache,
                model_commitment,
            }));
        Ok(model_commitment)
    }

    /// Chat requests carry neither QAUTH nor a payer. Enabling this
    /// explicitly donates chat work even when matrix queries are billed.
    pub fn set_unbilled_chat_enabled(&self, enabled: bool) {
        self.state.unbilled_chat.store(enabled, Ordering::Release);
    }

    /// Pin the worker's master VRF seed (never revealed directly; each `GET /v1/chat/vrf_commit`
    /// derives a fresh single-use ephemeral nonce `H(master_seed || vrf_seq)`).
    pub fn set_vrf_master_seed(&self, master_seed: [u8; 32]) {
        *self.state.vrf_master_seed.lock().unwrap_or_else(|e| e.into_inner()) = master_seed;
        self.state.vrf_issued_commits.lock().unwrap_or_else(|e| e.into_inner()).clear();
    }

    /// Adversarial fault-injection helper: silently replace the server's secret ephemeral VRF nonce
    /// for an already-issued `vrf_seq` so tests verify that clients detect server VRF rerolls!
    #[cfg(any(test, feature = "fault-injection"))]
    pub fn tamper_issued_vrf_nonce(&self, vrf_seq: u64, forged_nonce: [u8; 32]) {
        let mut map = self
            .state
            .vrf_issued_commits
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if let Some(entry) = map.get_mut(&vrf_seq) {
            entry.0 = forged_nonce;
        }
    }

    /// Configure adversarial fault injection for packed multi-row `OP_QUERY_PACKED_COMPACT` calls.
    #[cfg(any(test, feature = "fault-injection"))]
    pub fn set_packed_cheat_mode(&self, mode: PackedCheatMode) {
        *self.state.packed_cheat.lock().unwrap_or_else(|e| e.into_inner()) = mode;
    }

    /// Shrink the RAM defense ring below its `4,096`-entry retention floor, so a test can push a
    /// defense out to the journal with a few queries. Takes effect at the next insert.
    #[cfg(any(test, feature = "fault-injection"))]
    pub fn set_defense_cache_capacity(&self, capacity: usize) {
        self.state.packed_defense_cache.lock().unwrap_or_else(|e| e.into_inner()).capacity = capacity.max(1);
    }

    /// Retrieve cached per-row [`StreamWorkerDefense`] bundles retained for `(tab, seq)` so
    /// an interactive `Dispute58` court test can exercise worker defense & single-step conviction.
    pub fn packed_defenses(&self, tab: &[u8; 32], seq: u64) -> Option<Vec<StreamWorkerDefense>> {
        self.state
            .packed_defense_cache
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(&(*tab, seq))
            .cloned()
    }

    pub fn stream_server(&self) -> Option<&StreamReinsPireServer> {
        self.state.matrices[0].stream.as_deref()
    }

    /// The live dual-signed `DRGWADV1` discovery advert served at `GET /v1/worker/advert`.
    pub fn signed_worker_advert(&self) -> Result<SignedWorkerAdvert, NodeError> {
        self.state.signed_worker_advert().map_err(NodeError::Http)
    }

    /// Override the externally reachable endpoint URL in subsequently signed adverts.
    pub fn set_worker_advert_endpoint(&self, endpoint: impl Into<String>) {
        *self.state.advertised_endpoint.lock().unwrap_or_else(|e| e.into_inner()) = Some(endpoint.into());
    }

    /// Advertise this endpoint as column shard `Some((index, count))`, or as an unsharded worker for `None`.
    pub fn set_col_shard_assignment(&self, assignment: Option<(u16, u16)>) {
        *self.state.col_shard_assignment.lock().unwrap_or_else(|e| e.into_inner()) = assignment;
    }

    /// Returns the Ed448 verifying key if this worker was started with a persistent Ed448 signer.
    pub fn ed448_verifying_key(&self) -> Option<Ed448VerifyingKey> {
        self.state.signer.public_keys().ed448.map(|id| id.verifying_key)
    }

    /// Sign (or return the idempotently cached) `CorruptStreamColumn` commitment via the worker's
    /// crash-persistent Ed448 signer.
    pub fn sign_ed448_commitment(
        &self,
        receipt: &WorkerStreamReceipt,
    ) -> Result<Ed448Signature, WorkerSignerError> {
        self.state.signer.sign_commitment(receipt)
    }

    /// Start the worker HTTP server and register a `DRGPOOL4` anonymous Merkle pool in one call.
    pub fn start_with_anon_pool(
        bind_addr: &str,
        cfg: WorkerServerConfig,
        policy: AnonPoolPolicyConfig,
    ) -> Result<Self, NodeError> {
        let srv = Self::start(bind_addr, cfg)?;
        srv.register_anon_pool(policy)?;
        Ok(srv)
    }

    /// Register a `DRGPOOL4` anonymous Merkle pool hosted on `/v1/pool/{deposit,merkle-proof,open-tab}`.
    pub fn register_anon_pool(&self, policy: AnonPoolPolicyConfig) -> Result<Address, NodeError> {
        let pool_id = policy.pool_id;
        let ledger = AnonPoolLedger::new(
            self.state.program_id,
            self.state.cluster_genesis,
            self.state.worker_address,
            self.state.model_id,
            self.state.worker_address,
            policy,
        )
        .map_err(|e| NodeError::Serialization(format!("invalid anon pool config: {e:?}")))?;
        let (pda, _) = anon_pool_pda(&self.state.program_id, &pool_id);
        self.state
            .anon_pools
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(pool_id, Arc::new(Mutex::new(ledger)));
        Ok(pda)
    }

    pub fn anon_pool_state(&self, pool_id: &[u8; 32]) -> Option<AnonPoolState<Box<[u8]>>> {
        let ledger = self.state.anon_pools.lock().unwrap_or_else(|e| e.into_inner()).get(pool_id).cloned()?;
        let guard = ledger.lock().unwrap_or_else(|e| e.into_inner());
        Some(guard.state().clone())
    }

    pub fn anon_pool_quad_state(&self, pool_id: &[u8; 32]) -> Option<AnonPoolState<Box<[u8]>>> {
        let ledger = self.state.anon_pools.lock().unwrap_or_else(|e| e.into_inner()).get(pool_id).cloned()?;
        let guard = ledger.lock().unwrap_or_else(|e| e.into_inner());
        Some(guard.quad_state().clone())
    }

    pub fn anon_pool_nullifier(
        &self,
        pool_id: &[u8; 32],
        nullifier: &[u8; 32],
    ) -> Option<PoolNullifierRecord> {
        let ledger = self.state.anon_pools.lock().unwrap_or_else(|e| e.into_inner()).get(pool_id).cloned()?;
        let guard = ledger.lock().unwrap_or_else(|e| e.into_inner());
        guard.nullifier_record(nullifier).copied()
    }

    pub fn shutdown(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
        if let Some(h) = self.channel_watcher.take() {
            let _ = h.join();
        }
    }
}

impl Drop for WorkerHttpServer {
    fn drop(&mut self) {
        self.shutdown();
    }
}

/// A blocking reader whose syscall timeout is recomputed from one absolute per-frame deadline.
/// Unlike a bare `SO_RCVTIMEO`, a peer dribbling one byte per syscall cannot extend the frame
/// forever. `BufReader` may already hold later bytes; those do not perform I/O or reset the clock.
struct DeadlineReader {
    stream: TcpStream,
    deadline: Instant,
    prefix: [u8; 8],
    prefix_pos: usize,
}

impl DeadlineReader {
    fn new(stream: TcpStream, timeout: Duration) -> Self {
        Self {
            stream,
            deadline: Instant::now() + timeout,
            prefix: [0u8; 8],
            prefix_pos: 8,
        }
    }

    fn reset(&mut self, timeout: Duration) {
        self.deadline = Instant::now() + timeout;
    }

    fn unread_prefix(&mut self, prefix: [u8; 8]) {
        self.prefix = prefix;
        self.prefix_pos = 0;
    }
}

impl Read for DeadlineReader {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        if self.prefix_pos < self.prefix.len() {
            let n = (self.prefix.len() - self.prefix_pos).min(buf.len());
            buf[..n].copy_from_slice(&self.prefix[self.prefix_pos..self.prefix_pos + n]);
            self.prefix_pos += n;
            return Ok(n);
        }
        let remaining = self.deadline.checked_duration_since(Instant::now()).ok_or_else(|| {
            std::io::Error::new(std::io::ErrorKind::TimedOut, "frame read deadline expired")
        })?;
        if remaining.is_zero() {
            return Err(std::io::Error::new(
                std::io::ErrorKind::TimedOut,
                "frame read deadline expired",
            ));
        }
        self.stream.set_read_timeout(Some(remaining))?;
        self.stream.read(buf)
    }
}

impl CaseDefenseSource for WorkerState {
    fn defense_for_case(
        &self,
        case_state: &[u8],
    ) -> Result<Option<(StreamWorkerDefense, StreamModelCommitments)>, String> {
        self.dispute58_defense_for_case(case_state)
    }
}

fn connection_read_budget(started: Instant, now: Instant, keepalive: bool) -> Option<Duration> {
    let lifetime = MAX_CONNECTION_LIFETIME.checked_sub(now.saturating_duration_since(started))?;
    if lifetime.is_zero() {
        return None;
    }
    let request = if keepalive {
        KEEPALIVE_NEXT_REQ_TIMEOUT
    } else {
        FRAME_READ_TIMEOUT
    };
    Some(request.min(lifetime))
}

fn serve_worker_connection(state: &Arc<WorkerState>, stream: TcpStream, permit: &Permit) {
    let started = Instant::now();
    let _ = stream.set_nonblocking(false);
    let _ = stream.set_nodelay(true);
    let _ = stream.set_write_timeout(Some(FRAME_READ_TIMEOUT));

    // Read strictly the 8-byte discriminator under a five-second absolute deadline before wrapping
    // in BufReader; for HTTP/1.1 connections those 8 bytes are replayed via `unread_prefix`.
    let mut deadline_reader = DeadlineReader::new(stream, INITIAL_READ_TIMEOUT);
    let mut magic = [0u8; 8];
    if deadline_reader.read_exact(&mut magic).is_err() {
        return;
    }
    if magic == DRGBIN_MAGIC {
        let mut reader = BufReader::new(deadline_reader);
        let Ok(mut writer) = reader.get_ref().stream.try_clone() else {
            return;
        };
        let mut served = 0usize;
        loop {
            let Some(budget) = connection_read_budget(started, Instant::now(), served > 0) else {
                break;
            };
            reader.get_mut().reset(budget);
            let Ok(Some(frame)) = DrgBinFrame::read_from(&mut reader) else {
                break;
            };
            permit.touch();
            let resp = handle_worker_bin_frame(state, frame);
            if resp.write_to(&mut writer).is_err() {
                break;
            }
            served += 1;
            if started.elapsed() >= MAX_CONNECTION_LIFETIME {
                break;
            }
        }
        return;
    }

    deadline_reader.unread_prefix(magic);
    let mut reader = BufReader::new(deadline_reader);
    // Persistent HTTP/1.1 Keep-Alive loop over the buffered, deadline-bounded reader.
    let Ok(mut writer) = reader.get_ref().stream.try_clone() else {
        return;
    };
    let mut served = 0usize;
    loop {
        let Some(budget) = connection_read_budget(started, Instant::now(), served > 0) else {
            let _ = write_http_response(
                &mut writer,
                "408 Request Timeout",
                "application/json",
                &err_json("connection lifetime expired"),
                false,
            );
            break;
        };
        reader.get_mut().reset(budget);
        let req = match read_http_request_keepalive(&mut reader) {
            Ok(Some(req)) => req,
            Ok(None) => break,
            Err(e) => {
                if matches!(e.kind(), std::io::ErrorKind::TimedOut | std::io::ErrorKind::WouldBlock) {
                    let _ = write_http_response(
                        &mut writer,
                        "408 Request Timeout",
                        "application/json",
                        &err_json("keep-alive next-request deadline expired"),
                        false,
                    );
                }
                break;
            }
        };
        permit.touch();
        let (status, ctype, resp_bytes) =
            handle_worker_http_req(state, &req.method, &req.path, &req.content_type, &req.body);
        #[cfg(test)]
        if req.path == "/v1/chat/completions" && status == "200 OK"
            && state.drop_chat_reply.swap(false, Ordering::SeqCst)
        {
            break;
        }
        let keep_alive = req.keep_alive && started.elapsed() < MAX_CONNECTION_LIFETIME;
        if write_http_response(&mut writer, status, ctype, &resp_bytes, keep_alive).is_err() {
            break;
        }
        served += 1;
        if !keep_alive {
            break;
        }
    }
}

fn handle_worker_bin_frame(state: &Arc<WorkerState>, frame: DrgBinFrame) -> DrgBinFrame {
    let sid = frame.stream_id;
    let m_idx = usize::from(frame.matrix_idx);
    match frame.op {
        OP_INFO => {
            let info = build_worker_info(state);
            DrgBinFrame::response(sid, OP_INFO, 0, frame.matrix_idx, serde_json::to_vec(&info).unwrap())
        }
        OP_STREAM_PARAMS => match state.matrix(m_idx).ok().and_then(|s| s.stream.as_ref()) {
            Some(srv) => {
                let wire = StreamParamsWire::from_server_at_epoch(
                    state.security,
                    srv,
                    &state.cluster_genesis,
                    state.crs_epoch,
                );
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
            Ok(staged) => match state.stage_session_ksk(
                staged.session_id,
                staged.uploads,
                m_idx,
                staged.bind.as_ref(),
            ) {
                Ok(()) => DrgBinFrame::response(sid, OP_STAGE_KSK, 0, frame.matrix_idx, vec![1]),
                Err(msg) => DrgBinFrame::error(sid, msg),
            },
            Err(e) => DrgBinFrame::error(sid, e.to_string()),
        },
        OP_QUERY_COMPACT => {
            let req = match QueryBinReq::decode(&frame.payload) {
                Ok(r) => r,
                Err(e) => return DrgBinFrame::error(sid, e.to_string()),
            };
            let Some(session_id) = req.session_id.as_deref() else {
                return DrgBinFrame::error(sid, "stream query requires session_id");
            };
            match state.execute_query(
                m_idx,
                req.tab,
                req.seq,
                req.fee,
                req.min_slot,
                req.m_rows,
                req.qauth.as_ref(),
                &req.query,
                session_id,
            ) {
                Ok((receipt, resp)) => {
                    let payload = QueryCompactBinResp::encode(&receipt, &resp);
                    let mut flags = FLAG_COMPACT_BSTAR_ONLY;
                    if state.matrices.len() > 1 {
                        flags |= FLAG_MANIFEST_MATRIX;
                    }
                    DrgBinFrame::response(sid, OP_QUERY_COMPACT, flags, frame.matrix_idx, payload)
                }
                Err((_, msg)) => DrgBinFrame::error(sid, msg),
            }
        }
        OP_CLAIM_TAB => {
            let req: TabClaimRequest = match serde_json::from_slice(&frame.payload) {
                Ok(r) => r,
                Err(e) => return DrgBinFrame::error(sid, e.to_string()),
            };
            match handle_tab_claim(state, req) {
                Ok(rep) => DrgBinFrame::response(
                    sid,
                    OP_CLAIM_TAB,
                    0,
                    frame.matrix_idx,
                    serde_json::to_vec(&rep).unwrap(),
                ),
                Err((_, msg)) => DrgBinFrame::error(sid, msg),
            }
        }
        OP_STAGE_PACKED_KSK => match StagePackedKskBin::decode(&frame.payload) {
            Ok(staged) => match state.stage_packed_session_ksk(
                staged.session_id,
                staged.packed_rows as usize,
                staged.block_cols as usize,
                staged.upload,
                m_idx,
                staged.bind.as_ref(),
            ) {
                Ok(()) => DrgBinFrame::response(
                    sid,
                    OP_STAGE_PACKED_KSK,
                    FLAG_PACKED_MULTI_ROW,
                    frame.matrix_idx,
                    vec![1],
                ),
                Err(msg) => DrgBinFrame::error(sid, msg),
            },
            Err(e) => DrgBinFrame::error(sid, e.to_string()),
        },
        OP_QUERY_PACKED_COMPACT => {
            let req = match QueryPackedCompactBinReq::decode(&frame.payload) {
                Ok(r) => r,
                Err(e) => return DrgBinFrame::error(sid, e.to_string()),
            };
            match state.execute_packed_query(m_idx, req) {
                Ok(reply) => {
                    let mut flags = FLAG_COMPACT_BSTAR_ONLY | FLAG_PACKED_MULTI_ROW;
                    if state.matrices.len() > 1 {
                        flags |= FLAG_MANIFEST_MATRIX;
                    }
                    if reply.ed448_bundle.is_some() {
                        flags |= FLAG_HAS_ED448_RECEIPT;
                    }
                    if !reply.per_row_d58_open_sigs.is_empty() {
                        flags |= FLAG_HAS_D58_OPEN_SIGS;
                    }
                    match reply.encode() {
                        Ok(payload) => DrgBinFrame::response(
                            sid,
                            OP_QUERY_PACKED_COMPACT,
                            flags,
                            frame.matrix_idx,
                            payload,
                        ),
                        Err(e) => DrgBinFrame::error(sid, e.to_string()),
                    }
                }
                Err(msg) => DrgBinFrame::error(sid, msg),
            }
        }
        OP_PAY_TAB_TICK => match state.verify_tab_tick_wire(&frame.payload) {
            Ok(ack) => DrgBinFrame::response(
                sid,
                OP_PAY_TAB_TICK,
                0,
                frame.matrix_idx,
                ack.encode().to_vec(),
            ),
            Err(msg) => DrgBinFrame::error(sid, msg),
        },
        OP_PAY_CHANNEL_VOUCHER => match state.verify_channel_voucher_wire(&frame.payload) {
            Ok(ack) => DrgBinFrame::response(
                sid,
                OP_PAY_CHANNEL_VOUCHER,
                0,
                frame.matrix_idx,
                ack.encode().to_vec(),
            ),
            Err(msg) => DrgBinFrame::error(sid, msg),
        },
        other => DrgBinFrame::error(sid, format!("unknown DRGBIN01 opcode {other}")),
    }
}

fn build_worker_info(state: &WorkerState) -> WorkerInfoResponse {
    let m0 = &state.matrices[0];
    WorkerInfoResponse {
        status: "ok".into(),
        worker_pubkey: state.worker_address.to_string(),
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
        ed448_pubkey_hex: state
            .signer
            .public_keys()
            .ed448
            .map(|id| hex_encode(id.verifying_key.as_bytes())),
    }
}

/// Land the worker's highest verified voucher of one escrow on chain, for the operator only.
fn handle_tab_claim(
    state: &WorkerState,
    req: TabClaimRequest,
) -> Result<TabClaimResponse, (&'static str, String)> {
    state
        .authorize_admin(req.admin_token.as_deref())
        .map_err(|e| ("403 Forbidden", e))?;
    let tab = hex_decode_fixed::<32>(&req.tab_hex).map_err(|e| ("400 Bad Request", e))?;
    claim_tab_now(state, &tab)
}

/// Land the highest verified voucher of escrow `tab` and record the landed tick.
fn claim_tab_now(
    state: &WorkerState,
    tab: &TabId,
) -> Result<TabClaimResponse, (&'static str, String)> {
    let tab = *tab;
    let _rpc_permit = ThreadSlot::try_acquire(&ACTIVE_CLAIM_RPC_CALLS, MAX_CLAIM_RPC_CALLS)
        .ok_or(("429 Too Many Requests", "worker claim RPC concurrency budget exhausted".into()))?;
    let mut rpc = state
        .rpc_client
        .clone()
        .ok_or(("400 Bad Request", "worker has no Solana RPC configured".into()))?;
    let (address, claim_lock) = {
        let map = state.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
        find_tab_by_address(&map, &tab)
            .or_else(|| map.range((tab, [0u8; 32])..=(tab, [0xFFu8; 32])).next())
            .map(|(_, a)| (a.address, Arc::clone(&a.claim_lock)))
            .ok_or_else(|| ("404 Not Found", "no tick verifier is registered for this escrow".into()))?
    };
    let _claim = claim_lock.lock().unwrap_or_else(|e| e.into_inner());
    let voucher = {
        let map = state.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
        find_tab_by_address(&map, address.as_array())
            .map(|(_, a)| a.verifier.current_voucher())
            .ok_or_else(|| ("404 Not Found", "escrow disappeared before its claim".into()))?
    };
    let rep = submit_tab_claim(
        &mut rpc,
        &state.program_id,
        &*state.signer.solana_signer(),
        &address,
        &voucher,
    )
    .map_err(|e| {
        // A prefix of the multi-transaction claim may already have landed.
        let mut map = state.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
        if let Some((_, acct)) = find_tab_by_address_mut(&mut map, address.as_array()) {
            acct.refresh_claim = true;
        }
        eprintln!("[worker] tab claim error: {e}");
        ("500 Internal Server Error", e.to_string())
    })?;
    let mut map = state.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
    if let Some((_, acct)) = find_tab_by_address_mut(&mut map, address.as_array()) {
        acct.claimed_tick = acct.claimed_tick.max(rep.settled_tick);
        acct.refresh_claim = false;
    }
    Ok(rep)
}

/// Bind the query key named by a `POST /v1/tab/qauth-key` body to its registered escrow.
fn handle_tab_qauth_key(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    let req: TabQauthKeyRequest = match serde_json::from_slice(body) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let parsed = hex_decode_fixed::<32>(&req.tab_hex).and_then(|tab| {
        Ok((
            tab,
            hex_decode_fixed::<ED448_PUBLIC_KEY_LEN>(&req.ed448_pk_hex)?,
            hex_decode_fixed::<64>(&req.payer_sig_hex)?,
        ))
    });
    let (tab, pk, sig) = match parsed {
        Ok(p) => p,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    match state.bind_qauth_key(&tab, &pk, &sig) {
        Ok(()) => ("200 OK", b"{}".to_vec()),
        Err((status, msg)) => (status, err_json(msg)),
    }
}

/// Register the escrow named by a `POST /v1/tab/register` body, reading it from the chain.
fn handle_tab_register(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    let req: TabRegisterRequest = match serde_json::from_slice(body) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let tab = match hex_decode_fixed::<32>(&req.tab_hex) {
        Ok(t) => t,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let qauth = match (
        req.qauth_ed448_pk_hex.as_deref(),
        req.qauth_payer_sig_hex.as_deref(),
    ) {
        (Some(pk), Some(sig)) => match (
            hex_decode_fixed::<ED448_PUBLIC_KEY_LEN>(pk),
            hex_decode_fixed::<64>(sig),
        ) {
            (Ok(pk), Ok(sig)) => Some((pk, sig)),
            (Err(e), _) | (_, Err(e)) => return ("400 Bad Request", err_json(e)),
        },
        (None, None) if state.fee_per_prompt == 0 => None,
        (None, None) => {
            return (
                "401 Unauthorized",
                err_json("paid escrow registration requires a payer-signed QAUTH key binding"),
            )
        }
        _ => return ("400 Bad Request", err_json("incomplete QAUTH key binding")),
    };
    if !state.tab_registered(&tab) {
        let Some(_rpc_permit) = ThreadSlot::try_acquire(&ACTIVE_CHAIN_RPC_CALLS, MAX_CHAIN_RPC_CALLS) else {
            return ("429 Too Many Requests", err_json("worker chain-RPC concurrency budget exhausted"));
        };
        if let Err((status, msg)) = state.register_tab_from_chain(&tab) {
            return (status, err_json(msg));
        }
    }
    if let Some((pk, sig)) = qauth.as_ref() {
        if let Err((status, msg)) = state.bind_qauth_key(&tab, pk, sig) {
            return (status, err_json(msg));
        }
    }
    let map = state.tab_verifiers.lock().unwrap_or_else(|e| e.into_inner());
    match find_tab_by_address(&map, &tab) {
        Some((_, a)) => (
            "200 OK",
            serde_json::to_vec(&TabTickResponse {
                delta_ticks: 0,
                highest_tick: a.highest_tick(),
                accrued_payout: a.total_payout(),
            })
            .unwrap(),
        ),
        None => ("404 Not Found", err_json("escrow is not registered")),
    }
}

fn decode_hex_vec(hex: &str) -> Result<Vec<u8>, String> {
    let clean = hex.strip_prefix("0x").unwrap_or(hex);
    if clean.len() % 2 != 0 || clean.len() > 2 * dreggference_wire::tab_voucher::merkle::MERKLE_VOUCHER_MAX_WIRE_BYTES {
        return Err("invalid voucher hex length".into());
    }
    (0..clean.len() / 2)
        .map(|i| u8::from_str_radix(&clean[2 * i..2 * i + 2], 16).map_err(|e| e.to_string()))
        .collect()
}

/// Register the vault/channel pair named by `POST /v1/channel/register`, reading both accounts
/// from the chain and checking their program ownership and canonical PDAs before serving them.
fn handle_channel_register(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    let req: ChannelRegisterRequest = match serde_json::from_slice(body) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let vault_arr = match hex_decode_fixed::<32>(&req.vault_hex) {
        Ok(v) => v,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let channel_id = match hex_decode_fixed::<32>(&req.channel_id_hex) {
        Ok(c) => c,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let Some(rpc) = state.rpc_client.clone() else {
        return ("503 Service Unavailable", err_json("worker has no chain RPC configured"));
    };
    let Some(_rpc_permit) = ThreadSlot::try_acquire(&ACTIVE_CHAIN_RPC_CALLS, MAX_CHAIN_RPC_CALLS) else {
        return ("429 Too Many Requests", err_json("worker chain-RPC concurrency budget exhausted"));
    };
    let vault = Address::new_from_array(vault_arr);
    let channel = dreggference_sdk::pay_channel::pay_channel_pda(&state.program_id, &vault, &channel_id).0;
    // A channel is billed by its address; an escrow registered under the same id would shadow it.
    if state.tab_registered(channel.as_array()) {
        return ("409 Conflict", err_json("this id is already a registered escrow on this worker"));
    }
    let vault_info = match rpc.get_account_info(&vault) {
        Ok(Some(info)) => info,
        Ok(None) => return ("404 Not Found", err_json(format!("UserVault {vault} missing on chain"))),
        Err(e) => return ("502 Bad Gateway", err_json(e)),
    };
    let channel_info = match rpc.get_account_info(&channel) {
        Ok(Some(info)) => info,
        Ok(None) => return ("404 Not Found", err_json(format!("PayChannel {channel} missing on chain"))),
        Err(e) => return ("502 Bad Gateway", err_json(e)),
    };
    let worker = state.worker_address;
    let floor = state.min_unit_price.load(Ordering::Relaxed);
    let reply = state
        .pay_channels
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .register(&state.program_id, &worker, &vault, &vault_info, &channel, &channel_info, floor);
    match reply {
        Ok(resp) => ("200 OK", serde_json::to_vec(&resp).unwrap()),
        Err(msg) if msg.contains("already registered") => ("409 Conflict", err_json(msg)),
        Err(msg) if msg.contains("close") || msg.contains("exhausted") => ("410 Gone", err_json(msg)),
        Err(msg) => ("400 Bad Request", err_json(msg)),
    }
}

/// Admit and durably persist one cold Merkle PayWord voucher.
fn handle_channel_voucher(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    let req: ChannelVoucherRequest = match serde_json::from_slice(body) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let wire = match decode_hex_vec(&req.voucher_hex) {
        Ok(w) => w,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    match state.verify_channel_voucher_wire(&wire) {
        Ok(ack) => (
            "200 OK",
            serde_json::to_vec(&ChannelVoucherResponse {
                delta_ticks: ack.delta_ticks,
                highest_tick: ack.highest_tick,
                accrued_payout: ack.accrued_payout,
            })
            .unwrap(),
        ),
        Err(msg) if msg.contains("unknown") => ("404 Not Found", err_json(msg)),
        Err(msg) => ("400 Bad Request", err_json(msg)),
    }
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
    state: &Arc<WorkerState>,
    method: &str,
    path: &str,
    _content_type: &str,
    body: &[u8],
) -> (&'static str, &'static str, Vec<u8>) {
    if method == "POST" && path == "/bin" {
        return match DrgBinFrame::decode_http_body(body) {
            Ok(frame) => {
                let resp = handle_worker_bin_frame(state, frame);
                let status = if resp.op == OP_ERROR && resp.payload == PRESTAGE_BUSY.as_bytes() {
                    STATUS_UNAVAILABLE
                } else if resp.op == OP_ERROR {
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
        ("GET", "/v1/worker/advert") => {
            match state.signed_worker_advert() {
                Ok(advert) => ("200 OK", serde_json::to_vec(&SignedWorkerAdvertJson::from(&advert)).unwrap()),
                Err(e) => ("503 Service Unavailable", err_json(e)),
            }
        }
        ("GET", "/stream/params") => {
            match state.matrix(query_matrix_idx).ok().and_then(|s| s.stream.as_ref()) {
                Some(srv) => {
                    let wire = StreamParamsWire::from_server_at_epoch(
                    state.security,
                    srv,
                    &state.cluster_genesis,
                    state.crs_epoch,
                );
                    ("200 OK", serde_json::to_vec(&wire).unwrap())
                }
                None => (
                    "404 Not Found",
                    err_json("StreamReinsPIRe not enabled on this worker"),
                ),
            }
        }
        ("GET", "/v1/pir/raa/layer") | ("POST", "/v1/pir/raa/query") => {
            let packed_rows: usize = query_str
                .split('&')
                .find_map(|kv| kv.strip_prefix("packed_rows="))
                .and_then(|v| v.parse().ok())
                .unwrap_or(0);
            let svc = state
                .raa_pir
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .get(&(query_matrix_idx, packed_rows))
                .cloned();
            match (svc, method) {
                (None, _) => ("404 Not Found", err_json("no RAA PIR database for this matrix and packing")),
                (Some(svc), "GET") => ("200 OK", serde_json::to_vec(&svc.layer_wire()).unwrap()),
                (Some(svc), _) => match serde_json::from_slice::<crate::sketch_pir::RaaPirQueryWire>(body)
                    .map_err(|e| e.to_string())
                    .and_then(|req| svc.answer_wire(&req).map_err(|e| e.to_string()))
                {
                    Ok(answer) => ("200 OK", serde_json::to_vec(&answer).unwrap()),
                    Err(e) => ("400 Bad Request", err_json(e)),
                },
            }
        }
        ("POST", "/v1/tab/register") => handle_tab_register(state, body),
        ("POST", "/v1/channel/register") => handle_channel_register(state, body),
        ("POST", "/v1/channel/voucher") => handle_channel_voucher(state, body),
        ("GET", "/v1/channel/backlog") => (
            "200 OK",
            serde_json::to_vec(&state.pay_channels.lock().unwrap_or_else(|e| e.into_inner()).backlog()).unwrap(),
        ),
        ("POST", "/v1/tab/qauth-key") => handle_tab_qauth_key(state, body),
        ("POST", "/v1/tab/tick") => {
            let req: TabTickRequest = match serde_json::from_slice(body) {
                Ok(r) => r,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let wire = match hex_decode_fixed::<{ dreggference_wire::tab_voucher::TAB_TICK_WIRE_BYTES }>(
                &req.tick_hex,
            ) {
                Ok(w) => w,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            match state.verify_tab_tick_wire(&wire) {
                Ok(ack) => (
                    "200 OK",
                    serde_json::to_vec(&TabTickResponse {
                        delta_ticks: ack.delta_ticks,
                        highest_tick: ack.highest_tick,
                        accrued_payout: ack.accrued_payout,
                    })
                    .unwrap(),
                ),
                Err(e) => ("403 Forbidden", err_json(e)),
            }
        }
        ("POST", "/v1/tab/claim") => {
            let req: TabClaimRequest = match serde_json::from_slice(body) {
                Ok(r) => r,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            match handle_tab_claim(state, req) {
                Ok(rep) => ("200 OK", serde_json::to_vec(&rep).unwrap()),
                Err((status, msg)) => (status, err_json(msg)),
            }
        }
        ("POST", "/v1/pool/deposit") => handle_pool_deposit(state, body),
        ("GET", "/v1/pool/merkle-proof") => handle_pool_merkle_proof_query(state, query_str),
        ("POST", "/v1/pool/merkle-proof") => handle_pool_merkle_proof_post(state, body),
        ("POST", "/v1/pool/open-tab") => handle_pool_open_tab(state, body),
        ("POST", "/v1/stream/bsgs_session") => handle_bsgs_session(state, body),
        ("POST", "/v1/stream/bsgs_query") => handle_bsgs_query(state, body),
        ("GET", "/v1/chat/vrf_commit") => handle_chat_vrf_commit(state),
        ("POST", "/v1/chat/completions") => handle_chat_completions(state, body),
        _ => ("404 Not Found", err_json("not found")),
    }
}

fn get_or_build_bsgs_server(
    state: &WorkerState,
    matrix_idx: usize,
) -> Result<Arc<BsgsMatrixServer>, String> {
    let slot = state.matrix(matrix_idx)?;
    if let Some(existing) = slot.bsgs.lock().unwrap_or_else(|e| e.into_inner()).clone() {
        return Ok(existing);
    }
    let _guard = slot.bsgs_build.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(existing) = slot.bsgs.lock().unwrap_or_else(|e| e.into_inner()).clone() {
        return Ok(existing);
    }
    let iw = slot
        .int_weight
        .as_ref()
        .ok_or_else(|| format!("matrix {matrix_idx} has no IntWeight for BSGS"))?;
    let (layer, mask) = BsgsSubringServerLayer::setup(
        &state.bsgs_config,
        &state.stream_crs,
        matrix_idx as u64,
        iw,
    )
    .map_err(|e| format!("BsgsSubringServerLayer::setup: {e:?}"))?;
    let mut h0_cols = Vec::with_capacity(layer.public.n_cols);
    for j in 0..layer.public.n_cols {
        h0_cols.push(
            layer
                .extract_h0_col(j)
                .map_err(|e| format!("extract_h0_col({j}): {e:?}"))?,
        );
    }
    let (h0_mat_tree, _, _) = dreggference_wire::col_dispute::dispute58::host::build_h_mat_tree(&h0_cols)
        .ok_or_else(|| "failed to build BSGS H'_0 matrix root".to_string())?;
    let w_mat_root = slot.w_mat_root.unwrap_or([0u8; 32]);
    let case_a_len = (state.bsgs_config.num_ksk_polys() * state.bsgs_config.n) as u32;
    let built = Arc::new(BsgsMatrixServer {
        layer,
        mask,
        w_mat_root,
        h0_mat_root: h0_mat_tree.root(),
        case_a_len,
    });
    *slot.bsgs.lock().unwrap_or_else(|e| e.into_inner()) = Some(Arc::clone(&built));
    Ok(built)
}

fn handle_bsgs_session(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    let req: BsgsSessionStageRequest = match serde_json::from_slice(body) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    if req.session_id.is_empty() || req.session_id.len() > 128 {
        return ("400 Bad Request", err_json("invalid session_id length"));
    }
    let ksk_bytes = match BASE64.decode(&req.ksk_b64) {
        Ok(b) => b,
        Err(e) => return ("400 Bad Request", err_json(format!("ksk_b64 decode: {e}"))),
    };
    let Some(ksk) = BsgsSubringKskUpload::from_bytes(&ksk_bytes, &state.bsgs_config) else {
        return (
            "400 Bad Request",
            err_json("malformed or non-canonical BsgsSubringKskUpload for worker BSGS config"),
        );
    };
    let Some(ksk_root) = ksk.dispute58_ksk_root() else {
        return ("400 Bad Request", err_json("failed to build BSGS ksk_root"));
    };

    let bind = match (&req.tab_hex, &req.payer_sig_hex, req.min_slot) {
        (Some(th), Some(sh), Some(min_slot)) => {
            let tab = match hex_decode_fixed::<32>(th) {
                Ok(t) => t,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let sig = match hex_decode_fixed::<64>(sh) {
                Ok(s) => s,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            Some(SessionBind {
                tab,
                min_slot,
                proof: SessionProof::Payer(sig),
            })
        }
        (None, None, None) => None,
        _ => {
            return (
                "400 Bad Request",
                err_json("partial BSGS session bind (provide tab_hex, min_slot, and payer_sig_hex together)"),
            );
        }
    };
    let tab = match state.claimed_session_tab(bind.as_ref()) {
        Ok(t) => t,
        Err(e) => return ("403 Forbidden", err_json(e)),
    };
    if let Some(ref b) = bind {
        if let Err(e) = state.admit_session(&req.session_id, &ksk_root, b) {
            return ("403 Forbidden", err_json(e));
        }
    }

    let srv = match get_or_build_bsgs_server(state, req.matrix_idx) {
        Ok(s) => s,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let prestaged = match srv.layer.prestage_ksk(&ksk) {
        Ok(p) => Arc::new(p),
        Err(e) => return ("500 Internal Server Error", err_json(format!("prestage_ksk: {e:?}"))),
    };
    let mut pre_map = BTreeMap::new();
    pre_map.insert(req.matrix_idx, prestaged);
    let byte_charge = ksk.wire_bytes(&state.bsgs_config)
        + srv.layer.public.out_blocks * state.bsgs_config.n * 8;
    let staged = Arc::new(StagedBsgsSession {
        config: state.bsgs_config,
        ksk,
        ksk_root,
        prestaged: Mutex::new(pre_map),
        prestage_lock: Mutex::new(()),
        used_slots: Mutex::new(BTreeMap::new()),
    });
    if let Err(e) = state
        .bsgs_sessions
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(tab, req.session_id.clone(), ksk_root, staged, byte_charge)
    {
        return ("429 Too Many Requests", err_json(e));
    }

    let lp = &srv.layer.public;
    let mut flat_mask = Vec::with_capacity(lp.out_blocks * state.bsgs_config.n);
    for poly in &srv.mask.a_pub {
        flat_mask.extend_from_slice(poly);
    }
    let resp = BsgsSessionStageResponse {
        session_id: req.session_id,
        matrix_idx: req.matrix_idx,
        ring_n: lp.config.n,
        d_feat: lp.config.d_feat,
        b1: lp.config.b1,
        b2: lp.config.b2,
        t_slots: lp.t_slots(),
        k: lp.k,
        n_cols: lp.n_cols,
        delta_bits: lp.delta_bits,
        msg_abs_max: lp.msg_abs_max,
        col_l1_max: lp.col_l1_max,
        col_l2sq_max: lp.col_l2sq_max,
        noise_bound: lp.noise_bound,
        w_digest_hex: hex_encode(&lp.w_digest),
        mask_digest_hex: hex_encode(&lp.mask_digest),
        w_mat_root_hex: hex_encode(&srv.w_mat_root),
        h0_mat_root_hex: hex_encode(&srv.h0_mat_root),
        ksk_root_hex: hex_encode(&ksk_root),
        case_a_len: srv.case_a_len,
        a_pub_b64: BASE64.encode(pack_bits(&flat_mask, STREAM_Q_BITS)),
        digit_ntt_speedup_vs_s4_r8: lp.config.digit_ntt_speedup_vs_s4_r8(lp.n_cols),
    };
    ("200 OK", serde_json::to_vec(&resp).unwrap())
}

fn handle_bsgs_query(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    let req: BsgsQueryRequest = match serde_json::from_slice(body) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let tab = match &req.tab_hex {
        Some(th) => match hex_decode_fixed::<32>(th) {
            Ok(t) => t,
            Err(e) => return ("400 Bad Request", err_json(e)),
        },
        None => UNBILLED_TAB,
    };
    let Some(staged) = state
        .bsgs_sessions
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&tab, &req.session_id)
    else {
        return ("404 Not Found", err_json("unknown BSGS session_id"));
    };
    let srv = match get_or_build_bsgs_server(state, req.matrix_idx) {
        Ok(s) => s,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let slot = match state.matrix(req.matrix_idx) {
        Ok(s) => s,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let Some(ref iw) = slot.int_weight else {
        return ("500 Internal Server Error", err_json("matrix lacks IntWeight"));
    };
    let t_slots = staged.config.t_slots();
    if req.active_rows == 0 || req.row_offset >= t_slots || req.active_rows > t_slots - req.row_offset {
        return ("400 Bad Request", err_json("BSGS slice row_offset/active_rows out of range"));
    }

    // Validate slot freshness, fee floor, query_root, and mandatory QAUTH BEFORE billing,
    // burning time-slots, prestaging masks, or executing any BSGS compute (`F1.2b`).
    let issued_slot = match state.checked_receipt_slot(req.min_slot) {
        Ok(s) => s,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let minimum_fee = state
        .fee_per_prompt
        .saturating_mul((req.active_rows.max(1)) as u64);
    let fee = req.fee.max(minimum_fee);
    if req.fee < minimum_fee {
        return (
            "402 Payment Required",
            err_json(format!(
                "BSGS query fee {} below worker minimum {minimum_fee} for {} rows",
                req.fee, req.active_rows
            )),
        );
    }
    let query = BsgsSubringBatchQuery {
        layer: srv.layer.public.layer,
        row_offset: req.row_offset,
        active_rows: req.active_rows,
        k: srv.layer.public.k,
        b_packed: req.b_packed,
    };
    let Some(query_root) = query.dispute58_query_root() else {
        return ("400 Bad Request", err_json("non-canonical BSGS query residues"));
    };
    let Some(ref qauth_hex) = req.qauth_hex else {
        return (
            "401 Unauthorized",
            err_json("BSGS query requires signed Ed448 WorkerQueryAuth (qauth_hex)"),
        );
    };
    let qauth_bytes = match decode_hex_vec(qauth_hex) {
        Ok(b) => b,
        Err(e) => return ("401 Unauthorized", err_json(format!("invalid qauth_hex: {e}"))),
    };
    let Some(auth) = WorkerQueryAuth::from_bytes(&qauth_bytes) else {
        return ("401 Unauthorized", err_json("malformed Ed448 WorkerQueryAuth"));
    };
    if !auth.verify() {
        return ("401 Unauthorized", err_json("invalid Ed448 WorkerQueryAuth signature"));
    }
    if auth.channel != tab
        || auth.seq != req.seq
        || auth.query_root != query_root
        || auth.ksk_root != staged.ksk_root
        || auth.min_slot != req.min_slot
        || auth.fee != fee
    {
        return (
            "401 Unauthorized",
            err_json("WorkerQueryAuth metadata mismatch against BSGS query"),
        );
    }

    // Escrow debit + seq/in-flight/qauth_key gate (`TabCharge` auto-refunds on any later error).
    let charge = match state.charge_tab(&tab, req.seq, fee, Some(&auth.client_pubkey.0)) {
        Ok(c) => c,
        Err((status, msg)) => return (status, err_json(msg)),
    };

    // Meter every lazily prestaged BSGS matrix against `SessionTable` byte quotas BEFORE
    // allocating `BsgsPrestagedMasks` (`F1.2c`).
    let prestaged = {
        let existing = staged
            .prestaged
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(&req.matrix_idx)
            .cloned();
        match existing {
            Some(p) => p,
            None => {
                let _pre_guard = staged.prestage_lock.lock().unwrap_or_else(|e| e.into_inner());
                let recheck = staged
                    .prestaged
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .get(&req.matrix_idx)
                    .cloned();
                if let Some(p) = recheck {
                    p
                } else {
                    let extra_bytes = srv.layer.public.out_blocks * state.bsgs_config.n * 8;
                    if let Err(e) = state
                        .bsgs_sessions
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .charge_extra_bytes(&tab, &req.session_id, extra_bytes)
                    {
                        return ("429 Too Many Requests", err_json(e));
                    }
                    match srv.layer.prestage_ksk(&staged.ksk) {
                        Ok(p) => {
                            let arc = Arc::new(p);
                            staged
                                .prestaged
                                .lock()
                                .unwrap_or_else(|e| e.into_inner())
                                .insert(req.matrix_idx, Arc::clone(&arc));
                            arc
                        }
                        Err(e) => {
                            return (
                                "500 Internal Server Error",
                                err_json(format!("prestage_ksk: {e:?}")),
                            );
                        }
                    }
                }
            }
        }
    };

    // Enforce disjoint time-slot discipline ONLY after auth + escrow + quota checks pass.
    {
        let mut used_map = staged.used_slots.lock().unwrap_or_else(|e| e.into_inner());
        let slots = used_map
            .entry(req.matrix_idx)
            .or_insert_with(|| vec![false; t_slots]);
        for t in req.row_offset..req.row_offset + req.active_rows {
            if slots[t] {
                return (
                    "409 Conflict",
                    err_json(format!("BSGS time-slot {t} already consumed in session")),
                );
            }
        }
        for t in req.row_offset..req.row_offset + req.active_rows {
            slots[t] = true;
        }
    }

    #[allow(unused_mut)]
    let (mut bsgs_resp, y_mod_q) = match srv.layer.respond_slice_with_scan(iw, &query, &prestaged) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(format!("respond_slice: {e:?}"))),
    };

    #[cfg(any(test, feature = "fault-injection"))]
    if let Some((dr, col)) = *state.bsgs_cheat_cell.lock().unwrap_or_else(|e| e.into_inner()) {
        let idx = (dr % bsgs_resp.active_rows) * bsgs_resp.n_cols + (col % bsgs_resp.n_cols);
        bsgs_resp.b_star[idx] = (bsgs_resp.b_star[idx] + 1) % Q_STREAM;
    }

    let Some(b_star_root) = bsgs_resp.dispute58_b_star_root() else {
        return ("500 Internal Server Error", err_json("non-canonical BSGS b*"));
    };
    let Some(y_tree) = build_y58_tree(&y_mod_q) else {
        return ("500 Internal Server Error", err_json("non-canonical BSGS Y"));
    };
    let y_root = y_tree.root();
    let defense = match build_bsgs_stream_defense(&query, &staged.ksk, bsgs_resp.n_cols, y_mod_q, y_tree) {
        Ok(d) => d,
        Err(e) => return ("500 Internal Server Error", err_json(e)),
    };

    // Encode `(ring_n, d_feat, slice_offset)` into `StreamReceipt.m_rows` so on-chain SBF
    // `Dispute58` Case A runs shifted (`F1.2a`) and never falsely slashes honest BSGS operators!
    let Some(packed_m_rows) = encode_packed_m_rows(
        bsgs_resp.active_rows as u32,
        Some(CaseASubringShift {
            ring_n: staged.config.n,
            d_feat: staged.config.d_feat,
            slice_offset: bsgs_resp.row_offset,
        }),
    ) else {
        return ("500 Internal Server Error", err_json("invalid BSGS shift metadata for receipt"));
    };
    let worker_pk = state.signer.public_keys().ed25519;
    let receipt = dreggference_wire::receipt::StreamReceipt {
        tab,
        model_id: state.model_id,
        matrix_idx: req.matrix_idx as u32,
        seq: req.seq,
        issued_slot,
        fee,
        m_rows: packed_m_rows,
        query_root,
        ksk_root: staged.ksk_root,
        y_root,
        b_star_root,
        worker: worker_pk,
    };
    let signed = match state.sign_retained_answer(receipt, defense, charge) {
        Ok(signed) => signed,
        Err(e) => return ("500 Internal Server Error", err_json(e)),
    };
    state.packed_queries_served.fetch_add(1, Ordering::Relaxed);

    let out = BsgsQueryResponse {
        session_id: req.session_id,
        matrix_idx: req.matrix_idx,
        row_offset: bsgs_resp.row_offset,
        active_rows: bsgs_resp.active_rows,
        n_cols: bsgs_resp.n_cols,
        b_star: bsgs_resp.b_star,
        y_root_hex: hex_encode(&y_root),
        b_star_root_hex: hex_encode(&b_star_root),
        h0_mat_root_hex: hex_encode(&srv.h0_mat_root),
        ksk_root_hex: hex_encode(&staged.ksk_root),
        worker_ed25519_hex: hex_encode(&worker_pk),
        signed_receipt_b64: BASE64.encode(signed.to_bytes()),
    };
    ("200 OK", serde_json::to_vec(&out).unwrap())
}

fn get_or_init_stapled_matrix0(state: &WorkerState) -> Result<Arc<CachedStapledMatrix0>, String> {
    if let Some(cached) = state
        .stapled_matrix0_cache
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone()
    {
        return Ok(cached);
    }
    let slot = state.matrix(0)?;
    let iw = slot
        .int_weight
        .as_ref()
        .ok_or_else(|| "worker has no hosted PTQ1_0 weights for stapled proving".to_string())?;
    let trits: Vec<i8> = iw
        .w
        .iter()
        .map(|&v| if v > 0 { 1 } else if v < 0 { -1 } else { 0 })
        .collect();
    // IntWeight is K x N; PackedFourRussiansTernary is rows(N) x cols(K).
    let mut wt = vec![0i8; iw.n * iw.k];
    for r in 0..iw.n {
        for c in 0..iw.k {
            wt[r * iw.k + c] = trits[c * iw.n + r];
        }
    }
    let packed = Arc::new(
        bonsai_model::four_russians_sumcheck::PackedFourRussiansTernary::from_trits(
            iw.n, iw.k, &wt,
        )
        .map_err(|e| e.to_string())?,
    );
    let weight_commit = packed.commitment();
    let model_commitment =
        crate::verifiable_math::compute_stapled_model_commitment(&[("matrix.0.weight", weight_commit)]);
    let entry = Arc::new(CachedStapledMatrix0 {
        packed,
        weight_commit,
        model_commitment,
    });
    let mut guard = state
        .stapled_matrix0_cache
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    if let Some(existing) = guard.as_ref() {
        return Ok(Arc::clone(existing));
    }
    *guard = Some(Arc::clone(&entry));
    Ok(entry)
}

fn current_stapled_model_commitment(state: &WorkerState) -> Result<(String, [u8; 32]), String> {
    if let Some(cached) = state
        .stapled_model
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone()
    {
        return Ok((cached.model_name.clone(), cached.model_commitment));
    }
    let m0 = get_or_init_stapled_matrix0(state)?;
    Ok(("Ternary-Bonsai-2-2B".to_string(), m0.model_commitment))
}

fn issue_single_use_vrf_commit(
    state: &WorkerState,
) -> (u64, bonsai_model::four_russians_sumcheck::VrfServerCommitment) {
    let seq = state.vrf_next_seq.fetch_add(1, Ordering::Relaxed);
    let master = *state
        .vrf_master_seed
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let ephemeral_nonce = derive_ephemeral_vrf_nonce(&master, seq);
    let server_commit =
        bonsai_model::four_russians_sumcheck::VrfServerCommitment::commit(&ephemeral_nonce);
    let mut issued = state
        .vrf_issued_commits
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    while issued.len() >= MAX_PENDING_VRF_COMMITS {
        let Some(&oldest_seq) = issued.keys().next() else {
            break;
        };
        issued.remove(&oldest_seq);
    }
    issued.insert(seq, (ephemeral_nonce, server_commit));
    (seq, server_commit)
}

/// Prompt digest bound into a chat completion's stapled step chain: the request's messages, so
/// a client can recompute it without the tokenizer.
pub fn chat_messages_prompt_digest(messages: &[ChatMessage]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key("DRGSTPL1/chat-messages/v1");
    for msg in messages {
        h.update(msg.role.as_bytes());
        h.update(&[0u8]);
        h.update(msg.content.as_bytes());
        h.update(&[0u8]);
    }
    h.finalize().into()
}

/// Chat template the worker tokenizes; a replaying client tokenizes the same string.
pub fn format_chat_messages_for_tokenizer(messages: &[ChatMessage]) -> String {
    let mut out = String::new();
    for msg in messages {
        out.push_str("<|im_start|>");
        out.push_str(&msg.role);
        out.push('\n');
        out.push_str(&msg.content);
        out.push_str("<|im_end|>\n");
    }
    out.push_str("<|im_start|>assistant\n");
    out
}

// Chat has no QAUTH-protected fee contract. It is available only on
// free workers (--fee 0) or by explicit opt-in (--allow-unbilled-chat).
fn chat_permit(state: &WorkerState) -> Result<std::sync::MutexGuard<'_, Option<ChatReply>>, (&'static str, Vec<u8>)> {
    if !state.unbilled_chat.load(Ordering::Acquire) {
        return Err(("403 Forbidden", err_json("unbilled chat disabled; operator must opt in with --allow-unbilled-chat")));
    }
    match state.chat_slot.try_lock() {
        Ok(slot) => Ok(slot),
        Err(std::sync::TryLockError::Poisoned(e)) => Ok(e.into_inner()),
        Err(std::sync::TryLockError::WouldBlock) =>
            Err((STATUS_UNAVAILABLE, err_json("chat generation busy"))),
    }
}

fn handle_chat_vrf_commit(state: &WorkerState) -> (&'static str, Vec<u8>) {
    let _permit = match chat_permit(state) {
        Ok(slot) => slot,
        Err(err) => return err,
    };
    let (model, model_commitment) = match current_stapled_model_commitment(state) {
        Ok(v) => v,
        Err(e) => return ("503 Service Unavailable", err_json(e)),
    };
    let (vrf_seq, server_commit) = issue_single_use_vrf_commit(state);
    let resp = ChatVrfCommitResponse {
        vrf_seq,
        model,
        model_commitment_hex: hex_encode(&model_commitment),
        vrf_server_commit_hex: hex_encode(&server_commit.0),
        prove_modes: vec!["none".to_string(), "stapled".to_string()],
    };
    ("200 OK", serde_json::to_vec(&resp).unwrap())
}

fn handle_chat_completions(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    let mut slot = match chat_permit(state) {
        Ok(slot) => slot,
        Err(err) => return err,
    };
    let ChatOperation { request: req, delivery_id }: ChatOperation<ChatCompletionsRequest> =
        match serde_json::from_slice(body) {
            Ok(r) => r,
            Err(e) => return ("400 Bad Request", err_json(e)),
        };
    // The digest covers the entire operation including vrf_seq, prompt,
    // options and private delivery ID. No second draw or proof is issued.
    let digest = delivery_id.map(|_| blake3::hash(body));
    if slot.as_ref().is_some_and(|reply| reply.at.elapsed() >= CHAT_REDELIVERY_TTL) {
        *slot = None;
    }
    if let Some(reply) = slot.as_ref().filter(|reply| Some(reply.digest) == digest) {
        return ("200 OK", reply.bytes.clone());
    }
    let prove_mode = match req.prove_mode.as_deref() {
        Some(s) => match crate::verifiable_math::ProveMode::parse(s) {
            Ok(m) => m,
            Err(e) => return ("400 Bad Request", err_json(e)),
        },
        None => crate::verifiable_math::ProveMode::None,
    };
    let temperature_q16 = req.temperature_q16.unwrap_or(65_536);
    let step_index = req.step_index.unwrap_or(0);
    let max_tokens = req.max_tokens.unwrap_or(1).clamp(1, 16);

    // `F1.1c`: under `--prove=stapled`, require a fresh non-zero `client_nonce_hex` AND a
    // valid single-use `vrf_seq` previously issued by `GET /v1/chat/vrf_commit` (never a
    // static boot-time nonce or static default client nonce!).
    let client_nonce = match &req.client_nonce_hex {
        Some(h) => match hex_decode_fixed::<32>(h) {
            Ok(n) => {
                if prove_mode == crate::verifiable_math::ProveMode::Stapled && n == [0u8; 32] {
                    return (
                        "400 Bad Request",
                        err_json("client_nonce_hex must be a fresh non-zero 32-byte nonce for prove_mode=stapled"),
                    );
                }
                n
            }
            Err(e) => return ("400 Bad Request", err_json(e)),
        },
        None => {
            if prove_mode == crate::verifiable_math::ProveMode::Stapled {
                return (
                    "400 Bad Request",
                    err_json("client_nonce_hex is required for prove_mode=stapled"),
                );
            }
            dark_pouw::xof::SeedSource::OsEntropy.draw(b"dreggference/chat/unproved-client-nonce")
        }
    };

    let (server_nonce, server_commit) = if prove_mode == crate::verifiable_math::ProveMode::Stapled {
        let Some(vseq) = req.vrf_seq else {
            return (
                "400 Bad Request",
                err_json("vrf_seq from GET /v1/chat/vrf_commit is required for prove_mode=stapled"),
            );
        };
        let Some((nonce, _issued_commit)) = state
            .vrf_issued_commits
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .remove(&vseq)
        else {
            return (
                "409 Conflict",
                err_json(format!(
                    "unknown or already-consumed vrf_seq={vseq}; fetch a fresh GET /v1/chat/vrf_commit"
                )),
            );
        };
        let commit = bonsai_model::four_russians_sumcheck::VrfServerCommitment::commit(&nonce);
        (nonce, commit)
    } else {
        let nonce = dark_pouw::xof::SeedSource::OsEntropy.draw(b"dreggference/chat/unproved-server-nonce");
        let commit = bonsai_model::four_russians_sumcheck::VrfServerCommitment::commit(&nonce);
        (nonce, commit)
    };

    let formatted_prompt = format_chat_messages_for_tokenizer(&req.messages);
    let prompt_digest = chat_messages_prompt_digest(&req.messages);

    // Optional Ziv canonical single-RN bf16 MatMul certificate when requested.
    let ziv_cert = if req.include_ziv_bf16_cert.unwrap_or(false) {
        let a_bf16: Vec<crate::verifiable_math::Bf16> = (0..16)
            .map(|i| {
                let v = (prompt_digest[i % 32] as i32 - 128) as f64 / 64.0;
                crate::verifiable_math::Bf16::from_f64_rn(v).unwrap_or(crate::verifiable_math::Bf16::ZERO)
            })
            .collect();
        let b_bf16: Vec<crate::verifiable_math::Bf16> = (0..16 * 8)
            .map(|i| {
                let v = (((i * 29 + 7) % 17) as f64 - 8.0) / 8.0;
                crate::verifiable_math::Bf16::from_f64_rn(v).unwrap_or(crate::verifiable_math::Bf16::ZERO)
            })
            .collect();
        crate::verifiable_math::ziv_canonical_bf16_matmul(
            &a_bf16,
            &b_bf16,
            None,
            1,
            16,
            8,
            crate::verifiable_math::ZivAccumMode::F64,
        )
        .ok()
        .map(|o| o.cert)
    } else {
        None
    };

    let attached = state.stapled_model.lock().unwrap_or_else(|e| e.into_inner()).clone();
    let (selected_token, reply_text, stapled_bundle, step_bundles, model_commit_opt) = if let Some(cached) = attached {
        // `F1.1e`: real message tokenization via model vocabulary (never a 2-token hash slice!).
        let prompt_tokens = cached.model.tokenize_text(&formatted_prompt);
        let cfg = crate::bonsai_engine::BonsaiRunConfig::default();
        let mut model_state = crate::bonsai_engine::BonsaiModelState::new_for_model(
            &cached.model,
            cfg.chunk_buf_config(),
        );
        if prove_mode == crate::verifiable_math::ProveMode::Stapled {
            let mut backend = crate::bonsai_engine::StapledBonsaiBackend::with_shared_cache(
                crate::bonsai_engine::ClearFp32Backend::default(),
                cached.model_name.clone(),
                cfg.act_bits,
                None,
                Arc::clone(&cached.shared_cache),
                cached.model_commitment,
            );
            backend.elide_scale_tables = !req.include_scale_tables.unwrap_or(false);
            let mut chain = crate::verifiable_math::StapledStepChain::new(prompt_digest);
            let mut generated_tokens = Vec::with_capacity(max_tokens);
            let mut bundles = Vec::with_capacity(max_tokens);
            for sub_step in 0..max_tokens {
                let input_toks: Vec<u32> = if sub_step == 0 {
                    prompt_tokens.clone()
                } else {
                    vec![*generated_tokens.last().unwrap()]
                };
                let sub_nonce = derive_substep_vrf_nonce(&server_nonce, sub_step);
                let sub_commit =
                    bonsai_model::four_russians_sumcheck::VrfServerCommitment::commit(&sub_nonce);
                let pass = match crate::bonsai_engine::run_stapled_bonsai_pass(
                    &cached.model,
                    &mut backend,
                    &mut model_state,
                    &input_toks,
                    &chain,
                    temperature_q16,
                    client_nonce,
                    sub_commit,
                    sub_nonce,
                    step_index.saturating_add(sub_step as u64),
                    if sub_step == 0 { ziv_cert.clone() } else { None },
                ) {
                    Ok(p) => p,
                    Err(e) => return ("500 Internal Server Error", err_json(e)),
                };
                chain.advance(step_index.saturating_add(sub_step as u64), pass.bundle.selected_token);
                generated_tokens.push(pass.bundle.selected_token);
                bundles.push(pass.bundle);
            }
            let first_tok = generated_tokens[0];
            let first_bundle = bundles[0].clone();
            let extra_bundles = if bundles.len() > 1 { bundles } else { Vec::new() };
            let text = cached
                .model
                .decode_tokens_lossy(&generated_tokens)
                .unwrap_or_else(|| {
                    generated_tokens
                        .iter()
                        .map(|t| format!("tok:{t}"))
                        .collect::<Vec<_>>()
                        .join(" ")
                });
            (
                first_tok,
                text,
                Some(first_bundle),
                extra_bundles,
                Some(cached.model_commitment),
            )
        } else {
            let mut clear = crate::bonsai_engine::ClearFp32Backend::default();
            let mut generated_tokens = Vec::with_capacity(max_tokens);
            for sub_step in 0..max_tokens {
                let input_toks: Vec<u32> = if sub_step == 0 {
                    prompt_tokens.clone()
                } else {
                    vec![*generated_tokens.last().unwrap()]
                };
                let (_last_hidden, logits) = match crate::bonsai_engine::forward_tokens(
                    &cached.model,
                    &mut clear,
                    &mut model_state,
                    &input_toks,
                    false,
                    Some((crate::gguf_import::ScaleQuantMode::ColMaxNorm7, cfg.act_bits)),
                ) {
                    Ok(v) => v,
                    Err(e) => return ("500 Internal Server Error", err_json(e)),
                };
                let tok = crate::verifiable_math::sample_verifiable_token(
                    &logits,
                    &client_nonce,
                    step_index.saturating_add(sub_step as u64),
                    temperature_q16,
                );
                generated_tokens.push(tok);
            }
            let first_tok = generated_tokens[0];
            let text = cached
                .model
                .decode_tokens_lossy(&generated_tokens)
                .unwrap_or_else(|| {
                    generated_tokens
                        .iter()
                        .map(|t| format!("tok:{t}"))
                        .collect::<Vec<_>>()
                        .join(" ")
                });
            (first_tok, text, None, Vec::new(), None)
        }
    } else {
        // Cached matrix-0 fallback path when serving raw PTQ1_0 matrices without full GGUF trunk.
        let m0 = match get_or_init_stapled_matrix0(state) {
            Ok(c) => c,
            Err(e) => return ("503 Service Unavailable", err_json(e)),
        };
        let x_i64: Vec<i64> = (0..m0.packed.cols())
            .map(|c| i64::from(prompt_digest[c % 32] as i8))
            .collect();
        let y_i128 = m0.packed.cleartext_gemv_i128(&x_i64);
        let logit_scale_bits = 0.01f32.to_bits();
        if prove_mode == crate::verifiable_math::ProveMode::Stapled {
            let model_commit = m0.model_commitment;
            let x_fp: Vec<_> = x_i64
                .iter()
                .map(|&v| bonsai_model::four_russians_sumcheck::fp_from_i64(v))
                .collect();
            let y_fp: Vec<_> = y_i128
                .iter()
                .map(|&v| bonsai_model::four_russians_sumcheck::fp_from_i128(v))
                .collect();
            let chain = crate::verifiable_math::StapledStepChain::new(prompt_digest);
            let mut tr = bonsai_model::four_russians_sumcheck::FourRussiansTranscript::new(
                crate::verifiable_math::STAPLED_BUNDLE_DOMAIN,
            );
            crate::verifiable_math::absorb_stapled_bundle_header(
                &mut tr,
                &model_commit,
                &prompt_digest,
                &chain.digest(),
                step_index,
                temperature_q16,
                1,
                ziv_cert.as_ref(),
            );
            tr.absorb_bytes(b"layer_name", b"matrix.0.weight");
            let proof = match bonsai_model::four_russians_sumcheck::prove_matmul_sumcheck(
                &mut tr,
                &m0.packed,
                m0.weight_commit,
                &x_fp,
                &y_fp,
                1,
            ) {
                Ok(p) => p,
                Err(e) => return ("500 Internal Server Error", err_json(e)),
            };
            let logits = match crate::verifiable_math::derive_logits_from_final_projection(
                &proof,
                logit_scale_bits,
            ) {
                Ok(l) => l,
                Err(e) => return ("500 Internal Server Error", err_json(e)),
            };
            let probs = match crate::verifiable_math::quantize_logits_to_vrf_probs(
                &logits,
                temperature_q16,
            ) {
                Ok(p) => p,
                Err(e) => return ("500 Internal Server Error", err_json(e)),
            };
            let tree = match bonsai_model::four_russians_sumcheck::ProbMerkleSumTree::build(&probs) {
                Ok(t) => t,
                Err(e) => return ("500 Internal Server Error", err_json(e)),
            };
            let vrf_sample = match bonsai_model::four_russians_sumcheck::prove_vrf_inverse_cdf(
                &tree,
                client_nonce,
                server_commit,
                server_nonce,
                crate::verifiable_math::stapled_vrf_binding_digest(
                    &model_commit,
                    &chain.digest(),
                    temperature_q16,
                ),
                step_index,
            ) {
                Ok(v) => v,
                Err(e) => return ("500 Internal Server Error", err_json(e)),
            };
            let tok = vrf_sample.token_id as u32;
            let bundle = crate::verifiable_math::StapledInferenceBundle {
                version: crate::verifiable_math::STAPLED_BUNDLE_VERSION,
                model_name: req.model.clone(),
                model_commitment: model_commit,
                domain: crate::verifiable_math::STAPLED_BUNDLE_DOMAIN.to_vec(),
                step_index,
                prompt_digest,
                step_chain_digest: chain.digest(),
                temperature_q16,
                logit_scale_f32_bits: logit_scale_bits,
                expected_projection_count: 1,
                selected_token: tok,
                projections: vec![crate::verifiable_math::StapledProjectionRecord {
                    layer_name: "matrix.0.weight".to_string(),
                    proof,
                }],
                layer_links: Vec::new(),
                vrf_sample,
                ziv_cert: ziv_cert.clone(),
            };
            (tok, format!("tok:{tok}"), Some(bundle), Vec::new(), Some(model_commit))
        } else {
            let logits: Vec<f32> = y_i128.iter().map(|&v| (v as f32) * 0.01).collect();
            let tok = crate::verifiable_math::sample_verifiable_token(
                &logits,
                &client_nonce,
                step_index,
                temperature_q16,
            );
            (tok, format!("tok:{tok}"), None, Vec::new(), None)
        }
    };

    let resp = ChatCompletionsResponse {
        id: format!("drgchat-{step_index}-{}", hex_encode(&prompt_digest[..6])),
        object: "chat.completion".to_string(),
        model: req.model,
        prove_mode: prove_mode.as_str().to_string(),
        selected_token,
        choices: vec![ChatCompletionChoice {
            index: 0,
            message: ChatMessage {
                role: "assistant".to_string(),
                content: reply_text,
            },
            finish_reason: "stop".to_string(),
        }],
        model_commitment_hex: model_commit_opt.map(|m| hex_encode(&m)),
        vrf_server_commit_hex: stapled_bundle.as_ref().map(|_| hex_encode(&server_commit.0)),
        stapled_bundle_b64: stapled_bundle.as_ref().map(|b| BASE64.encode(b.to_bytes())),
        step_bundles_b64: step_bundles
            .iter()
            .map(|b| BASE64.encode(b.to_bytes()))
            .collect(),
        ziv_bf16_cert: ziv_cert,
    };
    let bytes = serde_json::to_vec(&resp).unwrap();
    if let Some(digest) = digest {
        if prove_mode == crate::verifiable_math::ProveMode::Stapled && bytes.len() <= MAX_CHAT_REDELIVERY_BYTES {
            *slot = Some(ChatReply { at: Instant::now(), digest, bytes: bytes.clone() });
        }
    }
    ("200 OK", bytes)
}

fn get_pool_ledger(
    state: &WorkerState,
    pool_id: &[u8; 32],
) -> Result<Arc<Mutex<AnonPoolLedger>>, (&'static str, Vec<u8>)> {
    state
        .anon_pools
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(pool_id)
        .cloned()
        .ok_or_else(|| ("404 Not Found", err_json("unknown anon pool_id")))
}

fn handle_pool_deposit(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    let req: PoolDepositRequest = match serde_json::from_slice(body) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let pool_id = match hex_decode_fixed::<32>(&req.pool_id_hex) {
        Ok(id) => id,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let id_leaf = match hex_decode_fixed::<32>(&req.id_leaf_hex) {
        Ok(l) => l,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let qsag_bytes = match req.funding_mode.as_str() {
        "direct" => None,
        "qsag_atomic_1tx" => {
            let Some(profile) = req.qsag_profile else {
                return (
                    "400 Bad Request",
                    err_json("qsag_profile is required for qsag_atomic_1tx funding"),
                );
            };
            let Some(ref b64) = req.qsag_spend_ix_b64 else {
                return (
                    "400 Bad Request",
                    err_json("qsag_spend_ix_b64 is required for qsag_atomic_1tx funding"),
                );
            };
            let raw = match BASE64.decode(b64) {
                Ok(b) => b,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            Some((profile, raw))
        }
        other => {
            return (
                "400 Bad Request",
                err_json(format!("unsupported funding_mode '{other}'")),
            )
        }
    };

    let ledger = match get_pool_ledger(state, &pool_id) {
        Ok(l) => l,
        Err(e) => return e,
    };
    let qsag_ref = qsag_bytes
        .as_ref()
        .map(|(profile, raw)| (*profile, raw.as_slice()));
    let (
        base_quad_state,
        mut candidate,
        leaf_index,
        candidate_root,
        candidate_quad_root,
        candidate_next,
        deposit_ix,
        depth,
        denomination,
        current_root,
        current_quad_root,
        current_next,
    ) = {
        let guard = ledger.lock().unwrap_or_else(|e| e.into_inner());
        let base_quad_state = guard.quad_state().as_bytes().to_vec();
        let mut candidate = guard.clone();
        let (leaf_index, candidate_root, deposit_ix) =
            match candidate.deposit_leaf(id_leaf, req.amount, qsag_ref) {
                Ok(v) => v,
                Err(e) => return (e.http_status(), err_json(e)),
            };
        let candidate_quad_root = candidate.quad_state().current_root();
        (
            base_quad_state,
            candidate.clone(),
            leaf_index,
            candidate_root,
            candidate_quad_root,
            candidate.state().next_leaf_index(),
            deposit_ix,
            guard.delegation_depth(),
            guard.state().denomination(),
            guard.delegation_current_root(),
            guard.state().current_root(),
            guard.state().next_leaf_index(),
        )
    };

    let (pool_pda, _) = anon_pool_pda(&state.program_id, &pool_id);
    let mut confirmed = false;
    if let Some(rpc) = state.rpc_client.as_ref() {
        match rpc.get_account_info(&pool_pda) {
            Ok(Some(info)) if info.owner == state.program_id => {
                // Validate the live on-chain 10,006 B 4-ary TurboSHAKE256 `DRGPOOL4` account
                // header and root rings (op 17/18) instead of comparing against binary `DRGPOOL2`.
                confirmed = candidate.confirm_onchain_quad_state(info.data.as_slice());
            }
            Ok(_) => {}
            Err(e) => return ("502 Bad Gateway", err_json(format!("pool confirmation RPC: {e}"))),
        }
    }
    #[cfg(any(test, feature = "fault-injection"))]
    if state.offline_pool_open() {
        // Explicit offline integration mode emulates the already-confirmed chain account.
        confirmed = true;
    }
    if confirmed {
        let mut guard = ledger.lock().unwrap_or_else(|e| e.into_inner());
        if guard.quad_state().as_bytes() != base_quad_state.as_slice() {
            return (
                "409 Conflict",
                err_json("pool changed while confirming deposit; repeat the confirmation request"),
            );
        }
        std::mem::swap(&mut *guard, &mut candidate);
    }
    let (pool_root, quad_pool_root, next_leaf_index) = if confirmed {
        (candidate_root, candidate_quad_root, candidate_next)
    } else {
        (current_root, current_quad_root, current_next)
    };
    let (pool_vault_pda, _) = anon_pool_vault_pda(&state.program_id, &pool_id);
    let resp = PoolDepositResponse {
        pool_id_hex: hex_encode(&pool_id),
        pool_pda: pool_pda.to_string(),
        pool_vault_pda: pool_vault_pda.to_string(),
        depth,
        denomination,
        leaf_index,
        pool_root_hex: hex_encode(&pool_root),
        next_leaf_index,
        confirmed,
        deposit_ix_data_b64: BASE64.encode(&deposit_ix.data),
        quad_pool_root_hex: Some(hex_encode(&quad_pool_root)),
    };
    (if confirmed { "200 OK" } else { "202 Accepted" }, serde_json::to_vec(&resp).unwrap())
}

fn respond_pool_merkle_proof(
    state: &WorkerState,
    pool_id: [u8; 32],
    leaf_index: u32,
) -> (&'static str, Vec<u8>) {
    let ledger = match get_pool_ledger(state, &pool_id) {
        Ok(l) => l,
        Err(e) => return e,
    };
    let guard = ledger.lock().unwrap_or_else(|e| e.into_inner());
    let Some(proof) = guard.merkle_proof_detailed(leaf_index) else {
        return (
            "404 Not Found",
            err_json(format!("leaf_index {leaf_index} out of range")),
        );
    };
    let quad_proof = guard.quad_merkle_proof_detailed(leaf_index);
    let depth = guard.delegation_depth();
    let denomination = guard.state().denomination();
    drop(guard);

    let (
        quad_pool_root_hex,
        quad_is_checkpoint_root,
        quad_checkpoint_root_hex,
        quad_current_root_hex,
        quad_path,
    ) = match quad_proof {
        Some(qp) => (
            Some(hex_encode(&qp.pool_root)),
            qp.is_checkpoint_root,
            qp.checkpoint_root.as_ref().map(|r| hex_encode(r)),
            Some(hex_encode(&qp.current_root)),
            Some(
                qp.path
                    .iter()
                    .map(|step| QuadStepWire {
                        position: step.position,
                        siblings_hex: [
                            hex_encode(&step.siblings[0]),
                            hex_encode(&step.siblings[1]),
                            hex_encode(&step.siblings[2]),
                        ],
                    })
                    .collect(),
            ),
        ),
        None => (None, false, None, None, None),
    };

    let resp = PoolMerkleProofResponse {
        pool_id_hex: hex_encode(&pool_id),
        depth,
        denomination,
        leaf_index,
        pool_root_hex: hex_encode(&proof.pool_root),
        spend_ticket_nonce_hex: hex_encode(&spend_ticket_nonce(&pool_id)),
        merkle_sibs_hex: proof.merkle_sibs.iter().map(|s| hex_encode(s)).collect(),
        merkle_dirs: proof.merkle_dirs,
        is_checkpoint_root: proof.is_checkpoint_root,
        checkpoint_root_hex: proof.checkpoint_root.as_ref().map(|r| hex_encode(r)),
        current_root_hex: Some(hex_encode(&proof.current_root)),
        quad_pool_root_hex,
        quad_is_checkpoint_root,
        quad_checkpoint_root_hex,
        quad_current_root_hex,
        quad_path,
    };
    ("200 OK", serde_json::to_vec(&resp).unwrap())
}

fn handle_pool_merkle_proof_query(state: &WorkerState, query_str: &str) -> (&'static str, Vec<u8>) {
    let mut pool_id_hex: Option<&str> = None;
    let mut leaf_index: Option<u32> = None;
    for kv in query_str.split('&') {
        if let Some(v) = kv.strip_prefix("pool_id=") {
            pool_id_hex = Some(v);
        } else if let Some(v) = kv.strip_prefix("leaf_index=") {
            leaf_index = v.parse().ok();
        }
    }
    let Some(pid_str) = pool_id_hex else {
        return ("400 Bad Request", err_json("missing pool_id query parameter"));
    };
    let Some(idx) = leaf_index else {
        return (
            "400 Bad Request",
            err_json("missing or invalid leaf_index query parameter"),
        );
    };
    let pool_id = match hex_decode_fixed::<32>(pid_str) {
        Ok(id) => id,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    respond_pool_merkle_proof(state, pool_id, idx)
}

fn handle_pool_merkle_proof_post(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    let req: PoolMerkleProofRequest = match serde_json::from_slice(body) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let pool_id = match hex_decode_fixed::<32>(&req.pool_id_hex) {
        Ok(id) => id,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    respond_pool_merkle_proof(state, pool_id, req.leaf_index)
}

/// RAII guard releasing an in-flight nullifier reservation if an open aborts before commit.
struct InFlightNullifierGuard {
    ledger: Arc<Mutex<AnonPoolLedger>>,
    nullifier: [u8; 32],
    committed: bool,
}

impl Drop for InFlightNullifierGuard {
    fn drop(&mut self) {
        if !self.committed {
            if let Ok(mut g) = self.ledger.lock() {
                g.release_in_flight(&self.nullifier);
            }
        }
    }
}

/// Last slot at which an escrow with these terms can still be claimed from.
fn last_claim_slot(expiry_slot: u64, claim_grace_slots: u64) -> u64 {
    expiry_slot
        .saturating_add(claim_grace_slots)
        .saturating_add(TAB_EXPIRY_FINALIZE_SLOTS)
}

/// Whether an escrow claimable until `last_claim_slot` may still be served at `now`.
fn serve_window_open(now: u64, last_claim_slot: u64) -> bool {
    now.saturating_add(TAB_SERVE_MARGIN_SLOTS) < last_claim_slot
}

/// Check that `info`, read at `address`, is a live `DRGTAB01` escrow of `program_id` at its
/// canonical `[SEED_PQ_TAB, payer, nonce]` address. Every escrow, direct or pool-funded, lives
/// there; an account under any other owner or address can carry escrow-shaped bytes naming any
/// worker and any `payword_id`, and claims against it never pay.
fn check_escrow_account(
    program_id: &Address,
    address: &Address,
    info: &AccountInfoSummary,
) -> Result<TabEscrow, String> {
    if info.owner != *program_id {
        return Err(format!("account {address} is owned by {}, not the escrow program", info.owner));
    }
    if info.lamports == 0 {
        return Err(format!("account {address} holds no lamports"));
    }
    check_escrow_address(program_id, address, &info.data)
}

/// Check that `data` is a `DRGTAB01` escrow whose canonical `[SEED_PQ_TAB, payer, nonce]`
/// address under `program_id` (with its recorded bump) is `address`. This is the one address
/// check of every escrow registration; [`check_escrow_account`] adds the owner and lamports a
/// chain read can show.
fn check_escrow_address(program_id: &Address, address: &Address, data: &[u8]) -> Result<TabEscrow, String> {
    let escrow = TabEscrow::unpack(data)
        .ok_or_else(|| format!("account {address} is not a DRGTAB01 escrow"))?;
    let (pda, bump) = pq_tab_pda(
        program_id,
        &Address::new_from_array(escrow.payer),
        &escrow.nonce,
    );
    if pda != *address || bump != escrow.bump {
        return Err(format!("account {address} is not the canonical escrow address of its payer and nonce"));
    }
    Ok(escrow)
}

/// Read the escrow account a confirmed `OPEN_ANON_POOL_TAB` left at `tab` and check that it is
/// the escrow `open` describes, paying `worker` on the chain `chain_id` of `payword_id`.
fn confirm_pool_escrow(
    rpc: &RpcChainClient,
    program_id: &Address,
    tab: &Address,
    worker: &Address,
    payword_id: &[u8; 32],
    chain_id: &[u8; 32],
    open: &OpenPqTabArgs,
) -> Result<(), String> {
    let info = rpc
        .get_account_info(tab)
        .map_err(|e| format!("read escrow {tab}: {e}"))?
        .ok_or_else(|| format!("the confirmed open left no escrow account at {tab}"))?;
    let escrow = check_escrow_account(program_id, tab, &info)?;
    if escrow.worker != worker.to_bytes()
        || escrow.payword_id != *payword_id
        || escrow.chain_id != *chain_id
        || escrow.pay_root != open.pay_root
        || escrow.settled_tick != 0
        || escrow.max_ticks != open.max_ticks
        || escrow.unit_price != open.unit_price
        || escrow.expiry_slot != open.expiry_slot
    {
        return Err(format!("escrow {tab} does not carry the terms of this open"));
    }
    Ok(())
}

fn handle_pool_open_tab(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    // The permit covers chain reads and writes only. It is released across the CPU-bound proof
    // verification below and taken again for the submission, so proof work never holds one.
    let acquire_rpc = || -> Result<Option<ThreadSlot>, (&'static str, Vec<u8>)> {
        if state.rpc_client.is_none() {
            return Ok(None);
        }
        ThreadSlot::try_acquire(&ACTIVE_CHAIN_RPC_CALLS, MAX_CHAIN_RPC_CALLS)
            .map(Some)
            .ok_or_else(|| {
                (
                    "429 Too Many Requests",
                    err_json("worker chain-RPC concurrency budget exhausted"),
                )
            })
    };
    let mut rpc_permit = match acquire_rpc() {
        Ok(p) => p,
        Err(e) => return e,
    };
    let req: PoolOpenTabRequest = match serde_json::from_slice(body) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    if req.bundle_b64.len() > MAX_POOL_BUNDLE_B64_LEN {
        return (
            "413 Payload Too Large",
            err_json("bundle_b64 exceeds maximum DRGDEL02 bundle size"),
        );
    }
    let pool_id = match hex_decode_fixed::<32>(&req.pool_id_hex) {
        Ok(id) => id,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let bundle_bytes = match BASE64.decode(&req.bundle_b64) {
        Ok(b) => b,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    if bundle_bytes.len() > MAX_POOL_BUNDLE_BYTES {
        return (
            "413 Payload Too Large",
            err_json("decoded bundle exceeds 768 KiB limit"),
        );
    }
    let pq_key = match &req.pq_key_hex {
        Some(h) => match hex_decode_fixed::<64>(h) {
            Ok(raw) => Some(decode_baggy_pk(&raw)),
            Err(e) => return ("400 Bad Request", err_json(e)),
        },
        None => None,
    };
    let pq_signature = match &req.pq_signature_b64 {
        Some(b64) => {
            if b64.len() > MAX_POOL_PQ_SIG_B64_LEN {
                return (
                    "413 Payload Too Large",
                    err_json("pq_signature_b64 exceeds maximum Baggy signature size"),
                );
            }
            match BASE64.decode(b64) {
                Ok(b) => Some(b),
                Err(e) => return ("400 Bad Request", err_json(e)),
            }
        }
        None => None,
    };
    let refund_owner = match &req.refund_owner_hex {
        Some(h) => match hex_decode_fixed::<32>(h) {
            Ok(pk) => Some(pk),
            Err(e) => return ("400 Bad Request", err_json(e)),
        },
        None => None,
    };
    let terms = match req.terms.to_terms() {
        Ok(t) => t,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let zk_stage = match &req.zk_stage_hex {
        Some(h) => match hex_decode_fixed::<32>(h) {
            Ok(a) => Some(Address::new_from_array(a)),
            Err(e) => return ("400 Bad Request", err_json(e)),
        },
        None => None,
    };
    let ledger = match get_pool_ledger(state, &pool_id) {
        Ok(l) => l,
        Err(e) => return e,
    };
    // An escrow is served only if this worker put it on chain itself.
    let mut rpc = state.rpc_client.clone();
    if (rpc.is_none() || !req.submit_onchain) && !state.offline_pool_open() {
        return (
            "400 Bad Request",
            err_json(
                "this worker serves a pool escrow only after submitting OPEN_ANON_POOL_TAB itself: set submit_onchain, and the worker needs a Solana RPC",
            ),
        );
    }
    // The slot is the chain's, never the opener's, whenever there is a chain to ask.
    let current_slot = match &rpc {
        Some(_) => match state.chain_slot() {
            Some(slot) => slot,
            None => return ("502 Bad Gateway", err_json("worker slot clock unavailable")),
        },
        None => req.current_slot,
    };
    if req.submit_onchain && rpc.is_some() {
        let policy = ledger
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .check_worker_open_terms(&terms, current_slot);
        if let Err(e) = policy {
            return (e.http_status(), err_json(e));
        }
    }
    // The worker must be able to verify the ticks of the escrow it is about to open.
    if !state.tab_capacity_at(rpc.is_some().then_some(current_slot)) {
        return (
            "503 Service Unavailable",
            err_json("tab_verifiers capacity exceeded"),
        );
    }

    // Phase 1 (under lock, microseconds): policy/PQ-leg/root/nullifier precheck + atomic reservation.
    let reserved = ledger
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .precheck_and_reserve_open_tab(
            &bundle_bytes,
            pq_key.as_ref(),
            pq_signature.as_deref(),
            &terms,
            refund_owner,
            current_slot,
        );
    let pending = match reserved {
        Ok(p) => p,
        Err(e) => return (e.http_status(), err_json(e)),
    };
    let mut in_flight = InFlightNullifierGuard {
        ledger: Arc::clone(&ledger),
        nullifier: pending.prepared.claim.nullifier,
        committed: false,
    };

    // Phase 2 (lock-free, multi-core parallel): full zero-knowledge proof verification!
    drop(rpc_permit.take());
    let prepared = match pending.verify_zk_proof() {
        Ok(p) => p,
        Err(e) => return (e.http_status(), err_json(e)),
    };
    rpc_permit = match acquire_rpc() {
        Ok(p) => p,
        Err(e) => return e,
    };
    let _rpc_permit = rpc_permit;
    if let Err(e) = state.check_unit_price(prepared.binding.open.unit_price) {
        return ("400 Bad Request", err_json(e));
    }

    // The bundle check above is this worker's own admission decision. What moves pool funds is
    // the spend proof the chain's pinned verifier accepted: the open consumes its stage against
    // the on-chain 4-ary `TurboSHAKE256` `DRGPOOL4` root ring.
    let quad_root_override = match &req.quad_pool_root_hex {
        Some(h) => match hex_decode_fixed::<32>(h) {
            Ok(r) => Some(r),
            Err(e) => return ("400 Bad Request", err_json(e)),
        },
        None => None,
    };
    let recovery_error = |error: String, signature: Option<&str>| {
        serde_json::to_vec(&serde_json::json!({
            "error": error,
            "tab_hex": hex_encode(&prepared.binding.tab),
            "tx_signature": signature,
            "recovery": "Reconcile this escrow with payer-signed POST /v1/tab/register before retrying any spend."
        })).expect("pool recovery JSON")
    };
    let mut tx_signature = None;
    if req.submit_onchain {
        if let Some(rpc) = rpc.as_mut() {
            let Some(zk_stage) = zk_stage else {
                return (
                    "400 Bad Request",
                    err_json("submit_onchain requires zk_stage_hex: the verified spend-proof stage this open consumes"),
                );
            };
            let (pool_pda, _) = anon_pool_pda(&state.program_id, &pool_id);
            let onchain_quad_root = match quad_root_override {
                Some(r) => r,
                None => ledger
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .quad_state()
                    .current_root(),
            };
            match rpc.get_account_info(&pool_pda) {
                Ok(Some(info)) if info.owner == state.program_id => {
                    let valid = AnonPoolState::load_strict(info.data.as_slice()).is_some_and(|chain| {
                        chain.pool_id() == &pool_id
                            && chain.depth() == POOL_QUAD_DEPTH as u8
                            && chain.is_known_root(&onchain_quad_root)
                    });
                    if !valid {
                        return (
                            "400 Bad Request",
                            err_json("on-chain DRGPOOL4 pool does not hold the requested 4-ary spend root"),
                        );
                    }
                }
                Ok(_) => {
                    return (
                        "404 Not Found",
                        err_json("on-chain DRGPOOL4 pool account missing or wrong owner"),
                    );
                }
                Err(e) => {
                    return (
                        "502 Bad Gateway",
                        err_json(format!("on-chain DRGPOOL4 pool read: {e}")),
                    );
                }
            }
            let mut onchain_prepared = prepared.clone();
            onchain_prepared.claim.depth = POOL_QUAD_DEPTH as u8;
            onchain_prepared.claim.pool_root = onchain_quad_root;
            onchain_prepared.open_args.claim.depth = POOL_QUAD_DEPTH as u8;
            onchain_prepared.open_args.claim.pool_root = onchain_quad_root;
            let open_ix = ledger
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .open_ix(&onchain_prepared, &zk_stage);
            let worker_signer = state.signer.solana_signer();
            match rpc.send_and_confirm(&[open_ix], &*worker_signer, &[&*worker_signer]) {
                Ok(tx) => tx_signature = Some(tx.signature),
                Err(e) => {
                    let sig = match &e {
                        crate::chain::ChainError::ConfirmTimeout(_, sig) => Some(sig.as_str()),
                        _ => None,
                    };
                    return ("500 Internal Server Error", recovery_error(e.to_string(), sig));
                }
            }
        }
    }

    // The verifier of the escrow this open creates, built from the terms the claim commits.
    let open: &OpenPqTabArgs = &prepared.binding.open;
    let tab_address = Address::new_from_array(prepared.binding.tab);
    let (payword_id, chain_id) = pool_payword_chain(
        &pool_id,
        &prepared.binding.nullifier,
        &open.payer_pq_root,
        &state.worker_address,
        &open.worker_ed448_id,
    );
    // A submitted open is served only once its escrow account is read back from the chain.
    if tx_signature.is_some() {
        let Some(rpc) = rpc.as_ref() else {
            return ("500 Internal Server Error", err_json("open submitted without an RPC client"));
        };
        if let Err(e) = confirm_pool_escrow(
            rpc,
            &state.program_id,
            &tab_address,
            &state.worker_address,
            &payword_id,
            &chain_id,
            open,
        ) {
            return ("502 Bad Gateway", recovery_error(e, tx_signature.as_deref()));
        }
    }

    let mut guard = ledger.lock().unwrap_or_else(|e| e.into_inner());
    if let Err(e) = guard.commit_open_tab(&prepared) {
        return (e.http_status(), recovery_error(e.to_string(), tx_signature.as_deref()));
    }
    in_flight.committed = true;
    drop(guard);

    // Register through the same canonical DRGTAB01 path as direct escrows so the pool escrow,
    // its later ticks/bills, and its QAUTH binding all survive replay.
    let refund_owner = Address::new_from_array(prepared.binding.refund_owner);
    let (canonical_tab, tab_bump) = pq_tab_pda(&state.program_id, &refund_owner, &open.nonce);
    if canonical_tab != tab_address {
        return ("500 Internal Server Error", err_json("pool escrow address is not its canonical PDA"));
    }
    let escrow = TabEscrow::opened(
        sha256,
        &payword_id,
        prepared.binding.refund_owner,
        state.worker_address.to_bytes(),
        open,
        dreggference_wire::protocol::NATIVE_SOL_MINT,
        tab_bump,
        0,
    );
    let mut escrow_bytes = Box::new([0u8; TabEscrow::LEN]);
    escrow.pack(&mut escrow_bytes[..]).expect("DRGTAB01 length");
    if let Err(e) = state.register_tab_escrow_at(tab_address, &escrow_bytes[..], state.chain_slot()) {
        return ("503 Service Unavailable", recovery_error(e, tx_signature.as_deref()));
    }

    let (pool_pda, _) = anon_pool_pda(&state.program_id, &pool_id);
    let (pool_vault_pda, _) = anon_pool_vault_pda(&state.program_id, &pool_id);
    let (nullifier_pda, _) =
        pool_nullifier_pda(&state.program_id, &pool_id, &prepared.binding.nullifier);
    let resp = PoolOpenTabResponse {
        pool_id_hex: hex_encode(&pool_id),
        pool_pda: pool_pda.to_string(),
        pool_vault_pda: pool_vault_pda.to_string(),
        nullifier_pda: nullifier_pda.to_string(),
        tab: tab_address.to_string(),
        tab_hex: hex_encode(&prepared.binding.tab),
        open_args_hex: hex_encode(&prepared.binding.open.encode()),
        refund_owner_hex: hex_encode(&prepared.binding.refund_owner),
        chan_nym_hex: hex_encode(&prepared.binding.chan_nym),
        nullifier_hex: hex_encode(&prepared.binding.nullifier),
        pool_root_hex: hex_encode(&prepared.claim.pool_root),
        denomination: prepared.binding.denomination,
        spent_slot: prepared.binding.spent_slot,
        open_tab_ix_data_b64: BASE64.encode(prepared.open_args.encode_bytes()),
        spend_statements_root_hex: hex_encode(
            &prepared.claim.spend_statements_root(state.program_id.as_array()),
        ),
        tx_signature,
    };
    ("200 OK", serde_json::to_vec(&resp).unwrap())
}

/// Compute units one `CLAIM_PQ_TAB_TICKS` checkpoint may need: a fixed part for the accounts and
/// transfers, and one `sol_keccak256` per `PayWord` step. Measured on a local validator: about
/// 11.5k + 292 CU per step for a SOL escrow (384 steps 123,616 CU, 768 steps 235,775 CU); the
/// budget leaves room for Token-2022 transfers and stays under the cap for a 4,096-step checkpoint.
fn tab_claim_compute_units(steps: u32) -> u32 {
    60_000u32.saturating_add(320u32.saturating_mul(steps)).min(1_400_000)
}

/// Land `voucher` on the `DRGTAB01` escrow `tab` as `CLAIM_PQ_TAB_TICKS` checkpoints, one
/// transaction each, on any [`ChainClient`]. The claim is permissionless: `fee_payer` only pays
/// the transaction fees, and the payout goes to the payees the escrow, the protocol config and
/// the model record commit (the worker's bond vault when a `$DREGG` payout auto-compounds).
pub fn submit_tab_claim<C: ChainClient>(
    chain: &mut C,
    program_id: &Address,
    fee_payer: &dyn Signer,
    tab: &Address,
    voucher: &TabTickVoucher,
) -> Result<TabClaimResponse, NodeError> {
    let escrow = chain
        .fetch_tab(tab)?
        .ok_or_else(|| NodeError::Dispute(format!("tab {tab} missing on chain")))?;
    if voucher.tab_id != escrow.payword_id || voucher.allowance_id != escrow.allowance_id {
        return Err(NodeError::Dispute(format!(
            "voucher does not name tab {tab} and its allowance"
        )));
    }
    // A restart can restore the voucher before learning of a landed claim.
    // The escrow alone settles that question. Don't load model, payee, mint
    // and ATA accounts when there are no transfers left to construct.
    if voucher.tick <= escrow.settled_tick {
        return Ok(TabClaimResponse {
            settled_tick: escrow.settled_tick,
            claimed_ticks: 0,
            payout: 0,
            signatures: Vec::new(),
            compute_units: 0,
        });
    }
    let worker = Address::new_from_array(escrow.worker);
    let cfg = chain.fetch_config(program_id)?;
    let model = chain.fetch_model(program_id, escrow.model_id)?;
    let treasury = Address::new_from_array(cfg.builder_treasury);
    let royalty = Address::new_from_array(model.creator_royalty_pubkey);
    let (payees, token, worker_compounds) = if escrow.is_native_sol() {
        (
            TabPayees {
                worker,
                treasury,
                royalty,
            },
            None,
            false,
        )
    } else {
        let mint = Address::new_from_array(escrow.payment_mint);
        let token_program = chain
            .get_account_owner(&mint)?
            .ok_or_else(|| NodeError::Dispute(format!("mint {mint} missing")))?;
        let bond = chain.fetch_operator_bond(program_id, &worker)?;
        let worker_compounds = escrow.payment_mint == cfg.dregg_mint && bond.can_compound();
        let worker_dst = if worker_compounds {
            Address::new_from_array(bond.vault)
        } else {
            derive_ata(&worker, &mint, &token_program)
        };
        (
            TabPayees {
                worker: worker_dst,
                treasury: derive_ata(&treasury, &mint, &token_program),
                royalty: derive_ata(&royalty, &mint, &token_program),
            },
            Some(TabToken {
                mint,
                token_program,
            }),
            worker_compounds,
        )
    };

    let mut signatures = Vec::new();
    let mut compute_units = 0u64;
    let mut settled = escrow.settled_tick;
    // The first SPL / Token-2022 claim on a mint pays recipients that may never have held it: the
    // program transfers only into existing token accounts, so create the missing ones (paid by
    // `fee_payer`) in the first checkpoint's transaction (GLM-PE-U-7). A `$DREGG` claim pays no
    // treasury fee and a model without royalty pays no creator, so neither gets an account then.
    let mut create_atas = match token {
        None => Vec::new(),
        Some(t) => {
            let mut wallets = Vec::with_capacity(3);
            if !worker_compounds {
                wallets.push(worker);
            }
            if escrow.payment_mint != cfg.dregg_mint {
                wallets.push(treasury);
            }
            if model.royalty_bps != 0 {
                wallets.push(royalty);
            }
            missing_ata_ixs(&*chain, &fee_payer.pubkey(), &t.mint, &t.token_program, &wallets)?
        }
    };
    for claim in pq_tab_claim_checkpoints(&escrow.chain_id, escrow.settled_tick, voucher) {
        let ata_cu = ATA_CREATE_COMPUTE_UNITS.saturating_mul(create_atas.len() as u32);
        let mut ixs = vec![ComputeBudgetInstruction::set_compute_unit_limit(
            tab_claim_compute_units(claim.tick - settled).saturating_add(ata_cu).min(1_400_000),
        )];
        ixs.append(&mut create_atas);
        ixs.push(ix_claim_pq_tab_ticks(
            program_id,
            tab,
            &worker,
            escrow.model_id,
            &payees,
            token,
            &claim,
        ));
        let tx = chain.send_and_confirm(&ixs, fee_payer, &[fee_payer])?;
        settled = claim.tick;
        compute_units += tx.compute_units;
        signatures.push(tx.signature);
    }
    let claimed_ticks = settled - escrow.settled_tick;
    Ok(TabClaimResponse {
        settled_tick: settled,
        claimed_ticks,
        payout: u64::from(claimed_ticks) * escrow.unit_price,
        signatures,
        compute_units,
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

    /// [`Self::send_bin_frame_once`], sent again after `Retry-After` for as long as the worker
    /// answers [`PRESTAGE_BUSY`] (it charged nothing and freed the sequence number).
    fn send_bin_frame(&self, frame: &DrgBinFrame) -> Result<(DrgBinFrame, usize), NodeError> {
        let deadline = Instant::now() + PRESTAGE_WAIT_TIMEOUT;
        loop {
            match self.send_bin_frame_once(frame) {
                Err(NodeError::Http(msg)) if msg.ends_with(PRESTAGE_BUSY) && Instant::now() < deadline => {
                    thread::sleep(Duration::from_secs(PRESTAGE_RETRY_AFTER_SECS));
                }
                other => return other,
            }
        }
    }

    fn send_bin_frame_once(&self, frame: &DrgBinFrame) -> Result<(DrgBinFrame, usize), NodeError> {
        let mut guard = self.bin_pool.lock().unwrap_or_else(|e| e.into_inner());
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
        let deadline = Instant::now() + PRESTAGE_WAIT_TIMEOUT;
        let resp = loop {
            match self
                .agent
                .post(&format!("{}/bin", self.base_url))
                .set("Content-Type", "application/octet-stream")
                .send_bytes(&raw)
            {
                Ok(resp) => break resp,
                // Prestage pending and no waiter slot: nothing was charged, ask again.
                Err(ureq::Error::Status(503, _)) if Instant::now() < deadline => {
                    thread::sleep(Duration::from_secs(PRESTAGE_RETRY_AFTER_SECS));
                }
                Err(e) => return Err(NodeError::Http(e.to_string())),
            }
        };
        let mut out = Vec::new();
        resp.into_reader()
            .take(MAX_HTTP_BODY as u64 + 1)
            .read_to_end(&mut out)
            .map_err(NodeError::Io)?;
        if out.len() > MAX_HTTP_BODY {
            return Err(NodeError::Http(
                "HTTP /bin response exceeds 32 MiB limit".into(),
            ));
        }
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
    /// exact `STREAM_Q_BITS` packing, triggers immediate background wavefront `H' * vec(ksk)` on the worker!).
    /// `bind` ties the session to the escrow that pays for it; a worker that bills refuses a
    /// session without one.
    pub fn stage_ksk_bin(
        &self,
        matrix_idx: u16,
        session_id: &str,
        uploads: &[KskUpload],
        bind: Option<&SessionBind>,
    ) -> Result<(), NodeError> {
        let mut payload = StageKskBin::encode(session_id, uploads)?;
        if let Some(bind) = bind {
            bind.append_to(&mut payload);
        }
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
    ) -> Result<(SignedStreamReceipt, StreamResponse, usize), NodeError> {
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_QUERY_COMPACT,
            flags: FLAG_COMPACT_BSTAR_ONLY,
            matrix_idx,
            payload: req.encode()?,
        };
        let (resp, wire_bytes) = self.send_bin_frame(&frame)?;
        let decoded = QueryCompactBinResp::decode(&resp.payload)?;
        Ok((decoded.receipt, decoded.resp, wire_bytes))
    }

    /// Ask the worker over `DRGBIN01` (`OP_CLAIM_TAB`) to land its highest voucher of `tab`.
    pub fn claim_tab_bin(&self, tab: &[u8; 32]) -> Result<TabClaimResponse, NodeError> {
        self.claim_tab_bin_with_token(tab, None)
    }

    /// [`Self::claim_tab_bin`] carrying the worker operator's `admin_token`.
    pub fn claim_tab_bin_with_token(
        &self,
        tab: &[u8; 32],
        admin_token: Option<&str>,
    ) -> Result<TabClaimResponse, NodeError> {
        let req = TabClaimRequest {
            tab_hex: hex_encode(tab),
            admin_token: admin_token.map(str::to_owned),
        };
        let raw = self.call_bin(
            OP_CLAIM_TAB,
            &serde_json::to_vec(&req).map_err(|e| NodeError::Serialization(e.to_string()))?,
        )?;
        serde_json::from_slice(&raw).map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// One request over the persistent `DRGBIN01` socket; returns the response payload.
    pub fn call_bin(&self, op: u8, payload: &[u8]) -> Result<Vec<u8>, NodeError> {
        let stream_id = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame { stream_id, op, flags: 0, matrix_idx: 0, payload: payload.to_vec() };
        Ok(self.send_bin_frame(&frame)?.0.payload)
    }

    /// Fetch [`WorkerInfoResponse`] directly over the pooled `TCP_NODELAY` `DRGBIN01` socket
    /// (`OP_INFO`, zero HTTP/1.1 connection overhead).
    pub fn info_bin(&self) -> Result<WorkerInfoResponse, NodeError> {
        let raw = self.call_bin(OP_INFO, &[])?;
        serde_json::from_slice(&raw).map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// Pre-stage ONE shared Galois key (`KskUpload`) for multi-row packed `StreamReinsPIRe`
    /// (`OP_STAGE_PACKED_KSK`) over the pooled `DRGBIN01` socket, triggering background wavefront
    /// `PackedStreamServerLayer::prestage_mask` across all hosted matrices.
    pub fn stage_packed_ksk_bin(
        &self,
        matrix_idx: u16,
        session_id: &str,
        packed_rows: u32,
        block_cols: u32,
        upload: &KskUpload,
        bind: Option<&SessionBind>,
    ) -> Result<usize, NodeError> {
        let mut payload = StagePackedKskBin::encode(session_id, packed_rows, block_cols, upload)?;
        if let Some(bind) = bind {
            bind.append_to(&mut payload);
        }
        let sent_bytes = payload.len();
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_STAGE_PACKED_KSK,
            flags: FLAG_PACKED_MULTI_ROW,
            matrix_idx,
            payload,
        };
        let _ = self.send_bin_frame(&frame)?;
        Ok(sent_bytes)
    }

    /// Execute a multi-row packed [`PackedStreamBatchQuery`] (`OP_QUERY_PACKED_COMPACT`) over the
    /// pooled `DRGBIN01` socket, returning `b*`-only [`QueryPackedCompactBinResp`] + wire bytes.
    pub fn query_packed_compact_bin(
        &self,
        matrix_idx: u16,
        req: &QueryPackedCompactBinReq,
    ) -> Result<(QueryPackedCompactBinResp, usize), NodeError> {
        let payload = req.encode()?;
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_QUERY_PACKED_COMPACT,
            flags: FLAG_COMPACT_BSTAR_ONLY | FLAG_PACKED_MULTI_ROW,
            matrix_idx,
            payload,
        };
        let (resp, wire_bytes) = self.send_bin_frame(&frame)?;
        let decoded = QueryPackedCompactBinResp::decode(&resp.payload)?;
        Ok((decoded, wire_bytes))
    }

    /// Stream one `108 B` post-quantum [`TabTickFrame`] (`DTIK0001`, `OP_PAY_TAB_TICK`) over the
    /// pooled `DRGBIN01` socket for `~114 ns` server-side `TabTickVerifier` verification.
    pub fn pay_tab_tick_bin(&self, tick: &TabTickFrame) -> Result<PayTabTickBinResp, NodeError> {
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_PAY_TAB_TICK,
            flags: 0,
            matrix_idx: 0,
            payload: encode_pay_tab_tick_req(tick).to_vec(),
        };
        let (resp, _) = self.send_bin_frame(&frame)?;
        PayTabTickBinResp::decode(&resp.payload)
    }

    /// Pay a registered `PayChannel` with one wire-encoded cold Merkle voucher (`DVCH0002`) over
    /// `DRGBIN01` (`OP_PAY_CHANNEL_VOUCHER`). The voucher prepays the channel's next queries.
    pub fn pay_channel_voucher_bin(&self, voucher_wire: &[u8]) -> Result<PayTabTickBinResp, NodeError> {
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_PAY_CHANNEL_VOUCHER,
            flags: 0,
            matrix_idx: 0,
            payload: voucher_wire.to_vec(),
        };
        let (resp, _) = self.send_bin_frame(&frame)?;
        PayTabTickBinResp::decode(&resp.payload)
    }

    /// Ask the worker (`POST /v1/channel/register`) to read the `UserVault` at `vault` and its
    /// `PayChannel` `channel_id` from the chain and serve queries billed to the channel's address.
    pub fn register_pay_channel(
        &self,
        vault: &[u8; 32],
        channel_id: &[u8; 32],
    ) -> Result<ChannelVoucherResponse, NodeError> {
        self.agent
            .post(&format!("{}/v1/channel/register", self.base_url))
            .send_json(ChannelRegisterRequest {
                vault_hex: hex_encode(vault),
                channel_id_hex: hex_encode(channel_id),
            })
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// Every registered channel's settlement state and bill (`GET /v1/channel/backlog`).
    pub fn pay_channel_backlog(&self) -> Result<Vec<crate::paychannel::ChannelBacklog>, NodeError> {
        self.agent
            .get(&format!("{}/v1/channel/backlog", self.base_url))
            .call()
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    pub fn info(&self) -> Result<WorkerInfoResponse, NodeError> {
        self.agent
            .get(&format!("{}/info", self.base_url))
            .call()
            .map_err(|e| NodeError::Http(e.to_string()))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// The worker's dual-signed `DRGWADV1` advert (`GET /v1/worker/advert`). Its signatures are
    /// checked here; whether its operator is bonded, verified and serving the model is the
    /// [`crate::worker_discovery::WorkerClusterDirectory`]'s chain check.
    pub fn worker_advert(&self) -> Result<SignedWorkerAdvert, NodeError> {
        let json: SignedWorkerAdvertJson = self
            .agent
            .get(&format!("{}/v1/worker/advert", self.base_url))
            .call()
            .map_err(|e| NodeError::Http(e.to_string()))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))?;
        let advert = SignedWorkerAdvert::try_from(json)
            .map_err(|e| NodeError::Serialization(format!("worker advert: {e:?}")))?;
        advert
            .verify_signatures()
            .map_err(|e| NodeError::Http(format!("worker advert signature: {e:?}")))?;
        Ok(advert)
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

    /// Ask the worker (`POST /v1/tab/register`) to read the escrow at `tab` from the chain and
    /// verify its ticks from now on. Registering an escrow twice returns its current state.
    pub fn register_tab(&self, tab: &[u8; 32]) -> Result<TabTickResponse, NodeError> {
        self.register_tab_request(TabRegisterRequest {
            tab_hex: hex_encode(tab),
            qauth_ed448_pk_hex: None,
            qauth_payer_sig_hex: None,
        })
    }

    /// Register a paid escrow and its final payer-bound Ed448 query key in one durable flow.
    pub fn register_tab_with_qauth(
        &self,
        tab: &[u8; 32],
        ed448_pk: &[u8; ED448_PUBLIC_KEY_LEN],
        payer_sig: &[u8; 64],
    ) -> Result<TabTickResponse, NodeError> {
        self.register_tab_request(TabRegisterRequest {
            tab_hex: hex_encode(tab),
            qauth_ed448_pk_hex: Some(hex_encode(ed448_pk)),
            qauth_payer_sig_hex: Some(hex_encode(payer_sig)),
        })
    }

    fn register_tab_request(&self, req: TabRegisterRequest) -> Result<TabTickResponse, NodeError> {
        self.agent
            .post(&format!("{}/v1/tab/register", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// Bind a pool-funded (or already registered) escrow's final Ed448 query key.
    pub fn bind_tab_qauth(
        &self,
        tab: &[u8; 32],
        ed448_pk: &[u8; ED448_PUBLIC_KEY_LEN],
        payer_sig: &[u8; 64],
    ) -> Result<(), NodeError> {
        self.agent
            .post(&format!("{}/v1/tab/qauth-key", self.base_url))
            .send_json(TabQauthKeyRequest {
                tab_hex: hex_encode(tab),
                ed448_pk_hex: hex_encode(ed448_pk),
                payer_sig_hex: hex_encode(payer_sig),
            })
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?;
        Ok(())
    }

    /// Pay one `DTIK0001` frame over JSON (`POST /v1/tab/tick`).
    pub fn pay_tab_tick(&self, tick: &TabTickFrame) -> Result<TabTickResponse, NodeError> {
        let req = TabTickRequest {
            tick_hex: hex_encode(&tick.to_wire_bytes()),
        };
        self.agent
            .post(&format!("{}/v1/tab/tick", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// Ask the worker (`POST /v1/tab/claim`) to land its highest voucher of `tab` on chain.
    pub fn claim_tab(&self, req: &TabClaimRequest) -> Result<TabClaimResponse, NodeError> {
        self.agent
            .post(&format!("{}/v1/tab/claim", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    pub fn pool_deposit(&self, req: &PoolDepositRequest) -> Result<PoolDepositResponse, NodeError> {
        self.agent
            .post(&format!("{}/v1/pool/deposit", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    pub fn pool_merkle_proof(
        &self,
        pool_id: &[u8; 32],
        leaf_index: u32,
    ) -> Result<PoolMerkleProofResponse, NodeError> {
        let url = format!(
            "{}/v1/pool/merkle-proof?pool_id={}&leaf_index={leaf_index}",
            self.base_url,
            hex_encode(pool_id)
        );
        self.agent
            .get(&url)
            .call()
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// Reconcile an interrupted pool open from the original request. This
    /// only asks for an escrow read and payer-signed QAUTH registration.
    /// An absent account is inconclusive and never triggers another spend.
    pub fn recover_pool_open(
        &self,
        req: &PoolOpenTabRequest,
        ed448_pk: &[u8; ED448_PUBLIC_KEY_LEN],
        payer_sig: &[u8; 64],
    ) -> Result<TabTickResponse, NodeError> {
        let address = req.recovery_tab().map_err(NodeError::Serialization)?;
        self.register_tab_with_qauth(&address, ed448_pk, payer_sig)
    }

    pub fn pool_open_tab(
        &self,
        req: &PoolOpenTabRequest,
    ) -> Result<PoolOpenTabResponse, NodeError> {
        self.agent
            .post(&format!("{}/v1/pool/open-tab", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// Stage one acyclic `8x4` BSGS subring epoch session (`POST /v1/stream/bsgs_session`).
    pub fn stage_bsgs_session(
        &self,
        req: &BsgsSessionStageRequest,
    ) -> Result<BsgsSessionStageResponse, NodeError> {
        self.agent
            .post(&format!("{}/v1/stream/bsgs_session", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// Execute one BSGS epoch slice `[row_offset .. row_offset + active_rows)` (`POST /v1/stream/bsgs_query`).
    pub fn query_bsgs_slice(
        &self,
        req: &BsgsQueryRequest,
    ) -> Result<BsgsQueryResponse, NodeError> {
        self.agent
            .post(&format!("{}/v1/stream/bsgs_query", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// Fetch the worker's pre-committed `VrfServerCommitment` and static `model_commitment`
    /// (`GET /v1/chat/vrf_commit`) strictly BEFORE submitting a `--prove=stapled` chat completion.
    pub fn chat_vrf_commit(&self) -> Result<ChatVrfCommitResponse, NodeError> {
        self.agent
            .get(&format!("{}/v1/chat/vrf_commit", self.base_url))
            .call()
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// Submit an OpenAI-compatible chat completion (`POST /v1/chat/completions`), optionally with
    /// `prove_mode: Some("stapled")` to receive a self-verifying `b"DRGSTPL1"` bundle.
    pub fn chat_completions(
        &self,
        req: &ChatCompletionsRequest,
    ) -> Result<ChatCompletionsResponse, NodeError> {
        self.agent
            .post(&format!("{}/v1/chat/completions", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// Verify an already-received `prove_mode: "stapled"` [`ChatCompletionsResponse`] by
    /// whole-pass replay of every generated step, strictly BEFORE releasing a PayWord tick
    /// (`0` ticks burned on a `selected_token`, temperature, chain or proof mismatch).
    ///
    /// `replay` must be fresh for this request, built from the client's own copy of the model
    /// (so the model commitment is the client's, not the worker's advertised one), the request's
    /// messages tokenized through [`format_chat_messages_for_tokenizer`], and
    /// [`chat_messages_prompt_digest`].
    pub fn verify_chat_response_and_pay(
        req: &ChatCompletionsRequest,
        resp: ChatCompletionsResponse,
        replay: &mut crate::bonsai_engine::StapledReplayVerifier<'_>,
        expected_client_nonce: [u8; 32],
        expected_server_commit: bonsai_model::four_russians_sumcheck::VrfServerCommitment,
        payer: &mut crate::bonsai_engine::TabTickSession,
    ) -> Result<(ChatCompletionsResponse, Vec<crate::verifiable_math::StapledVerdict>), NodeError> {
        fn decode(
            b64: &str,
            what: &str,
        ) -> Result<crate::verifiable_math::StapledInferenceBundle, NodeError> {
            let wire = BASE64
                .decode(b64)
                .map_err(|e| NodeError::Serialization(format!("{what}: {e}")))?;
            crate::verifiable_math::StapledInferenceBundle::from_bytes(&wire)
                .map_err(|e| NodeError::Serialization(format!("{what}: {e}")))
        }
        let mut validate = || -> Result<_, NodeError> {
            let Some(ref b64) = resp.stapled_bundle_b64 else {
                return Err(NodeError::Http(
                    "worker omitted stapled_bundle_b64 for prove_mode=stapled".into(),
                ));
            };
            let first = decode(b64, "stapled_bundle_b64")?;
            let step_index = req.step_index.unwrap_or(0);
            let expected_temp = req.temperature_q16.unwrap_or(65_536);
            if first.selected_token != resp.selected_token {
                return Err(NodeError::Http(
                    "chat response selected_token disagrees with DRGSTPL1 bundle".into(),
                ));
            }
            let mut steps = vec![first];
            for (sub_step, extra_b64) in resp.step_bundles_b64.iter().enumerate() {
                let b = decode(extra_b64, &format!("step_bundles_b64[{sub_step}]"))?;
                if sub_step == 0 {
                    if b != steps[0] {
                        return Err(NodeError::Http(
                            "step_bundles_b64[0] differs from stapled_bundle_b64".into(),
                        ));
                    }
                } else {
                    steps.push(b);
                }
            }
            let first_server_nonce = steps[0].vrf_sample.server_nonce;
            let mut verdicts = Vec::with_capacity(steps.len());
            for (sub_step, b) in steps.iter().enumerate() {
                let server_commit = if sub_step == 0 {
                    expected_server_commit
                } else {
                    bonsai_model::four_russians_sumcheck::VrfServerCommitment::commit(
                        &derive_substep_vrf_nonce(&first_server_nonce, sub_step),
                    )
                };
                match replay.verify_next_step(
                    b,
                    expected_client_nonce,
                    server_commit,
                    step_index.saturating_add(sub_step as u64),
                    expected_temp,
                ) {
                    Ok(v) => verdicts.push(v),
                    Err(err) => {
                        return Err(NodeError::Http(format!(
                            "stapled proof rejected before PayWord tick release (step {sub_step}): {err}"
                        )));
                    }
                }
            }
            Ok(verdicts)
        };
        let verdicts = validate().map_err(|error| {
            payer.record_tamper_blocked();
            error
        })?;
        payer
            .release_stapled_verified_tick(&verdicts[0])
            .map_err(NodeError::Inference)?;
        Ok((resp, verdicts))
    }

    /// Submit a `prove_mode: "stapled"` `/v1/chat/completions` request and verify it with
    /// [`Self::verify_chat_response_and_pay`] (whole-pass replay) before releasing a PayWord tick.
    pub fn chat_completions_verified_and_pay(
        &self,
        req: &ChatCompletionsRequest,
        replay: &mut crate::bonsai_engine::StapledReplayVerifier<'_>,
        expected_client_nonce: [u8; 32],
        expected_server_commit: bonsai_model::four_russians_sumcheck::VrfServerCommitment,
        payer: &mut crate::bonsai_engine::TabTickSession,
    ) -> Result<(ChatCompletionsResponse, Vec<crate::verifiable_math::StapledVerdict>), NodeError> {
        // One operation, at most one transport retry and one validation.
        // A status refusal or a malformed proof never requests another draw.
        let operation = ChatOperation {
            request: req,
            delivery_id: Some(dark_pouw::xof::SeedSource::OsEntropy.draw(b"chat/delivery-id/v1")),
        };
        let bytes = serde_json::to_vec(&operation).map_err(|e| NodeError::Serialization(e.to_string()))?;
        let mut retry = true;
        let resp = loop {
            let response = self.agent.post(&format!("{}/v1/chat/completions", self.base_url))
                .set("Content-Type", "application/json")
                .send_bytes(&bytes);
            match response {
                Err(ureq::Error::Transport(_)) if retry => {}
                Err(e) => return Err(NodeError::Http(ureq_err_msg(e))),
                Ok(reply) => match reply.into_json::<ChatCompletionsResponse>() {
                    Ok(resp) => break resp,
                    Err(e) if retry && matches!(e.kind(), std::io::ErrorKind::ConnectionReset
                        | std::io::ErrorKind::UnexpectedEof | std::io::ErrorKind::TimedOut) => {}
                    Err(e) => return Err(NodeError::Serialization(e.to_string())),
                },
            }
            retry = false;
        };
        Self::verify_chat_response_and_pay(
            req,
            resp,
            replay,
            expected_client_nonce,
            expected_server_commit,
            payer,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dregg_id::ed448::Ed448SigningKey;
    use ed25519_dalek::SigningKey;

    #[test]
    fn session_table_keeps_an_escrow_session_through_floods_and_name_collisions() {
        let mut table: SessionTable<u32> = SessionTable::new();
        let paid = [7u8; 32];
        table.insert(paid, "s".into(), [1; 32], Arc::new(1), 1).unwrap();
        // More unbilled sessions than the table holds: they displace each other, and a name
        // that sorts first does not choose the victim.
        for i in 0..=MAX_SESSIONS {
            table.insert(UNBILLED_TAB, format!("{i:08}"), [2; 32], Arc::new(0), 1).unwrap();
        }
        assert_eq!(table.slots.len(), MAX_SESSIONS);
        assert_eq!(table.get(&paid, "s").as_deref(), Some(&1));
        // Another escrow staging under the same name gets its own session.
        let other = [8u8; 32];
        table.insert(other, "s".into(), [3; 32], Arc::new(2), 1).unwrap();
        assert_eq!(table.get(&paid, "s").as_deref(), Some(&1));
        assert!(table.holds(&paid, "s", &[1; 32]) && !table.holds(&paid, "s", &[3; 32]));
        // An escrow past its own cap sheds its own least recently used session.
        for i in 0..=MAX_SESSIONS_PER_TAB {
            table.insert(other, format!("o{i}"), [4; 32], Arc::new(3), 1).unwrap();
        }
        assert_eq!(table.of_tab(&other).count(), MAX_SESSIONS_PER_TAB);
        assert!(table.get(&other, "s").is_none());
        assert_eq!(table.get(&paid, "s").as_deref(), Some(&1));
        assert_eq!(table.slots.len(), table.order.len());

        table.insert(UNBILLED_TAB, "shared-name".into(), [9; 32], Arc::new(9), 1).unwrap();
        assert!(
            table
                .insert(UNBILLED_TAB, "shared-name".into(), [10; 32], Arc::new(10), 1)
                .is_err(),
            "one unbilled client cannot replace another client's staged key"
        );
        assert!(table.holds(&UNBILLED_TAB, "shared-name", &[9; 32]));
    }

    #[test]
    fn session_table_enforces_per_tab_and_global_byte_budgets() {
        let mut table: SessionTable<u32> = SessionTable::new();
        assert!(table
            .insert([1; 32], "too-big".into(), [0; 32], Arc::new(0), MAX_SESSION_BYTES_PER_TAB + 1)
            .is_err());
        for i in 0..17u8 {
            let tab = [i + 1; 32];
            table
                .insert(tab, "a".into(), [1; 32], Arc::new(1), MAX_SESSION_BYTES_PER_TAB / 2)
                .unwrap();
            table
                .insert(tab, "b".into(), [2; 32], Arc::new(2), MAX_SESSION_BYTES_PER_TAB / 2)
                .unwrap();
            assert!(table.bytes_of_tab(&tab) <= MAX_SESSION_BYTES_PER_TAB);
            assert!(table.bytes <= MAX_SESSION_BYTES_TOTAL);
        }
        assert!(table.bytes <= MAX_SESSION_BYTES_TOTAL);
        assert_eq!(table.bytes, table.slots.values().map(|slot| slot.bytes).sum::<usize>());
    }

    #[test]
    fn conn_pool_handler_panic_does_not_kill_worker_thread() {
        let calls = Arc::new(AtomicUsize::new(0));
        let worker_calls = Arc::clone(&calls);
        let pool = ConnPool::new(1, move |value: u32| {
            worker_calls.fetch_add(1, Ordering::Relaxed);
            if value == 1 {
                panic!("injected connection panic");
            }
        });
        pool.submit(1);
        pool.submit(2);
        pool.shutdown();
        assert_eq!(calls.load(Ordering::Relaxed), 2);
    }

    #[test]
    fn packed_geometry_cache_evicts_lru_but_never_operator_pins() {
        let mut geometries = PackedGeometryCache::new();
        for key in (0..MAX_PACKED_GEOMETRIES).map(|i| (i + 1, 1)) {
            geometries.insert(key, key.0).unwrap();
        }
        assert_eq!(geometries.get((1, 1)), Some(1));
        geometries.insert((99, 1), 99).unwrap();
        assert_eq!(geometries.get((2, 1)), None, "the least recently used shape is evicted");
        assert_eq!(geometries.get((1, 1)), Some(1));
        assert_eq!(geometries.get((99, 1)), Some(99));
        assert_eq!(geometries.entries.len(), MAX_PACKED_GEOMETRIES);

        let mut pinned = PackedGeometryCache::new();
        for key in (0..MAX_PACKED_GEOMETRIES).map(|i| (i + 1, 1)) {
            pinned.insert(key, key.0).unwrap();
            pinned.pin(key, key.0).unwrap();
        }
        assert!(!pinned.can_build((99, 1)));
        assert!(pinned.insert((99, 1), 99).is_err());
        assert_eq!(pinned.entries.len(), MAX_PACKED_GEOMETRIES);
    }

    #[test]
    fn keepalive_budget_is_short_and_absolute_lifetime_cannot_be_touched_forward() {
        let started = Instant::now();
        assert_eq!(
            connection_read_budget(started, started + Duration::from_secs(1), true),
            Some(KEEPALIVE_NEXT_REQ_TIMEOUT)
        );
        assert_eq!(
            connection_read_budget(
                started,
                started + MAX_CONNECTION_LIFETIME - Duration::from_secs(1),
                false,
            ),
            Some(Duration::from_secs(1))
        );
        assert_eq!(connection_read_budget(started, started + MAX_CONNECTION_LIFETIME, true), None);
    }

    #[test]
    fn frame_deadline_is_absolute_not_a_per_syscall_allowance() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let mut client = TcpStream::connect(addr).unwrap();
        let (stream, _) = listener.accept().unwrap();
        let mut reader = DeadlineReader::new(stream, Duration::from_millis(20));
        client.write_all(b"x").unwrap();
        thread::sleep(Duration::from_millis(40));
        let mut byte = [0u8; 1];
        assert_eq!(reader.read(&mut byte).unwrap_err().kind(), std::io::ErrorKind::TimedOut);
    }

    #[test]
    fn stream_params_wire_refuses_cross_epoch_and_cross_cluster_replay() {
        use crate::inference::bonsai_column;

        let worker = Ptq1MatrixWorker::new(1, 128)
            .unwrap()
            .with_weight_tiles(bonsai_column::packed_weights())
            .unwrap();
        let iw = worker.to_int_weight("epoch-stream-layer").unwrap();
        let params = StreamParams::insecure_test(16);
        let genesis = [0xA7; 32];
        let crs = derive_epoch_stream_crs(&STREAM_CRS, &genesis, 7);
        let srv = StreamReinsPireServer::setup(&params, &crs, 0, &worker, 1).unwrap();
        let wire = StreamParamsWire::from_server_at_epoch(SecurityTier::Everyday80, &srv, &genesis, 7);
        let (lp, mask) = wire
            .to_layer_and_mask_from_weight_at_epoch(true, &STREAM_CRS, &genesis, 7, 0, &iw)
            .unwrap();
        assert!((lp, mask) == (srv.layer.public, srv.mask_public));

        for (foreign_genesis, foreign_epoch) in [(genesis, 6), (genesis, 8), ([0xB8; 32], 7)] {
            assert!(wire
                .to_layer_and_mask_from_weight_at_epoch(
                    true,
                    &STREAM_CRS,
                    &foreign_genesis,
                    foreign_epoch,
                    0,
                    &iw,
                )
                .is_err());
        }
        let mut wrong_epoch = wire.clone();
        wrong_epoch.crs_epoch = 8;
        assert!(wrong_epoch
            .to_layer_and_mask_from_weight_at_epoch(true, &STREAM_CRS, &genesis, 7, 0, &iw)
            .is_err());
        let mut wrong_genesis = wire;
        wrong_genesis.cluster_genesis_hex = hex_encode(&[0xB8; 32]);
        assert!(wrong_genesis
            .to_layer_and_mask_from_weight_at_epoch(true, &STREAM_CRS, &genesis, 7, 0, &iw)
            .is_err());
    }

    /// R1-F1 and R1-F3 on the HTTP direct path. The worker's record is range-checked, and a client
    /// that holds the weight accepts only the record it derives itself.
    #[test]
    fn stream_params_wire_is_range_checked_and_bound_to_the_local_weight() {
        use crate::inference::{bonsai_column, stream_mask_digest};
        use dark_pouw::stream_reinspire::Q_STREAM;

        let worker = Ptq1MatrixWorker::new(1, 128)
            .unwrap()
            .with_weight_tiles(bonsai_column::packed_weights())
            .unwrap();
        let params = StreamParams::insecure_test(16);
        let srv = StreamReinsPireServer::setup(&params, &STREAM_CRS, 0, &worker, 1).unwrap();
        let wire = StreamParamsWire::from_server(SecurityTier::Everyday80, &srv);
        let iw = worker.to_int_weight("stream-layer").unwrap();
        let (lp, mask) = wire
            .to_layer_and_mask_from_weight(true, &STREAM_CRS, 0, &iw)
            .unwrap();
        assert_eq!(lp, srv.layer.public);
        assert!(mask == srv.mask_public);
        assert!(wire.to_layer_and_mask_from_weight(true, &[0x55; 32], 0, &iw).is_err());
        assert!(wire.to_layer_and_mask_from_weight(true, &STREAM_CRS, 1, &iw).is_err());
        let digest_of = |m: &StreamMaskPublic| {
            hex_encode(&stream_mask_digest(&lp.params, &lp.seed, lp.layer, &lp.w_digest, m))
        };

        // Mask poisoning: `A_1 + Delta * G` on block 0, with the digest recomputed over it.
        let delta = lp.delta();
        let mut poisoned_mask = mask.clone();
        for (i, v) in poisoned_mask.a1[0].iter_mut().enumerate() {
            *v = ((*v as u128 + delta as u128 * (i as u128 + 1)) % Q_STREAM as u128) as u64;
        }
        let mut poisoned = wire.clone();
        poisoned.a1_b64[0] = encode_u64_slice(&poisoned_mask.a1[0]);
        poisoned.mask_digest_hex = digest_of(&poisoned_mask);
        let (plp, pmask) = poisoned
            .to_layer_and_mask(true)
            .expect("the poisoned record is self-consistent");
        assert!(pmask == poisoned_mask);

        // What the poisoned record does to a client that trusts it: every check passes on the
        // honest `b*`, and the decrypted output is not `x W`.
        let x = vec![1i8; lp.k];
        let decrypt_under = |lp: &StreamLayerParams, mask: &StreamMaskPublic| {
            let sketch = DirectStreamSketch::build(lp, &iw, &SeedSource::OsEntropy).unwrap();
            let client = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
            let (_, query, pending) = client.encrypt(lp, &x).unwrap();
            let pre = srv.prestage(client.upload()).unwrap();
            let (resp, _scan) = srv.respond(&query, &pre).unwrap();
            client.verify_and_decrypt(pending, lp, &resp, mask, &sketch).unwrap()
        };
        let honest_out = decrypt_under(&lp, &mask);
        let forged_out = decrypt_under(&plp, &pmask);
        assert_ne!(forged_out, honest_out, "the worker moved the plaintext by G * s");
        // The client that derives the record from its weight never gets that far.
        let refused = poisoned
            .to_layer_and_mask_from_weight(true, &STREAM_CRS, 0, &iw)
            .err()
            .expect("poisoned mask must be refused");
        assert!(refused.to_string().contains("differs"), "{refused}");

        // Range and shape checks of the wire record itself.
        for bits in [0u32, 3, 55, 58, 64, 4096] {
            let mut bad = wire.clone();
            bad.delta_bits = bits;
            assert!(bad.to_layer_and_mask(true).is_err(), "delta_bits {bits}");
        }
        for ring_n in [0usize, 3, 17, 8192] {
            let mut bad = wire.clone();
            bad.ring_n = ring_n;
            assert!(bad.to_layer_and_mask(true).is_err(), "ring_n {ring_n}");
        }
        let mut bad = wire.clone();
        bad.ell += 1;
        assert!(bad.to_layer_and_mask(true).is_err());
        // A residue `>= q`, digest recomputed over it.
        let mut wide = mask.clone();
        wide.a2[0][1] += Q_STREAM;
        let mut bad = wire.clone();
        bad.a2_b64[0] = encode_u64_slice(&wide.a2[0]);
        bad.mask_digest_hex = digest_of(&wide);
        assert!(bad.to_layer_and_mask(true).is_err());
        // The same residue stream regrouped: `A_1` blocks of twice the ring length, empty `A_2`.
        let regrouped = StreamMaskPublic {
            a1: mask
                .a1
                .iter()
                .zip(&mask.a2)
                .map(|(p, q)| p.iter().chain(q).copied().collect())
                .collect(),
            a2: vec![Vec::new(); mask.a2.len()],
        };
        assert_eq!(digest_of(&regrouped), wire.mask_digest_hex);
        let mut bad = wire.clone();
        bad.a1_b64 = regrouped.a1.iter().map(|p| encode_u64_slice(p)).collect();
        bad.a2_b64 = regrouped.a2.iter().map(|p| encode_u64_slice(p)).collect();
        assert!(bad.to_layer_and_mask(true).is_err());
        // A changed mask under the honest digest.
        let mut bad = wire.clone();
        bad.a1_b64[0] = encode_u64_slice(&poisoned_mask.a1[0]);
        assert!(bad.to_layer_and_mask(true).is_err());
    }
    use crate::channel::{PqTabPayer, StreamAnswer};
    use crate::inference::StreamReinsPireClient;
    use dark_pouw::stream_reinspire::DirectStreamSketch;
    use dark_pouw::xof::SeedSource;
    use base64::engine::general_purpose::URL_SAFE_NO_PAD;
    use dreggference_wire::anon_pool::{
        encode_qsag_spend_atomic_1tx, redelegation_ticket_nonce, OpenAnonPoolTabArgs,
        PoolSpendGate, QSAG_EV80_SIG_BYTES, QSAG_EV80_SPEND_IX_BYTES, QSAG_PROFILE_EV80_1TX,
    };
    use dreggference_wire::protocol::ix as proto_ix;
    use p256::ecdsa::{signature::hazmat::PrehashSigner, Signature as P256Sig, SigningKey as P256Sk};
    use panzk_passkey::delegation::{
        delegation_challenge_in, derive_pool_nullifier_key, es256_cose_key, pool_chan_nym,
        pool_id_leaf, pool_merkle_root, pool_nullifier, ChannelDelegationScope,
        DelegationDeployment, PoolDelegationBundle, PoolWitness, DEFAULT_STATEMENT_BASE,
    };
    use panzk_passkey::statement::Assertion;
    use panzk_passkey::zk_passkey::PasskeyProfile;
    use qsag_core::baggy::{
        baggy_reference_keygen, baggy_reference_sign, BaggyKeyBinding, BaggyPublicKey,
    };
    use qsag_core::tsw_baggy::PqSecretKey;
    use sha2::{Digest, Sha256};

    use crate::channel::{
        anon_pool_pq_leg_message, encode_baggy_pk, ANON_POOL_PQ_PARAMS,
    };
    use dreggference_wire::tab_escrow::MIN_CLAIM_GRACE_SLOTS;

    /// The `OperatorId` every pool-serving worker of these tests is configured with.
    const TEST_WORKER_ED448_ID: [u8; 32] = [0x72; 32];

    /// Verify a binary `BLAKE3` `DRGDEL02` passkey delegation Merkle opening against `expected_root`.
    fn verify_blake3_delegation_inclusion(
        leaf: &[u8; 32],
        sibs: &[[u8; 32]],
        dirs: &[bool],
        expected_root: &[u8; 32],
    ) -> bool {
        if sibs.len() != dirs.len() {
            return false;
        }
        let mut cur = *leaf;
        for (sib, &is_right) in sibs.iter().zip(dirs.iter()) {
            let mut cat = [0u8; 64];
            if is_right {
                cat[..32].copy_from_slice(sib);
                cat[32..].copy_from_slice(&cur);
            } else {
                cat[..32].copy_from_slice(&cur);
                cat[32..].copy_from_slice(sib);
            }
            cur = *blake3::hash(&cat).as_bytes();
        }
        cur == *expected_root
    }

    /// The payer session of the escrow `passkey`'s spend of `pool_id` opens for `refund_owner`
    /// to `worker`: 100 ticks, expiring 10,000 slots after `slot`, with `payer_pq_root` bound
    /// directly to `passkey`'s per-deposit `Baggy` verifying-key identity (`pq_key_id`).
    fn pool_session(
        program: Address,
        pool_id: [u8; 32],
        passkey: &TestPasskey,
        denomination: u64,
        refund_owner: [u8; 32],
        worker: Address,
        slot: u64,
    ) -> PqTabPayer {
        let nullifier = pool_nullifier(&passkey.nk(&pool_id), &spend_ticket_nonce(&pool_id));
        PqTabPayer::for_pool(
            program,
            pool_id,
            nullifier,
            denomination,
            &Address::new_from_array(refund_owner),
            worker,
            TEST_WORKER_ED448_ID,
            PoolTabTerms {
                pay_root: [0; 32],
                payer_pq_root: passkey.pq_key_id(),
                max_ticks: 100,
                expiry_slot: slot + 10_000,
                claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
                model_id: 1,
            },
            [0x5E; 32],
        )
        .unwrap()
    }

    /// The open request for `session`'s escrow, carrying both the `DRGDEL02` v4 bundle and its
    /// conjunctive `Baggy` (`SHA3_128F`) post-quantum key + signature.
    #[allow(clippy::too_many_arguments)]
    fn open_tab_request(
        pool_id: &[u8; 32],
        bundle_b64: String,
        pq_key: &BaggyPublicKey,
        pq_sig: &[u8],
        session: &PqTabPayer,
        refund_owner_hex: Option<String>,
        current_slot: u64,
        submit_onchain: bool,
    ) -> PoolOpenTabRequest {
        PoolOpenTabRequest {
            pool_id_hex: hex_encode(pool_id),
            bundle_b64,
            pq_key_hex: Some(hex_encode(&encode_baggy_pk(pq_key))),
            pq_signature_b64: Some(BASE64.encode(pq_sig)),
            terms: PoolTabTermsWire::from_terms(&session.pool_terms().unwrap()),
            refund_owner_hex,
            current_slot,
            submit_onchain,
            zk_stage_hex: None,
            quad_pool_root_hex: None,
        }
    }

    const TEST_RP_ID: &str = "dregg.example";
    const TEST_ORIGIN: &str = "https://dregg.example";

    struct TestPasskey {
        sk: P256Sk,
        qx: [u8; 32],
        qy: [u8; 32],
        cose: Vec<u8>,
        prf: [u8; 32],
        pq_sk: PqSecretKey,
        pq_pk: BaggyPublicKey,
    }

    impl TestPasskey {
        fn new(seed: u8) -> Self {
            let sk = P256Sk::from_slice(&[seed; 32]).unwrap();
            let pt = sk.verifying_key().to_encoded_point(false);
            let xy = &pt.as_bytes()[1..];
            let qx: [u8; 32] = xy[..32].try_into().unwrap();
            let qy: [u8; 32] = xy[32..].try_into().unwrap();
            let cose = es256_cose_key(&qx, &qy).to_vec();
            let part = |tag: u8| -> [u8; 32] {
                Sha256::digest([b"dreggference test pool pq key".as_slice(), &[tag, seed]].concat())
                    .into()
            };
            let pq_sk = PqSecretKey {
                sk_seed: part(0),
                sk_prf: part(1),
                pk_seed: part(2),
            };
            let pq_pk = baggy_reference_keygen(&ANON_POOL_PQ_PARAMS, &pq_sk).unwrap();
            Self {
                sk,
                qx,
                qy,
                cose,
                prf: [seed ^ 0x5A; 32],
                pq_sk,
                pq_pk,
            }
        }

        fn pq_key_id(&self) -> [u8; 32] {
            BaggyKeyBinding::new(&ANON_POOL_PQ_PARAMS, &self.pq_pk).identity()
        }

        fn nk(&self, pool_id: &[u8; 32]) -> [u8; 32] {
            derive_pool_nullifier_key(&self.prf, pool_id)
        }

        fn id_leaf(&self, pool_id: &[u8; 32]) -> [u8; 32] {
            pool_id_leaf(&self.qx, &self.qy, &self.pq_key_id(), &self.nk(pool_id))
        }

        fn sign_pq_leg(
            &self,
            pool_id: &[u8; 32],
            nullifier: &[u8; 32],
            action_digest: &[u8; 32],
        ) -> Vec<u8> {
            let pq_id = self.pq_key_id();
            let msg = anon_pool_pq_leg_message(pool_id, &pq_id, nullifier, action_digest);
            baggy_reference_sign(&ANON_POOL_PQ_PARAMS, &self.pq_sk, &self.pq_pk, &msg)
                .unwrap()
                .to_wire_bytes()
        }

        #[allow(clippy::too_many_arguments)]
        fn prove_pool_bundle(
            &self,
            program: Address,
            pk_chan: [u8; 32],
            epoch: u64,
            scope: ChannelDelegationScope,
            pool_id: [u8; 32],
            pool_root: [u8; 32],
            ticket_nonce: [u8; 32],
            merkle_sibs: Vec<[u8; 32]>,
            merkle_dirs: Vec<bool>,
            seed: [u8; 32],
        ) -> (PoolDelegationBundle, Vec<u8>) {
            let deployment = DelegationDeployment::new(program.to_bytes(), [0u8; 32]);
            let challenge = delegation_challenge_in(&deployment, &pk_chan, epoch, &scope);
            let cdj = format!(
                "{{\"type\":\"webauthn.get\",\"challenge\":\"{}\",\"origin\":\"{TEST_ORIGIN}\",\"crossOrigin\":false}}",
                URL_SAFE_NO_PAD.encode(challenge)
            )
            .into_bytes();
            let mut auth_data = Sha256::digest(TEST_RP_ID).to_vec();
            auth_data.extend_from_slice(&[0x05, 0, 0, 0, 1]);
            let prehash = Sha256::digest([auth_data.as_slice(), &Sha256::digest(&cdj)].concat());
            let sig: P256Sig = self.sk.sign_prehash(&prehash).unwrap();
            let rs = sig.to_bytes();
            let assertion = Assertion {
                auth_data,
                client_data_json: cdj,
                cose_key: self.cose.clone(),
                blind: [0u8; 32],
                sig_r: rs[..32].try_into().unwrap(),
                sig_s: rs[32..].try_into().unwrap(),
            };
            let witness = PoolWitness {
                nk: self.nk(&pool_id),
                merkle_sibs,
                merkle_dirs,
            };
            let bundle = PoolDelegationBundle::prove_in(
                &deployment,
                PasskeyProfile::Everyday80,
                DEFAULT_STATEMENT_BASE,
                TEST_RP_ID.as_bytes().to_vec(),
                TEST_ORIGIN.into(),
                true,
                0,
                pk_chan,
                epoch,
                scope,
                pool_id,
                pool_root,
                ticket_nonce,
                self.pq_key_id(),
                &assertion,
                &witness,
                seed,
                None,
            )
            .expect("prove PoolDelegationBundle");
            let pq_sig = self.sign_pq_leg(&pool_id, &bundle.pool.nullifier, &challenge);
            (bundle, pq_sig)
        }
    }

    /// The spend gate every test pool pins.
    const TEST_SPEND_GATE: PoolSpendGate =
        PoolSpendGate { verifier_program: [0xE7; 32], spend_vk_digest: [0x5C; 32] };

    fn tiny_worker_weights() -> Ptq1MatrixWorker {
        let mut tiles = vec![0x55u8; 128 * 29];
        tiles[128 * 28..].fill(1u8);
        Ptq1MatrixWorker::new_with_k(1, 128, 128)
            .unwrap()
            .with_weight_tiles(tiles)
            .unwrap()
    }

    #[test]
    fn http_anon_pool_d10_deposit_zk_open_channel_inference_and_rejections() {
        let program_id = Address::new_unique();
        let worker_kp = Keypair::new();
        let weights = tiny_worker_weights();
        let pool_id = [0x42u8; 32];
        let denomination = 100_000_000u64;
        let qsag_vault = [0x33u8; 32];
        let depth = 10u8;

        let srv = WorkerHttpServer::start_with_anon_pool(
            "127.0.0.1:0",
            WorkerServerConfig {
                program_id,
                model_id: 1,
                worker_keypair: worker_kp.insecure_clone(),
                weights: weights.clone(),
                extra_matrices: Vec::new(),
                security: SecurityTier::Everyday80,
                stream_params_override: Some(StreamParams::insecure_test(16)),
                cluster_genesis: [0u8; 32],
                crs_epoch: 0,
                fee_per_prompt: 1_000,
                rpc_url: None,
                defense_cache_capacity: DEFAULT_DEFENSE_CACHE_CAPACITY,
                ed448_signer: None,
            },
            AnonPoolPolicyConfig {
                pool_id,
                depth,
                denomination,
                qsag_vault,
                qsag_program_id: Some(Address::new_unique()),
                rp_id: TEST_RP_ID.as_bytes().to_vec(),
                origin: TEST_ORIGIN.into(),
                require_uv: true,
                worker_ed448_id: TEST_WORKER_ED448_ID,
                min_epoch: 1,
                spend_gate: TEST_SPEND_GATE,
            },
        )
        .unwrap();

        let client = HttpWorkerClient::new(srv.base_url());
        let passkey_1 = TestPasskey::new(0x17);
        let passkey_2 = TestPasskey::new(0x29);

        let unconfirmed = client
            .pool_deposit(&PoolDepositRequest {
                pool_id_hex: hex_encode(&pool_id),
                id_leaf_hex: hex_encode(&[0xEE; 32]),
                amount: denomination,
                funding_mode: "direct".into(),
                qsag_spend_ix_b64: None,
                qsag_profile: None,
            })
            .unwrap();
        assert!(!unconfirmed.confirmed);
        assert_eq!(srv.anon_pool_state(&pool_id).unwrap().next_leaf_index(), 0);
        srv.set_offline_pool_open(true);

        // 1. Honest direct deposit of user 1's identity leaf over HTTP.
        let leaf_1 = passkey_1.id_leaf(&pool_id);
        let dep_1 = client
            .pool_deposit(&PoolDepositRequest {
                pool_id_hex: hex_encode(&pool_id),
                id_leaf_hex: hex_encode(&leaf_1),
                amount: denomination,
                funding_mode: "direct".into(),
                qsag_spend_ix_b64: None,
                qsag_profile: None,
            })
            .unwrap();
        assert_eq!(dep_1.leaf_index, 0);
        assert!(dep_1.confirmed);
        assert_eq!(dep_1.depth, depth);
        assert_eq!(dep_1.denomination, denomination);

        // 2. Second user deposits via `qsag` `SPEND_ATOMIC_1TX_POOL` (`Ev80-1TX`, 941 B) funding mode!
        let mut fake_ev80_sig = [0x55u8; QSAG_EV80_SIG_BYTES];
        fake_ev80_sig[..4].copy_from_slice(&1u32.to_le_bytes());
        let mut spend_ix = [0u8; QSAG_EV80_SPEND_IX_BYTES];
        encode_qsag_spend_atomic_1tx(
            QSAG_PROFILE_EV80_1TX,
            &pool_id,
            &passkey_2.id_leaf(&pool_id),
            denomination,
            &fake_ev80_sig,
            &mut spend_ix,
        )
        .unwrap();
        let dep_2 = client
            .pool_deposit(&PoolDepositRequest {
                pool_id_hex: hex_encode(&pool_id),
                id_leaf_hex: hex_encode(&passkey_2.id_leaf(&pool_id)),
                amount: denomination,
                funding_mode: "qsag_atomic_1tx".into(),
                qsag_spend_ix_b64: Some(BASE64.encode(&spend_ix)),
                qsag_profile: Some(QSAG_PROFILE_EV80_1TX),
            })
            .unwrap();
        assert_eq!(dep_2.leaf_index, 1);
        assert!(dep_2.confirmed);
        srv.set_offline_pool_open(false);

        // 3. Fetch Merkle inclusion proof for leaf 0 over HTTP (`GET /v1/pool/merkle-proof`).
        let proof_resp = client.pool_merkle_proof(&pool_id, 0).unwrap();
        assert_eq!(proof_resp.depth, depth);
        assert_eq!(proof_resp.merkle_sibs_hex.len(), usize::from(depth));
        let sibs: Vec<[u8; 32]> = proof_resp
            .merkle_sibs_hex
            .iter()
            .map(|h| hex_decode_fixed::<32>(h).unwrap())
            .collect();
        let pool_root = hex_decode_fixed::<32>(&proof_resp.pool_root_hex).unwrap();
        let spend_nonce = hex_decode_fixed::<32>(&proof_resp.spend_ticket_nonce_hex).unwrap();
        assert_eq!(spend_nonce, spend_ticket_nonce(&pool_id));
        assert!(verify_blake3_delegation_inclusion(
            &leaf_1,
            &sibs,
            &proof_resp.merkle_dirs,
            &pool_root,
        ));

        // 4. Prove real D=10 `panzk-passkey` `PoolDelegationBundle` bound to a fresh unlinkable channel.
        let chan_sk = SigningKey::from_bytes(&[0x61; 32]);
        let pk_chan = chan_sk.verifying_key().to_bytes();
        let refund_key = SigningKey::from_bytes(&[0x62u8; 32]);
        let refund_owner = refund_key.verifying_key().to_bytes();
        let open_slot = 1_234u64;
        let mut keys = pool_session(
            program_id,
            pool_id,
            &passkey_1,
            denomination,
            refund_owner,
            worker_kp.pubkey(),
            open_slot,
        );
        let channel_pda = keys.tab().to_bytes();
        let scope = ChannelDelegationScope {
            channel_id: channel_pda,
            spend_cap: denomination,
            expiry_epoch: 10,
        };
        let (bundle, pq_sig_1) = passkey_1.prove_pool_bundle(
            program_id,
            pk_chan,
            1,
            scope,
            pool_id,
            pool_root,
            spend_nonce,
            sibs.clone(),
            proof_resp.merkle_dirs.clone(),
            [0x31; 32],
        );
        assert!(
            bundle
                .verify_in(
                    usize::from(depth),
                    &pool_id,
                    &DelegationDeployment::new(program_id.to_bytes(), [0xF0; 32]),
                )
                .is_err(),
            "a proof for this cluster must not verify under another genesis"
        );
        let bundle_bytes = bundle.to_bytes();
        // Zero secret/linkable depositor bytes on the wire!
        for secret in [
            &passkey_1.qx[..],
            &passkey_1.qy[..],
            &passkey_1.prf[..],
            &passkey_1.nk(&pool_id)[..],
            &leaf_1[..],
        ] {
            assert!(!bundle_bytes.windows(secret.len()).any(|w| w == secret));
        }

        // 4b. Conjunctive PQ custody guard on HTTP `/v1/pool/open-tab`:
        //     - P-256-only request (no pq_signature_b64) -> 403 PqLegMissing (nullifier unspent!)
        //     - Wrong Baggy key (`passkey_2`) -> 403 PqLegBadSignature
        //     - Mismatched `terms.payer_pq_root != bundle.pool.pq_key_id` -> 403 PolicyRejected
        let valid_req = open_tab_request(
            &pool_id,
            BASE64.encode(&bundle_bytes),
            &passkey_1.pq_pk,
            &pq_sig_1,
            &keys,
            Some(hex_encode(&refund_owner)),
            open_slot + 3,
            false,
        );
        // A worker that cannot put the escrow on chain serves none: without an RPC, or with
        // `submit_onchain` unset, a production worker refuses before it verifies anything.
        let unfunded_err = client.pool_open_tab(&valid_req).unwrap_err().to_string();
        assert!(
            unfunded_err.contains("400") && unfunded_err.contains("OPEN_ANON_POOL_TAB"),
            "expected 400 for an open the worker cannot submit, got: {unfunded_err}"
        );
        assert!(srv.anon_pool_nullifier(&pool_id, &pool_nullifier(&passkey_1.nk(&pool_id), &spend_nonce)).is_none());
        srv.set_offline_pool_open(true);
        let missing_pq_err = client
            .pool_open_tab(&PoolOpenTabRequest {
                pq_signature_b64: None,
                ..valid_req.clone()
            })
            .unwrap_err()
            .to_string();
        assert!(
            missing_pq_err.contains("403") && missing_pq_err.contains("PqLegMissing"),
            "expected 403 PqLegMissing for P-256-only open, got: {missing_pq_err}"
        );
        let wrong_pq_err = client
            .pool_open_tab(&PoolOpenTabRequest {
                pq_key_hex: Some(hex_encode(&encode_baggy_pk(&passkey_2.pq_pk))),
                ..valid_req.clone()
            })
            .unwrap_err()
            .to_string();
        assert!(
            wrong_pq_err.contains("403") && wrong_pq_err.contains("PqLegBadSignature"),
            "expected 403 PqLegBadSignature for wrong Baggy key, got: {wrong_pq_err}"
        );
        let mut wrong_root_terms = valid_req.terms.clone();
        wrong_root_terms.payer_pq_root_hex = hex_encode(&passkey_2.pq_key_id());
        let wrong_root_err = client
            .pool_open_tab(&PoolOpenTabRequest {
                terms: wrong_root_terms,
                ..valid_req.clone()
            })
            .unwrap_err()
            .to_string();
        assert!(
            wrong_root_err.contains("403") && wrong_root_err.contains("payer_pq_root"),
            "expected 403 payer_pq_root mismatch, got: {wrong_root_err}"
        );

        // 5. Open the unlinkable inference channel over HTTP (`POST /v1/pool/open-tab`).
        let retained_tab = valid_req.recovery_tab().unwrap();
        assert_eq!(retained_tab, channel_pda);
        let open_resp = client.pool_open_tab(&valid_req).unwrap();
        assert_eq!(open_resp.tab_hex, hex_encode(&channel_pda));
        assert_eq!(
            open_resp.chan_nym_hex,
            hex_encode(&pool_chan_nym(&passkey_1.nk(&pool_id), &channel_pda))
        );
        let want_nullifier = pool_nullifier(&passkey_1.nk(&pool_id), &spend_nonce);
        assert_eq!(open_resp.nullifier_hex, hex_encode(&want_nullifier));
        assert_eq!(open_resp.denomination, denomination);

        let ix_raw = BASE64.decode(&open_resp.open_tab_ix_data_b64).unwrap();
        assert_eq!(ix_raw[0], proto_ix::OPEN_ANON_POOL_TAB);
        let dec_open = OpenAnonPoolTabArgs::decode(&ix_raw[1..]).unwrap();
        // The open carries exactly the compact terms of the payer's session.
        assert_eq!(Some(dec_open.terms), keys.pool_terms());
        assert_eq!(dec_open.refund_owner, refund_owner);
        // The response names the statement a spend proof for this claim must be staged under.
        assert_eq!(
            open_resp.spend_statements_root_hex,
            hex_encode(&dec_open.claim.spend_statements_root(program_id.as_array()))
        );
        assert!(open_resp.tx_signature.is_none());
        assert_eq!(dec_open.claim.channel_pda, channel_pda);
        assert_eq!(dec_open.claim.nullifier, want_nullifier);

        let null_rec = srv
            .anon_pool_nullifier(&pool_id, &want_nullifier)
            .expect("PoolNullifierRecord stored");
        assert_eq!(null_rec.channel_pda, channel_pda);
        assert_eq!(null_rec.spent_slot, open_slot + 3);

        // 6. Execute a real `StreamReinsPIRe` `DRGBIN01` query over HTTP billed to the newly opened
        //    unlinkable escrow, covered by a tick released before the query. PayWord ticks carry
        //    its pool-derived `payword_id` (`TabTickVerifier`), while SessionBind, QAUTH, queries,
        //    and `StreamReceipt.tab` carry `tab_pda` (`channel_pda`) so pool payers satisfy
        //    `TabPayerProof::PqTab` and recover the 10% slash finder share!
        assert_ne!(keys.payword_id(), channel_pda);
        let (lp, mask) = client
            .stream_params_for_matrix(0)
            .unwrap()
            .to_layer_and_mask(true)
            .unwrap();
        let int_w = weights.to_int_weight("stream-layer").unwrap();
        let sketch = DirectStreamSketch::build(&lp, &int_w, &SeedSource::OsEntropy).unwrap();
        let s_client = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
        let session_id = "pool-tab-1".to_string();
        // A worker that bills stages nothing unbound, and nothing bound by another key.
        assert!(client.stage_ksk_bin(0, &session_id, s_client.upload(), None).is_err());
        let ksk_root = ksk_upload_dispute58_root(s_client.upload()).unwrap();
        let stranger = SigningKey::from_bytes(&[0x63u8; 32]);
        let forged = SessionBind::sign_payer(channel_pda, &session_id, &ksk_root, &stranger);
        assert!(client
            .stage_ksk_bin(0, &session_id, s_client.upload(), Some(&forged))
            .is_err());
        let bind = SessionBind::sign_payer(channel_pda, &session_id, &ksk_root, &refund_key);
        // A pool-funded escrow gets no credit: nothing is staged for it before its first tick.
        assert!(client
            .stage_ksk_bin(0, &session_id, s_client.upload(), Some(&bind))
            .is_err());
        let prepaid = keys.prepay(1_000).unwrap();
        // 1,000 lamports rounds up to one tick of the 100-tick escrow, keyed by `payword_id`.
        assert_eq!(prepaid.len(), 1);
        assert_eq!(prepaid[0].tab_id, keys.payword_id());
        let paid = client.pay_tab_tick(&prepaid[0]).unwrap();
        assert_eq!((paid.highest_tick, paid.accrued_payout), (1, denomination / 100));
        client
            .stage_ksk_bin(0, &session_id, s_client.upload(), Some(&bind))
            .unwrap();
        let amp = lp.x_abs_max().clamp(1, 127) as i8;
        let x: Vec<i8> = (0..weights.k_cols as usize)
            .map(|i| (((i % 7) as i8) - 3).clamp(-amp, amp))
            .collect();
        let (q_bytes, stream_query, pending) = s_client.encrypt(&lp, &x).unwrap();
        let min_slot = open_slot + 3;
        use ed25519_dalek::Signer as _;
        let query_key = Ed448SigningKey::from_seed([0x64; 57]);
        let query_sig = refund_key
            .sign(&qauth_key_bind_message(
                &channel_pda,
                &query_key.verifying_key().0,
            ))
            .to_bytes();
        client
            .bind_tab_qauth(&channel_pda, &query_key.verifying_key().0, &query_sig)
            .unwrap();
        let seq = keys.next_seq();
        // Passing `payword_id` instead of `tab_pda` in a query MUST be rejected (never mint an
        // unrecoverable receipt whose `tab` fails `TabPayerProof`).
        let bad_qauth = WorkerQueryAuth::sign(
            keys.payword_id(),
            seq,
            stream_query.dispute58_query_root().unwrap(),
            ksk_root,
            min_slot,
            1_000,
            &query_key,
        );
        assert!(client
            .query_compact_bin(
                0,
                &QueryBinReq {
                    tab: keys.payword_id(),
                    seq,
                    fee: 1_000,
                    min_slot,
                    m_rows: 1,
                    session_id: Some(session_id.clone()),
                    qauth: Some(bad_qauth),
                    query: q_bytes.clone(),
                },
            )
            .is_err());
        let qauth = WorkerQueryAuth::sign(
            channel_pda,
            seq,
            stream_query.dispute58_query_root().unwrap(),
            ksk_root,
            min_slot,
            1_000,
            &query_key,
        );
        let (receipt, stream_resp, _) = client
            .query_compact_bin(
                0,
                &QueryBinReq {
                    tab: channel_pda,
                    seq,
                    fee: 1_000,
                    min_slot,
                    m_rows: 1,
                    session_id: Some(session_id),
                    qauth: Some(qauth),
                    query: q_bytes,
                },
            )
            .unwrap();
        assert_eq!(receipt.receipt.tab, channel_pda);
        assert_ne!(receipt.receipt.tab, keys.payword_id());
        // Pool payer opens `StreamReceipt.tab` with `TabPayerProof::PqTab` to claim the 10% slash share.
        let payer_proof = keys.tab_payer_proof();
        assert_eq!(payer_proof.payer(), &refund_owner);
        assert!(payer_proof.derives(&receipt.receipt.tab, |seeds| {
            Address::create_program_address(seeds, &program_id)
                .ok()
                .map(|a| *a.as_array())
        }));
        let ticks = keys
            .accept_stream(&StreamAnswer {
                pending: &pending,
                query: &stream_query,
                lp: &lp,
                mask: &mask,
                sketch: &sketch,
                ksk: s_client.upload(),
                min_slot,
                max_fee: 10_000,
                receipt: &receipt,
                resp: &stream_resp,
            })
            .unwrap();
        // The tick released before the query already covers the answer.
        assert!(ticks.is_empty());
        assert_eq!(keys.released_ticks(), 1);

        // 7. Double-spend nullifier rejection (HTTP 409 Conflict + NullifierAlreadySpent):
        //    (a) Exact bundle replay rejected, AND
        //    (b) Freshly proved bundle from the SAME passkey targeting a DIFFERENT escrow
        //        yields the exact same pool-scoped spend nullifier and is ALSO rejected!
        let replay_err = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(&bundle_bytes),
                &passkey_1.pq_pk,
                &pq_sig_1,
                &keys,
                Some(hex_encode(&refund_owner)),
                open_slot + 4,
                false,
            ))
            .unwrap_err()
            .to_string();
        assert!(
            replay_err.contains("409") && replay_err.contains("NullifierAlreadySpent"),
            "expected 409 NullifierAlreadySpent on replay, got: {replay_err}"
        );

        let chan_sk_1b = SigningKey::from_bytes(&[0x65; 32]);
        let pk_chan_1b = chan_sk_1b.verifying_key().to_bytes();
        let keys_1b = pool_session(
            program_id,
            pool_id,
            &passkey_1,
            denomination,
            pk_chan_1b,
            worker_kp.pubkey(),
            open_slot + 4,
        );
        let scope_1b = ChannelDelegationScope {
            channel_id: keys_1b.tab().to_bytes(),
            spend_cap: denomination,
            expiry_epoch: 10,
        };
        let (double_spend_bundle, double_spend_pq_sig) = passkey_1.prove_pool_bundle(
            program_id,
            pk_chan_1b,
            1,
            scope_1b,
            pool_id,
            pool_root,
            spend_nonce,
            sibs.clone(),
            proof_resp.merkle_dirs.clone(),
            [0x39; 32],
        );
        assert_eq!(double_spend_bundle.pool.nullifier, want_nullifier);
        assert_ne!(double_spend_bundle.pool.chan_nym, bundle.pool.chan_nym);
        let ds_err = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(double_spend_bundle.to_bytes()),
                &passkey_1.pq_pk,
                &double_spend_pq_sig,
                &keys_1b,
                None,
                open_slot + 5,
                false,
            ))
            .unwrap_err()
            .to_string();
        assert!(
            ds_err.contains("409") && ds_err.contains("NullifierAlreadySpent"),
            "expected 409 NullifierAlreadySpent on cross-channel double-spend, got: {ds_err}"
        );

        // 8. `D - 1` depth mismatch rejection (HTTP 400 + DepthMismatch)!
        let d_minus_1 = usize::from(depth) - 1;
        let d_minus_1_sibs = sibs[..d_minus_1].to_vec();
        let d_minus_1_dirs = proof_resp.merkle_dirs[..d_minus_1].to_vec();
        let d_minus_1_root = pool_merkle_root(&leaf_1, &d_minus_1_sibs, &d_minus_1_dirs);
        let chan_sk_2 = SigningKey::from_bytes(&[0x71; 32]);
        let pk_chan_2 = chan_sk_2.verifying_key().to_bytes();
        let keys_2 = pool_session(
            program_id,
            pool_id,
            &passkey_2,
            denomination,
            pk_chan_2,
            worker_kp.pubkey(),
            open_slot + 5,
        );
        let scope_2 = ChannelDelegationScope {
            channel_id: keys_2.tab().to_bytes(),
            spend_cap: denomination,
            expiry_epoch: 10,
        };
        let (bad_depth_bundle, bad_depth_pq_sig) = passkey_2.prove_pool_bundle(
            program_id,
            pk_chan_2,
            1,
            scope_2,
            pool_id,
            pool_merkle_root(&passkey_2.id_leaf(&pool_id), &d_minus_1_sibs, &d_minus_1_dirs),
            spend_nonce,
            d_minus_1_sibs,
            d_minus_1_dirs,
            [0x32; 32],
        );
        let _ = d_minus_1_root;
        let depth_err = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(bad_depth_bundle.to_bytes()),
                &passkey_2.pq_pk,
                &bad_depth_pq_sig,
                &keys_2,
                None,
                open_slot + 6,
                false,
            ))
            .unwrap_err()
            .to_string();
        assert!(
            depth_err.contains("400") && depth_err.contains("DepthMismatch"),
            "expected 400 DepthMismatch, got: {depth_err}"
        );

        // 9. Unknown Merkle root rejection (HTTP 400 + UnknownRoot)!
        let mut fake_sibs = sibs.clone();
        fake_sibs[0][0] ^= 0xFF;
        let unknown_root =
            pool_merkle_root(&passkey_2.id_leaf(&pool_id), &fake_sibs, &proof_resp.merkle_dirs);
        let (bad_root_bundle, bad_root_pq_sig) = passkey_2.prove_pool_bundle(
            program_id,
            pk_chan_2,
            1,
            scope_2,
            pool_id,
            unknown_root,
            spend_nonce,
            fake_sibs,
            proof_resp.merkle_dirs.clone(),
            [0x33; 32],
        );
        let root_err = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(bad_root_bundle.to_bytes()),
                &passkey_2.pq_pk,
                &bad_root_pq_sig,
                &keys_2,
                None,
                open_slot + 6,
                false,
            ))
            .unwrap_err()
            .to_string();
        assert!(
            root_err.contains("400") && root_err.contains("UnknownRoot"),
            "expected 400 UnknownRoot, got: {root_err}"
        );

        // 10. Re-delegation ticket_nonce MUST NOT open a new funded channel (HTTP 400 + InvalidSpendTicketNonce)!
        let proof_2 = client.pool_merkle_proof(&pool_id, 1).unwrap();
        let sibs_2: Vec<[u8; 32]> = proof_2
            .merkle_sibs_hex
            .iter()
            .map(|h| hex_decode_fixed::<32>(h).unwrap())
            .collect();
        let redel_nonce = redelegation_ticket_nonce(&pool_id, &scope_2.channel_id, 1);
        let (redel_bundle, redel_pq_sig) = passkey_2.prove_pool_bundle(
            program_id,
            pk_chan_2,
            1,
            scope_2,
            pool_id,
            pool_root,
            redel_nonce,
            sibs_2,
            proof_2.merkle_dirs,
            [0x34; 32],
        );
        let redel_err = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(redel_bundle.to_bytes()),
                &passkey_2.pq_pk,
                &redel_pq_sig,
                &keys_2,
                None,
                open_slot + 6,
                false,
            ))
            .unwrap_err()
            .to_string();
        assert!(
            redel_err.contains("400") && redel_err.contains("InvalidSpendTicketNonce"),
            "expected 400 InvalidSpendTicketNonce, got: {redel_err}"
        );
    }

    #[test]
    fn http_anon_pool_d20_production_depth_deposit_prove_open_and_replay_reject() {
        let program_id = Address::new_unique();
        let worker_kp = Keypair::new();
        let pool_id = [0x99u8; 32];
        let denomination = 250_000_000u64;
        let depth = 20u8;

        let srv = WorkerHttpServer::start_with_anon_pool(
            "127.0.0.1:0",
            WorkerServerConfig {
                program_id,
                model_id: 1,
                worker_keypair: worker_kp.insecure_clone(),
                weights: tiny_worker_weights(),
                extra_matrices: Vec::new(),
                security: SecurityTier::Everyday80,
                stream_params_override: Some(StreamParams::insecure_test(16)),
                cluster_genesis: [0u8; 32],
                crs_epoch: 0,
                fee_per_prompt: 1_000,
                rpc_url: None,
                defense_cache_capacity: DEFAULT_DEFENSE_CACHE_CAPACITY,
                ed448_signer: None,
            },
            AnonPoolPolicyConfig {
                pool_id,
                depth,
                denomination,
                qsag_vault: [0u8; 32],
                qsag_program_id: None,
                rp_id: TEST_RP_ID.as_bytes().to_vec(),
                origin: TEST_ORIGIN.into(),
                require_uv: true,
                worker_ed448_id: TEST_WORKER_ED448_ID,
                min_epoch: 1,
                spend_gate: TEST_SPEND_GATE,
            },
        )
        .unwrap();
        srv.set_offline_pool_open(true);

        let client = HttpWorkerClient::new(srv.base_url());
        let passkey = TestPasskey::new(0x41);
        let leaf = passkey.id_leaf(&pool_id);

        let dep = client
            .pool_deposit(&PoolDepositRequest {
                pool_id_hex: hex_encode(&pool_id),
                id_leaf_hex: hex_encode(&leaf),
                amount: denomination,
                funding_mode: "direct".into(),
                qsag_spend_ix_b64: None,
                qsag_profile: None,
            })
            .unwrap();
        assert_eq!(dep.depth, 20);
        assert_eq!(dep.leaf_index, 0);

        let proof_resp = client.pool_merkle_proof(&pool_id, 0).unwrap();
        assert_eq!(proof_resp.merkle_sibs_hex.len(), 20);
        let sibs: Vec<[u8; 32]> = proof_resp
            .merkle_sibs_hex
            .iter()
            .map(|h| hex_decode_fixed::<32>(h).unwrap())
            .collect();
        let pool_root = hex_decode_fixed::<32>(&proof_resp.pool_root_hex).unwrap();
        let spend_nonce = hex_decode_fixed::<32>(&proof_resp.spend_ticket_nonce_hex).unwrap();

        let chan_sk = SigningKey::from_bytes(&[0x88; 32]);
        let pk_chan = chan_sk.verifying_key().to_bytes();
        let open_slot = 9_000u64;
        let keys = pool_session(
            program_id,
            pool_id,
            &passkey,
            denomination,
            pk_chan,
            worker_kp.pubkey(),
            open_slot,
        );
        let scope = ChannelDelegationScope {
            channel_id: keys.tab().to_bytes(),
            spend_cap: denomination,
            expiry_epoch: 5,
        };
        let (bundle, pq_sig) = passkey.prove_pool_bundle(
            program_id,
            pk_chan,
            1,
            scope,
            pool_id,
            pool_root,
            spend_nonce,
            sibs,
            proof_resp.merkle_dirs,
            [0x44; 32],
        );
        let raw = bundle.to_bytes();
        let open = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(&raw),
                &passkey.pq_pk,
                &pq_sig,
                &keys,
                None,
                open_slot + 1,
                false,
            ))
            .unwrap();
        assert_eq!(open.tab_hex, hex_encode(keys.tab().as_array()));
        assert_eq!(open.denomination, denomination);

        // Replay must fail closed with 409 NullifierAlreadySpent.
        let err = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(&raw),
                &passkey.pq_pk,
                &pq_sig,
                &keys,
                None,
                open_slot + 2,
                false,
            ))
            .unwrap_err()
            .to_string();
        assert!(err.contains("409") && err.contains("NullifierAlreadySpent"));
    }

    #[test]
    fn http_anon_pool_checkpoint_root_survives_fast_ring_eviction_flood() {
        use dreggference_wire::anon_pool::{CHECKPOINT_INTERVAL, RECENT_ROOTS_CAP};

        let program_id = Address::new_unique();
        let worker_kp = Keypair::new();
        let pool_id = [0x58u8; 32];
        let denomination = 50_000_000u64;
        let depth = 10u8;

        let srv = WorkerHttpServer::start_with_anon_pool(
            "127.0.0.1:0",
            WorkerServerConfig {
                program_id,
                model_id: 1,
                worker_keypair: worker_kp.insecure_clone(),
                weights: tiny_worker_weights(),
                extra_matrices: Vec::new(),
                security: SecurityTier::Everyday80,
                stream_params_override: Some(StreamParams::insecure_test(16)),
                cluster_genesis: [0u8; 32],
                crs_epoch: 0,
                fee_per_prompt: 1_000,
                rpc_url: None,
                defense_cache_capacity: DEFAULT_DEFENSE_CACHE_CAPACITY,
                ed448_signer: None,
            },
            AnonPoolPolicyConfig {
                pool_id,
                depth,
                denomination,
                qsag_vault: [0u8; 32],
                qsag_program_id: None,
                rp_id: TEST_RP_ID.as_bytes().to_vec(),
                origin: TEST_ORIGIN.into(),
                require_uv: true,
                worker_ed448_id: TEST_WORKER_ED448_ID,
                min_epoch: 1,
                spend_gate: TEST_SPEND_GATE,
            },
        )
        .unwrap();
        srv.set_offline_pool_open(true);

        let client = HttpWorkerClient::new(srv.base_url());
        let passkey_ckpt = TestPasskey::new(0x52);
        let ckpt_leaf = passkey_ckpt.id_leaf(&pool_id);

        // Deposit 69 leaves (crossing the first 64-deposit checkpoint plus 5 newer leaves).
        let deposit_leaf = |leaf: [u8; 32]| {
            client
                .pool_deposit(&PoolDepositRequest {
                    pool_id_hex: hex_encode(&pool_id),
                    id_leaf_hex: hex_encode(&leaf),
                    amount: denomination,
                    funding_mode: "direct".into(),
                    qsag_spend_ix_b64: None,
                    qsag_profile: None,
                })
                .unwrap()
        };
        for i in 0..(CHECKPOINT_INTERVAL + 5) {
            let leaf = if i == 5 {
                ckpt_leaf
            } else {
                let mut l = [0u8; 32];
                l[..4].copy_from_slice(&(i + 1).to_le_bytes());
                l[31] = 0x7E;
                l
            };
            let dep = deposit_leaf(leaf);
            assert_eq!(dep.leaf_index, i);
        }

        // Leaf 5 is covered by checkpoint 1 (at 64 deposits): `/v1/pool/merkle-proof` must
        // automatically return `checkpoint_root_covering(5)` with a matching historical opening!
        let proof_5 = client.pool_merkle_proof(&pool_id, 5).unwrap();
        assert!(proof_5.is_checkpoint_root);
        assert!(proof_5.quad_is_checkpoint_root);
        let root_5 = hex_decode_fixed::<32>(&proof_5.pool_root_hex).unwrap();
        let ckpt_5 = hex_decode_fixed::<32>(proof_5.checkpoint_root_hex.as_deref().unwrap()).unwrap();
        let head_69 = hex_decode_fixed::<32>(proof_5.current_root_hex.as_deref().unwrap()).unwrap();
        let quad_root_5 = hex_decode_fixed::<32>(proof_5.quad_pool_root_hex.as_deref().unwrap()).unwrap();
        let quad_ckpt_5 =
            hex_decode_fixed::<32>(proof_5.quad_checkpoint_root_hex.as_deref().unwrap()).unwrap();
        let quad_head_69 =
            hex_decode_fixed::<32>(proof_5.quad_current_root_hex.as_deref().unwrap()).unwrap();
        assert_eq!(root_5, ckpt_5);
        assert_ne!(root_5, head_69);
        assert_eq!(quad_root_5, quad_ckpt_5);
        assert_ne!(quad_root_5, quad_head_69);
        assert_eq!(
            srv.anon_pool_state(&pool_id)
                .unwrap()
                .checkpoint_root_covering(5),
            Some(quad_root_5)
        );
        let sibs_5: Vec<[u8; 32]> = proof_5
            .merkle_sibs_hex
            .iter()
            .map(|h| hex_decode_fixed::<32>(h).unwrap())
            .collect();
        assert!(verify_blake3_delegation_inclusion(
            &ckpt_leaf,
            &sibs_5,
            &proof_5.merkle_dirs,
            &root_5,
        ));

        // Leaf 66 is NOT yet under a checkpoint: `/v1/pool/merkle-proof` falls back to fast-ring head.
        let proof_66 = client.pool_merkle_proof(&pool_id, 66).unwrap();
        assert!(!proof_66.is_checkpoint_root);
        assert!(proof_66.checkpoint_root_hex.is_none());
        let root_66 = hex_decode_fixed::<32>(&proof_66.pool_root_hex).unwrap();
        assert_eq!(root_66, head_69);

        // Attacker floods RECENT_ROOTS_CAP + 8 deposits while the browser is proving:
        // the fast ring completely forgets both `quad_head_69` and `quad_root_5`, but
        // `quad_root_5` (and binary `root_5`) stay valid in their checkpoint rings!
        for j in 0..(RECENT_ROOTS_CAP as u32 + 8) {
            let mut l = [0u8; 32];
            l[..4].copy_from_slice(&(10_000 + j).to_le_bytes());
            l[31] = 0x9D;
            deposit_leaf(l);
        }
        let pool_after_flood = srv.anon_pool_state(&pool_id).unwrap();
        assert!(
            !pool_after_flood.is_known_root(&quad_head_69),
            "fast-ring quad_head_69 must be evicted after > RECENT_ROOTS_CAP flood deposits"
        );
        assert!(
            pool_after_flood.is_known_root(&quad_root_5),
            "DRGPOOL4 checkpoint quad_root_5 must survive fast-ring eviction flood"
        );

        // Prover finishes proving against `root_5` and opens over HTTP -> succeeds!
        let chan_sk = SigningKey::from_bytes(&[0x73; 32]);
        let pk_chan = chan_sk.verifying_key().to_bytes();
        let open_slot = 5_000u64;
        let keys = pool_session(
            program_id,
            pool_id,
            &passkey_ckpt,
            denomination,
            pk_chan,
            worker_kp.pubkey(),
            open_slot,
        );
        let scope = ChannelDelegationScope {
            channel_id: keys.tab().to_bytes(),
            spend_cap: denomination,
            expiry_epoch: 10,
        };
        let spend_nonce = hex_decode_fixed::<32>(&proof_5.spend_ticket_nonce_hex).unwrap();
        let (bundle, pq_sig) = passkey_ckpt.prove_pool_bundle(
            program_id,
            pk_chan,
            1,
            scope,
            pool_id,
            root_5,
            spend_nonce,
            sibs_5,
            proof_5.merkle_dirs,
            [0x74; 32],
        );
        let open = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(bundle.to_bytes()),
                &passkey_ckpt.pq_pk,
                &pq_sig,
                &keys,
                None,
                open_slot + 1,
                false,
            ))
            .unwrap();
        assert_eq!(open.pool_root_hex, hex_encode(&root_5));
    }

    #[test]
    fn http_keepalive_rejects_smuggling_and_truncated_oom_body() {
        use std::net::TcpListener;

        let check_raw = |raw: &'static [u8]| -> std::io::Result<Option<HttpReq>> {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            let t = thread::spawn(move || {
                let mut client = TcpStream::connect(addr).unwrap();
                client.write_all(raw).unwrap();
                client.shutdown(std::net::Shutdown::Write).unwrap();
            });
            let (stream, _) = listener.accept().unwrap();
            let mut reader = BufReader::new(stream);
            let res = read_http_request_keepalive(&mut reader);
            t.join().unwrap();
            res
        };

        // 1. Transfer-Encoding: chunked is rejected fail-closed (no request smuggling).
        let err = check_raw(
            b"POST /info HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
        )
        .unwrap_err();
        assert!(err.to_string().contains("Transfer-Encoding"), "{err}");

        // 2. Conflicting duplicate Content-Length headers are rejected fail-closed.
        let err = check_raw(
            b"POST /info HTTP/1.1\r\nHost: localhost\r\nContent-Length: 5\r\nContent-Length: 10\r\n\r\nhello",
        )
        .unwrap_err();
        assert!(err.to_string().contains("Content-Length"), "{err}");

        // 3. Stalled/truncated 32 MiB Content-Length does NOT OOM-preallocate and fails cleanly on EOF.
        let err = check_raw(
            b"POST /info HTTP/1.1\r\nHost: localhost\r\nContent-Length: 33554432\r\n\r\nshort",
        )
        .unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::UnexpectedEof);
    }

    #[test]
    fn worker_http_server_persistent_ed448_signer_enforces_lock_and_restart_anti_equivocation() {
        use dregg_id::ed448::SIGNATURE_LEN;

        let program_id = Address::new_unique();
        let worker_kp = Keypair::new();
        let ed_sk = Ed448SigningKey::from_seed([0x51; 57]);
        let pq_root = [0x6A; 32];
        let dir = tempfile::tempdir().unwrap();
        let journal_path = dir.path().join("http_worker_ed448.log");

        let mk_cfg = || {
            let ed_cfg = WorkerEd448PersistentConfig {
                signing_key: ed_sk.clone(),
                epoch: 7,
                pq_root,
                journal_path: journal_path.clone(),
                max_entries: 16,
            };
            // Verify Debug formatting redacts the secret seed.
            let dbg = format!("{ed_cfg:?}");
            assert!(dbg.contains("<redacted>"));
            assert!(!dbg.contains(&hex_encode(ed_sk.as_seed())));
            WorkerServerConfig {
                program_id,
                model_id: 1,
                worker_keypair: worker_kp.insecure_clone(),
                weights: tiny_worker_weights(),
                extra_matrices: Vec::new(),
                security: SecurityTier::Everyday80,
                stream_params_override: Some(StreamParams::insecure_test(16)),
                cluster_genesis: [0u8; 32],
                crs_epoch: 0,
                fee_per_prompt: 1_000,
                rpc_url: None,
                defense_cache_capacity: DEFAULT_DEFENSE_CACHE_CAPACITY,
                ed448_signer: Some(ed_cfg),
            }
        };

        let srv1 = WorkerHttpServer::start("127.0.0.1:0", mk_cfg()).unwrap();
        assert_eq!(srv1.ed448_verifying_key(), Some(ed_sk.verifying_key()));
        let info = HttpWorkerClient::new(srv1.base_url()).info().unwrap();
        assert_eq!(
            info.ed448_pubkey_hex.as_deref(),
            Some(hex_encode(ed_sk.verifying_key().as_bytes()).as_str())
        );

        // Concurrent server on the exact same journal MUST be blocked via OS flock (`JournalLocked`).
        #[cfg(unix)]
        {
            let err = match WorkerHttpServer::start("127.0.0.1:0", mk_cfg()) {
                Ok(_) => panic!("concurrent server must fail with JournalLocked"),
                Err(e) => e,
            };
            match err {
                NodeError::Io(io_err) => {
                    let inner = io_err
                        .get_ref()
                        .and_then(|e| e.downcast_ref::<WorkerSignerError>());
                    assert_eq!(inner, Some(&WorkerSignerError::JournalLocked));
                }
                other => panic!("expected NodeError::Io(JournalLocked), got {other:?}"),
            }
        }

        // Sign a commitment through srv1, verify idempotence and anti-equivocation.
        let rc = WorkerStreamReceipt {
            channel: [0xC7; 32],
            worker: ed_sk.verifying_key(),
            model_id: 1,
            matrix_idx: 0,
            m_rows: 1,
            seq: 42,
            issued_slot: 10_000,
            query_root: [0x11; 32],
            ksk_root: [0x22; 32],
            y_root: [0x33; 32],
            b_star_root: [0x44; 32],
            fee: 1_000,
            signature: Ed448Signature([0u8; SIGNATURE_LEN]),
            pq: dreggference_wire::pq_receipt::PqAttestation::UNSIGNED,
        }
        .sign(&ed_sk);
        let sig1 = srv1.sign_ed448_commitment(&rc).unwrap();
        assert_eq!(srv1.sign_ed448_commitment(&rc).unwrap(), sig1);

        let mut equiv = rc;
        equiv.issued_slot += 1;
        let equiv = equiv.sign(&ed_sk);
        assert_eq!(
            srv1.sign_ed448_commitment(&equiv),
            Err(WorkerSignerError::EquivocationRefused {
                channel: rc.channel,
                seq: rc.seq,
            })
        );

        // Restart server on the same journal: idempotent retry returns cached sig, equivocation stays blocked!
        drop(srv1);
        let srv2 = WorkerHttpServer::start("127.0.0.1:0", mk_cfg()).unwrap();
        assert_eq!(srv2.sign_ed448_commitment(&rc).unwrap(), sig1);
        assert_eq!(
            srv2.sign_ed448_commitment(&equiv),
            Err(WorkerSignerError::EquivocationRefused {
                channel: rc.channel,
                seq: rc.seq,
            })
        );
    }

    #[test]
    fn expired_slot_refresh_is_single_flight_and_failure_is_short_lived() {
        use std::sync::mpsc;
        let cache = Arc::new(ChainSlotCache::default());
        *cache.value.lock().unwrap() = Some((Instant::now() - CHAIN_SLOT_CACHE_TTL, Some(7)));
        let (started, wait_started) = mpsc::channel();
        let (release, wait_release) = mpsc::channel();
        let owner = Arc::clone(&cache);
        let refresh = thread::spawn(move || owner.get(|| {
            started.send(()).unwrap();
            wait_release.recv().unwrap();
            None
        }));
        wait_started.recv().unwrap();
        let (done, wait_done) = mpsc::channel();
        let callers: Vec<_> = (0..16).map(|_| {
            let cache = Arc::clone(&cache);
            let done = done.clone();
            thread::spawn(move || done.send(cache.get(|| panic!("duplicate refresh"))).unwrap())
        }).collect();
        for _ in 0..16 {
            assert_eq!(wait_done.recv_timeout(Duration::from_secs(2)).unwrap(), None);
        }
        release.send(()).unwrap();
        assert_eq!(refresh.join().unwrap(), None);
        for caller in callers { caller.join().unwrap(); }
        assert_eq!(cache.get(|| panic!("negative cache lost")), None);
        *cache.value.lock().unwrap() = Some((Instant::now() - Duration::from_secs(1), None));
        assert_eq!(cache.get(|| Some(42)), Some(42));
        assert_eq!(cache.get(|| panic!("positive cache lost")), Some(42));
    }

    #[test]
    fn defense_expiry_reads_finalized_independently_of_receipt_time() {
        use dreggference_sdk::config_pda;
        use dreggference_wire::protocol::ProtocolConfig;

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let rpc = RpcChainClient::new(format!("http://{}", listener.local_addr().unwrap())).unwrap();
        let program = Address::new_unique();
        let (address, bump) = config_pda(&program);
        let server = thread::spawn(move || {
            for (commitment, slot, window) in [
                ("finalized", 89_960, 14_400), ("confirmed", 90_001, 14_400),
                ("finalized", 150_000, 14_400), ("confirmed", 90_002, 14_400),
                ("finalized", 90_000, 24_400), ("confirmed", 90_002, 24_400),
                ("finalized", 90_000, 14_400), ("confirmed", 90_002, 24_400),
                ("finalized", 90_000, 1_500), ("confirmed", 90_002, 1_500),
                ("finalized", 90_000, 0),
            ] {
                let (mut stream, _) = listener.accept().unwrap();
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let request = read_http_request_keepalive(&mut reader).unwrap().unwrap();
                let body: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
                assert_eq!(body["method"], "getAccountInfo");
                assert_eq!(body["params"][0], address.to_string());
                assert_eq!(body["params"][1]["commitment"], commitment);
                let config = ProtocolConfig {
                    authority: [1; 32], dregg_mint: [2; 32], builder_treasury: [3; 32],
                    col_dispute_program_id: [4; 32], treasury_bps: 100, slash_bps: 500,
                    unbond_slots: 100_000, challenge_window_slots: if window == 0 { 14_400 } else { window },
                    max_bond_cap: 100_000_000, min_operator_bond: 1_000_000,
                    dregg_decimals: 8, bump,
                };
                let mut bytes = vec![0; ProtocolConfig::LEN];
                config.pack(&mut bytes).unwrap();
                let owner = if window == 0 { Address::new_unique() } else { program };
                let reply = serde_json::json!({
                    "jsonrpc":"2.0","id":1,"result":{"context":{"slot":slot},"value":{
                        "owner":owner.to_string(),"lamports":1,"executable":false,
                        "data":[BASE64.encode(bytes),"base64"]
                    }}
                }).to_string();
                write!(stream, "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{reply}", reply.len()).unwrap();
            }
        });
        let clock = DefenseClock::default();
        assert_eq!(clock.observe(Some(&rpc), &program), 89_960);
        assert_eq!(clock.observe(Some(&rpc), &program), 0);
        // Fresh starts against an inconsistent slot, a longer window, an
        // in-flight update, a shorter window and a wrong account owner.
        for expected in [0, 80_000, 0, 90_000, 0] {
            assert_eq!(DefenseClock::default().observe(Some(&rpc), &program), expected);
        }
        server.join().unwrap();
    }

    #[test]
    fn receipt_slots_follow_the_worker_clock_and_reject_client_future_dating() {
        assert_eq!(receipt_slot_at(50_000, 49_990).unwrap(), 50_000);
        assert_eq!(receipt_slot_at(50_000, 50_010).unwrap(), 50_010);
        assert!(receipt_slot_at(50_000, 49_989).is_err());
        assert!(receipt_slot_at(50_000, 150_000).is_err());
    }

    #[test]
    fn defense_ring_retains_4096_and_evicts_only_the_oldest_on_overflow() {
        let mut cache = DefenseCache::new(DEFAULT_DEFENSE_CACHE_CAPACITY);
        for seq in 0..=DEFAULT_DEFENSE_CACHE_CAPACITY as u64 {
            cache.insert(([7; 32], seq), Vec::new()).unwrap();
        }
        assert_eq!(cache.entries.len(), DEFAULT_DEFENSE_CACHE_CAPACITY);
        assert!(cache.get(&([7; 32], 0)).is_none());
        assert!(cache.get(&([7; 32], 1)).is_some());
        assert!(cache.get(&([7; 32], DEFAULT_DEFENSE_CACHE_CAPACITY as u64)).is_some());
    }

    #[test]
    fn unjournaled_cache_refuses_new_work_instead_of_losing_a_defense() {
        let mut cache = DefenseCache::new(1);
        cache.insert_retaining(([7; 32], 1), Vec::new()).unwrap();
        assert!(cache.insert_retaining(([7; 32], 2), Vec::new()).is_err());
        assert!(cache.get(&([7; 32], 1)).is_some());
        assert!(cache.get(&([7; 32], 2)).is_none());
        cache.insert_retaining(([7; 32], 1), Vec::new()).unwrap();
        assert_eq!(cache.entries.len(), 1);
    }

    #[test]
    fn defense_cache_evicts_by_resident_bytes_not_only_entry_count() {
        let defense = |v| StreamWorkerDefense {
            m_rows: 1,
            dim_k: 1,
            dim_n: 1,
            query_b: vec![1],
            ksk_rows: vec![vec![2]],
            y_row_major: vec![v],
            y_tree: build_y58_tree(&[v]).unwrap(),
        };
        let one_bytes = DefenseCache::defenses_bytes(&[defense(1)]).unwrap();
        let mut cache = DefenseCache::new(DEFAULT_DEFENSE_CACHE_CAPACITY);
        cache.max_bytes = one_bytes;
        cache.insert(([7; 32], 1), vec![defense(1)]).unwrap();
        cache.insert(([7; 32], 2), vec![defense(2)]).unwrap();
        assert_eq!(cache.entries.len(), 1);
        assert!(cache.get(&([7; 32], 1)).is_none());
        assert!(cache.get(&([7; 32], 2)).is_some());
        assert!(cache.bytes <= one_bytes);
    }

    fn economics_test_server(model_id: u64) -> (WorkerHttpServer, Keypair) {
        let worker_kp = Keypair::new();
        let srv = WorkerHttpServer::start(
            "127.0.0.1:0",
            WorkerServerConfig {
                program_id: Address::new_unique(),
                model_id,
                worker_keypair: worker_kp.insecure_clone(),
                weights: tiny_worker_weights(),
                extra_matrices: Vec::new(),
                security: SecurityTier::Everyday80,
                stream_params_override: Some(StreamParams::insecure_test(16)),
                cluster_genesis: [0u8; 32],
                crs_epoch: 0,
                fee_per_prompt: 1_000,
                rpc_url: None,
                defense_cache_capacity: DEFAULT_DEFENSE_CACHE_CAPACITY,
                ed448_signer: None,
            },
        )
        .unwrap();
        (srv, worker_kp)
    }

    /// `DRGTAB01` bytes of an open lamport escrow paying `worker` for `model_id` at `unit_price`.
    fn open_escrow_bytes(worker: &Address, tab: &Address, model_id: u64, unit_price: u64) -> Vec<u8> {
        let (allowance_id, payer_pq_root, worker_ed448_id) = ([0x11; 32], [0x22; 32], [0x33; 32]);
        let chain_id = dreggference_sdk::pq_tab::pq_tab_chain_id(
            tab,
            &allowance_id,
            &payer_pq_root,
            worker,
            &worker_ed448_id,
        );
        let escrow = TabEscrow {
            payer: [0x44; 32],
            nonce: [0x55; 32],
            worker: worker.to_bytes(),
            worker_ed448_id,
            payer_pq_root,
            allowance_id,
            chain_id,
            pay_root: [0x66; 32],
            last_preimage: [0x66; 32],
            settled_tick: 0,
            max_ticks: 1_024,
            unit_price,
            expiry_slot: 1_000_000,
            claim_grace_slots: 150,
            expiry_initiated_slot: 0,
            payment_mint: dreggference_wire::protocol::NATIVE_SOL_MINT,
            model_id,
            status: 0,
            bump: 255,
            payment_decimals: 9,
            vault_bump: 0,
            payword_id: tab.to_bytes(),
        };
        let mut out = vec![0u8; TabEscrow::LEN];
        escrow.pack(&mut out).unwrap();
        out
    }

    #[test]
    fn tab_admission_refuses_unit_price_below_the_operator_floor() {
        let (srv, worker_kp) = economics_test_server(7);
        let worker = worker_kp.pubkey();
        srv.set_min_unit_price(2);
        let program = srv.state.program_id;
        let (dust_tab, dust) = canonical_escrow(&program, &worker, [0x44; 32], 7, 1);
        let err = srv.register_tab_escrow(dust_tab, &dust).unwrap_err().to_string();
        assert!(err.contains("below this worker's floor"), "{err}");
        assert!(srv.tab_backlog().is_empty(), "a refused escrow is not registered");

        let (priced_tab, priced) = canonical_escrow(&program, &worker, [0x44; 32], 7, 2);
        srv.register_tab_escrow(priced_tab, &priced).unwrap();
        let backlog = srv.tab_backlog();
        assert_eq!(backlog.len(), 1);
        assert_eq!((backlog[0].unit_price, backlog[0].unclaimed_payout), (2, 0));
        assert_eq!(backlog[0].last_claim_slot, Some(1_000_000 + 150 + TAB_EXPIRY_FINALIZE_SLOTS));
    }

    /// [`open_escrow_bytes`] of `payer` under a fresh nonce, at that payer and nonce's canonical
    /// escrow address under `program` (returned with them), as `OPEN_PQ_TAB` would leave it.
    fn canonical_escrow(
        program: &Address,
        worker: &Address,
        payer: [u8; 32],
        model_id: u64,
        unit_price: u64,
    ) -> (Address, Vec<u8>) {
        let nonce = Address::new_unique().to_bytes();
        let (tab, bump) = pq_tab_pda(program, &Address::new_from_array(payer), &nonce);
        let data = repack_escrow(&open_escrow_bytes(worker, &tab, model_id, unit_price), |e| {
            e.payer = payer;
            e.nonce = nonce;
            e.bump = bump;
        });
        (tab, data)
    }

    fn repack_escrow(data: &[u8], edit: impl FnOnce(&mut TabEscrow)) -> Vec<u8> {
        let mut escrow = TabEscrow::unpack(data).unwrap();
        edit(&mut escrow);
        let mut out = vec![0u8; TabEscrow::LEN];
        escrow.pack(&mut out).unwrap();
        out
    }

    /// Fable #1: escrow-shaped bytes count only in an account the escrow program owns, at the
    /// canonical `[SEED_PQ_TAB, payer, nonce]` address. A 416-byte `DRGTAB01` blob under a foreign
    /// owner (free inference) or at another address (squatting a real escrow's `payword_id`) is
    /// refused before any verifier is registered.
    #[test]
    fn forged_escrow_under_foreign_owner_or_address_is_refused_at_registration() {
        let (program, worker, payer) = (Address::new_unique(), Address::new_unique(), Address::new_unique());
        let nonce = [0x55; 32];
        let (pda, bump) = pq_tab_pda(&program, &payer, &nonce);
        let data = repack_escrow(&open_escrow_bytes(&worker, &pda, 7, 5_000), |e| {
            e.payer = payer.to_bytes();
            e.nonce = nonce;
            e.bump = bump;
        });
        let info = |owner: Address, lamports: u64| AccountInfoSummary {
            owner,
            lamports,
            executable: false,
            data: data.clone(),
        };
        check_escrow_account(&program, &pda, &info(program, 1_000_000)).unwrap();

        let foreign = check_escrow_account(&program, &pda, &info(Address::new_unique(), 1_000_000));
        assert!(foreign.unwrap_err().contains("not the escrow program"));
        let squat = check_escrow_account(&program, &Address::new_unique(), &info(program, 1_000_000));
        assert!(squat.unwrap_err().contains("canonical escrow address"));
        let wrong_bump = AccountInfoSummary {
            data: repack_escrow(&data, |e| e.bump = bump.wrapping_sub(1)),
            ..info(program, 1_000_000)
        };
        assert!(check_escrow_account(&program, &pda, &wrong_bump).is_err());
        assert!(check_escrow_account(&program, &pda, &info(program, 0)).is_err());
    }

    /// Fable #6: an escrow the chain has carried inside the serving cutoff, or one already
    /// expiring, is neither registered nor served: its answers could not be claimed before the
    /// payer refunds the deposit.
    #[test]
    fn escrow_past_the_serving_cutoff_or_expiring_is_refused() {
        let (srv, worker_kp) = economics_test_server(7);
        let worker = worker_kp.pubkey();
        let last = 1_000_000 + 150 + TAB_EXPIRY_FINALIZE_SLOTS;
        let cutoff = last - TAB_SERVE_MARGIN_SLOTS;
        let (tab, data) = canonical_escrow(&srv.state.program_id, &worker, [0x44; 32], 7, 5_000);
        let late = srv.state.register_tab_escrow_at(tab, &data, Some(cutoff)).unwrap_err();
        assert!(late.contains("serving cutoff"), "{late}");
        let expiring = repack_escrow(&data, |e| {
            e.status = TabEscrowStatus::Expiring as u8;
            e.expiry_initiated_slot = 1_000_200;
        });
        let err = srv.state.register_tab_escrow_at(tab, &expiring, Some(1_000)).unwrap_err();
        assert!(err.contains("expiring"), "{err}");
        assert!(srv.tab_backlog().is_empty());

        srv.state.register_tab_escrow_at(tab, &data, Some(cutoff - 1)).unwrap();
        let map = srv.state.tab_verifiers.lock().unwrap();
        let (_, acct) = map.iter().next().unwrap();
        acct.check_serving(Some(cutoff - 1)).unwrap();
        acct.check_serving(None).unwrap();
        assert_eq!(acct.check_serving(Some(cutoff)).unwrap_err().0, "410 Gone");
        assert_eq!(acct.check_serving(Some(last + 1)).unwrap_err().0, "410 Gone");
    }

    /// Fable #5: one query cannot park `last_seq` near `u64::MAX`, and once the escrow's payer has
    /// bound an Ed448 query key, a query without an authorization under that key is refused
    /// before it is charged. Only the payer can bind, and a binding cannot be swapped.
    #[test]
    fn seq_jumps_are_bounded_and_a_payer_bound_query_key_is_mandatory() {
        use ed25519_dalek::Signer as _;
        let (srv, worker_kp) = economics_test_server(7);
        let payer = SigningKey::from_bytes(&[0x61; 32]);
        let (tab, data) = canonical_escrow(
            &srv.state.program_id,
            &worker_kp.pubkey(),
            payer.verifying_key().to_bytes(),
            7,
            5_000,
        );
        srv.register_tab_escrow(tab, &data).unwrap();
        let t = tab.to_bytes();
        let fee = 1_000;
        let status = |r: Result<Option<TabCharge<'_>>, (&'static str, String)>| r.err().unwrap().0;

        let key = Ed448SigningKey::from_seed([0x92; 57]).verifying_key().0;
        let other = Ed448SigningKey::from_seed([0x93; 57]).verifying_key().0;
        let bind_sig = |k: &[u8; ED448_PUBLIC_KEY_LEN], sk: &SigningKey| {
            sk.sign(&qauth_key_bind_message(&t, k)).to_bytes()
        };
        let forged = bind_sig(&key, &SigningKey::from_bytes(&[0x62; 32]));
        assert_eq!(srv.state.bind_qauth_key(&t, &key, &forged).unwrap_err().0, "401 Unauthorized");
        assert_eq!(status(srv.state.charge_tab(&t, 1, fee, None)), "401 Unauthorized");
        srv.state.bind_qauth_key(&t, &key, &bind_sig(&key, &payer)).unwrap();
        srv.state.bind_qauth_key(&t, &key, &bind_sig(&key, &payer)).unwrap();

        assert_eq!(
            status(srv.state.charge_tab(&t, MAX_SEQ_ADVANCE + 1, fee, Some(&key))),
            "409 Conflict"
        );
        assert_eq!(status(srv.state.charge_tab(&t, u64::MAX - 1, fee, Some(&key))), "409 Conflict");
        drop(srv.state.charge_tab(&t, MAX_SEQ_ADVANCE, fee, Some(&key)).unwrap());
        srv.state.charge_tab(&t, 1, fee, Some(&key)).unwrap().unwrap().keep();
        assert_eq!(
            srv.state.bind_qauth_key(&t, &other, &bind_sig(&other, &payer)).unwrap_err().0,
            "409 Conflict"
        );
        assert_eq!(status(srv.state.charge_tab(&t, 2, fee, None)), "401 Unauthorized");
        assert_eq!(status(srv.state.charge_tab(&t, 2, fee, Some(&other))), "401 Unauthorized");
        srv.state.charge_tab(&t, 2, fee, Some(&key)).unwrap().unwrap();
    }

    /// Fable #4 (persistence): a crash loses neither an escrow's registration nor its bill. The
    /// restarted worker serves the escrow without a chain read, refuses the answered `seq` again,
    /// and keeps the fee already billed; a refunded charge leaves no trace in the bill.
    /// Program of [`journaled_test_server`].
    const JOURNALED_PROGRAM: [u8; 32] = [0x0D; 32];

    /// A worker for model `7` at `1_000` per prompt, no RPC, whose persistent journals (`.tabs`,
    /// `.channels`, `.defenses`) live in `dir`: starting it again on `dir` is a restart.
    fn journaled_test_server(dir: &std::path::Path, worker_kp: &Keypair) -> WorkerHttpServer {
        (0..200)
            .find_map(|_| {
                WorkerHttpServer::start(
                    "127.0.0.1:0",
                    WorkerServerConfig {
                        program_id: Address::new_from_array(JOURNALED_PROGRAM),
                        model_id: 7,
                        worker_keypair: worker_kp.insecure_clone(),
                        weights: tiny_worker_weights(),
                        extra_matrices: Vec::new(),
                        security: SecurityTier::Everyday80,
                        stream_params_override: Some(StreamParams::insecure_test(16)),
                        cluster_genesis: [0u8; 32],
                        crs_epoch: 0,
                        fee_per_prompt: 1_000,
                        rpc_url: None,
                        defense_cache_capacity: DEFAULT_DEFENSE_CACHE_CAPACITY,
                        ed448_signer: Some(WorkerEd448PersistentConfig {
                            signing_key: Ed448SigningKey::from_seed([0x5A; 57]),
                            epoch: 1,
                            pq_root: [0xAB; 32],
                            journal_path: dir.join("worker.log"),
                            max_entries: 64,
                        }),
                    },
                )
                .map_err(|_| std::thread::sleep(Duration::from_millis(50)))
                .ok()
            })
            .expect("worker starts on its journals")
    }

    #[test]
    fn offline_receipt_time_cannot_age_out_worker_evidence() {
        let dir = tempfile::tempdir().unwrap();
        let worker = Keypair::new();
        let make = |value| {
            let y = vec![value; 256];
            StreamWorkerDefense {
                m_rows: 1,
                dim_k: 128,
                dim_n: 256,
                query_b: vec![1; 128],
                ksk_rows: vec![vec![2; 16]],
                y_tree: build_y58_tree(&y).unwrap(),
                y_row_major: y,
            }
        };
        let tab = [7; 32];
        let expected = make(3).open_y_args(0, 139).unwrap();
        {
            let worker = journaled_test_server(dir.path(), &worker);
            worker.state.cache_defenses(tab, 1, 10, vec![make(3)]).unwrap();
            worker.state.cache_defenses(tab, 2, 90_000, vec![make(5)]).unwrap();
        }
        let restarted = journaled_test_server(dir.path(), &worker);
        let old = restarted.packed_defenses(&tab, 1).unwrap();
        assert_eq!(old[0].open_y_args(0, 139).unwrap(), expected);
        assert!(restarted.packed_defenses(&tab, 2).is_some());
    }

    #[test]
    fn tab_resumed_from_partial_settlement_replays_absolute_ticks_and_only_bills_the_tail() {
        use dreggference_wire::tab_voucher::StackTabPayer;

        let dir = tempfile::tempdir().unwrap();
        let worker = Keypair::new();
        let key = SigningKey::from_bytes(&[0x44; 32]);
        let start = || journaled_test_server(dir.path(), &worker);
        let (tab, data) = canonical_escrow(
            &Address::new_from_array(JOURNALED_PROGRAM),
            &worker.pubkey(),
            key.verifying_key().to_bytes(),
            7,
            1_000,
        );
        let escrow = TabEscrow::unpack(&data).unwrap();
        let id = escrow.payword_id;
        let allowance = escrow.allowance_id;
        let (mut payer, root) = StackTabPayer::new(id, allowance, escrow.chain_id, 4, [7; 32]).unwrap();
        let checkpoint = payer.issue_tick(2).unwrap();
        let data = repack_escrow(&data, |e| {
            e.max_ticks = 4;
            e.pay_root = root;
            e.settled_tick = checkpoint.tick;
            e.last_preimage = checkpoint.preimage;
        });
        let third = payer.next_tick().unwrap();
        {
            let srv = start();
            srv.register_tab_escrow(tab, &data).unwrap();
            assert_eq!(srv.tab_verifier_stats(&id, &allowance), Some((2, 2_000)));
            assert!(srv.state.verify_tab_tick_wire(&checkpoint.to_wire_bytes()).is_err());
            let paid = srv.state.verify_tab_tick_wire(&third.to_wire_bytes()).unwrap();
            assert_eq!((paid.delta_ticks, paid.highest_tick, paid.accrued_payout), (1, 3, 3_000));
        }
        let srv = start();
        let voucher = srv.tab_verifier_voucher(&id, &allowance).unwrap();
        assert_eq!((voucher.tick, voucher.preimage), (3, third.preimage));
        let backlog = &srv.tab_backlog()[0];
        assert_eq!((backlog.claimed_tick, backlog.unclaimed_payout), (2, 1_000));
        let bind = |tick| SessionBind::with_tick(tick, "tail", &[9; 32], 0, &key);
        assert!(srv.state.admit_session("tail", &[9; 32], &bind(third)).is_err());
        assert_eq!(srv.total_tab_ticks_verified(), 1);
        let fourth = payer.next_tick().unwrap();
        srv.state.admit_session("tail", &[9; 32], &bind(fourth)).unwrap();
        assert_eq!(srv.total_tab_ticks_verified(), 2);
        drop(srv);
        let srv = start();
        assert_eq!(srv.tab_verifier_stats(&id, &allowance), Some((4, 4_000)));
        let mut map = srv.state.tab_verifiers.lock().unwrap();
        let acct = map.get_mut(&(id, allowance)).unwrap();
        assert_eq!(acct.verifier.accrued_payout(), Ok(2_000));
        acct.claimed_tick = 4;
        assert_eq!(acct.billable(2_000), Ok(2_000));
        assert_eq!(acct.billable(2_001).unwrap_err().0, "402 Payment Required");
    }

    #[test]
    fn compacted_voucher_restarts_across_multiple_claim_steps() {
        use dreggference_wire::tab_escrow::MAX_CLAIM_STEP_TICKS as STEP;
        use dreggference_wire::tab_voucher::StackTabPayer;

        let dir = tempfile::tempdir().unwrap();
        let worker = Keypair::new();
        let start = || journaled_test_server(dir.path(), &worker);
        let (tab, data) = canonical_escrow(
            &Address::new_from_array(JOURNALED_PROGRAM),
            &worker.pubkey(),
            SigningKey::from_bytes(&[0x44; 32]).verifying_key().to_bytes(),
            7,
            1_000,
        );
        let escrow = TabEscrow::unpack(&data).unwrap();
        let id = escrow.payword_id;
        let allowance = escrow.allowance_id;
        let (mut payer, root) = StackTabPayer::new(id, allowance, escrow.chain_id, STEP + 4, [7; 32]).unwrap();
        let checkpoint = payer.issue_tick(2).unwrap();
        let data = repack_escrow(&data, |e| {
            e.max_ticks = STEP + 4;
            e.pay_root = root;
            e.settled_tick = checkpoint.tick;
            e.last_preimage = checkpoint.preimage;
        });
        let first = payer.issue_tick(STEP + 2).unwrap();
        let last = payer.next_tick().unwrap();
        {
            let srv = start();
            srv.register_tab_escrow(tab, &data).unwrap();
            assert!(srv.state.verify_tab_tick_wire(&last.to_wire_bytes()).is_err());
            srv.state.verify_tab_tick_wire(&first.to_wire_bytes()).unwrap();
            srv.state.verify_tab_tick_wire(&last.to_wire_bytes()).unwrap();
        }
        let srv = start();
        let voucher = srv.tab_verifier_voucher(&id, &allowance).unwrap();
        assert_eq!((voucher.tick, voucher.preimage), (last.tick, last.preimage));
        assert_eq!(srv.total_tab_ticks_verified(), u64::from(STEP + 1));
        assert_eq!(srv.tab_backlog()[0].unclaimed_payout, u64::from(STEP + 1) * 1_000);
        // Checkpoint one landed before the worker disappeared. No active
        // client or retained transaction response is needed to learn that.
        let mut report = TabSweepReport::default();
        srv.state.reconcile_tab_claims(|_| Err("offline".into()), &mut report);
        assert_eq!(report.errors.len(), 1);
        assert_eq!(srv.tab_backlog()[0].claimed_tick, 2);
        assert!(srv.tab_backlog()[0].reconciliation_pending);
        let snapshot = |bytes| Some(AccountInfoSummary {
            owner: srv.state.program_id,
            executable: false,
            lamports: 1,
            data: bytes,
        });
        let paid = repack_escrow(&data, |e| {
            e.settled_tick = first.tick;
            e.last_preimage = first.preimage;
        });
        let unrelated = repack_escrow(&paid, |e| e.allowance_id = [0xcc; 32]);
        srv.state.reconcile_tab_claims(|_| Ok(vec![snapshot(unrelated.clone())]), &mut report);
        assert_eq!(report.errors.len(), 2);
        assert_eq!(srv.tab_backlog()[0].claimed_tick, 2);
        srv.state.reconcile_tab_claims(|tabs| {
            assert_eq!(tabs, &[tab]);
            Ok(vec![snapshot(paid.clone())])
        }, &mut report);
        assert_eq!(report.errors.len(), 2);
        let backlog = srv.tab_backlog().pop().unwrap();
        assert_eq!((backlog.claimed_tick, backlog.unclaimed_payout), (first.tick, 1_000));
        assert!(!backlog.reconciliation_pending);
        let policy = TabSweepPolicy { min_claim_payout: 2_000, expiry_margin_slots: 10 };
        assert_eq!(sweep_due(&backlog, Some(1), &policy), SweepDecision::Defer);
        assert_eq!(sweep_due(&backlog, backlog.last_claim_slot, &policy), SweepDecision::Claim);
        srv.state.reconcile_tab_claims(|_| panic!("already reconciled"), &mut report);
        // Collection and billing use distinct baselines.
        assert_eq!(srv.tab_verifier_voucher(&id, &allowance).unwrap().tick, last.tick);
        assert_eq!(srv.state.tab_verifiers.lock().unwrap()[&(id, allowance)].verifier.base_tick(), 2);
        let tail = payer.next_tick().unwrap();
        assert_eq!(srv.state.verify_tab_tick_wire(&tail.to_wire_bytes()).unwrap().delta_ticks, 1);
    }

    #[test]
    fn registration_and_receipt_failures_do_not_publish_unjournaled_state() {
        use ed25519_dalek::Signer as _;
        let dir = tempfile::tempdir().unwrap();
        let worker = Keypair::new();
        let start = || journaled_test_server(dir.path(), &worker);
        let payer = SigningKey::from_bytes(&[0x44; 32]);
        let (tab, data) = canonical_escrow(
            &Address::new_from_array(JOURNALED_PROGRAM), &worker.pubkey(),
            payer.verifying_key().to_bytes(), 7, 5_000,
        );
        let t = tab.to_bytes();
        let key = Ed448SigningKey::from_seed([0x77; 57]).verifying_key().0;
        let signature = payer.sign(&qauth_key_bind_message(&t, &key)).to_bytes();
        {
            let srv = start();
            srv.state.fail_next_tab_record.store(true, Ordering::SeqCst);
            assert!(srv.register_tab_escrow(tab, &data).is_err());
            assert!(!srv.state.tab_registered(&t));
        }
        {
            let srv = start();
            assert!(!srv.state.tab_registered(&t));
            // Re-admit the same confirmed account after restart. No new open.
            srv.register_tab_escrow(tab, &data).unwrap();
            srv.state.bind_qauth_key(&t, &key, &signature).unwrap();
            let attempt = || {
                let charge = srv.state.charge_tab(&t, 1, 1_000, Some(&key)).unwrap();
                let defense = StreamWorkerDefense {
                    m_rows: 1, dim_k: 128, dim_n: 256, query_b: vec![1; 128],
                    ksk_rows: vec![vec![2; 16]], y_row_major: vec![3; 256],
                    y_tree: build_y58_tree(&[3; 256]).unwrap(),
                };
                let receipt = dreggference_wire::receipt::StreamReceipt {
                    tab: t, worker: worker.pubkey().to_bytes(), model_id: 7, matrix_idx: 0,
                    seq: 1, issued_slot: 1_000, fee: 1_000, m_rows: 1,
                    query_root: [5; 32], ksk_root: [6; 32], y_root: defense.y_tree.root(),
                    b_star_root: [8; 32],
                };
                srv.state.sign_retained_answer(receipt, defense, charge)
            };
            srv.state.packed_defense_cache.lock().unwrap().max_bytes = 0;
            assert!(attempt().err().unwrap().contains("byte budget"));
            srv.state.packed_defense_cache.lock().unwrap().max_bytes = MAX_DEFENSE_BYTES;
            srv.state.fail_next_tab_record.store(true, Ordering::SeqCst);
            assert!(attempt().err().unwrap().contains("injected"));
            assert!(attempt().unwrap().verify_worker_sig());
        }
        let srv = start();
        let map = srv.state.tab_verifiers.lock().unwrap();
        let (_, acct) = find_tab_by_address(&map, &t).unwrap();
        assert_eq!((acct.last_seq, acct.answered_fee, acct.in_flight), (1, 1_000, 0));
    }

    #[test]
    fn restarted_worker_restores_escrow_bill_from_its_tab_journal() {
        let dir = tempfile::tempdir().unwrap();
        let worker_kp = Keypair::new();
        let start = || journaled_test_server(dir.path(), &worker_kp);
        // The escrow's payer is the Ed25519 key that signs its query-key binding.
        let payer_key = SigningKey::from_bytes(&[0x44; 32]);
        let (tab, data) = canonical_escrow(
            &Address::new_from_array(JOURNALED_PROGRAM),
            &worker_kp.pubkey(),
            payer_key.verifying_key().to_bytes(),
            7,
            5_000,
        );
        let t = tab.to_bytes();
        let fee = 1_000;
        use ed25519_dalek::Signer as _;
        let query_key = Ed448SigningKey::from_seed([0x77; 57]);
        let query_pk = query_key.verifying_key().0;
        let payer_sig = payer_key.sign(&qauth_key_bind_message(&t, &query_pk)).to_bytes();
        {
            let srv = start();
            srv.register_tab_escrow(tab, &data).unwrap();
            srv.state.bind_qauth_key(&t, &query_pk, &payer_sig).unwrap();
            let mut refunded = srv.state.charge_tab(&t, 9, fee, Some(&query_pk)).unwrap().unwrap();
            refunded.persist().unwrap();
            drop(refunded);
            let mut kept = srv.state.charge_tab(&t, 5, fee, Some(&query_pk)).unwrap().unwrap();
            kept.persist().unwrap();
            kept.keep();
        }
        let srv = start();
        let map = srv.state.tab_verifiers.lock().unwrap();
        let (_, acct) = map.iter().next().expect("escrow re-registered from the journal");
        assert_eq!((acct.address, acct.last_seq, acct.answered_fee), (tab, 5, fee));
        assert_eq!(acct.qauth_key, Some(query_pk), "the payer-bound query key must survive replay");
        drop(map);
        let missing = srv.state.charge_tab(&t, 6, fee, None).err().unwrap();
        assert_eq!(missing.0, "401 Unauthorized");
        let replay = srv.state.charge_tab(&t, 5, fee, Some(&query_pk)).err().unwrap();
        assert_eq!(replay.0, "409 Conflict");
    }

    #[test]
    fn tab_claim_endpoint_is_operator_only() {
        let (srv, worker_kp) = economics_test_server(7);
        let (tab, data) = canonical_escrow(&srv.state.program_id, &worker_kp.pubkey(), [0x44; 32], 7, 5_000);
        srv.register_tab_escrow(tab, &data).unwrap();
        let client = HttpWorkerClient::new(srv.base_url());
        let claim = |token: Option<&str>| {
            client
                .claim_tab(&TabClaimRequest {
                    tab_hex: hex_encode(tab.as_array()),
                    admin_token: token.map(str::to_owned),
                })
                .unwrap_err()
                .to_string()
        };
        // No operator token configured: every on-demand claim is refused before any chain work.
        let e = claim(None);
        assert!(e.contains("403") && e.contains("disabled"), "{e}");
        assert!(srv.set_admin_token(Some("too-short")).is_err());
        let token = "operator-token-0123456789abcdef-xyz";
        srv.set_admin_token(Some(token)).unwrap();
        let e = claim(None);
        assert!(e.contains("403") && e.contains("missing admin_token"), "{e}");
        let e = claim(Some("operator-token-0123456789abcdef-XYZ"));
        assert!(e.contains("403") && e.contains("mismatch"), "{e}");
        // The operator's token passes authorization and reaches the chain step.
        let e = claim(Some(token));
        assert!(e.contains("400") && e.contains("no Solana RPC"), "{e}");
    }

    #[test]
    fn claim_sweeper_defers_dust_and_claims_threshold_or_near_expiry() {
        let policy = TabSweepPolicy { min_claim_payout: 250_000, expiry_margin_slots: 1_500 };
        let backlog = |unclaimed_payout: u64, last_claim_slot: Option<u64>| TabBacklog {
            tab_hex: String::new(),
            address: String::new(),
            claimed_tick: 0,
            reconciliation_pending: false,
            highest_tick: 0,
            unit_price: 1,
            unclaimed_payout,
            last_claim_slot,
        };
        assert_eq!(sweep_due(&backlog(0, Some(10)), Some(10), &policy), SweepDecision::Nothing);
        // Dust far from expiry waits: one claim checkpoint costs a 5,000-lamport signature.
        assert_eq!(sweep_due(&backlog(4_999, Some(100_000)), Some(10), &policy), SweepDecision::Defer);
        assert_eq!(sweep_due(&backlog(4_999, None), Some(10), &policy), SweepDecision::Defer);
        assert_eq!(sweep_due(&backlog(4_999, Some(100_000)), None, &policy), SweepDecision::Defer);
        assert_eq!(sweep_due(&backlog(250_000, None), None, &policy), SweepDecision::Claim);
        // Within the margin of the last claim slot, any backlog is claimed before a refund.
        assert_eq!(sweep_due(&backlog(1, Some(11_500)), Some(10_000), &policy), SweepDecision::Claim);
        assert_eq!(sweep_due(&backlog(1, Some(11_501)), Some(10_000), &policy), SweepDecision::Defer);
    }

    /// Review 2026-12-08 section 3, "Forged escrow", at the public embedder entry point:
    /// [`WorkerHttpServer::register_tab_escrow`] takes raw bytes with no chain read, so the
    /// canonical-address check must run inside it. Escrow-shaped bytes naming an arbitrary
    /// `payword_id`, a genuine escrow's bytes copied to another address, and an escrow canonical
    /// under another program are each refused; the genuine escrow at its own address registers.
    #[test]
    fn public_register_tab_escrow_refuses_a_non_canonical_escrow_address() {
        let (srv, worker_kp) = economics_test_server(7);
        let worker = worker_kp.pubkey();
        let program = srv.state.program_id;
        let refused = |tab: Address, data: &[u8]| {
            let err = srv.register_tab_escrow(tab, data).unwrap_err().to_string();
            assert!(err.contains("canonical escrow address"), "{err}");
            assert!(!srv.state.tab_registered(tab.as_array()));
        };

        let squatted = Address::new_unique();
        refused(squatted, &open_escrow_bytes(&worker, &squatted, 7, 5_000));
        let (tab, data) = canonical_escrow(&program, &worker, [0x44; 32], 7, 5_000);
        refused(Address::new_unique(), &data);
        let (foreign_tab, foreign) = canonical_escrow(&Address::new_unique(), &worker, [0x44; 32], 7, 5_000);
        refused(foreign_tab, &foreign);
        assert!(srv.tab_backlog().is_empty(), "no forgery reached the table");

        srv.register_tab_escrow(tab, &data).unwrap();
        assert!(srv.state.tab_registered(tab.as_array()));
    }

    /// Review 2026-12-08 section 3, "Forged escrow", at journal replay: a `Register` record is
    /// replayed through the same registration check as a chain read. A forged record in the tab
    /// journal (escrow-shaped bytes at an address that is not their payer's escrow) is skipped on
    /// restart; the genuine record next to it is restored.
    #[test]
    fn tab_journal_replay_refuses_a_forged_escrow_record() {
        let dir = tempfile::tempdir().unwrap();
        let worker_kp = Keypair::new();
        let worker = worker_kp.pubkey();
        let program = Address::new_from_array(JOURNALED_PROGRAM);
        let forged = Address::new_unique();
        let forged_bytes = open_escrow_bytes(&worker, &forged, 7, 5_000);
        let (genuine, genuine_bytes) = canonical_escrow(&program, &worker, [0x44; 32], 7, 5_000);
        {
            let (mut journal, records) = TabJournal::open(dir.path().join("worker.tabs")).unwrap();
            assert!(records.is_empty());
            for (address, bytes) in [(forged, &forged_bytes), (genuine, &genuine_bytes)] {
                journal
                    .append(&TabRecord::Register {
                        address: address.to_bytes(),
                        escrow: Box::new(bytes[..].try_into().unwrap()),
                    })
                    .unwrap();
            }
        }
        let srv = journaled_test_server(dir.path(), &worker_kp);
        assert!(!srv.state.tab_registered(forged.as_array()), "the forged record was replayed");
        assert!(srv.state.tab_registered(genuine.as_array()));
        assert_eq!(srv.tab_backlog().len(), 1);
    }

    /// A registered `UserVault`/`PayChannel` with an open lamport vault owned by `owner`, paying
    /// `worker` `unit_price` per tick over a 4-tick Merkle segment. Returns the channel's
    /// address, the payer that issues its `DVCH0002` vouchers, and the channel as opened.
    fn register_test_channel(
        srv: &WorkerHttpServer,
        worker: &Address,
        owner: &SigningKey,
        unit_price: u64,
    ) -> (Address, dreggference_wire::tab_voucher::merkle::MerklePaywordPayer, dreggference_wire::pay_channel::PayChannel) {
        use dreggference_sdk::pay_channel::{pay_channel_pda, user_vault_pda};
        use dreggference_wire::pay_channel::{channel_payer, PayChannel, UserVault};
        let program = srv.state.program_id;
        let owner_address = Address::new_from_array(owner.verifying_key().to_bytes());
        let (nonce, channel_id) = ([0x36; 32], [0x37; 32]);
        let (vault, vault_bump) = user_vault_pda(&program, &owner_address, &nonce);
        let vault_state = UserVault::opened(
            owner_address.to_bytes(), nonce, [0u8; 32], 0, program.to_bytes(), 1_000_000, [vault_bump, 0],
        )
        .unwrap();
        let mut vault_data = vec![0u8; UserVault::LEN];
        vault_state.pack(&mut vault_data).unwrap();
        let (channel, channel_bump) = pay_channel_pda(&program, &vault, &channel_id);
        let cap_ticks = 4;
        let (payer, seg_root) =
            channel_payer(program.as_array(), vault.as_array(), &channel_id, 0, 2, cap_ticks, [0x38; 32]).unwrap();
        let channel_state = PayChannel {
            channel_id,
            payee: worker.to_bytes(),
            seg_root,
            release_commit: [1; 32],
            split_recipient: [0; 32],
            unit_price,
            close_requested_at: 0,
            cap_ticks,
            settled_tick: 0,
            split_bps: 0,
            log2_len: 0,
            log2_chains: 2,
            close_requested: false,
            layer: channel_bump,
        };
        let mut channel_data = vec![0u8; PayChannel::LEN];
        channel_state.pack(&mut channel_data).unwrap();
        let info = |data: Vec<u8>| AccountInfoSummary { owner: program, lamports: 1_000_000, executable: false, data };
        srv.state
            .pay_channels
            .lock()
            .unwrap()
            .register(&program, worker, &vault, &info(vault_data), &channel, &info(channel_data), 0)
            .unwrap();
        (channel, payer, channel_state)
    }

    /// The next `DVCH0002` voucher of `payer`, as the client sends it.
    fn next_channel_voucher(payer: &mut dreggference_wire::tab_voucher::merkle::MerklePaywordPayer) -> Vec<u8> {
        use dreggference_wire::tab_voucher::merkle::{MerkleTabVoucher, MERKLE_VOUCHER_MAX_WIRE_BYTES};
        let tick = payer.next_tick().unwrap();
        let voucher = MerkleTabVoucher::new(
            tick.frame.tab_id,
            payer.segment().seg_id,
            tick.frame.tick,
            tick.frame.preimage,
            tick.path(),
        )
        .unwrap();
        let mut wire = [0u8; MERKLE_VOUCHER_MAX_WIRE_BYTES];
        let len = voucher.write_wire_bytes(&mut wire);
        wire[..len].to_vec()
    }

    /// A `PayChannel` pays for inference through the one billing path of escrows: a query (and a
    /// staged session) billed to the channel's address is served only under the vault owner's
    /// bound query key and only while the `DVCH0002` vouchers it prepaid cover every answered fee
    /// plus this one. The bill (`answered_fee`, `last_seq`) and the key survive a restart from the
    /// `.channels` journal; a refunded charge leaves no trace; a close request stops serving.
    #[test]
    fn pay_channel_bills_queries_against_its_vouchers_and_restores_the_bill_on_restart() {
        use ed25519_dalek::Signer as _;
        let dir = tempfile::tempdir().unwrap();
        let worker_kp = Keypair::new();
        let owner = SigningKey::from_bytes(&[0x35; 32]);
        let fee = 1_000;
        let status = |r: Result<Option<TabCharge<'_>>, (&'static str, String)>| r.err().unwrap();
        let key = Ed448SigningKey::from_seed([0x94; 57]).verifying_key().0;
        let (channel, opened);
        {
            let srv = journaled_test_server(dir.path(), &worker_kp);
            let (address, mut payer, state) = register_test_channel(&srv, &worker_kp.pubkey(), &owner, fee);
            opened = state;
            channel = address.to_bytes();
            let charge = |seq| srv.state.charge_tab(&channel, seq, fee, Some(&key));

            // No query key bound: nobody may spend the channel. Only the vault owner can bind one.
            assert_eq!(status(srv.state.charge_tab(&channel, 1, fee, None)).0, "401 Unauthorized");
            let forged = SigningKey::from_bytes(&[0x39; 32]).sign(&qauth_key_bind_message(&channel, &key));
            assert_eq!(srv.state.bind_qauth_key(&channel, &key, &forged.to_bytes()).unwrap_err().0, "401 Unauthorized");
            let bind = owner.sign(&qauth_key_bind_message(&channel, &key)).to_bytes();
            srv.state.bind_qauth_key(&channel, &key, &bind).unwrap();

            // Nothing prepaid: the query is refused before it is charged, and so is staging.
            let (err_status, err) = status(charge(1));
            assert_eq!(err_status, "402 Payment Required", "{err}");
            assert!(err.contains("DVCH0002"), "{err}");
            let ksk_root = [0x3A; 32];
            let session_bind = SessionBind {
                tab: channel,
                min_slot: 0,
                proof: SessionProof::Payer(owner.sign(&session_bind_message(&channel, "s", &ksk_root, 0)).to_bytes()),
            };
            assert!(srv.state.admit_session("s", &ksk_root, &session_bind).is_err());

            // Two ticks prepay two queries at one tick each.
            for _ in 0..2 {
                srv.state.verify_channel_voucher_wire(&next_channel_voucher(&mut payer)).unwrap();
            }
            srv.state.admit_session("s", &ksk_root, &session_bind).unwrap();
            for seq in [1, 2] {
                let mut kept = charge(seq).unwrap().unwrap();
                kept.persist().unwrap();
                kept.keep();
            }
            assert_eq!(status(charge(3)).0, "402 Payment Required");

            // A third tick pays seq 3; the query fails, and its charge is refunded and journaled.
            srv.state.verify_channel_voucher_wire(&next_channel_voucher(&mut payer)).unwrap();
            let mut refunded = charge(3).unwrap().unwrap();
            refunded.persist().unwrap();
            drop(refunded);
            let backlog = srv.state.pay_channels.lock().unwrap().backlog();
            assert_eq!((backlog[0].answered_fee, backlog[0].highest_tick), (2 * fee, 3));
        }

        let srv = journaled_test_server(dir.path(), &worker_kp);
        let backlog = srv.state.pay_channels.lock().unwrap().backlog();
        assert_eq!((backlog[0].answered_fee, backlog[0].highest_tick), (2 * fee, 3));
        assert_eq!(status(srv.state.charge_tab(&channel, 2, fee, Some(&key))).0, "409 Conflict");
        assert_eq!(status(srv.state.charge_tab(&channel, 3, fee, None)).0, "401 Unauthorized");
        let mut kept = srv.state.charge_tab(&channel, 3, fee, Some(&key)).unwrap().unwrap();
        kept.persist().unwrap();
        kept.keep();
        assert_eq!(status(srv.state.charge_tab(&channel, 4, fee, Some(&key))).0, "402 Payment Required");

        // The owner started the close clock: the watcher settles the channel, nobody spends it.
        let (vault, channel_id) = {
            let reg = srv.state.pay_channels.lock().unwrap();
            let item = reg.watch_items()[0];
            (item.vault, item.channel_id)
        };
        let mut closing = opened;
        closing.close_requested = true;
        closing.close_requested_at = 1;
        srv.state
            .pay_channels
            .lock()
            .unwrap()
            .note_chain_state(&vault, &channel_id, &closing)
            .unwrap();
        assert_eq!(status(srv.state.charge_tab(&channel, 4, fee, Some(&key))).0, "410 Gone");
    }

    /// Regression: `POST /v1/pool/deposit` confirms against the real on-chain `10,006 B` 4-ary
    /// `TurboSHAKE256` `DRGPOOL4` account (written by op 17/18), rejects dead binary `DRGPOOL2`
    /// accounts and tampered roots, and `/v1/pool/merkle-proof` serves the matching 4-ary
    /// `QuadStep` path.
    #[test]
    fn http_anon_pool_deposit_confirms_against_real_drgpool4_rpc_and_rejects_drgpool2() {
        use dreggference_wire::anon_pool::AnonPoolParams;
        use dreggference_wire::pool_spend::{quad_path_root, QuadStep};
        use dreggference_wire::protocol::NATIVE_SOL_MINT;

        let program_id = Address::new_unique();
        let worker_kp = Keypair::new();
        let pool_id = [0x4Cu8; 32];
        let denomination = 100_000_000u64;
        let (pool_pda, pool_bump) = anon_pool_pda(&program_id, &pool_id);
        let leaf_0 = [0x7Au8; 32];

        // Shared mock Solana JSON-RPC account bytes returned for `getAccountInfo(pool_pda)`.
        let rpc_account_bytes: Arc<Mutex<Option<Vec<u8>>>> = Arc::new(Mutex::new(None));
        let stop_rpc = Arc::new(AtomicBool::new(false));
        let rpc_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        rpc_listener.set_nonblocking(true).unwrap();
        let rpc_addr = rpc_listener.local_addr().unwrap();
        let rpc_bytes_t = Arc::clone(&rpc_account_bytes);
        let stop_rpc_t = Arc::clone(&stop_rpc);
        let owner_b58 = program_id.to_string();
        let rpc_thread = thread::spawn(move || {
            while !stop_rpc_t.load(Ordering::Relaxed) {
                let Ok((mut stream, _)) = rpc_listener.accept() else {
                    thread::sleep(Duration::from_millis(5));
                    continue;
                };
                let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let Ok(Some(req)) = read_http_request_keepalive(&mut reader) else {
                    continue;
                };
                let body_str = String::from_utf8_lossy(&req.body);
                let json = if body_str.contains("\"getSlot\"") {
                    r#"{"jsonrpc":"2.0","result":500,"id":1}"#.to_string()
                } else if body_str.contains("\"getAccountInfo\"") {
                    let bytes = rpc_bytes_t.lock().unwrap().clone();
                    match bytes {
                        Some(raw) => format!(
                            r#"{{"jsonrpc":"2.0","result":{{"context":{{"slot":500}},"value":{{"data":["{}","base64"],"executable":false,"lamports":70000000,"owner":"{}","rentEpoch":0}}}},"id":1}}"#,
                            BASE64.encode(&raw),
                            owner_b58
                        ),
                        None => r#"{"jsonrpc":"2.0","result":{"context":{"slot":500},"value":null},"id":1}"#.to_string(),
                    }
                } else {
                    r#"{"jsonrpc":"2.0","result":null,"id":1}"#.to_string()
                };
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                    json.len(),
                    json
                );
                let _ = stream.write_all(resp.as_bytes());
                let _ = stream.flush();
            }
        });

        let srv = WorkerHttpServer::start_with_anon_pool(
            "127.0.0.1:0",
            WorkerServerConfig {
                program_id,
                model_id: 1,
                worker_keypair: worker_kp.insecure_clone(),
                weights: tiny_worker_weights(),
                extra_matrices: Vec::new(),
                security: SecurityTier::Everyday80,
                stream_params_override: Some(StreamParams::insecure_test(16)),
                cluster_genesis: [0u8; 32],
                crs_epoch: 0,
                fee_per_prompt: 1_000,
                rpc_url: Some(format!("http://{rpc_addr}")),
                defense_cache_capacity: DEFAULT_DEFENSE_CACHE_CAPACITY,
                ed448_signer: None,
            },
            AnonPoolPolicyConfig {
                pool_id,
                depth: 10u8,
                denomination,
                qsag_vault: [0u8; 32],
                qsag_program_id: None,
                rp_id: TEST_RP_ID.as_bytes().to_vec(),
                origin: TEST_ORIGIN.into(),
                require_uv: true,
                worker_ed448_id: TEST_WORKER_ED448_ID,
                min_epoch: 1,
                spend_gate: TEST_SPEND_GATE,
            },
        )
        .unwrap();

        let client = HttpWorkerClient::new(srv.base_url());
        let dep_req = PoolDepositRequest {
            pool_id_hex: hex_encode(&pool_id),
            id_leaf_hex: hex_encode(&leaf_0),
            amount: denomination,
            funding_mode: "direct".into(),
            qsag_spend_ix_b64: None,
            qsag_profile: None,
        };

        // Build the real on-chain 10,006 B 4-ary `TurboSHAKE256` `DRGPOOL4` account (op 17/18).
        let mut onchain_quad = AnonPoolState::new_boxed(&AnonPoolParams {
            pool_id,
            payment_mint: NATIVE_SOL_MINT,
            denomination,
            qsag_vault: [0u8; 32],
            qsag_program: [0u8; 32],
            depth: POOL_QUAD_DEPTH as u8,
            bump: pool_bump,
        })
        .unwrap();
        let (idx_q, quad_root) = onchain_quad.insert_leaf(leaf_0).unwrap();
        assert_eq!(idx_q, 0);

        // 1. Dead legacy `DRGPOOL2` discriminator bytes on chain MUST NOT confirm.
        let mut legacy_drgpool2 = onchain_quad.as_bytes().to_vec();
        legacy_drgpool2[..8].copy_from_slice(b"DRGPOOL2");
        *rpc_account_bytes.lock().unwrap() = Some(legacy_drgpool2);
        let r_bin = client.pool_deposit(&dep_req).unwrap();
        assert!(!r_bin.confirmed, "dead legacy DRGPOOL2 account must be rejected");
        assert_eq!(srv.anon_pool_quad_state(&pool_id).unwrap().next_leaf_index(), 0);

        // 2. Real on-chain 10,006 B 4-ary `TurboSHAKE256` `DRGPOOL4` bytes (matching op 17/18)
        //    MUST confirm cleanly!
        *rpc_account_bytes.lock().unwrap() = Some(onchain_quad.as_bytes().to_vec());
        let r_quad = client.pool_deposit(&dep_req).unwrap();
        assert!(r_quad.confirmed, "real DRGPOOL4 on-chain account must confirm");
        assert_eq!(r_quad.leaf_index, 0);
        assert_eq!(r_quad.next_leaf_index, 1);
        assert_eq!(r_quad.quad_pool_root_hex.as_deref(), Some(hex_encode(&quad_root).as_str()));
        assert_eq!(srv.anon_pool_quad_state(&pool_id).unwrap().current_root(), quad_root);
        assert_eq!(r_quad.pool_pda, pool_pda.to_string());

        // 3. `/v1/pool/merkle-proof` serves the matching 4-ary `DRGPOOL4` `QuadStep` path.
        let proof = client.pool_merkle_proof(&pool_id, 0).unwrap();
        assert_eq!(proof.quad_pool_root_hex.as_deref(), Some(hex_encode(&quad_root).as_str()));
        let steps: Vec<QuadStep> = proof
            .quad_path
            .expect("quad_path present")
            .iter()
            .map(|w| QuadStep {
                position: w.position,
                siblings: [
                    hex_decode_fixed::<32>(&w.siblings_hex[0]).unwrap(),
                    hex_decode_fixed::<32>(&w.siblings_hex[1]).unwrap(),
                    hex_decode_fixed::<32>(&w.siblings_hex[2]).unwrap(),
                ],
            })
            .collect();
        assert_eq!(steps.len(), POOL_QUAD_DEPTH);
        assert_eq!(quad_path_root(&leaf_0, &steps), quad_root);

        stop_rpc.store(true, Ordering::Relaxed);
        drop(srv);
        rpc_thread.join().unwrap();
    }

    #[test]
    fn http_bsgs_session_and_query_end_to_end_and_tamper_blocks_payword_with_zero_sk_reads() {
        use dark_pouw::stream_reinspire::{
            BsgsSubringResponse, BsgsSubringServerLayer, BsgsSubringSession, BSGS_SKETCH_TAU,
        };
        use dark_pouw::xof::SeedSource;

        let dim_k = 128u32;
        let dim_n = 128u32;
        let worker_kp = Keypair::new();
        let cfg = WorkerServerConfig {
            program_id: Address::new_unique(),
            model_id: 77,
            worker_keypair: worker_kp,
            weights: tiny_worker_weights(),
            extra_matrices: Vec::new(),
            security: SecurityTier::Everyday80,
            stream_params_override: Some(StreamParams::insecure_test(256)),
            cluster_genesis: [0u8; 32],
            crs_epoch: 0,
            fee_per_prompt: 0,
            rpc_url: None,
            ed448_signer: None,
            defense_cache_capacity: DEFAULT_DEFENSE_CACHE_CAPACITY,
        };
        let srv = WorkerHttpServer::start("127.0.0.1:0", cfg).unwrap();
        let client = HttpWorkerClient::new(srv.base_url());
        let bsgs_cfg = srv.bsgs_config();
        assert_eq!((bsgs_cfg.n, bsgs_cfg.d_feat, bsgs_cfg.t_slots()), (256, 32, 8));

        // Client derives local IntWeight + 3-probe shift-equivariant row-0 sketch from weights.
        let local_w = tiny_worker_weights();
        let iw = local_w.to_int_weight("bsgs-http").unwrap();
        let (local_srv, local_mask, sketch) = BsgsSubringServerLayer::setup_and_build_sketch(
            &bsgs_cfg,
            &STREAM_CRS,
            0,
            &iw,
            &SeedSource::OsEntropy,
        )
        .unwrap();
        assert_eq!(sketch.probes(), BSGS_SKETCH_TAU);

        // 1. Stage ONE BSGS epoch session covering T = 8 time-slots (`POST /v1/stream/bsgs_session`).
        let session = BsgsSubringSession::new(&bsgs_cfg, &STREAM_CRS, &SeedSource::OsEntropy).unwrap();
        let stage_resp = client
            .stage_bsgs_session(&BsgsSessionStageRequest {
                session_id: "bsgs-ep-1".to_string(),
                matrix_idx: 0,
                ksk_b64: BASE64.encode(session.ksk().to_bytes(&bsgs_cfg)),
                tab_hex: None,
                min_slot: None,
                payer_sig_hex: None,
            })
            .unwrap();
        let (lp, mask) = stage_resp.to_layer_and_mask(&bsgs_cfg, &STREAM_CRS, 0).unwrap();
        assert_eq!(lp, local_srv.public);
        assert_eq!(mask, local_mask);
        assert_eq!(stage_resp.t_slots, 8);

        // 2. Execute TWO disjoint multi-row MTP slices (`[0..2)` and `[2..5)`) on the SAME session!
        let mut tab = crate::bonsai_engine::TabTickSession::ephemeral_os_seeded(16, 50).unwrap();
        let client_sk = ed25519_dalek::SigningKey::from_bytes(&[0x44u8; 32]);
        let client_qauth_sk = Ed448SigningKey::from_seed([0x45u8; 57]);
        let worker_pk = srv.worker_ed25519_pubkey();
        let worker_pq_pin = srv.worker_public_keys().mldsa44_pk_hash();
        let ksk_root = session.ksk().dispute58_ksk_root().unwrap();

        let mut last_shifted_receipt: Option<(SignedStreamReceipt, BsgsSubringResponse, [u8; 32], usize)> = None;
        for (seq, (row_offset, active_rows)) in [(0usize, 2usize), (2usize, 3usize)].into_iter().enumerate() {
            let x: Vec<i8> = (0..active_rows * dim_k as usize)
                .map(|i| (((i * 11 + seq) % 5) as i8) - 2)
                .collect();
            let (q, pending) = session.query_slice(&lp, &x, row_offset, active_rows).unwrap();
            let q_root = q.dispute58_query_root().unwrap();
            if seq == 0 {
                // Negative F1.2b: Unauthenticated POST /v1/stream/bsgs_query (missing qauth_hex) MUST be
                // rejected with HTTP 401 and must NOT burn time-slots or emit any signed receipt!
                let unauth_err = client
                    .query_bsgs_slice(&BsgsQueryRequest {
                        session_id: "bsgs-ep-1".to_string(),
                        matrix_idx: 0,
                        row_offset,
                        active_rows,
                        b_packed: q.b_packed.clone(),
                        tab_hex: None,
                        seq: 0,
                        fee: 0,
                        min_slot: 100,
                        qauth_hex: None,
                    })
                    .expect_err("unauthenticated /v1/stream/bsgs_query MUST fail with 401 Unauthorized");
                assert!(unauth_err.to_string().contains("401"), "{unauth_err}");

                // Negative F1.2b(2): Tampered QAUTH signature MUST also fail with HTTP 401 without
                // burning server slots `[0..2)`!
                let mut forged_qauth = WorkerQueryAuth::sign(
                    UNBILLED_TAB,
                    0,
                    q_root,
                    ksk_root,
                    100,
                    0,
                    &client_qauth_sk,
                );
                forged_qauth.signature.0[0] ^= 0xFF;
                let forged_err = client
                    .query_bsgs_slice(&BsgsQueryRequest {
                        session_id: "bsgs-ep-1".to_string(),
                        matrix_idx: 0,
                        row_offset,
                        active_rows,
                        b_packed: q.b_packed.clone(),
                        tab_hex: None,
                        seq: 0,
                        fee: 0,
                        min_slot: 100,
                        qauth_hex: Some(hex_encode(&forged_qauth.to_bytes())),
                    })
                    .expect_err("forged QAUTH on /v1/stream/bsgs_query MUST fail with 401");
                assert!(forged_err.to_string().contains("401"), "{forged_err}");
            }
            let auth = crate::stream_dispute::SignedStreamQueryAuth::sign_roots(
                UNBILLED_TAB,
                seq as u64,
                q_root,
                ksk_root,
                100,
                0,
                &client_sk,
            );
            let qauth = WorkerQueryAuth::sign(
                UNBILLED_TAB,
                seq as u64,
                q_root,
                ksk_root,
                100,
                0,
                &client_qauth_sk,
            );
            let qresp = client
                .query_bsgs_slice(&BsgsQueryRequest {
                    session_id: "bsgs-ep-1".to_string(),
                    matrix_idx: 0,
                    row_offset,
                    active_rows,
                    b_packed: q.b_packed.clone(),
                    tab_hex: None,
                    seq: seq as u64,
                    fee: 0,
                    min_slot: 100,
                    qauth_hex: Some(hex_encode(&qauth.to_bytes())),
                })
                .unwrap();
            let receipt_bytes = BASE64.decode(&qresp.signed_receipt_b64).unwrap();
            let signed_rcpt = SignedStreamReceipt::from_bytes(&receipt_bytes).unwrap();
            let expected_packed_m_rows = encode_packed_m_rows(
                active_rows as u32,
                Some(CaseASubringShift {
                    ring_n: bsgs_cfg.n,
                    d_feat: bsgs_cfg.d_feat,
                    slice_offset: row_offset,
                }),
            )
            .unwrap();
            assert_eq!(signed_rcpt.receipt.m_rows, expected_packed_m_rows);
            let bsgs_resp = BsgsSubringResponse {
                row_offset: qresp.row_offset,
                active_rows: qresp.active_rows,
                n_cols: qresp.n_cols,
                b_star: qresp.b_star,
            };
            let y_root = hex_decode_fixed::<32>(&qresp.y_root_hex).unwrap();
            let env = crate::verified_receipt::BsgsVerifiableResponse {
                response: &bsgs_resp,
                y_root,
            };
            let expected = crate::verified_receipt::ReceiptExpectation {
                expected_worker_pk: worker_pk,
                expected_model_id: 77,
                expected_matrix_idx: 0,
                expected_m_rows: expected_packed_m_rows,
                non_zero_mldsa44_pin: worker_pq_pin,
                max_slot_skew: 16,
            };
            let vr = crate::verified_receipt::VerifiedReceipt::verify(
                &signed_rcpt,
                expected,
                &auth,
                &env,
                &crate::slot_clock::SlotClock::manual(100),
            )
            .unwrap();
            let (clear, sk_pass) = crate::verified_receipt::sketch_verify_bsgs(
                &session,
                pending,
                &lp,
                &bsgs_resp,
                y_root,
                &mask,
                &sketch,
            )
            .unwrap();
            // Exact integer matmul parity check!
            for r in 0..active_rows {
                for j in 0..dim_n as usize {
                    let mut want = 0i64;
                    for i in 0..dim_k as usize {
                        want += i64::from(x[r * dim_k as usize + i]) * i64::from(iw.w[i * dim_n as usize + j]);
                    }
                    assert_eq!(clear[r * dim_n as usize + j], want);
                }
            }
            tab.release_verified_tick(vr, sk_pass).unwrap();
            if row_offset > 0 {
                last_shifted_receipt = Some((signed_rcpt, bsgs_resp, y_root, row_offset));
            }
        }
        assert_eq!(tab.released_ticks(), 2);
        assert_eq!(session.sk_reads(), 2);

        // 2b. Verify F1.2b CourtWatcher defense retention: open a Dispute58 state on the shifted
        //     BSGS receipt (row_offset = 2) and confirm `dispute58_defense_for_case` resolves
        //     `slot.bsgs` and retains the exact `y_mod_q` defense!
        {
            use dreggference_wire::col_dispute::dispute58::{init_dispute_state, OpenDisputeParams};
            let (rcpt, resp_s, y_r, row_off) = last_shifted_receipt.unwrap();
            let mut st = vec![0u8; DISPUTE58_STATE_LEN];
            init_dispute_state(
                &mut st,
                &OpenDisputeParams {
                    bump: 0,
                    scale_mode: ScaleMode::ColMaxNorm7Int,
                    scale_shift_s: 0,
                    receipt_digest: rcpt.receipt.digest(sha256),
                    worker: worker_pk,
                    challenger: [0x99; 32],
                    source_record: [0u8; 32],
                    w_matrix_root: hex_decode_fixed::<32>(&stage_resp.w_mat_root_hex).unwrap(),
                    h_matrix_root: hex_decode_fixed::<32>(&stage_resp.h0_mat_root_hex).unwrap(),
                    query_root: rcpt.receipt.query_root,
                    ksk_root: rcpt.receipt.ksk_root,
                    y_root: y_r,
                    b_star_root: rcpt.receipt.b_star_root,
                    m_rows: rcpt.receipt.m_rows,
                    dim_k,
                    dim_n,
                    case_a_len: stage_resp.case_a_len,
                },
                Some((1, 5, resp_s.b_star[dim_n as usize + 5])),
                200,
            )
            .unwrap();
            let (def, model_c) = srv
                .dispute58_defense_for_case_state(&st)
                .unwrap()
                .expect("worker MUST retain BSGS defense for CourtWatcher automatic defense");
            assert_eq!(def.m_rows, 3);
            assert_eq!(def.y_tree.root(), y_r);
            assert_eq!(
                model_c.h_mat_root(),
                hex_decode_fixed::<32>(&stage_resp.h0_mat_root_hex).unwrap()
            );
            assert_eq!(
                dreggference_wire::col_dispute::dispute58::read_case_a_shift(&st).unwrap(),
                Some(CaseASubringShift {
                    ring_n: bsgs_cfg.n,
                    d_feat: bsgs_cfg.d_feat,
                    slice_offset: row_off,
                })
            );
        }

        // 3. Arm worker tamper on slice `[5..7)` -> constant-time 3-probe sketch rejects BEFORE
        //    decryption (`sk_reads` stays 2, delta == 0!) and BEFORE PayWord tick release (`released_ticks` stays 2!).
        srv.set_bsgs_cheat_cell(Some((1, 7)));
        let x_bad: Vec<i8> = vec![1i8; 2 * dim_k as usize];
        let (q_bad, pending_bad) = session.query_slice(&lp, &x_bad, 5, 2).unwrap();
        let qauth_bad = WorkerQueryAuth::sign(
            UNBILLED_TAB,
            2,
            q_bad.dispute58_query_root().unwrap(),
            ksk_root,
            100,
            0,
            &client_qauth_sk,
        );
        let qresp_bad = client
            .query_bsgs_slice(&BsgsQueryRequest {
                session_id: "bsgs-ep-1".to_string(),
                matrix_idx: 0,
                row_offset: 5,
                active_rows: 2,
                b_packed: q_bad.b_packed,
                tab_hex: None,
                seq: 2,
                fee: 0,
                min_slot: 100,
                qauth_hex: Some(hex_encode(&qauth_bad.to_bytes())),
            })
            .unwrap();
        let bsgs_resp_bad = BsgsSubringResponse {
            row_offset: qresp_bad.row_offset,
            active_rows: qresp_bad.active_rows,
            n_cols: qresp_bad.n_cols,
            b_star: qresp_bad.b_star,
        };
        let y_root_bad = hex_decode_fixed::<32>(&qresp_bad.y_root_hex).unwrap();
        let reads_before = session.sk_reads();
        let err = crate::verified_receipt::sketch_verify_bsgs(
            &session,
            pending_bad,
            &lp,
            &bsgs_resp_bad,
            y_root_bad,
            &mask,
            &sketch,
        )
        .expect_err("tampered HTTP BSGS slice must fail pre-decrypt 3-probe sketch");
        assert_eq!(err, dark_pouw::stream_reinspire::StreamReject::Direct);
        assert_eq!(session.sk_reads(), reads_before, "sk_reads delta MUST be 0 on tamper");
        assert!(sketch.is_retired(), "burned BSGS sketch must immediately retire");
        tab.record_tamper_blocked();
        assert_eq!(tab.released_ticks(), 2, "0 ticks released for tampered BSGS slice");
        assert_eq!(tab.blocked_on_tamper(), 1);
    }

    #[test]
    fn http_bsgs_lazy_multi_matrix_prestage_is_metered_and_paid_worker_rejects_unbilled() {
        use dark_pouw::stream_reinspire::BsgsSubringSession;
        use dark_pouw::xof::SeedSource;

        // 1. Multi-matrix worker (2 matrices) meters lazy matrix-1 prestage into `bsgs_sessions.bytes` (`F1.2c`).
        let cfg = WorkerServerConfig {
            program_id: Address::new_unique(),
            model_id: 78,
            worker_keypair: Keypair::new(),
            weights: tiny_worker_weights(),
            extra_matrices: vec![tiny_worker_weights()],
            security: SecurityTier::Everyday80,
            stream_params_override: Some(StreamParams::insecure_test(256)),
            cluster_genesis: [0u8; 32],
            crs_epoch: 0,
            fee_per_prompt: 0,
            rpc_url: None,
            ed448_signer: None,
            defense_cache_capacity: DEFAULT_DEFENSE_CACHE_CAPACITY,
        };
        let srv = WorkerHttpServer::start("127.0.0.1:0", cfg).unwrap();
        let client = HttpWorkerClient::new(srv.base_url());
        let bsgs_cfg = srv.bsgs_config();
        let session = BsgsSubringSession::new(&bsgs_cfg, &STREAM_CRS, &SeedSource::OsEntropy).unwrap();
        let stage = client
            .stage_bsgs_session(&BsgsSessionStageRequest {
                session_id: "bsgs-multi".to_string(),
                matrix_idx: 0,
                ksk_b64: BASE64.encode(session.ksk().to_bytes(&bsgs_cfg)),
                tab_hex: None,
                min_slot: None,
                payer_sig_hex: None,
            })
            .unwrap();
        let bytes_after_m0 = srv.bsgs_session_bytes();
        let (lp0, _) = stage.to_layer_and_mask(&bsgs_cfg, &STREAM_CRS, 0).unwrap();
        let ksk_root = session.ksk().dispute58_ksk_root().unwrap();
        let qauth_sk = Ed448SigningKey::from_seed([0x51u8; 57]);
        let x: Vec<i8> = vec![1i8; 128];
        let (q1, _) = session.query_slice(&lp0, &x, 0, 1).unwrap();
        let qauth1 = WorkerQueryAuth::sign(
            UNBILLED_TAB,
            1,
            q1.dispute58_query_root().unwrap(),
            ksk_root,
            100,
            0,
            &qauth_sk,
        );
        let _ = client
            .query_bsgs_slice(&BsgsQueryRequest {
                session_id: "bsgs-multi".to_string(),
                matrix_idx: 1,
                row_offset: 0,
                active_rows: 1,
                b_packed: q1.b_packed,
                tab_hex: None,
                seq: 1,
                fee: 0,
                min_slot: 100,
                qauth_hex: Some(hex_encode(&qauth1.to_bytes())),
            })
            .unwrap();
        let bytes_after_m1 = srv.bsgs_session_bytes();
        assert!(
            bytes_after_m1 > bytes_after_m0,
            "lazy matrix-1 BSGS prestage MUST charge SessionTable bytes ({bytes_after_m0} -> {bytes_after_m1})"
        );
        // Unit check that SessionTable::charge_extra_bytes rejects over-budget growth!
        let mut table: SessionTable<u32> = SessionTable::new();
        table.insert(UNBILLED_TAB, "s".into(), [1; 32], Arc::new(1), 1024).unwrap();
        assert!(
            table
                .charge_extra_bytes(&UNBILLED_TAB, "s", MAX_SESSION_BYTES_PER_TAB)
                .is_err(),
            "SessionTable::charge_extra_bytes MUST enforce MAX_SESSION_BYTES_PER_TAB"
        );

        // 2. Paid worker (`fee_per_prompt > 0`) MUST refuse unbilled `/v1/stream/bsgs_query` with 402!
        let paid_cfg = WorkerServerConfig {
            program_id: Address::new_unique(),
            model_id: 79,
            worker_keypair: Keypair::new(),
            weights: tiny_worker_weights(),
            extra_matrices: Vec::new(),
            security: SecurityTier::Everyday80,
            stream_params_override: Some(StreamParams::insecure_test(256)),
            cluster_genesis: [0u8; 32],
            crs_epoch: 0,
            fee_per_prompt: 100,
            rpc_url: None,
            ed448_signer: None,
            defense_cache_capacity: DEFAULT_DEFENSE_CACHE_CAPACITY,
        };
        let paid_srv = WorkerHttpServer::start("127.0.0.1:0", paid_cfg).unwrap();
        let paid_client = HttpWorkerClient::new(paid_srv.base_url());
        // Unbilled staging on a paid worker is refused by claimed_session_tab (`403`)!
        let err_stage = paid_client
            .stage_bsgs_session(&BsgsSessionStageRequest {
                session_id: "unbilled".to_string(),
                matrix_idx: 0,
                ksk_b64: BASE64.encode(session.ksk().to_bytes(&bsgs_cfg)),
                tab_hex: None,
                min_slot: None,
                payer_sig_hex: None,
            })
            .expect_err("paid worker MUST refuse unbilled BSGS session staging");
        assert!(err_stage.to_string().contains("403"), "{err_stage}");
    }

    #[test]
    fn chat_admission_precedes_single_use_draw_consumption() {
        let (srv, _) = economics_test_server(7);
        let state = &srv.state;
        let (seq, _) = issue_single_use_vrf_commit(state);
        let body = serde_json::to_vec(&serde_json::json!({
            "messages": [], "model": "tiny", "prove_mode": "stapled",
            "vrf_seq": seq, "client_nonce_hex": hex_encode(&[1; 32]),
        })).unwrap();
        assert_eq!(handle_chat_vrf_commit(state).0, "403 Forbidden");
        assert_eq!(handle_chat_completions(state, &body).0, "403 Forbidden");
        srv.set_unbilled_chat_enabled(true);
        let _occupied = chat_permit(state).unwrap();
        assert_eq!(handle_chat_completions(state, &body).0, STATUS_UNAVAILABLE);
        assert!(state.vrf_issued_commits.lock().unwrap().contains_key(&seq));
    }

    #[test]
    fn http_chat_completions_prove_stapled_end_to_end_and_tamper_blocks_payword() {
        let mut seed = 0xC4A7_57A9u64;
        let model = Arc::new(crate::bonsai_engine::tests::synth_bonsai_model(false, &mut seed));
        let cfg = WorkerServerConfig {
            program_id: Address::new_unique(),
            model_id: 88,
            worker_keypair: Keypair::new(),
            weights: tiny_worker_weights(),
            extra_matrices: Vec::new(),
            security: SecurityTier::Everyday80,
            stream_params_override: Some(StreamParams::insecure_test(256)),
            cluster_genesis: [0u8; 32],
            crs_epoch: 0,
            fee_per_prompt: 0,
            rpc_url: None,
            ed448_signer: None,
            defense_cache_capacity: DEFAULT_DEFENSE_CACHE_CAPACITY,
        };
        let srv = WorkerHttpServer::start("127.0.0.1:0", cfg).unwrap();
        let attached_commit = srv
            .attach_stapled_model("Ternary-Bonsai-2-2B", Arc::clone(&model))
            .unwrap();
        srv.set_vrf_master_seed([0x6Du8; 32]);
        let client = HttpWorkerClient::new(srv.base_url());

        // 1. Two consecutive `GET /v1/chat/vrf_commit` MUST return distinct single-use
        //    `vrf_seq` and distinct `vrf_server_commit_hex` while reusing cached `model_commitment`.
        let vrf_info = client.chat_vrf_commit().unwrap();
        let vrf_info_2 = client.chat_vrf_commit().unwrap();
        assert_eq!(vrf_info.model, "Ternary-Bonsai-2-2B");
        assert_ne!(vrf_info.vrf_seq, vrf_info_2.vrf_seq);
        assert_ne!(vrf_info.vrf_server_commit_hex, vrf_info_2.vrf_server_commit_hex);
        let expected_model_commit = hex_decode_fixed::<32>(&vrf_info.model_commitment_hex).unwrap();
        assert_eq!(expected_model_commit, attached_commit);
        let expected_server_commit = bonsai_model::four_russians_sumcheck::VrfServerCommitment(
            hex_decode_fixed::<32>(&vrf_info.vrf_server_commit_hex).unwrap(),
        );

        // 1b. Negative (`F1.1c`): omitting `client_nonce_hex` on `prove_mode: "stapled"` -> 400!
        let missing_nonce_req = ChatCompletionsRequest {
            model: "Ternary-Bonsai-2-2B".to_string(),
            messages: vec![ChatMessage {
                role: "user".to_string(),
                content: "Missing client nonce must fail".to_string(),
            }],
            max_tokens: Some(1),
            temperature_q16: Some(65_536),
            prove_mode: Some("stapled".to_string()),
            vrf_seq: Some(vrf_info.vrf_seq),
            client_nonce_hex: None,
            step_index: Some(0),
            include_ziv_bf16_cert: Some(false),
            include_scale_tables: None,
        };
        let err_missing = client
            .chat_completions(&missing_nonce_req)
            .expect_err("omitting client_nonce_hex under prove_mode=stapled MUST be rejected");
        assert!(err_missing.to_string().contains("400"), "{err_missing}");

        // 2. Client requests `POST /v1/chat/completions` with `prove_mode: "stapled"` + Ziv bf16 cert.
        let client_nonce = [0x91u8; 32];
        let req = ChatCompletionsRequest {
            model: "Ternary-Bonsai-2-2B".to_string(),
            messages: vec![ChatMessage {
                role: "user".to_string(),
                content: "Verify this ternary inference step!".to_string(),
            }],
            max_tokens: Some(1),
            temperature_q16: Some(65_536),
            prove_mode: Some("stapled".to_string()),
            vrf_seq: Some(vrf_info.vrf_seq),
            client_nonce_hex: Some(hex_encode(&client_nonce)),
            step_index: Some(0),
            include_ziv_bf16_cert: Some(true),
            include_scale_tables: None,
        };
        // The client replays with its own commitment of the model, never the advertised one.
        let committed = crate::bonsai_engine::StapledReplayModel::commit(&model).unwrap();
        assert_eq!(committed.model_commitment(), expected_model_commit);
        let run_cfg = crate::bonsai_engine::BonsaiRunConfig::default();
        let fresh_replay = |r: &ChatCompletionsRequest| {
            let tokens = model.tokenize_text(&format_chat_messages_for_tokenizer(&r.messages));
            crate::bonsai_engine::StapledReplayVerifier::new(
                &committed,
                &run_cfg,
                &tokens,
                chat_messages_prompt_digest(&r.messages),
            )
            .unwrap()
        };
        let mut tab = crate::bonsai_engine::TabTickSession::ephemeral_os_seeded(16, 25).unwrap();
        let mut replay = fresh_replay(&req);
        // Drop the first answer after proof generation. Only exact
        // redelivery can now succeed because the draw has been consumed.
        srv.state.drop_chat_reply.store(true, Ordering::SeqCst);
        let (resp, verdicts) = client
            .chat_completions_verified_and_pay(
                &req,
                &mut replay,
                client_nonce,
                expected_server_commit,
                &mut tab,
            )
            .unwrap();
        assert!(!srv.state.drop_chat_reply.load(Ordering::SeqCst));
        {
            let slot = srv.state.chat_slot.lock().unwrap();
            assert_eq!(slot.as_ref().unwrap().bytes, serde_json::to_vec(&resp).unwrap());
        }
        assert_eq!(resp.prove_mode, "stapled");
        assert_eq!(verdicts.len(), 1);
        assert!(verdicts[0].proves_whole_pass());
        assert_eq!(resp.selected_token, verdicts[0].selected_token());
        let bundle = crate::verifiable_math::StapledInferenceBundle::from_bytes(
            &BASE64.decode(resp.stapled_bundle_b64.as_deref().unwrap()).unwrap(),
        )
        .unwrap();
        // Includes `lm_head`, so the final logits and VRF probabilities are proved; the scale
        // tables stayed with the worker.
        assert_eq!(bundle.projections.len(), model.worker_weights(false, true).len());
        assert!(bundle.projections.iter().all(|r| !r.proof.ships_scale_table()));
        assert!(resp.ziv_bf16_cert.is_some());
        assert_eq!(tab.released_ticks(), 1);
        assert_eq!(tab.blocked_on_tamper(), 0);

        // 2b. Negative (`F1.1c`): replaying the consumed `vrf_seq` MUST return 409 Conflict!
        let err_replay = client
            .chat_completions(&req)
            .expect_err("replaying consumed single-use vrf_seq MUST be rejected with 409");
        assert!(err_replay.to_string().contains("409"), "{err_replay}");

        // 3. Server attempts to silently reroll its VRF server nonce for `vrf_info_2` AFTER
        //    committing -> client refuses verification and releases 0 PayWord ticks!
        let expected_server_commit_2 = bonsai_model::four_russians_sumcheck::VrfServerCommitment(
            hex_decode_fixed::<32>(&vrf_info_2.vrf_server_commit_hex).unwrap(),
        );
        srv.tamper_issued_vrf_nonce(vrf_info_2.vrf_seq, [0xEEu8; 32]);
        let mut req2 = req.clone();
        req2.vrf_seq = Some(vrf_info_2.vrf_seq);
        let mut replay2 = fresh_replay(&req2);
        let err = client
            .chat_completions_verified_and_pay(
                &req2,
                &mut replay2,
                client_nonce,
                expected_server_commit_2, // Client holds the ORIGINAL pre-committed server_commit!
                &mut tab,
            )
            .expect_err("rerolled server VRF nonce MUST be refused before PayWord tick release");
        assert!(err.to_string().contains("stapled proof rejected"), "{err}");
        assert_eq!(tab.released_ticks(), 1, "0 PayWord ticks released on VRF reroll");
        assert_eq!(tab.blocked_on_tamper(), 1);

        // 4. Negative (`F1.1e`): a tampered response claiming a different `selected_token` than
        //    its valid `DRGSTPL1` bundle MUST fail BEFORE releasing a PayWord tick (0 ticks burned!).
        let mut bad_resp = resp.clone();
        bad_resp.selected_token ^= 1;
        let mut replay4 = fresh_replay(&req);
        let err_mismatch = HttpWorkerClient::verify_chat_response_and_pay(
            &req,
            bad_resp,
            &mut replay4,
            client_nonce,
            expected_server_commit,
            &mut tab,
        )
        .expect_err("selected_token mismatch MUST fail BEFORE burning a PayWord tick");
        assert!(err_mismatch.to_string().contains("selected_token disagrees"), "{err_mismatch}");
        assert_eq!(tab.released_ticks(), 1, "0 PayWord ticks burned on selected_token mismatch");
        assert_eq!(tab.blocked_on_tamper(), 2);

        // 4b. The same valid response replayed against a different conversation is refused.
        let mut other_req = req.clone();
        other_req.messages[0].content.push('?');
        let mut replay_other = fresh_replay(&other_req);
        assert!(HttpWorkerClient::verify_chat_response_and_pay(
            &req,
            resp.clone(),
            &mut replay_other,
            client_nonce,
            expected_server_commit,
            &mut tab,
        )
        .is_err());
        assert_eq!(tab.released_ticks(), 1);
        assert_eq!(tab.blocked_on_tamper(), 3);

        // 5. Multi-token (`max_tokens = 2`) proves & replays EVERY generated step!
        let vrf_info_3 = client.chat_vrf_commit().unwrap();
        let expected_server_commit_3 = bonsai_model::four_russians_sumcheck::VrfServerCommitment(
            hex_decode_fixed::<32>(&vrf_info_3.vrf_server_commit_hex).unwrap(),
        );
        let mut req3 = req.clone();
        req3.vrf_seq = Some(vrf_info_3.vrf_seq);
        req3.max_tokens = Some(2);
        let mut replay3 = fresh_replay(&req3);
        let (resp3, verdicts3) = client
            .chat_completions_verified_and_pay(
                &req3,
                &mut replay3,
                client_nonce,
                expected_server_commit_3,
                &mut tab,
            )
            .unwrap();
        assert_eq!(verdicts3.len(), 2);
        assert!(verdicts3.iter().all(|v| v.proves_whole_pass()));
        assert_eq!(resp3.step_bundles_b64.len(), 2);
        assert_eq!(tab.released_ticks(), 2);

        for later_step in [false, true] {
            let mut malformed = resp3.clone();
            if later_step {
                malformed.step_bundles_b64[1] = BASE64.encode(b"invalid bundle");
            } else {
                malformed.stapled_bundle_b64 = Some("!".into());
            }
            let before = tab.blocked_on_tamper();
            assert!(HttpWorkerClient::verify_chat_response_and_pay(
                &req3, malformed, &mut fresh_replay(&req3), client_nonce,
                expected_server_commit_3, &mut tab,
            ).is_err());
            assert_eq!(tab.blocked_on_tamper(), before + 1);
            assert_eq!(tab.released_ticks(), 2);
        }
    }

    #[test]
    fn http_chat_completions_algebraic3_prove_stapled_end_to_end_and_tamper_blocks_shielded_payword() {
        use std::time::Instant;
        use dark_pouw::xof::SeedSource;

        // 1. Export a real `Algebraic3` GGUF v3 (`ChunkedPowerRetentionP2` + `BpMaxP4` +
        //    `BilinearGlu` + `TaperNorm`) and reload it through `BonsaiGgufModel::load`.
        let dir = tempfile::tempdir().unwrap();
        let gguf_path = dir.path().join("bonsai_algebraic3_http.gguf");
        let mut seed = 0xA16E_4779u64;
        let synth = crate::bonsai_engine::tests::synth_algebraic3_model(false, &mut seed);
        let _ref_alg = crate::bonsai_engine::tests::export_model_as_algebraic_gguf(&synth, &gguf_path);
        let model = Arc::new(crate::bonsai_engine::BonsaiGgufModel::load(&gguf_path, false).unwrap());
        assert!(model.is_algebraic());
        assert!(model.uses_power_retention());

        let cfg = WorkerServerConfig {
            program_id: Address::new_unique(),
            model_id: 89,
            worker_keypair: Keypair::new(),
            weights: tiny_worker_weights(),
            extra_matrices: Vec::new(),
            security: SecurityTier::Everyday80,
            stream_params_override: Some(StreamParams::insecure_test(256)),
            cluster_genesis: [0u8; 32],
            crs_epoch: 0,
            fee_per_prompt: 0,
            rpc_url: None,
            ed448_signer: None,
            defense_cache_capacity: DEFAULT_DEFENSE_CACHE_CAPACITY,
        };
        let srv = WorkerHttpServer::start("127.0.0.1:0", cfg).unwrap();
        let attached_commit = srv
            .attach_stapled_model("Bonsai-2B-Algebraic3", Arc::clone(&model))
            .unwrap();
        let client = HttpWorkerClient::new(srv.base_url());

        let committed = crate::bonsai_engine::StapledReplayModel::commit(&model).unwrap();
        assert_eq!(committed.model_commitment(), attached_commit);
        let run_cfg = crate::bonsai_engine::BonsaiRunConfig::default();
        fn fresh_replay<'a>(
            model: &crate::bonsai_engine::BonsaiGgufModel,
            m: &'a crate::bonsai_engine::StapledReplayModel<'a>,
            run_cfg: &crate::bonsai_engine::BonsaiRunConfig,
            r: &ChatCompletionsRequest,
        ) -> crate::bonsai_engine::StapledReplayVerifier<'a> {
            let tokens = model.tokenize_text(&format_chat_messages_for_tokenizer(&r.messages));
            crate::bonsai_engine::StapledReplayVerifier::new(
                m,
                run_cfg,
                &tokens,
                chat_messages_prompt_digest(&r.messages),
            )
            .unwrap()
        }

        // 2. Live HTTP `/v1/chat/completions` (`--prove=stapled`, `max_tokens=2`, scale tables
        //    elided by default) metered with OS-seeded `DRGPOOL5` `ShieldedPayWord`!
        let vrf_info = client.chat_vrf_commit().unwrap();
        assert_eq!(vrf_info.model, "Bonsai-2B-Algebraic3");
        let expected_server_commit = bonsai_model::four_russians_sumcheck::VrfServerCommitment(
            hex_decode_fixed::<32>(&vrf_info.vrf_server_commit_hex).unwrap(),
        );
        let client_nonce = SeedSource::OsEntropy.draw(b"http-alg3-stapled/client-nonce");
        let req = ChatCompletionsRequest {
            model: "Bonsai-2B-Algebraic3".to_string(),
            messages: vec![ChatMessage {
                role: "user".to_string(),
                content: "Run Algebraic3 PowerRetention+BpMaxP4+BilinearGlu stapled!".to_string(),
            }],
            max_tokens: Some(2),
            temperature_q16: Some(65_536),
            prove_mode: Some("stapled".to_string()),
            vrf_seq: Some(vrf_info.vrf_seq),
            client_nonce_hex: Some(hex_encode(&client_nonce)),
            step_index: Some(0),
            include_ziv_bf16_cert: Some(false),
            include_scale_tables: None,
        };

        let mut shielded_tab =
            crate::bonsai_engine::TabTickSession::ephemeral_shielded_pool5_os_seeded(16, 50, 10_000)
                .unwrap();
        assert!(shielded_tab.is_shielded_pool5());

        let t_http = Instant::now();
        let raw_resp = client.chat_completions(&req).unwrap();
        let http_prove_ms = t_http.elapsed().as_secs_f64() * 1e3;

        let t_verify = Instant::now();
        let mut replay = fresh_replay(&model, &committed, &run_cfg, &req);
        let (resp, verdicts) = HttpWorkerClient::verify_chat_response_and_pay(
            &req,
            raw_resp,
            &mut replay,
            client_nonce,
            expected_server_commit,
            &mut shielded_tab,
        )
        .unwrap();
        let verify_replay_ms = t_verify.elapsed().as_secs_f64() * 1e3;

        assert_eq!(resp.prove_mode, "stapled");
        assert_eq!(verdicts.len(), 2);
        assert!(verdicts.iter().all(|v| v.proves_whole_pass()));
        assert_eq!(resp.step_bundles_b64.len(), 2);
        let b0_wire = BASE64.decode(resp.stapled_bundle_b64.as_deref().unwrap()).unwrap();
        let b0 = crate::verifiable_math::StapledInferenceBundle::from_bytes(&b0_wire).unwrap();
        assert_eq!(b0.projections.len(), model.worker_weights(false, true).len());
        assert!(b0.projections.iter().all(|r| !r.proof.ships_scale_table()));
        assert_eq!(shielded_tab.released_ticks(), 1);
        assert_eq!(shielded_tab.verified_ticks(), 1);
        assert_eq!(shielded_tab.accrued_payout().unwrap(), 50);
        assert_eq!(shielded_tab.blocked_on_tamper(), 0);
        eprintln!(
            "HTTP Algebraic3 --prove=stapled (2 steps, {} projs/step, elided scales): http_prove={http_prove_ms:.1}ms replay_verify={verify_replay_ms:.1}ms step0_bundle={}B",
            b0.projections.len(),
            b0_wire.len()
        );

        // 3. Negative: cross-regime replay against stock Bonsai (identical `PTQ1_0` weights &
        //    `model_commitment`) MUST fail and release 0 `ShieldedPayWord` ticks!
        let mut stock_twin = (*model).clone();
        stock_twin.algebraic = bonsai_model::AlgebraicProfile::stock(&stock_twin.config);
        for lw in &mut stock_twin.layers {
            lw.attn_norm_mode = bonsai_model::NormMode::RmsNorm;
            lw.post_norm_mode = bonsai_model::NormMode::RmsNorm;
            lw.ffn_mode = bonsai_model::FfnMode::SwiGlu;
            lw.mixer_mode = match lw.mixer {
                crate::bonsai_engine::BonsaiMixerWeights::Gdn(_) => bonsai_model::MixerMode::Gdn,
                crate::bonsai_engine::BonsaiMixerWeights::FullAttn(_) => bonsai_model::MixerMode::SoftmaxGqa,
            };
        }
        let stock_committed = crate::bonsai_engine::StapledReplayModel::commit(&stock_twin).unwrap();
        assert_eq!(stock_committed.model_commitment(), committed.model_commitment());
        let mut stock_replay = fresh_replay(&model, &stock_committed, &run_cfg, &req);
        let cross_err = HttpWorkerClient::verify_chat_response_and_pay(
            &req,
            resp.clone(),
            &mut stock_replay,
            client_nonce,
            expected_server_commit,
            &mut shielded_tab,
        )
        .expect_err("stock verifier MUST reject Algebraic3 stapled HTTP response");
        assert!(cross_err.to_string().contains("stapled proof rejected"), "{cross_err}");
        assert_eq!(shielded_tab.released_ticks(), 1, "0 ShieldedPayWord ticks burned on cross-regime mismatch");
        assert_eq!(shielded_tab.blocked_on_tamper(), 1);

        // 4. Negative: worker rerolls pre-committed VRF nonce -> client blocks BEFORE releasing tick!
        let vrf_info_2 = client.chat_vrf_commit().unwrap();
        let expected_server_commit_2 = bonsai_model::four_russians_sumcheck::VrfServerCommitment(
            hex_decode_fixed::<32>(&vrf_info_2.vrf_server_commit_hex).unwrap(),
        );
        srv.tamper_issued_vrf_nonce(vrf_info_2.vrf_seq, [0xD3u8; 32]);
        let mut req2 = req.clone();
        req2.vrf_seq = Some(vrf_info_2.vrf_seq);
        req2.max_tokens = Some(1);
        let mut replay2 = fresh_replay(&model, &committed, &run_cfg, &req2);
        let err_reroll = client
            .chat_completions_verified_and_pay(
                &req2,
                &mut replay2,
                client_nonce,
                expected_server_commit_2,
                &mut shielded_tab,
            )
            .expect_err("rerolled VRF nonce on Algebraic3 MUST fail before releasing ShieldedPayWord tick");
        assert!(err_reroll.to_string().contains("stapled proof rejected"), "{err_reroll}");
        assert_eq!(shielded_tab.released_ticks(), 1);
        assert_eq!(shielded_tab.blocked_on_tamper(), 2);
    }

    #[test]
    fn http_bsgs_everyday80_8x4_epoch_pir_case_a_defense_and_shielded_payword() {
        use std::time::Instant;
        use dark_pouw::stream_reinspire::{
            BsgsSubringConfig, BsgsSubringResponse, BsgsSubringServerLayer, BsgsSubringSession,
            BSGS_SKETCH_TAU,
        };
        use dark_pouw::xof::SeedSource;

        let dim_k = 128u32;
        let dim_n = 128u32;
        // Non-toy production `Everyday80` (`n = 2048, d_feat = 32, 8x4 BSGS, T = 64` time-slots)!
        let cfg = WorkerServerConfig {
            program_id: Address::new_unique(),
            model_id: 91,
            worker_keypair: Keypair::new(),
            weights: tiny_worker_weights(),
            extra_matrices: Vec::new(),
            security: SecurityTier::Everyday80,
            stream_params_override: None,
            cluster_genesis: [0u8; 32],
            crs_epoch: 0,
            fee_per_prompt: 0,
            rpc_url: None,
            ed448_signer: None,
            defense_cache_capacity: DEFAULT_DEFENSE_CACHE_CAPACITY,
        };
        let srv = WorkerHttpServer::start("127.0.0.1:0", cfg).unwrap();
        let client = HttpWorkerClient::new(srv.base_url());
        let bsgs_cfg = srv.bsgs_config();
        assert_eq!(bsgs_cfg, BsgsSubringConfig::everyday80());
        assert_eq!((bsgs_cfg.n, bsgs_cfg.d_feat, bsgs_cfg.b1, bsgs_cfg.b2, bsgs_cfg.t_slots()), (2048, 32, 8, 4, 64));

        let local_w = tiny_worker_weights();
        let iw = local_w.to_int_weight("bsgs-ev80-http").unwrap();
        let (local_srv, local_mask, sketch) = BsgsSubringServerLayer::setup_and_build_sketch(
            &bsgs_cfg,
            &STREAM_CRS,
            0,
            &iw,
            &SeedSource::OsEntropy,
        )
        .unwrap();
        assert_eq!(sketch.probes(), BSGS_SKETCH_TAU);

        // 1. Stage ONE real `Everyday80` 8x4 BSGS epoch (`T = 64` slots).
        let session = BsgsSubringSession::new(&bsgs_cfg, &STREAM_CRS, &SeedSource::OsEntropy).unwrap();
        let ksk_bytes = session.ksk().to_bytes(&bsgs_cfg);
        let t_stage = Instant::now();
        let stage_resp = client
            .stage_bsgs_session(&BsgsSessionStageRequest {
                session_id: "bsgs-ev80-ep-1".to_string(),
                matrix_idx: 0,
                ksk_b64: BASE64.encode(&ksk_bytes),
                tab_hex: None,
                min_slot: None,
                payer_sig_hex: None,
            })
            .unwrap();
        let stage_ms = t_stage.elapsed().as_secs_f64() * 1e3;
        let (lp, mask) = stage_resp.to_layer_and_mask(&bsgs_cfg, &STREAM_CRS, 0).unwrap();
        assert_eq!(lp, local_srv.public);
        assert_eq!(mask, local_mask);
        assert_eq!(stage_resp.t_slots, 64);

        // 2. Run two disjoint multi-row slices (`[0..4)` and `[4..10)`) gated by `ShieldedPayWord`!
        let mut shielded_tab =
            crate::bonsai_engine::TabTickSession::ephemeral_shielded_pool5_os_seeded(64, 75, 20_000)
                .unwrap();
        let client_sk = ed25519_dalek::SigningKey::from_bytes(
            &SeedSource::OsEntropy.draw(b"http-bsgs-ev80/client-ed25519"),
        );
        let mut ed448_seed = [0u8; 57];
        let s_hi = SeedSource::OsEntropy.draw(b"http-bsgs-ev80/qauth-hi");
        let s_lo = SeedSource::OsEntropy.draw(b"http-bsgs-ev80/qauth-lo");
        ed448_seed[..32].copy_from_slice(&s_hi);
        ed448_seed[32..].copy_from_slice(&s_lo[..25]);
        let client_qauth_sk = Ed448SigningKey::from_seed(ed448_seed);
        let worker_pk = srv.worker_ed25519_pubkey();
        let worker_pq_pin = srv.worker_public_keys().mldsa44_pk_hash();
        let ksk_root = session.ksk().dispute58_ksk_root().unwrap();

        let mut slice_timings_ms = Vec::new();
        let mut shifted_receipt = None;
        for (seq, (row_offset, active_rows)) in [(0usize, 4usize), (4usize, 6usize)].into_iter().enumerate() {
            let x: Vec<i8> = (0..active_rows * dim_k as usize)
                .map(|i| (((i * 13 + seq * 7) % 5) as i8) - 2)
                .collect();
            let (q, pending) = session.query_slice(&lp, &x, row_offset, active_rows).unwrap();
            let q_root = q.dispute58_query_root().unwrap();
            let auth = crate::stream_dispute::SignedStreamQueryAuth::sign_roots(
                UNBILLED_TAB,
                seq as u64,
                q_root,
                ksk_root,
                200,
                0,
                &client_sk,
            );
            let qauth = WorkerQueryAuth::sign(
                UNBILLED_TAB,
                seq as u64,
                q_root,
                ksk_root,
                200,
                0,
                &client_qauth_sk,
            );
            let t_q = Instant::now();
            let qresp = client
                .query_bsgs_slice(&BsgsQueryRequest {
                    session_id: "bsgs-ev80-ep-1".to_string(),
                    matrix_idx: 0,
                    row_offset,
                    active_rows,
                    b_packed: q.b_packed,
                    tab_hex: None,
                    seq: seq as u64,
                    fee: 0,
                    min_slot: 200,
                    qauth_hex: Some(hex_encode(&qauth.to_bytes())),
                })
                .unwrap();
            slice_timings_ms.push(t_q.elapsed().as_secs_f64() * 1e3);

            let signed_rcpt =
                SignedStreamReceipt::from_bytes(&BASE64.decode(&qresp.signed_receipt_b64).unwrap())
                    .unwrap();
            let expected_packed_m_rows = encode_packed_m_rows(
                active_rows as u32,
                Some(CaseASubringShift {
                    ring_n: bsgs_cfg.n,
                    d_feat: bsgs_cfg.d_feat,
                    slice_offset: row_offset,
                }),
            )
            .unwrap();
            assert_eq!(signed_rcpt.receipt.m_rows, expected_packed_m_rows);
            let bsgs_resp = BsgsSubringResponse {
                row_offset: qresp.row_offset,
                active_rows: qresp.active_rows,
                n_cols: qresp.n_cols,
                b_star: qresp.b_star,
            };
            let y_root = hex_decode_fixed::<32>(&qresp.y_root_hex).unwrap();
            let env = crate::verified_receipt::BsgsVerifiableResponse {
                response: &bsgs_resp,
                y_root,
            };
            let expected = crate::verified_receipt::ReceiptExpectation {
                expected_worker_pk: worker_pk,
                expected_model_id: 91,
                expected_matrix_idx: 0,
                expected_m_rows: expected_packed_m_rows,
                non_zero_mldsa44_pin: worker_pq_pin,
                max_slot_skew: 16,
            };
            let vr = crate::verified_receipt::VerifiedReceipt::verify(
                &signed_rcpt,
                expected,
                &auth,
                &env,
                &crate::slot_clock::SlotClock::manual(200),
            )
            .unwrap();
            let (clear, sk_pass) = crate::verified_receipt::sketch_verify_bsgs(
                &session,
                pending,
                &lp,
                &bsgs_resp,
                y_root,
                &mask,
                &sketch,
            )
            .unwrap();
            for r in 0..active_rows {
                for j in 0..dim_n as usize {
                    let mut want = 0i64;
                    for i in 0..dim_k as usize {
                        want += i64::from(x[r * dim_k as usize + i]) * i64::from(iw.w[i * dim_n as usize + j]);
                    }
                    assert_eq!(clear[r * dim_n as usize + j], want);
                }
            }
            shielded_tab.release_verified_tick(vr, sk_pass).unwrap();
            if row_offset > 0 {
                shifted_receipt = Some((signed_rcpt, bsgs_resp, y_root, row_offset));
            }
        }
        assert_eq!(shielded_tab.released_ticks(), 2);
        assert_eq!(shielded_tab.accrued_payout().unwrap(), 150);
        assert_eq!(session.sk_reads(), 2);
        eprintln!(
            "HTTP Everyday80 8x4 BsgsSubringEngine (n=2048, d_feat=32, T=64, 128x128): ksk={}B stage={stage_ms:.1}ms slice[0..4]={:.1}ms slice[4..10]={:.1}ms speedup={:.1}x",
            ksk_bytes.len(),
            slice_timings_ms[0],
            slice_timings_ms[1],
            stage_resp.digit_ntt_speedup_vs_s4_r8
        );

        // 3. Verify `CaseASubringShift` defense retention for shifted slice `[4..10)`.
        {
            use dreggference_wire::col_dispute::dispute58::{init_dispute_state, OpenDisputeParams};
            let (rcpt, resp_s, y_r, row_off) = shifted_receipt.unwrap();
            let mut st = vec![0u8; DISPUTE58_STATE_LEN];
            init_dispute_state(
                &mut st,
                &OpenDisputeParams {
                    bump: 0,
                    scale_mode: ScaleMode::ColMaxNorm7Int,
                    scale_shift_s: 0,
                    receipt_digest: rcpt.receipt.digest(sha256),
                    worker: worker_pk,
                    challenger: [0xA7; 32],
                    source_record: [0u8; 32],
                    w_matrix_root: hex_decode_fixed::<32>(&stage_resp.w_mat_root_hex).unwrap(),
                    h_matrix_root: hex_decode_fixed::<32>(&stage_resp.h0_mat_root_hex).unwrap(),
                    query_root: rcpt.receipt.query_root,
                    ksk_root: rcpt.receipt.ksk_root,
                    y_root: y_r,
                    b_star_root: rcpt.receipt.b_star_root,
                    m_rows: rcpt.receipt.m_rows,
                    dim_k,
                    dim_n,
                    case_a_len: stage_resp.case_a_len,
                },
                Some((2, 9, resp_s.b_star[2 * dim_n as usize + 9])),
                250,
            )
            .unwrap();
            let (def, model_c) = srv
                .dispute58_defense_for_case_state(&st)
                .unwrap()
                .expect("Everyday80 BSGS worker MUST retain CaseASubringShift defense");
            assert_eq!(def.m_rows, 6);
            assert_eq!(def.y_tree.root(), y_r);
            assert_eq!(
                model_c.h_mat_root(),
                hex_decode_fixed::<32>(&stage_resp.h0_mat_root_hex).unwrap()
            );
            assert_eq!(
                dreggference_wire::col_dispute::dispute58::read_case_a_shift(&st).unwrap(),
                Some(CaseASubringShift {
                    ring_n: 2048,
                    d_feat: 32,
                    slice_offset: row_off,
                })
            );
        }

        // 4. Arm worker tamper on slice `[10..12)` -> pre-decrypt 3-probe sketch rejects with
        //    `sk_reads` delta == 0 and 0 `ShieldedPayWord` ticks released!
        srv.set_bsgs_cheat_cell(Some((1, 7)));
        let x_bad = vec![1i8; 2 * dim_k as usize];
        let (q_bad, pending_bad) = session.query_slice(&lp, &x_bad, 10, 2).unwrap();
        let qauth_bad = WorkerQueryAuth::sign(
            UNBILLED_TAB,
            2,
            q_bad.dispute58_query_root().unwrap(),
            ksk_root,
            200,
            0,
            &client_qauth_sk,
        );
        let qresp_bad = client
            .query_bsgs_slice(&BsgsQueryRequest {
                session_id: "bsgs-ev80-ep-1".to_string(),
                matrix_idx: 0,
                row_offset: 10,
                active_rows: 2,
                b_packed: q_bad.b_packed,
                tab_hex: None,
                seq: 2,
                fee: 0,
                min_slot: 200,
                qauth_hex: Some(hex_encode(&qauth_bad.to_bytes())),
            })
            .unwrap();
        let bsgs_resp_bad = BsgsSubringResponse {
            row_offset: qresp_bad.row_offset,
            active_rows: qresp_bad.active_rows,
            n_cols: qresp_bad.n_cols,
            b_star: qresp_bad.b_star,
        };
        let y_root_bad = hex_decode_fixed::<32>(&qresp_bad.y_root_hex).unwrap();
        let reads_before = session.sk_reads();
        let err = crate::verified_receipt::sketch_verify_bsgs(
            &session,
            pending_bad,
            &lp,
            &bsgs_resp_bad,
            y_root_bad,
            &mask,
            &sketch,
        )
        .expect_err("tampered Everyday80 HTTP BSGS slice must fail pre-decrypt 3-probe sketch");
        assert_eq!(err, dark_pouw::stream_reinspire::StreamReject::Direct);
        assert_eq!(session.sk_reads(), reads_before, "sk_reads delta MUST be 0 on tamper");
        assert!(sketch.is_retired());
        shielded_tab.record_tamper_blocked();
        assert_eq!(shielded_tab.released_ticks(), 2);
        assert_eq!(shielded_tab.blocked_on_tamper(), 1);
    }
}
