//! The dead drop over the network: an immutable-epoch [`EpochBoardManager`] replica behind an
//! HTTP/1.1 server (`dragon_dead_drop serve`) and an optional `dregg-onion` (`DRGHOR01` + `DRGCONV01`
//! + `DRGSTMP2`) 3-hop post-quantum anonymous conveyor gateway.
//!
//! | route | request body | response body |
//! |---|---|---|
//! | `GET /epoch-meta` | | JSON [`EpochMeta`] (open epoch shape + `frozen_epochs`; no occupancy) |
//! | `POST /post` | `DRGSLOT1 \|\| epoch_le8 \|\| slot_le8 \|\| payload` (replicated, write-once) or a bare payload (single replica), wrapped as `DRGDEP01 \|\| credential_len_le4 \|\| credential \|\| ...` when admission is configured | [`Receipt`] (48 bytes) into open epoch `E` |
//! | `POST /seal`, `/sync-state`, `/sync-quarantine` | `DRGROLL1 \|\| admin_token_32 \|\| ...` | this replica's operator only: seal, state fence, quarantined conflicts |
//! | `POST /sync-digests`, `/sync-fetch`, `/sync-merge` | `DRGROLL1 \|\| sync_token_32 \|\| ...` | reconciliation data plane; merges only while sealed |
//! | `POST /rollover` | `DRGROLL1 \|\| admin_token_32 [\|\| state_digest_32]` | JSON [`RolloverMeta`]; refuses `403` without the admin token, `409` when the fence digest differs |
//! | `POST /pir-dpf` | `epoch_le8 \|\| DpfKey` | board digest (32) + XOR of DPF-selected slots |
//! | `POST /pir-dpf-batch` | `epoch_le8 \|\| Q_le4 \|\| [len_le2 \|\| DpfKey]*`, `Q <= MAX_PIR_BATCH_QUERIES` | digest (32) + `Q_le4` + L2-tiled answers |
//! | `GET /hint-rlwe[?epoch=E]` | | compact 58-bit `StreamReinsPIRe-PIR` `(A_1, A_2)` hint (`~29 KiB` for `4 KiB` slots) |
//! | `POST /pir-rlwe` | `epoch_le8 \|\| ksk_len_le4 \|\| KskUpload \|\| StreamQuery` | digest (32) + 58-bit packed `b*` |
//! | `POST /pir-xor?epoch=E` | selection bit-vector | board digest (32) + XOR of selected slots |
//!
//! When the replica has deposit admission configured, every `/pir-*` request body is wrapped in
//! the same `DRGDEP01` credential envelope as `/post`. PIR scans run on a bounded number of
//! concurrent permits and connections are capped; requests past either cap get `503`. Every
//! request runs under absolute wall-clock budgets ([`RequestDeadlines`]): one for the request
//! line and headers, one for the body proportional to its declared length, so a client that
//! dribbles bytes holds a connection for at most those budgets, not per read.
//!
//! ## Pickup admission
//!
//! All four TCP pickup kinds support raw requests on open deployments.
//! For paid boards use [`pickup_dpf_tcp_with_credentials`],
//! [`pickup_dpf_batch_tcp_with_credentials`] or
//! [`pickup_xor_tcp_with_credentials`] with one credential per replica.
//! [`pickup_rlwe_tcp_with_credential`] takes one credential for the one
//! server. Its public epoch hint is fetched without a charge.
//! A batch spends one credential per server per request. Validate ticket
//! epochs and destination paths before dispatch. A transport error can
//! occur after a charge.
//!
//! ## Operator tokens
//! Each replica has two distinct tokens: its own `admin` token (seal, rollover, state fence,
//! quarantine) and a `sync` token for the reconciliation data plane. The peer's operator, or a
//! coordinator acting for it, holds only the `sync` token, so it can diff, fetch and merge, but
//! cannot seal or roll this replica over, and merges are refused unless this replica's own
//! operator sealed the epoch.
//!
//! ## Replica agreement
//! Two-server PIR reconstructs `A(k0) xor B(k1)`, the target slot only when both boards are equal
//! everywhere. So: replicated posts pin each entry to a content-derived write-once slot
//! ([`crate::dead_drop::placement_slot`]) and need identical receipts from both replicas; the
//! two-server routes serve frozen epochs only; and [`rollover_replicated_with_admin_token`] seals
//! both replicas, reconciles them slot by slot and bucket by bucket, and freezes both under one
//! fence digest. A write that reached one replica only (a stray post, a timeout) is copied to the
//! other or, if it conflicts, masked on both boards with each replica keeping its own entry in an
//! operator-visible quarantine ([`quarantine_tcp`]); it never shifts another entry's slot, and no
//! pickup is gated on a whole-board digest, so no single write can make an epoch unreadable or
//! erase a receipted entry.
//!
//! ## Transport Anonymity & Reaction-Attack Closure
//! Raw TCP reveals client IP, pickup timing, and retry behavior. Wrapping posts and pickups inside
//! [`OnionDeadDropGateway`] routes requests through a 3-hop `DRGHOR01` HORNET conveyor with `R_2`
//! Fisher-Yates shuffling + tamper cover-fill, `DRGSTMP2` post-quantum ZK-Merkle relay-bound stamps,
//! `SURB-AHDR` return onions, and [`FixedCadenceRetryPolicy`] so corrupting replicas gain `0` bits
//! of timing or reaction signal.
//!
//! ## Note discovery
//! A replica built [`Replica::with_discovery`] also runs a
//! [`DeadDropPirDirectory`](crate::dead_drop::discovery::DeadDropPirDirectory). Through the gateway,
//! senders deposit sealed fixed-size rows ([`onion_discovery_deposit`]) and recipients fetch their
//! epoch bucket from two replicas by DPF PIR ([`onion_discovery_pickup`]); neither replica learns
//! which bucket was read.
//!
//! ## First contact
//! [`Replica::with_handshake`] adds a second directory of `1,280 B` rows. A sender who knows only
//! a recipient's published static `ML-KEM-768 + Decaf448` key deposits one sealed capsule
//! ([`onion_handshake_deposit_replicated`]); the recipient fetches the bucket its key hashes to by
//! the same two-server DPF PIR ([`onion_handshake_pickup`]) and both ends hold a channel secret
//! for note discovery, with no rendezvous beforehand.

mod continuity;
pub use continuity::rollover_replicated_at;
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use chacha20poly1305::aead::{Aead, KeyInit, Payload};
use chacha20poly1305::{ChaCha20Poly1305, Nonce};
use dark_pouw::stream_reinspire::{
    pack_bits, unpack_bits, KskUpload, StreamParams, StreamQuery, StreamReinsPireProfile,
    Q_STREAM, STREAM_Q_BITS,
};
use dragons_breath_core::field::Xof;
use dregg_onion::conveyor::{
    pack_reply_data_cell, pack_sealed_e2e_data_cell, unpack_reply_cell, unpack_sealed_e2e_cell,
    CellClass, ConveyorConfig, ConveyorError, ConveyorFaults, CoverPayloadFormat, CoverReturnPool,
    EpochLockedPacer, LiveTcpConveyor, ManualTickClock, TcpConveyorClient,
};
use dregg_onion::hornet::{
    generate_worker_keypair, BackwardPacket, ClientCircuit, HornetError, RelayNode, SurbEnvelope,
    SurbState, WorkerKeypair, WorkerPublicKey, HOPS, SURB_ENVELOPE_LEN,
};
use dregg_onion::stamps::{
    BlindStamp, RelayStampVerifier, StampError, StampTier, MAX_BLIND_STAMP_WIRE_BYTES,
};
use dregg_tab::TabTickVerifier;
use serde_json::{json, Value};

use crate::dead_drop::discovery::{
    bucket_rows_of, handshake_buckets, open_first_contacts, recipient_pk_hash, seal_first_contact,
    BushelDiscoveryDrop, DeadDropPirDirectory, DiscoveryDirectoryManager, DiscoveryNote,
    FirstContactOffer, OpenedFirstContact, DISCOVERY_ROW_BYTES, HANDSHAKE_ROW_BYTES, SPILL_BUCKETS,
};
use crate::dead_drop::{
    content_address, dpf_depth_for, dpf_gen, open_slot, placement_slot, stream_pir_seed, xor_answer,
    xor_query, xor_reconstruct, Board, DeadDropError, DpfKey, EpochBoardManager, FrozenEpochBoard,
    QuarantinedSlot, Receipt, SlotMerge, StreamReinsPirePirClient, StreamReinsPirePirServer,
    StreamRlweHint, XorQuery, PLACEMENT_PROBES,
};
use sha2::{Digest, Sha256};
use crate::wire::os_random;

/// Per-read timeout of the HTTP client side.
const TIMEOUT: Duration = Duration::from_secs(60);
const MAX_HEADER: u64 = 8 << 10;
const MAX_RESPONSE: usize = 1 << 30;
const ROLLOVER_AUTH_MAGIC: &[u8; 8] = b"DRGROLL1";
const DEPOSIT_CREDENTIAL_MAGIC: &[u8; 8] = b"DRGDEP01";
const SLOT_POST_MAGIC: &[u8; 8] = b"DRGSLOT1";

/// Most DPF keys one `/pir-dpf-batch` request may carry.
pub const MAX_PIR_BATCH_QUERIES: usize = 64;
/// Default cap on concurrently served connections of one replica.
pub const DEFAULT_MAX_CONNECTIONS: usize = 256;
/// Default cap on concurrently running PIR scans of one replica.
pub const DEFAULT_MAX_PIR_INFLIGHT: usize = 8;
/// Idempotent re-sends of one replicated-post leg after a transport error.
const POST_LEG_RETRIES: usize = 3;
/// Requests that may wait for one RLWE server build at a time; more get `503`.
pub const MAX_RLWE_BUILD_WAITERS: usize = 4;

/// Absolute wall-clock budgets for one HTTP request on the replica. A per-read socket timeout is
/// not a deadline (a byte every `timeout - 1` keeps it alive forever), so every read and write
/// recomputes its timeout from the remaining budget and fails `TimedOut` once it is spent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RequestDeadlines {
    /// Request line and headers, counted from accept.
    pub head: Duration,
    /// Body (and response) budget: `transfer_base + len / min_bytes_per_s`, at most `transfer_max`.
    pub transfer_base: Duration,
    pub min_bytes_per_s: u64,
    pub transfer_max: Duration,
}

impl Default for RequestDeadlines {
    fn default() -> Self {
        RequestDeadlines {
            head: Duration::from_secs(10),
            transfer_base: Duration::from_secs(10),
            min_bytes_per_s: 64 << 10,
            transfer_max: Duration::from_secs(120),
        }
    }
}

impl RequestDeadlines {
    fn transfer(&self, len: usize) -> Duration {
        let rate = Duration::from_millis((len as u64).saturating_mul(1000) / self.min_bytes_per_s.max(1));
        self.transfer_base.saturating_add(rate).min(self.transfer_max)
    }
}

/// A reader over a socket that fails `TimedOut` once `deadline` has passed, and otherwise gives
/// each `read` only the time that remains.
struct DeadlineReader {
    stream: TcpStream,
    deadline: Instant,
}

fn deadline_remaining(deadline: Instant) -> io::Result<Duration> {
    match deadline.checked_duration_since(Instant::now()) {
        Some(d) if !d.is_zero() => Ok(d),
        _ => Err(io::Error::new(io::ErrorKind::TimedOut, "request deadline expired")),
    }
}

impl Read for DeadlineReader {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.stream.set_read_timeout(Some(deadline_remaining(self.deadline)?))?;
        self.stream.read(buf)
    }
}

/// `write_all` that gives up at `deadline` however slowly the peer drains the socket.
fn write_all_by(stream: &mut TcpStream, mut buf: &[u8], deadline: Instant) -> io::Result<()> {
    while !buf.is_empty() {
        stream.set_write_timeout(Some(deadline_remaining(deadline)?))?;
        match stream.write(buf) {
            Ok(0) => return Err(io::Error::new(io::ErrorKind::WriteZero, "peer closed")),
            Ok(n) => buf = &buf[n..],
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

fn is_timeout(e: &io::Error) -> bool {
    matches!(e.kind(), io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock)
}

/// Reconciliation scopes of `/sync-*`: the board and the two directories.
const SYNC_BOARD: u8 = 0;
const SYNC_NOTES: u8 = 1;
const SYNC_HANDSHAKE: u8 = 2;

#[derive(Debug)]
pub enum DropError {
    Io(io::Error),
    Board(DeadDropError),
    Http { status: u16, body: String },
    Protocol(&'static str),
    /// The two replicas disagree on an epoch's shape or on the outcome of a fenced rollover.
    ReplicaMismatch,
    Onion(ConveyorError),
    Hornet(HornetError),
    Stamp(StampError),
}

impl std::fmt::Display for DropError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for DropError {}
impl From<io::Error> for DropError {
    fn from(e: io::Error) -> Self {
        DropError::Io(e)
    }
}
impl From<DeadDropError> for DropError {
    fn from(e: DeadDropError) -> Self {
        DropError::Board(e)
    }
}
impl From<ConveyorError> for DropError {
    fn from(e: ConveyorError) -> Self {
        DropError::Onion(e)
    }
}
impl From<HornetError> for DropError {
    fn from(e: HornetError) -> Self {
        DropError::Hornet(e)
    }
}
impl From<StampError> for DropError {
    fn from(e: StampError) -> Self {
        DropError::Stamp(e)
    }
}

fn hex_digest(d: &[u8; 32]) -> String {
    d.iter().map(|x| format!("{x:02x}")).collect()
}

#[inline]
fn read_u16_le(buf: &[u8], off: usize) -> Option<u16> {
    let s = buf.get(off..off.checked_add(2)?)?;
    Some(u16::from_le_bytes([s[0], s[1]]))
}

#[inline]
fn read_u32_le(buf: &[u8], off: usize) -> Option<u32> {
    let s = buf.get(off..off.checked_add(4)?)?;
    Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

#[inline]
fn read_u64_le(buf: &[u8], off: usize) -> Option<u64> {
    let s = buf.get(off..off.checked_add(8)?)?;
    Some(u64::from_le_bytes([
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
    ]))
}

#[inline]
fn lock_board<T>(m: &Mutex<T>) -> Result<std::sync::MutexGuard<'_, T>, DeadDropError> {
    m.lock()
        .map_err(|_| DeadDropError::BadParams("internal replica lock poisoned"))
}

// ---------------------------------------------------------------------------------------------
// Server (Immutable Epoch Rollover + Batched L2-Tiled DPF-XOR + StreamReinsPIRe-PIR)
// ---------------------------------------------------------------------------------------------

struct CachedRlwe {
    /// [`Board::revision`] the server was built from (frozen boards never change).
    revision: u64,
    server: Arc<StreamReinsPirePirServer>,
    hint_bytes: Vec<u8>,
}

/// Optional admission control for public HTTP deposits. The credential travels in a `DRGDEP01`
/// envelope; successful stamps/ticks are spent before the payload enters the active board.
pub enum DepositAdmission {
    RelayStamp(Mutex<RelayStampVerifier>),
    TabTick(Mutex<TabTickVerifier>),
}

/// One replica's state supporting immutable epoch rollover (`epoch E-1` frozen for PIR pickup
/// while `epoch E` accepts `/post`s without ever rebuilding frozen hints or triggering `409`).
pub struct Replica {
    manager: Mutex<EpochBoardManager>,
    last_fence: Mutex<Option<(u64, [u8; 32])>>,
    /// This replica's own operator secret: `/seal`, `/rollover`, `/sync-state`,
    /// `/sync-quarantine`. Every remote operator route is refused while unset.
    admin_token: Option<[u8; 32]>,
    /// The reconciliation secret the peer side presents: `/sync-digests`, `/sync-fetch`,
    /// `/sync-merge`. Distinct from `admin_token`.
    sync_token: Option<[u8; 32]>,
    deposit_admission: Option<DepositAdmission>,
    /// Immutable frozen-epoch `StreamReinsPIRe-PIR` servers keyed by epoch (built at most once).
    rlwe_frozen: Mutex<BTreeMap<u64, Arc<CachedRlwe>>>,
    /// One RLWE server build at a time (frozen or active). Requests that miss the cache wait
    /// here holding no PIR permit, then re-check the cache, so concurrent cold requests for one
    /// epoch share one build.
    rlwe_build: Mutex<()>,
    /// Requests waiting on or running `rlwe_build`, capped at [`MAX_RLWE_BUILD_WAITERS`].
    rlwe_build_waiters: AtomicUsize,
    /// RLWE servers built so far.
    rlwe_builds: AtomicUsize,
    /// Active-epoch `StreamReinsPIRe-PIR` fallback (only when a client queries before rollover).
    rlwe_active: Mutex<Option<(u64, Arc<CachedRlwe>)>>,
    rlwe_params: StreamParams,
    /// Cap on precomputed unrolled NTT blocks per `StreamReinsPirePirServer` (`usize::MAX` = all).
    rlwe_max_precomputed_blocks: usize,
    /// Every PIR query as received: `kind` (1 XOR, 3 DPF, 4 RLWE), `u32` length, bytes.
    query_log: Option<Mutex<File>>,
    /// Optional note-discovery directory, rolled over together with the board.
    discovery: Option<Mutex<DiscoveryDirectoryManager>>,
    /// Optional first-contact directory, rolled over together with the board.
    handshake: Option<Mutex<DiscoveryDirectoryManager>>,
    /// Connections served right now, capped at `max_connections`.
    connections: AtomicUsize,
    max_connections: usize,
    /// PIR scans running right now, capped at `max_pir_inflight`.
    pir_inflight: AtomicUsize,
    max_pir_inflight: usize,
    deadlines: RequestDeadlines,
}

/// One admitted connection; gives its unit of `connections` back on drop, including on a panic
/// in the handler or a failed thread spawn.
struct ConnectionSlot(Arc<Replica>);

impl Drop for ConnectionSlot {
    fn drop(&mut self) {
        self.0.connections.fetch_sub(1, Ordering::AcqRel);
    }
}

/// A held unit of a counting limit; released on drop.
struct Permit<'a>(&'a AtomicUsize);

impl<'a> Permit<'a> {
    fn try_acquire(counter: &'a AtomicUsize, max: usize) -> Option<Self> {
        counter
            .try_update(Ordering::AcqRel, Ordering::Acquire, |n| (n < max).then_some(n + 1))
            .ok()
            .map(|_| Permit(counter))
    }
}

impl Drop for Permit<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Which bucketed directory of a replica a deposit or a PIR query is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DropDirectory {
    /// `256 B` note rows between parties who share a channel secret.
    Notes,
    /// `1,280 B` first-contact capsules to a recipient's published key.
    Handshake,
}

impl DropDirectory {
    /// Bytes of one row of this directory.
    pub const fn row_bytes(self) -> usize {
        match self {
            DropDirectory::Notes => DISCOVERY_ROW_BYTES,
            DropDirectory::Handshake => HANDSHAKE_ROW_BYTES,
        }
    }

    const fn deposit_op(self) -> u8 {
        match self {
            DropDirectory::Notes => ONION_OP_DISCOVERY_DEPOSIT,
            DropDirectory::Handshake => ONION_OP_HANDSHAKE_DEPOSIT,
        }
    }

    const fn pir_op(self) -> u8 {
        match self {
            DropDirectory::Notes => ONION_OP_DISCOVERY_PIR_DPF,
            DropDirectory::Handshake => ONION_OP_HANDSHAKE_PIR_DPF,
        }
    }
}

/// The HTTP status a board error maps to (`412` wrong epoch, `409` occupied or not sealed for a
/// merge, `503` sealed or busy).
fn board_status(e: &DeadDropError) -> u16 {
    match e {
        DeadDropError::PayloadTooLarge { .. } => 413,
        DeadDropError::EpochMismatch { .. } => 412,
        DeadDropError::Sealed | DeadDropError::Busy(_) => 503,
        DeadDropError::NotSealed => 409,
        DeadDropError::SlotOccupied { .. } | DeadDropError::BoardFull => 409,
        _ => 400,
    }
}

struct Reply {
    status: u16,
    body: Vec<u8>,
}

fn ok(body: Vec<u8>) -> Reply {
    Reply { status: 200, body }
}

fn fail(status: u16, m: impl std::fmt::Display) -> Reply {
    Reply { status, body: m.to_string().into_bytes() }
}

impl Replica {
    /// Construct a replica using production `Everyday80` (`n = 2048`, `29.0 KiB` hint on `4 KiB`
    /// boards) for `StreamReinsPIRe-PIR`.
    pub fn new(board: Board, query_log: Option<File>) -> Replica {
        Self::with_rlwe_params(board, query_log, StreamReinsPireProfile::Everyday80.params())
    }

    /// Construct a replica with custom [`StreamParams`] (e.g. `Standard128` or `insecure_test`).
    pub fn with_rlwe_params(
        board: Board,
        query_log: Option<File>,
        rlwe_params: StreamParams,
    ) -> Replica {
        Replica {
            manager: Mutex::new(EpochBoardManager::new(board)),
            last_fence: Mutex::new(None),
            admin_token: None,
            sync_token: None,
            deposit_admission: None,
            rlwe_frozen: Mutex::new(BTreeMap::new()),
            rlwe_build: Mutex::new(()),
            rlwe_build_waiters: AtomicUsize::new(0),
            rlwe_builds: AtomicUsize::new(0),
            rlwe_active: Mutex::new(None),
            rlwe_params,
            rlwe_max_precomputed_blocks: usize::MAX,
            query_log: query_log.map(Mutex::new),
            discovery: None,
            handshake: None,
            connections: AtomicUsize::new(0),
            max_connections: DEFAULT_MAX_CONNECTIONS,
            pir_inflight: AtomicUsize::new(0),
            max_pir_inflight: DEFAULT_MAX_PIR_INFLIGHT,
            deadlines: RequestDeadlines::default(),
        }
    }

    /// Replace the per-request wall-clock budgets of [`Self::serve`].
    pub fn with_request_deadlines(mut self, deadlines: RequestDeadlines) -> Self {
        self.deadlines = deadlines;
        self
    }

    /// Cap concurrently served connections (`503` past the cap) and concurrently running PIR
    /// scans (`503` past the cap).
    pub fn with_limits(mut self, max_connections: usize, max_pir_inflight: usize) -> Self {
        self.max_connections = max_connections.max(1);
        self.max_pir_inflight = max_pir_inflight.max(1);
        self
    }

    /// Cap the number of precomputed unrolled NTT blocks (`256 MiB`/block at `n=2048`) per epoch.
    pub fn with_max_precomputed_blocks(mut self, max_precomputed_blocks: usize) -> Self {
        self.rlwe_max_precomputed_blocks = max_precomputed_blocks;
        self
    }

    /// Enable the remote operator routes. `admin` is this replica's own operator secret (seal,
    /// rollover, state fence, quarantine); `sync` is what the reconciliation coordinator presents
    /// for the diff / fetch / merge data plane, and is the only token the peer side ever holds.
    /// The two must differ, or the peer's token would also seal and roll this replica over.
    /// Without this, every network operator route is refused; [`Self::rollover_direct`] remains
    /// local.
    pub fn with_admin_tokens(mut self, admin: [u8; 32], sync: [u8; 32]) -> Result<Self, DeadDropError> {
        if admin == sync {
            return Err(DeadDropError::BadParams("admin and sync tokens must differ"));
        }
        self.admin_token = Some(admin);
        self.sync_token = Some(sync);
        Ok(self)
    }

    /// Require one compact `DRGSTMP2` stamp per public HTTP `/post`.
    pub fn with_relay_stamp_admission(mut self, verifier: RelayStampVerifier) -> Self {
        self.deposit_admission = Some(DepositAdmission::RelayStamp(Mutex::new(verifier)));
        self
    }

    /// Require one fresh `DTIK0001` tick per public HTTP `/post`.
    pub fn with_tab_tick_admission(mut self, verifier: TabTickVerifier) -> Self {
        self.deposit_admission = Some(DepositAdmission::TabTick(Mutex::new(verifier)));
        self
    }

    /// The operator request body after `DRGROLL1 || token`, if the token equals `expected`.
    fn token_body<'b>(expected: Option<&[u8; 32]>, body: &'b [u8]) -> Option<&'b [u8]> {
        let expected = expected?;
        let head = ROLLOVER_AUTH_MAGIC.len() + expected.len();
        if body.len() < head || &body[..ROLLOVER_AUTH_MAGIC.len()] != ROLLOVER_AUTH_MAGIC {
            return None;
        }
        let diff = body[ROLLOVER_AUTH_MAGIC.len()..head]
            .iter()
            .zip(expected)
            .fold(0u8, |diff, (&actual, &wanted)| diff | (actual ^ wanted));
        (diff == 0).then_some(&body[head..])
    }

    /// Spend the `DRGDEP01` credential of a request when admission is configured; returns the
    /// request proper. Applies to `/post` and to every `/pir-*` route, so scanning the board costs
    /// the same credential as writing to it.
    fn admit<'b>(&self, body: &'b [u8]) -> Result<&'b [u8], Reply> {
        let Some(admission) = &self.deposit_admission else {
            return Ok(body);
        };
        if body.len() < 12 || &body[..8] != DEPOSIT_CREDENTIAL_MAGIC {
            return Err(fail(402, "admission credential required"));
        }
        let Some(credential_len) = read_u32_le(body, 8).map(|n| n as usize) else {
            return Err(fail(400, "malformed admission credential length"));
        };
        if credential_len > body.len().saturating_sub(12) {
            return Err(fail(400, "truncated admission credential"));
        }
        let credential = &body[12..12 + credential_len];
        let verdict = match admission {
            DepositAdmission::RelayStamp(verifier) => BlindStamp::from_bytes(credential)
                .map_err(|e| e.to_string())
                .and_then(|stamp| {
                    verifier
                        .lock()
                        .map_err(|_| "admission stamp verifier lock poisoned".to_string())?
                        .verify_and_spend_compact(&stamp, StampTier::StatelessDeadDropPir)
                        .map_err(|e| e.to_string())
                }),
            DepositAdmission::TabTick(verifier) => match verifier.lock() {
                Ok(mut verifier) => verifier
                    .verify_wire_tick(credential)
                    .map(|_| ())
                    .map_err(|e| e.to_string()),
                Err(_) => Err("admission tick verifier lock poisoned".to_string()),
            },
        };
        if let Err(e) = verdict {
            return Err(fail(402, format!("admission refused: {e}")));
        }
        Ok(&body[12 + credential_len..])
    }

    fn post_http(&self, body: &[u8]) -> Reply {
        let request = match self.admit(body) {
            Ok(r) => r,
            Err(reply) => return reply,
        };
        match self.post_request(request) {
            Ok(r) => ok(r.to_bytes().to_vec()),
            Err(e) => fail(board_status(&e), e),
        }
    }

    /// A `/post` request proper: `DRGSLOT1 || epoch_le8 || slot_le8 || payload` (replicated) or a
    /// bare payload (single replica, lowest free slot).
    fn post_request(&self, request: &[u8]) -> Result<Receipt, DeadDropError> {
        if request.len() >= 24 && &request[..8] == SLOT_POST_MAGIC {
            let epoch = read_u64_le(request, 8).ok_or(DeadDropError::Integrity)?;
            let slot = usize::try_from(read_u64_le(request, 16).ok_or(DeadDropError::Integrity)?)
                .map_err(|_| DeadDropError::BadParams("slot index does not fit"))?;
            return self.post_at_direct(epoch, slot, &request[24..]);
        }
        self.post_direct(request)
    }

    /// Post directly into the lowest free slot of the open epoch `E` (single-replica use).
    pub fn post_direct(&self, payload: &[u8]) -> Result<Receipt, DeadDropError> {
        lock_board(&self.manager)?.post(payload)
    }

    /// Replicated post: `payload` sealed for `epoch` into write-once `slot` of the open epoch.
    pub fn post_at_direct(&self, epoch: u64, slot: usize, payload: &[u8]) -> Result<Receipt, DeadDropError> {
        lock_board(&self.manager)?.post_at(epoch, slot, payload)
    }

    /// Attach a note-discovery directory of `n_buckets` buckets x `rows_per_bucket` rows whose
    /// epochs follow the board's.
    pub fn with_discovery(mut self, n_buckets: usize, rows_per_bucket: usize) -> Result<Self, DeadDropError> {
        let epoch = lock_board(&self.manager)?.active().epoch();
        let dir = DeadDropPirDirectory::new(epoch, n_buckets, rows_per_bucket)?;
        self.discovery = Some(Mutex::new(DiscoveryDirectoryManager::new(
            dir,
            EpochBoardManager::DEFAULT_RETAINED_EPOCHS,
        )));
        Ok(self)
    }

    /// Attach a first-contact directory of `n_buckets` buckets x `rows_per_bucket` capsule rows
    /// whose epochs follow the board's.
    pub fn with_handshake(mut self, n_buckets: usize, rows_per_bucket: usize) -> Result<Self, DeadDropError> {
        let epoch = lock_board(&self.manager)?.active().epoch();
        let dir = DeadDropPirDirectory::with_row_bytes(epoch, n_buckets, rows_per_bucket, HANDSHAKE_ROW_BYTES)?;
        self.handshake = Some(Mutex::new(DiscoveryDirectoryManager::new(
            dir,
            EpochBoardManager::DEFAULT_RETAINED_EPOCHS,
        )));
        Ok(self)
    }

    /// Stop public writes to the open epoch of the board and both directories until the next
    /// rollover, so the replicas can be reconciled against a state that no longer moves.
    pub fn seal_direct(&self) -> Result<u64, DeadDropError> {
        self.seal_epoch(None)
    }

    /// Digest of everything the open epoch holds (board and directories): the fence a replicated
    /// rollover freezes under.
    pub fn state_digest(&self) -> Result<[u8; 32], DeadDropError> {
        let mgr = lock_board(&self.manager)?;
        self.state_digest_locked(&mgr)
    }

    fn state_digest_locked(&self, mgr: &EpochBoardManager) -> Result<[u8; 32], DeadDropError> {
        let mut h = Sha256::new();
        h.update(b"DRAGONSBREATH/DEADDROP/REPLICA_STATE/v1");
        h.update(mgr.active().digest());
        for d in [&self.discovery, &self.handshake] {
            match d {
                Some(d) => {
                    h.update([1u8]);
                    h.update(lock_board(d)?.active().digest());
                }
                None => h.update([0u8]),
            }
        }
        Ok(h.finalize().into())
    }

    /// Atomically freeze active epoch `E` into an immutable [`FrozenEpochBoard`] and open `E + 1`
    /// (the discovery and first-contact directories, if any, roll over with it).
    pub fn rollover_direct(&self) -> Result<Arc<FrozenEpochBoard>, DeadDropError> {
        self.rollover_fenced(None)
    }

    /// [`Self::rollover_direct`], refused unless the open epoch's [`Self::state_digest`] equals
    /// `fence` (when given): replicas that reconciled to one state freeze exactly that state.
    pub fn rollover_fenced(&self, fence: Option<&[u8; 32]>) -> Result<Arc<FrozenEpochBoard>, DeadDropError> {
        let mut mgr = lock_board(&self.manager)?;
        let mut last = lock_board(&self.last_fence)?;
        if let Some(fence) = fence {
            if let Some((epoch, prior)) = *last {
                if prior == *fence {
                    return mgr.frozen_epoch(epoch).ok_or(DeadDropError::Integrity);
                }
            }
            if &self.state_digest_locked(&mgr)? != fence {
                return Err(DeadDropError::BadParams("replica state differs from the rollover fence"));
            }
        }
        for d in [&self.discovery, &self.handshake].into_iter().flatten() {
            lock_board(d)?.rollover()?;
        }
        let frozen = mgr.rollover()?;
        *last = fence.map(|digest| (frozen.epoch(), *digest));
        Ok(frozen)
    }

    fn directory(&self, which: DropDirectory) -> Result<&Mutex<DiscoveryDirectoryManager>, DeadDropError> {
        let dir = match which {
            DropDirectory::Notes => self.discovery.as_ref(),
            DropDirectory::Handshake => self.handshake.as_ref(),
        };
        dir.ok_or(DeadDropError::BadParams("replica has no such directory"))
    }

    /// Deposit one row sealed for `epoch` into the first of the spill `buckets` with room in the
    /// open epoch of a directory; returns that epoch. Rows sealed for another epoch are refused.
    pub fn directory_deposit_direct(
        &self,
        which: DropDirectory,
        epoch: u64,
        buckets: &[u32],
        row: &[u8],
    ) -> Result<u64, DeadDropError> {
        lock_board(self.directory(which)?)?.deposit(epoch, buckets, row)
    }

    fn frozen_directory(&self, which: DropDirectory, epoch: u64) -> Result<Arc<FrozenEpochBoard>, DeadDropError> {
        lock_board(self.directory(which)?)?
            .frozen_epoch(epoch)
            .ok_or(DeadDropError::BadParams("directory epoch not frozen"))
    }

    /// Answer a DPF PIR query against frozen `epoch` of a directory: `(board digest, XOR of
    /// selected bucket slots)`. The scan touches every bucket.
    pub fn directory_dpf_answer_direct(
        &self,
        which: DropDirectory,
        epoch: u64,
        key: &DpfKey,
    ) -> Result<([u8; 32], Vec<u8>), DeadDropError> {
        let frozen = self.frozen_directory(which, epoch)?;
        Ok((frozen.digest(), frozen.dpf_answer(key)?))
    }

    /// Answer `keys` against frozen `epoch` of a directory in one cache-tiled scan.
    pub fn directory_dpf_answer_batch_direct(
        &self,
        which: DropDirectory,
        epoch: u64,
        keys: &[DpfKey],
    ) -> Result<([u8; 32], Vec<Vec<u8>>), DeadDropError> {
        let frozen = self.frozen_directory(which, epoch)?;
        Ok((frozen.digest(), frozen.dpf_answer_batch(keys)?))
    }

    /// The frozen board of `epoch`. Two-server PIR serves only frozen (reconciled) epochs: the
    /// open epoch differs between replicas whenever a write lands between the two shares.
    fn frozen_board(&self, epoch: u64) -> Result<Arc<FrozenEpochBoard>, DeadDropError> {
        lock_board(&self.manager)?
            .frozen_epoch(epoch)
            .ok_or(DeadDropError::BadParams("two-server PIR serves frozen epochs only"))
    }

    /// Answer a single BGI16 DPF-XOR query against frozen `epoch`, outside every lock.
    pub fn dpf_answer_direct(
        &self,
        epoch: u64,
        key: &DpfKey,
    ) -> Result<([u8; 32], Vec<u8>), DeadDropError> {
        let frozen = self.frozen_board(epoch)?;
        Ok((frozen.digest(), frozen.dpf_answer(key)?))
    }

    /// Answer a cohort batch of `Q` simultaneous BGI16 DPF-XOR queries using L2-cache-tiled (`8 KiB`)
    /// scanning over frozen `epoch`, outside every lock.
    pub fn dpf_answer_batch_direct(
        &self,
        epoch: u64,
        keys: &[DpfKey],
    ) -> Result<([u8; 32], Vec<Vec<u8>>), DeadDropError> {
        let frozen = self.frozen_board(epoch)?;
        Ok((frozen.digest(), frozen.dpf_answer_batch(keys)?))
    }

    /// The cached RLWE server of `epoch` (newest frozen epoch when `None`): frozen epochs are
    /// built once, the open epoch whenever its [`Board::revision`] moved.
    fn rlwe_cached(&self, epoch: u64, active_revision: Option<u64>) -> Result<Option<Arc<CachedRlwe>>, DeadDropError> {
        Ok(match active_revision {
            None => lock_board(&self.rlwe_frozen)?.get(&epoch).cloned(),
            Some(rev) => lock_board(&self.rlwe_active)?
                .as_ref()
                .filter(|(ep, entry)| *ep == epoch && entry.revision == rev)
                .map(|(_, entry)| entry.clone()),
        })
    }

    /// Retrieve (or build) the `StreamReinsPIRe-PIR` server & hint of `epoch`.
    ///
    /// A cache miss waits on the single build slot without holding a PIR permit; at most
    /// [`MAX_RLWE_BUILD_WAITERS`] requests wait (`Busy` past that), and each re-checks the cache
    /// once it holds the slot, so concurrent cold requests for one epoch cost one build.
    fn rlwe_for_epoch(&self, epoch: Option<u64>) -> Result<Arc<CachedRlwe>, DeadDropError> {
        let (target_epoch, frozen_opt, active_revision) = {
            let mgr = lock_board(&self.manager)?;
            let ep = match epoch {
                Some(e) => e,
                None => mgr
                    .latest_frozen()
                    .map(|f| f.epoch())
                    .unwrap_or_else(|| mgr.active().epoch()),
            };
            if let Some(f) = mgr.frozen_epoch(ep) {
                (ep, Some(f), None)
            } else if mgr.active().epoch() == ep {
                (ep, None, Some(mgr.active().revision()))
            } else {
                return Err(DeadDropError::BadParams("requested epoch not found"));
            }
        };
        if let Some(hit) = self.rlwe_cached(target_epoch, active_revision)? {
            return Ok(hit);
        }
        let Some(_waiting) = Permit::try_acquire(&self.rlwe_build_waiters, MAX_RLWE_BUILD_WAITERS) else {
            return Err(DeadDropError::Busy("RLWE hint build capacity exhausted"));
        };
        let _build = lock_board(&self.rlwe_build)?;
        if let Some(hit) = self.rlwe_cached(target_epoch, active_revision)? {
            return Ok(hit);
        }
        let build = |b: &Board| -> Result<Arc<CachedRlwe>, DeadDropError> {
            let seed = stream_pir_seed(b.epoch(), b.n_slots(), b.slot_bytes());
            let (srv, hint) = StreamReinsPirePirServer::new_with_max_precomputed_blocks(
                b,
                seed,
                self.rlwe_params,
                self.rlwe_max_precomputed_blocks,
            )?;
            self.rlwe_builds.fetch_add(1, Ordering::Relaxed);
            Ok(Arc::new(CachedRlwe { revision: b.revision(), server: Arc::new(srv), hint_bytes: hint.to_bytes() }))
        };

        if let Some(frozen) = frozen_opt {
            let entry = build(frozen.board())?;
            let mut cache = lock_board(&self.rlwe_frozen)?;
            cache.insert(target_epoch, entry.clone());
            // Keep cache bounded alongside frozen epoch retention.
            while cache.len() > EpochBoardManager::DEFAULT_RETAINED_EPOCHS + 2 {
                if let Some(&oldest) = cache.keys().next() {
                    cache.remove(&oldest);
                }
            }
            return Ok(entry);
        }

        // Open epoch: copy the board as it is now (its revision may have moved since the lookup)
        // and key the cache on the revision actually built.
        let board = {
            let mgr = lock_board(&self.manager)?;
            if mgr.active().epoch() != target_epoch {
                return Err(DeadDropError::BadParams("requested epoch not found"));
            }
            mgr.active().clone()
        };
        let entry = build(&board)?;
        *lock_board(&self.rlwe_active)? = Some((target_epoch, entry.clone()));
        Ok(entry)
    }

    /// Answer a `StreamReinsPIRe-PIR` request directly (shared by HTTP `/pir-rlwe` and onion gateway).
    pub fn rlwe_answer_direct(
        &self,
        epoch: u64,
        ksk_bytes: &[u8],
        query_bytes: &[u8],
    ) -> Result<([u8; 32], Vec<u8>), DeadDropError> {
        Self::rlwe_answer_with(&*self.rlwe_for_epoch(Some(epoch))?, ksk_bytes, query_bytes)
    }

    fn rlwe_answer_with(
        entry: &CachedRlwe,
        ksk_bytes: &[u8],
        query_bytes: &[u8],
    ) -> Result<([u8; 32], Vec<u8>), DeadDropError> {
        let params = entry.server.params();
        let ksk = KskUpload::from_bytes(ksk_bytes, &params)
            .ok_or(DeadDropError::BadParams("invalid 58-bit KskUpload"))?;
        let query = StreamQuery::from_bytes(query_bytes)
            .ok_or(DeadDropError::BadParams("invalid 58-bit StreamQuery"))?;
        let b_star = entry.server.answer(&query, &ksk)?;
        Ok((entry.server.board_digest(), pack_bits(&b_star, STREAM_Q_BITS)))
    }

    /// `/pir-rlwe`: the server is fetched (or built) before a PIR permit is taken, so a cold build
    /// never holds scan capacity the DPF/XOR routes need; the permit covers the answer only.
    fn pir_rlwe(&self, body: &[u8]) -> Reply {
        let (Some(epoch), Some(ksk_len_u32)) = (read_u64_le(body, 0), read_u32_le(body, 8)) else {
            return fail(400, "malformed StreamReinsPIRe-PIR request");
        };
        if let Err(e) = self.log(4, body) {
            return fail(500, e);
        }
        let ksk_len = ksk_len_u32 as usize;
        if ksk_len > body.len().saturating_sub(12) {
            return fail(400, "truncated KskUpload in /pir-rlwe");
        }
        let entry = match self.rlwe_for_epoch(Some(epoch)) {
            Ok(entry) => entry,
            Err(e @ DeadDropError::Busy(_)) => return fail(503, e),
            Err(e) => return fail(400, e),
        };
        let Some(_permit) = Permit::try_acquire(&self.pir_inflight, self.max_pir_inflight) else {
            return fail(503, "PIR scan capacity exhausted");
        };
        match Self::rlwe_answer_with(&entry, &body[12..12 + ksk_len], &body[12 + ksk_len..]) {
            Ok((digest, packed_b_star)) => ok([&digest[..], &packed_b_star].concat()),
            Err(e) => fail(400, e),
        }
    }

    fn log(&self, kind: u8, q: &[u8]) -> io::Result<()> {
        let Some(f) = &self.query_log else { return Ok(()) };
        let mut rec = vec![kind];
        rec.extend_from_slice(&(q.len() as u32).to_le_bytes());
        rec.extend_from_slice(q);
        f.lock()
            .map_err(|_| io::Error::other("query log lock poisoned"))?
            .write_all(&rec)
    }

    fn parse_epoch_query(path: &str) -> (&str, Option<u64>) {
        match path.split_once('?') {
            Some((base, qs)) => {
                let mut ep = None;
                for kv in qs.split('&') {
                    if let Some((k, v)) = kv.split_once('=') {
                        if k == "epoch" {
                            ep = v.parse::<u64>().ok();
                        }
                    }
                }
                (base, ep)
            }
            None => (path, None),
        }
    }

    fn route(&self, method: &str, raw_path: &str, body: &[u8]) -> Reply {
        let (path, q_epoch) = Self::parse_epoch_query(raw_path);
        match (method, path) {
            ("GET", "/epoch-meta") => {
                // Shapes and frozen digests only: no occupancy counts and no digest of the open
                // epoch, either of which would let anyone poll the posting rate.
                let Ok(mgr) = self.manager.lock() else {
                    return fail(500, "internal replica lock poisoned");
                };
                let b = mgr.active();
                let frozen_json: Vec<Value> = mgr
                    .frozen_epochs()
                    .iter()
                    .map(|f| {
                        json!({
                            "epoch": f.epoch(),
                            "n_slots": f.n_slots(),
                            "slot_bytes": f.slot_bytes(),
                            "digest": hex_digest(&f.digest()),
                        })
                    })
                    .collect();
                let v = json!({
                    "epoch": b.epoch(),
                    "n_slots": b.n_slots(),
                    "slot_bytes": b.slot_bytes(),
                    "frozen_epochs": frozen_json,
                });
                ok(v.to_string().into_bytes())
            }
            ("POST", "/post") => self.post_http(body),
            ("POST", "/rollover" | "/seal" | "/sync-state" | "/sync-quarantine") => {
                match Self::token_body(self.admin_token.as_ref(), body) {
                    Some(rest) => self.admin_route(path, rest),
                    None => fail(403, "operator route requires this replica's admin token"),
                }
            }
            ("POST", "/sync-digests" | "/sync-fetch" | "/sync-merge") => {
                match Self::token_body(self.sync_token.as_ref(), body) {
                    Some(rest) => self.admin_route(path, rest),
                    None => fail(403, "reconciliation route requires the sync token"),
                }
            }
            ("POST", "/pir-rlwe") => match self.admit(body) {
                Ok(request) => self.pir_rlwe(request),
                Err(reply) => reply,
            },
            ("POST", "/pir-xor" | "/pir-dpf" | "/pir-dpf-batch") => {
                let request = match self.admit(body) {
                    Ok(r) => r,
                    Err(reply) => return reply,
                };
                let Some(_permit) = Permit::try_acquire(&self.pir_inflight, self.max_pir_inflight) else {
                    return fail(503, "PIR scan capacity exhausted");
                };
                self.pir_route(path, q_epoch, request)
            }
            // A cached hint is a copy; a cold one is built under the bounded single-flight build
            // slot, never under a PIR scan permit.
            ("GET", "/hint-rlwe") => match self.rlwe_for_epoch(q_epoch) {
                Ok(entry) => ok(entry.hint_bytes.clone()),
                Err(e @ DeadDropError::Busy(_)) => fail(503, e),
                Err(e) => fail(404, e),
            },
            _ => fail(404, "no such route"),
        }
    }

    fn admin_route(&self, path: &str, rest: &[u8]) -> Reply {
        let result: Result<Vec<u8>, DeadDropError> = match path {
            "/rollover" => {
                let fence: Option<[u8; 32]> = match rest.len() {
                    0 => None,
                    32 => rest.try_into().ok(),
                    _ => return fail(400, "rollover fence must be 32 bytes"),
                };
                return match self.rollover_fenced(fence.as_ref()) {
                    Ok(frozen) => {
                        let Ok(mgr) = self.manager.lock() else {
                            return fail(500, "internal replica lock poisoned");
                        };
                        let v = json!({
                            "frozen_epoch": frozen.epoch(),
                            "active_epoch": mgr.active().epoch(),
                            "n_slots": frozen.n_slots(),
                            "slot_bytes": frozen.slot_bytes(),
                            "filled": frozen.filled(),
                            "digest": hex_digest(&frozen.digest()),
                        });
                        ok(v.to_string().into_bytes())
                    }
                    Err(e) if fence.is_some() => fail(409, e),
                    Err(e) => fail(500, e),
                };
            }
            "/seal" if rest.is_empty() || rest.len() == 8 => self.seal_epoch(read_u64_le(rest, 0)).map(|e| e.to_le_bytes().to_vec()),
            "/sync-quarantine" => self.quarantine_direct().map(|q| encode_quarantine(&q)),
            "/sync-state" if rest.is_empty() || rest.len() == 8 => self.state_at(read_u64_le(rest, 0)),
            "/sync-digests" => match rest {
                [kind] | [kind, 1] => (|| {
                    let (epoch, hashes) = self.sync_digests_direct(*kind)?;
                    let mut out = Vec::with_capacity(20 + 32 * hashes.len());
                    out.extend_from_slice(&epoch.to_le_bytes());
                    out.extend_from_slice(&(hashes.len() as u32).to_le_bytes());
                    if rest.len() == 2 {
                        out.extend_from_slice(&(self.sync_entry_bytes(*kind)? as u64).to_le_bytes());
                    }
                    for h in hashes {
                        out.extend_from_slice(&h);
                    }
                    Ok(out)
                })(),
                _ => return fail(400, "malformed /sync-digests"),
            },
            "/sync-fetch" => {
                let (Some(&kind), Some(epoch), Some(count)) = (rest.first(), read_u64_le(rest, 1), read_u32_le(rest, 9)) else {
                    return fail(400, "malformed /sync-fetch");
                };
                if rest.len() != 13 + 4 * count as usize {
                    return fail(400, "malformed /sync-fetch index list");
                }
                let idx: Vec<u32> = rest[13..].chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
                self.sync_fetch_direct(kind, epoch, &idx).map(|e| encode_entries(&e))
            }
            "/sync-merge" => {
                let (Some(&kind), Some(epoch)) = (rest.first(), read_u64_le(rest, 1)) else {
                    return fail(400, "malformed /sync-merge");
                };
                let Ok(width) = self.sync_entry_bytes(kind) else {
                    return fail(400, "invalid sync scope");
                };
                if rest.len() - 9 > SYNC_CHUNK_BYTES.max(width.saturating_add(12)) {
                    return fail(413, "sync merge exceeds this scope's byte budget");
                }
                let Some(entries) = decode_entries(&rest[9..]) else {
                    return fail(400, "malformed /sync-merge entries");
                };
                self.sync_merge_direct(kind, epoch, &entries).map(|()| Vec::new())
            }
            _ => return fail(404, "no such route"),
        };
        match result {
            Ok(body) => ok(body),
            Err(e) => fail(board_status(&e), e),
        }
    }

    /// Board slots the replicas filled differently, with both entries, for the open and retained
    /// frozen epochs.
    pub fn quarantine_direct(&self) -> Result<Vec<QuarantinedSlot>, DeadDropError> {
        Ok(lock_board(&self.manager)?.quarantine().to_vec())
    }

    /// Per-entry hashes of the open epoch of one reconciliation scope.
    pub fn sync_digests_direct(&self, kind: u8) -> Result<(u64, Vec<[u8; 32]>), DeadDropError> {
        match kind {
            SYNC_BOARD => {
                let mgr = lock_board(&self.manager)?;
                Ok((mgr.active().epoch(), mgr.active().slot_hashes()))
            }
            _ => {
                let d = lock_board(self.directory(sync_directory(kind)?)?)?;
                Ok((d.active().epoch(), d.active().bucket_hashes()))
            }
        }
    }

    /// The open-epoch entries `idx` of one reconciliation scope (empty bytes for an empty entry).
    pub fn sync_fetch_direct(&self, kind: u8, epoch: u64, idx: &[u32]) -> Result<Vec<(u32, Vec<u8>)>, DeadDropError> {
        if idx.len() > continuity::chunk_size(self.sync_entry_bytes(kind)?) {
            return Err(DeadDropError::BadParams("sync fetch exceeds this scope's byte budget"));
        }
        let check = |open: u64| {
            if open == epoch { Ok(()) } else { Err(DeadDropError::EpochMismatch { have: epoch, want: open }) }
        };
        match kind {
            SYNC_BOARD => {
                let mgr = lock_board(&self.manager)?;
                let b = mgr.active();
                check(b.epoch())?;
                idx.iter()
                    .map(|&i| {
                        let i_us = i as usize;
                        if i_us >= b.n_slots() {
                            return Err(DeadDropError::IndexOutOfRange { index: i_us, n_slots: b.n_slots() });
                        }
                        Ok((i, if b.slot_is_empty(i_us) { Vec::new() } else { b.slot(i_us).to_vec() }))
                    })
                    .collect()
            }
            _ => {
                let d = lock_board(self.directory(sync_directory(kind)?)?)?;
                check(d.active().epoch())?;
                idx.iter()
                    .map(|&i| {
                        let rows = d.active().rows_in(i).ok_or(DeadDropError::IndexOutOfRange {
                            index: i as usize,
                            n_slots: d.active().n_buckets(),
                        })?;
                        Ok((i, rows.concat()))
                    })
                    .collect()
            }
        }
    }

    /// Merge the peer replica's open-epoch `entries` into one reconciliation scope. A board slot
    /// the two replicas filled differently is masked and quarantined ([`Self::quarantine_direct`]).
    pub fn sync_merge_direct(&self, kind: u8, epoch: u64, entries: &[(u32, Vec<u8>)]) -> Result<(), DeadDropError> {
        match kind {
            SYNC_BOARD => {
                let mut mgr = lock_board(&self.manager)?;
                for (i, raw) in entries.iter().filter(|(_, raw)| !raw.is_empty()) {
                    if let SlotMerge::Quarantined { .. } = mgr.merge_slot(epoch, *i as usize, raw)? {
                        eprintln!("dead drop: epoch {epoch} slot {i}: replicas disagree; both entries quarantined");
                    }
                }
                Ok(())
            }
            _ => {
                let mut d = lock_board(self.directory(sync_directory(kind)?)?)?;
                let row_bytes = d.active().row_bytes();
                for (i, rows) in entries {
                    if rows.len() % row_bytes != 0 {
                        return Err(DeadDropError::BadParams("peer bucket is not a whole number of rows"));
                    }
                    let rows: Vec<Vec<u8>> = rows.chunks_exact(row_bytes).map(<[u8]>::to_vec).collect();
                    d.merge_bucket(epoch, *i, &rows)?;
                }
                Ok(())
            }
        }
    }

    fn pir_route(&self, path: &str, q_epoch: Option<u64>, body: &[u8]) -> Reply {
        match path {
            "/pir-xor" => {
                if let Err(e) = self.log(1, body) {
                    return fail(500, e);
                }
                let Some(ep) = q_epoch else {
                    return fail(400, "two-server PIR needs ?epoch= of a frozen epoch");
                };
                let frozen = match self.frozen_board(ep) {
                    Ok(f) => f,
                    Err(e) => return fail(404, e),
                };
                match xor_answer(frozen.board(), &XorQuery(body.to_vec())) {
                    Ok(a) => ok([&frozen.digest()[..], &a].concat()),
                    Err(e) => fail(400, e),
                }
            }
            "/pir-dpf" => {
                let Some(epoch) = read_u64_le(body, 0) else {
                    return fail(400, "malformed DPF query");
                };
                if let Err(e) = self.log(3, body) {
                    return fail(500, e);
                }
                let key = match DpfKey::from_bytes(&body[8..]) {
                    Ok(k) => k,
                    Err(e) => return fail(400, e),
                };
                match self.dpf_answer_direct(epoch, &key) {
                    Ok((digest, ans)) => ok([&digest[..], &ans].concat()),
                    Err(e) => fail(400, e),
                }
            }
            "/pir-dpf-batch" => {
                let (Some(epoch), Some(q_count_u32)) = (read_u64_le(body, 0), read_u32_le(body, 8)) else {
                    return fail(400, "malformed batched DPF query");
                };
                if let Err(e) = self.log(3, body) {
                    return fail(500, e);
                }
                let q_count = q_count_u32 as usize;
                if q_count == 0 || q_count > MAX_PIR_BATCH_QUERIES {
                    return fail(400, "DPF batch count outside 1..=MAX_PIR_BATCH_QUERIES");
                }
                let frozen = match self.frozen_board(epoch) {
                    Ok(f) => f,
                    Err(e) => return fail(404, e),
                };
                let Ok(depth) = dpf_depth_for(frozen.n_slots()) else {
                    return fail(500, "board too large for DPF PIR");
                };
                // Every key carries a 2-byte length and is exactly `18 + 17 * depth` bytes.
                let key_wire = 2 + 18 + 17 * depth;
                if body.len() - 12 < q_count * key_wire {
                    return fail(400, "DPF batch count exceeds body length");
                }
                let mut off = 12usize;
                let mut keys = Vec::with_capacity(q_count);
                for _ in 0..q_count {
                    let Some(klen) = read_u16_le(body, off).map(|v| v as usize) else {
                        return fail(400, "truncated DPF batch key header");
                    };
                    off += 2;
                    if klen > body.len().saturating_sub(off) {
                        return fail(400, "truncated DPF batch key");
                    }
                    match DpfKey::from_bytes(&body[off..off + klen]) {
                        Ok(k) => keys.push(k),
                        Err(e) => return fail(400, e),
                    }
                    off += klen;
                }
                if off != body.len() {
                    return fail(400, "trailing bytes in DPF batch");
                }
                match frozen.dpf_answer_batch(&keys) {
                    Ok(answers) => {
                        let mut out = Vec::with_capacity(32 + 4 + answers.iter().map(|a| a.len()).sum::<usize>());
                        out.extend_from_slice(&frozen.digest());
                        out.extend_from_slice(&(answers.len() as u32).to_le_bytes());
                        for a in answers {
                            out.extend_from_slice(&a);
                        }
                        ok(out)
                    }
                    Err(e) => fail(400, e),
                }
            }
            _ => fail(404, "no such route"),
        }
    }

    fn handle(&self, stream: TcpStream) -> io::Result<()> {
        let accepted = Instant::now();
        stream.set_nodelay(true)?;
        let max_body = {
            let mgr = self
                .manager
                .lock()
                .map_err(|_| io::Error::other("manager lock poisoned"))?;
            let b = mgr.active();
            let mut max_entry = b.slot_bytes();
            for dir in [&self.discovery, &self.handshake].into_iter().flatten() {
                let d = dir.lock().map_err(|_| io::Error::other("directory lock poisoned"))?;
                max_entry = max_entry.max(d.active().slot_bytes());
            }
            (2 * 1024 * 1024).max(8 + 4 * b.n_slots()).max(max_entry.saturating_add(64))
        };
        let mut r = BufReader::new(DeadlineReader {
            stream: stream.try_clone()?,
            deadline: accepted + self.deadlines.head,
        });
        let reply = match read_head(&mut r) {
            Ok((line, len)) if len <= max_body => {
                r.get_mut().deadline = Instant::now() + self.deadlines.transfer(len);
                let mut body = vec![0; len];
                match r.read_exact(&mut body) {
                    Ok(()) => {
                        let mut parts = line.split_whitespace();
                        match (parts.next(), parts.next()) {
                            (Some(m), Some(p)) => self.route(m, p, &body),
                            _ => fail(400, "malformed request line"),
                        }
                    }
                    Err(e) if is_timeout(&e) => fail(408, "request body deadline expired"),
                    Err(e) => return Err(e),
                }
            }
            Ok(_) => fail(413, "request body too large"),
            Err(e) if is_timeout(&e) => fail(408, "request head deadline expired"),
            Err(e) => fail(400, e),
        };
        let mut w = stream;
        let head = format!(
            "HTTP/1.1 {} X\r\nContent-Length: {}\r\nContent-Type: application/octet-stream\r\nConnection: close\r\n\r\n",
            reply.status,
            reply.body.len()
        );
        let out = [head.as_bytes(), &reply.body].concat();
        let deadline = Instant::now() + self.deadlines.transfer(out.len());
        write_all_by(&mut w, &out, deadline)
    }

    /// Accept connections, one thread each, at most `max_connections` at a time; a connection
    /// past the cap is closed unanswered. Each admitted connection lives at most the
    /// [`RequestDeadlines`] budgets plus the time its route runs.
    pub fn serve(self: Arc<Self>, listener: TcpListener) -> io::Result<()> {
        for stream in listener.incoming() {
            let stream = match stream {
                Ok(s) => s,
                // Out of descriptors, or a connection that died in the backlog: keep serving.
                Err(e) if matches!(e.raw_os_error(), Some(23 | 24)) => {
                    std::thread::sleep(Duration::from_millis(50));
                    continue;
                }
                Err(e)
                    if matches!(
                        e.kind(),
                        io::ErrorKind::ConnectionAborted | io::ErrorKind::ConnectionReset | io::ErrorKind::Interrupted
                    ) =>
                {
                    continue
                }
                Err(e) => return Err(e),
            };
            let admitted = self
                .connections
                .try_update(Ordering::AcqRel, Ordering::Acquire, |n| (n < self.max_connections).then_some(n + 1))
                .is_ok();
            if !admitted {
                drop(stream);
                continue;
            }
            let slot = ConnectionSlot(self.clone());
            let spawned = std::thread::Builder::new().spawn(move || {
                let slot = slot;
                if let Err(e) = slot.0.handle(stream) {
                    eprintln!("dead drop connection: {e}");
                }
            });
            if let Err(e) = spawned {
                eprintln!("dead drop connection thread: {e}");
            }
        }
        Ok(())
    }
}

fn sync_directory(kind: u8) -> Result<DropDirectory, DeadDropError> {
    match kind {
        SYNC_NOTES => Ok(DropDirectory::Notes),
        SYNC_HANDSHAKE => Ok(DropDirectory::Handshake),
        _ => Err(DeadDropError::BadParams("unknown reconciliation scope")),
    }
}

/// `count_le4 || [index_le4 || len_le4 || bytes]*`.
fn encode_entries(entries: &[(u32, Vec<u8>)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(4 + entries.iter().map(|(_, b)| 8 + b.len()).sum::<usize>());
    out.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    for (i, b) in entries {
        out.extend_from_slice(&i.to_le_bytes());
        out.extend_from_slice(&(b.len() as u32).to_le_bytes());
        out.extend_from_slice(b);
    }
    out
}

fn decode_entries(buf: &[u8]) -> Option<Vec<(u32, Vec<u8>)>> {
    let count = read_u32_le(buf, 0)? as usize;
    if count > buf.len() / 8 {
        return None;
    }
    let mut off = 4usize;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let i = read_u32_le(buf, off)?;
        let len = read_u32_le(buf, off + 4)? as usize;
        off += 8;
        let b = buf.get(off..off.checked_add(len)?)?;
        out.push((i, b.to_vec()));
        off += len;
    }
    (off == buf.len()).then_some(out)
}

/// `count_le4 || [epoch_le8 || slot_le8 || local_len_le4 || local || peer_len_le4 || peer]*`.
fn encode_quarantine(q: &[QuarantinedSlot]) -> Vec<u8> {
    let mut out = (q.len() as u32).to_le_bytes().to_vec();
    for r in q {
        out.extend_from_slice(&r.epoch.to_le_bytes());
        out.extend_from_slice(&(r.slot as u64).to_le_bytes());
        for b in [&r.local, &r.peer] {
            out.extend_from_slice(&(b.len() as u32).to_le_bytes());
            out.extend_from_slice(b);
        }
    }
    out
}

fn decode_quarantine(buf: &[u8]) -> Option<Vec<QuarantinedSlot>> {
    let count = read_u32_le(buf, 0)? as usize;
    if count > buf.len() / 24 {
        return None;
    }
    let mut off = 4usize;
    let mut out = Vec::with_capacity(count);
    let take = |off: &mut usize| -> Option<Vec<u8>> {
        let len = read_u32_le(buf, *off)? as usize;
        *off += 4;
        let b = buf.get(*off..off.checked_add(len)?)?.to_vec();
        *off += len;
        Some(b)
    };
    for _ in 0..count {
        let epoch = read_u64_le(buf, off)?;
        let slot = usize::try_from(read_u64_le(buf, off + 8)?).ok()?;
        off += 16;
        let local = take(&mut off)?;
        let peer = take(&mut off)?;
        out.push(QuarantinedSlot { epoch, slot, local, peer });
    }
    (off == buf.len()).then_some(out)
}

/// The first line and the `Content-Length` of an HTTP message.
fn read_head(r: &mut impl BufRead) -> io::Result<(String, usize)> {
    let bad = |m: &str| io::Error::new(io::ErrorKind::InvalidData, m.to_string());
    let mut head = r.take(MAX_HEADER);
    let mut first = String::new();
    head.read_line(&mut first)?;
    let mut len = 0usize;
    loop {
        let mut line = String::new();
        if head.read_line(&mut line)? == 0 {
            return Err(bad("headers truncated"));
        }
        if line == "\r\n" || line == "\n" {
            break;
        }
        if let Some((k, v)) = line.split_once(':') {
            if k.eq_ignore_ascii_case("content-length") {
                len = v.trim().parse().map_err(|_| bad("bad content length"))?;
            }
        }
    }
    Ok((first, len))
}

// ---------------------------------------------------------------------------------------------
// HTTP/TCP Client
// ---------------------------------------------------------------------------------------------

fn request(addr: SocketAddr, method: &str, path: &str, body: &[u8]) -> Result<Vec<u8>, DropError> {
    let mut s = TcpStream::connect_timeout(&addr, Duration::from_secs(20))?;
    s.set_nodelay(true)?;
    s.set_read_timeout(Some(TIMEOUT))?;
    s.set_write_timeout(Some(TIMEOUT))?;
    let head = format!(
        "{method} {path} HTTP/1.1\r\nHost: {addr}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        body.len()
    );
    s.write_all(&[head.as_bytes(), body].concat())?;
    let mut r = BufReader::new(s);
    let (line, len) = read_head(&mut r)?;
    let status: u16 = line
        .split_whitespace()
        .nth(1)
        .and_then(|c| c.parse().ok())
        .ok_or(DropError::Protocol("bad status line"))?;
    if len > MAX_RESPONSE {
        return Err(DropError::Protocol("response too large"));
    }
    let mut out = Vec::new();
    r.take(len as u64).read_to_end(&mut out)?;
    if out.len() != len {
        return Err(DropError::Protocol("response truncated"));
    }
    if status != 200 {
        return Err(DropError::Http {
            status,
            body: String::from_utf8_lossy(&out).into_owned(),
        });
    }
    Ok(out)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrozenEpochMeta {
    pub epoch: u64,
    pub n_slots: usize,
    pub slot_bytes: usize,
    /// Hex of the frozen [`Board::digest`]; equal on reconciled replicas.
    pub digest: String,
}

/// What `/epoch-meta` publishes: shapes and frozen digests, no occupancy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpochMeta {
    pub epoch: u64,
    pub n_slots: usize,
    pub slot_bytes: usize,
    /// Immutable frozen epochs available for concurrent PIR pickup.
    pub frozen_epochs: Vec<FrozenEpochMeta>,
}

/// What an operator's `/rollover` returns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RolloverMeta {
    pub frozen_epoch: u64,
    pub active_epoch: u64,
    pub n_slots: usize,
    pub slot_bytes: usize,
    pub filled: usize,
    pub digest: String,
}

pub fn epoch_meta(addr: SocketAddr) -> Result<EpochMeta, DropError> {
    let v: Value =
        serde_json::from_slice(&request(addr, "GET", "/epoch-meta", &[])?).map_err(|_| DropError::Protocol("bad metadata"))?;
    let n = |obj: &Value, k: &str| obj[k].as_u64().ok_or(DropError::Protocol("bad metadata"));
    let mut frozen_epochs = Vec::new();
    if let Some(arr) = v["frozen_epochs"].as_array() {
        for item in arr {
            frozen_epochs.push(FrozenEpochMeta {
                epoch: n(item, "epoch")?,
                n_slots: n(item, "n_slots")? as usize,
                slot_bytes: n(item, "slot_bytes")? as usize,
                digest: item["digest"]
                    .as_str()
                    .ok_or(DropError::Protocol("bad metadata"))?
                    .to_string(),
            });
        }
    }
    Ok(EpochMeta {
        epoch: n(&v, "epoch")?,
        n_slots: n(&v, "n_slots")? as usize,
        slot_bytes: n(&v, "slot_bytes")? as usize,
        frozen_epochs,
    })
}

/// `DRGDEP01 || credential_len_le4 || credential || body`, or `body` when there is no credential.
fn with_credential(credential: Option<&[u8]>, body: &[u8]) -> Result<Vec<u8>, DropError> {
    let Some(credential) = credential else {
        return Ok(body.to_vec());
    };
    let credential_len = u32::try_from(credential.len()).map_err(|_| DropError::Protocol("credential too large"))?;
    let mut out = Vec::with_capacity(12 + credential.len() + body.len());
    out.extend_from_slice(DEPOSIT_CREDENTIAL_MAGIC);
    out.extend_from_slice(&credential_len.to_le_bytes());
    out.extend_from_slice(credential);
    out.extend_from_slice(body);
    Ok(out)
}

/// Run `f0` and `f1` at once on two threads, so the two shares of one PIR query leave in the same
/// window instead of share 1 waiting for the answer to share 0.
fn both<A: Send, B: Send>(f0: impl FnOnce() -> A + Send, f1: impl FnOnce() -> B + Send) -> (A, B) {
    std::thread::scope(|sc| {
        let h1 = sc.spawn(f1);
        let a = f0();
        (a, h1.join().expect("PIR share thread panicked"))
    })
}

/// The two secrets a coordinator holds for one replica: its `admin` token (seal, state fence,
/// rollover, quarantine) and its `sync` token (diff, fetch, merge). See
/// [`Replica::with_admin_tokens`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReplicaTokens {
    pub admin: [u8; 32],
    pub sync: [u8; 32],
}

fn admin_request(addr: SocketAddr, path: &str, token: &[u8; 32], rest: &[u8]) -> Result<Vec<u8>, DropError> {
    request(addr, "POST", path, &[ROLLOVER_AUTH_MAGIC.as_slice(), token, rest].concat())
}

/// The quarantined slot conflicts of one replica (its `admin` token).
pub fn quarantine_tcp(addr: SocketAddr, admin_token: &[u8; 32]) -> Result<Vec<QuarantinedSlot>, DropError> {
    decode_quarantine(&admin_request(addr, "/sync-quarantine", admin_token, &[])?)
        .ok_or(DropError::Protocol("bad /sync-quarantine"))
}

fn rollover_request(addr: SocketAddr, body: &[u8]) -> Result<RolloverMeta, DropError> {
    let v: Value = serde_json::from_slice(&request(addr, "POST", "/rollover", body)?)
        .map_err(|_| DropError::Protocol("bad rollover response"))?;
    let n = |k: &str| v[k].as_u64().ok_or(DropError::Protocol("bad rollover response"));
    Ok(RolloverMeta {
        frozen_epoch: n("frozen_epoch")?,
        active_epoch: n("active_epoch")?,
        n_slots: n("n_slots")? as usize,
        slot_bytes: n("slot_bytes")? as usize,
        filled: n("filled")? as usize,
        digest: v["digest"]
            .as_str()
            .ok_or(DropError::Protocol("bad rollover response"))?
            .to_string(),
    })
}

/// Unauthenticated rollover request, retained as the negative-path client.
/// Replicas built without an operator token always refuse it.
pub fn rollover_tcp(addr: SocketAddr) -> Result<RolloverMeta, DropError> {
    rollover_request(addr, &[])
}

pub fn rollover_tcp_with_admin_token(addr: SocketAddr, token: &[u8; 32]) -> Result<RolloverMeta, DropError> {
    rollover_request(addr, &[ROLLOVER_AUTH_MAGIC.as_slice(), token].concat())
}

/// Largest batch of entries one `/sync-fetch` or `/sync-merge` request carries (at least one).
const SYNC_CHUNK_BYTES: usize = 1 << 20;

/// Reconcile the open epoch of two replicas slot by slot (board) and bucket by bucket (both
/// directories): diff the per-entry hashes, fetch each side's differing entries, and merge them
/// into the other side, presenting each replica its own `sync` token. Returns the number of
/// entries that differed. Both replicas must be sealed ([`rollover_replicated_with_admin_token`]
/// seals them); merges into an unsealed replica are refused.
pub fn reconcile_replicated_with_admin_token(replicas: [SocketAddr; 2], tokens: &[ReplicaTokens; 2]) -> Result<usize, DropError> {
    let mut differed = 0usize;
    for kind in [SYNC_BOARD, SYNC_NOTES, SYNC_HANDSHAKE] {
        let digests = |r: usize| admin_request(replicas[r], "/sync-digests", &tokens[r].sync, &[kind, 1]);
        let (da, db) = both(|| digests(0), || digests(1));
        let (da, db) = match (da, db) {
            (Ok(a), Ok(b)) => (a, b),
            // Both replicas lack this directory: nothing to reconcile.
            (Err(DropError::Http { status: 400, .. }), Err(DropError::Http { status: 400, .. })) if kind != SYNC_BOARD => continue,
            (Err(e), _) | (_, Err(e)) => return Err(e),
        };
        let parse = |d: &[u8]| -> Result<(u64, usize, usize), DropError> {
            let epoch = read_u64_le(d, 0).ok_or(DropError::Protocol("bad /sync-digests"))?;
            let count = read_u32_le(d, 8).ok_or(DropError::Protocol("bad /sync-digests"))? as usize;
            let width = read_u64_le(d, 12).and_then(|v| usize::try_from(v).ok())
                .ok_or(DropError::Protocol("bad /sync-digests width"))?;
            if width == 0 || count.checked_mul(32) != Some(d.len() - 20) {
                return Err(DropError::Protocol("bad /sync-digests shape"));
            }
            Ok((epoch, count, width))
        };
        let (epoch, count, width) = parse(&da)?;
        if (epoch, count, width) != parse(&db)? {
            return Err(DropError::ReplicaMismatch);
        }
        let diff: Vec<u32> = da[20..].chunks_exact(32).zip(db[20..].chunks_exact(32))
            .enumerate().filter_map(|(i, (a,b))| (a != b).then_some(i as u32)).collect();
        differed += diff.len();
        drop((da, db));
        // Fetch both halves before merging each independent set of slots.
        // Keep only the current chunk of payloads, even if every slot differs.
        for chunk in diff.chunks(continuity::chunk_size(width)) {
            let mut request = vec![kind];
            request.extend_from_slice(&epoch.to_le_bytes());
            request.extend_from_slice(&(chunk.len() as u32).to_le_bytes());
            for i in chunk {
                request.extend_from_slice(&i.to_le_bytes());
            }
            let fetch = |r: usize| -> Result<Vec<u8>, DropError> {
                let raw = admin_request(replicas[r], "/sync-fetch", &tokens[r].sync, &request)?;
                if !continuity::valid_entries(&raw, chunk, width) {
                    return Err(DropError::Protocol("wrong /sync-fetch entries"));
                }
                Ok(raw)
            };
            let (a, b) = both(|| fetch(0), || fetch(1));
            let (a, b) = (a?, b?);
            let merge = |r: usize, raw: &[u8]| {
                let mut rest = Vec::with_capacity(9 + raw.len());
                rest.extend_from_slice(&request[..9]);
                rest.extend_from_slice(raw);
                admin_request(replicas[r], "/sync-merge", &tokens[r].sync, &rest)
            };
            let (ma, mb) = both(|| merge(0, &b), || merge(1, &a));
            ma?;
            mb?;
        }
    }
    Ok(differed)
}

/// Unauthenticated two-replica rollover, retained as the negative-path client; it cannot
/// reconcile and replicas without an operator token refuse it.
pub fn rollover_replicated(replicas: [SocketAddr; 2]) -> Result<RolloverMeta, DropError> {
    let a = rollover_tcp(replicas[0])?;
    let b = rollover_tcp(replicas[1])?;
    if a != b {
        return Err(DropError::ReplicaMismatch);
    }
    Ok(a)
}

/// The operators' replicated rollover: seal both replicas, reconcile them
/// ([`reconcile_replicated_with_admin_token`]), confirm they hold one state, and freeze both
/// under that state as a fence. Each replica sees only its own tokens. The frozen boards are
/// then identical, which is what two-server PIR needs; a write that reached one replica only
/// cannot make the epoch unreadable, and a conflicting one is quarantined, not erased.
/// If one replica is one epoch ahead, complete only its peer's matching rollover.
/// When both are at the same epoch, this starts a new operation. Persist the
/// intended epoch and use [`rollover_replicated_at`] for retries across restarts.
pub fn rollover_replicated_with_admin_token(replicas: [SocketAddr; 2], tokens: &[ReplicaTokens; 2]) -> Result<RolloverMeta, DropError> {
    continuity::next(replicas, tokens)
}

/// Single-replica post into the lowest free slot. Replicated posters use [`post_replicated`].
pub fn post(addr: SocketAddr, payload: &[u8]) -> Result<Receipt, DropError> {
    Receipt::from_bytes(&request(addr, "POST", "/post", payload)?).ok_or(DropError::Protocol("bad receipt"))
}

pub fn post_with_credential(addr: SocketAddr, credential: &[u8], payload: &[u8]) -> Result<Receipt, DropError> {
    let body = with_credential(Some(credential), payload)?;
    Receipt::from_bytes(&request(addr, "POST", "/post", &body)?).ok_or(DropError::Protocol("bad receipt"))
}

/// One replica leg of a replicated post: `payload` sealed for `epoch` into write-once `slot`.
/// The write is idempotent, so a transport error is retried on the same slot.
fn post_pinned_leg(
    addr: SocketAddr,
    credential: Option<&[u8]>,
    epoch: u64,
    slot: usize,
    payload: &[u8],
) -> Result<Receipt, DropError> {
    let mut req = Vec::with_capacity(24 + payload.len());
    req.extend_from_slice(SLOT_POST_MAGIC);
    req.extend_from_slice(&epoch.to_le_bytes());
    req.extend_from_slice(&(slot as u64).to_le_bytes());
    req.extend_from_slice(payload);
    let body = with_credential(credential, &req)?;
    let mut last = DropError::Protocol("no attempt");
    for _ in 0..POST_LEG_RETRIES {
        match request(addr, "POST", "/post", &body) {
            Ok(r) => return Receipt::from_bytes(&r).ok_or(DropError::Protocol("bad receipt")),
            Err(DropError::Io(e)) => last = DropError::Io(e),
            Err(e) => return Err(e),
        }
    }
    Err(last)
}

/// Post `payload` (sealed for `epoch`) to both replicas at the same content-derived write-once
/// slot ([`placement_slot`]), both legs at once. A slot taken on either replica moves both to the
/// next probe; a receipt is returned only when both replicas accepted the identical entry. Any
/// leg that landed alone is reconciled into the other replica, or cleared, before the epoch
/// freezes, and never shifts another entry's slot.
/// Callers resuming an interrupted upload must supply the original epoch and
/// exact sealed bytes. A spent admission credential may require reconciliation.
pub fn post_replicated_at(
    replicas: [SocketAddr; 2],
    credential: Option<&[u8]>,
    epoch: u64,
    payload: &[u8],
) -> Result<Receipt, DropError> {
    let n_slots = epoch_meta(replicas[0])?.n_slots;
    let address = content_address(epoch, payload);
    for attempt in 0..PLACEMENT_PROBES {
        let slot = placement_slot(epoch, &address, attempt, n_slots);
        let (ra, rb) = both(
            || post_pinned_leg(replicas[0], credential, epoch, slot, payload),
            || post_pinned_leg(replicas[1], credential, epoch, slot, payload),
        );
        match (ra, rb) {
            (Ok(a), Ok(b)) if a == b => return Ok(a),
            (Ok(_), Ok(_)) => return Err(DropError::ReplicaMismatch),
            // A credential is spent per accepted leg, so only an unpaid post walks on.
            (Err(DropError::Http { status: 409, .. }), _) | (_, Err(DropError::Http { status: 409, .. }))
                if credential.is_none() => {}
            (Err(e), _) | (_, Err(e)) => return Err(e),
        }
    }
    Err(DropError::Board(DeadDropError::BoardFull))
}

/// Post to both replicas of the open epoch (see [`post_replicated_at`]).
pub fn post_replicated(replicas: [SocketAddr; 2], payload: &[u8]) -> Result<Receipt, DropError> {
    let epoch = epoch_meta(replicas[0])?.epoch;
    post_replicated_at(replicas, None, epoch, payload)
}

/// Paid/stamped [`post_replicated`]. Each replica spends the credential once; if the probe slot
/// is taken the post fails with `409` and the caller retries with a fresh credential.
pub fn post_replicated_with_credential(replicas: [SocketAddr; 2], credential: &[u8], payload: &[u8]) -> Result<Receipt, DropError> {
    let epoch = epoch_meta(replicas[0])?.epoch;
    post_replicated_at(replicas, Some(credential), epoch, payload)
}

/// Resolve frozen board shape `(epoch, n_slots, slot_bytes)` for `receipt`. Two-server PIR reads
/// frozen epochs only.
fn shape_for(addr: SocketAddr, receipt: &Receipt) -> Result<(u64, usize, usize), DropError> {
    let m = epoch_meta(addr)?;
    let f = m
        .frozen_epochs
        .iter()
        .find(|f| f.epoch == receipt.epoch)
        .ok_or(DropError::Protocol("the receipt's epoch is not frozen on this replica"))?;
    if receipt.slot >= f.n_slots {
        return Err(DropError::Protocol("receipt slot out of range for frozen epoch"));
    }
    Ok((f.epoch, f.n_slots, f.slot_bytes))
}

fn shape_for_both(replicas: [SocketAddr; 2], receipt: &Receipt) -> Result<(u64, usize, usize), DropError> {
    let (a, b) = both(|| shape_for(replicas[0], receipt), || shape_for(replicas[1], receipt));
    let a = a?;
    if a != b? {
        return Err(DropError::ReplicaMismatch);
    }
    Ok(a)
}

/// Two-server XOR PIR over TCP from a frozen epoch, both queries at once.
pub fn pickup_xor_tcp(replicas: [SocketAddr; 2], receipt: &Receipt, rng: &mut Xof) -> Result<Vec<u8>, DropError> {
    pickup_xor_tcp_admitted(replicas, [None, None], receipt, rng)
}

/// One independently admitted XOR query per replica.
pub fn pickup_xor_tcp_with_credentials(
    replicas: [SocketAddr; 2], credentials: [&[u8]; 2], receipt: &Receipt, rng: &mut Xof,
) -> Result<Vec<u8>, DropError> {
    pickup_xor_tcp_admitted(replicas, credentials.map(Some), receipt, rng)
}

fn pickup_xor_tcp_admitted(
    replicas: [SocketAddr; 2], credentials: [Option<&[u8]>; 2], receipt: &Receipt, rng: &mut Xof,
) -> Result<Vec<u8>, DropError> {
    let (ep, n_slots, slot_bytes) = shape_for_both(replicas, receipt)?;
    let [q0, q1] = xor_query(n_slots, receipt.slot, rng)?;
    let path = format!("/pir-xor?epoch={ep}");
    let q0 = with_credential(credentials[0], &q0.0)?;
    let q1 = with_credential(credentials[1], &q1.0)?;
    let (a0, a1) = both(
        || request(replicas[0], "POST", &path, &q0),
        || request(replicas[1], "POST", &path, &q1),
    );
    let (a0, a1) = (a0?, a1?);
    if a0.len() != 32 + slot_bytes || a1.len() != 32 + slot_bytes {
        return Err(DropError::Protocol("answer has the wrong length"));
    }
    // No whole-board digest gate: the content address in the receipt checks the slot itself.
    Ok(open_slot(&xor_reconstruct(&a0[32..], &a1[32..]), receipt)?)
}

/// Two-server AES-NI BGI16 DPF-XOR PIR over TCP (`0 B` hint, `120–256 B` query upload).
pub fn pickup_dpf_tcp(replicas: [SocketAddr; 2], receipt: &Receipt, rng: &mut Xof) -> Result<Vec<u8>, DropError> {
    pickup_dpf_tcp_admitted(replicas, [None, None], receipt, rng)
}

/// [`pickup_dpf_tcp`] against replicas with admission configured: `credentials[i]` is spent at
/// replica `i`.
pub fn pickup_dpf_tcp_with_credentials(
    replicas: [SocketAddr; 2],
    credentials: [&[u8]; 2],
    receipt: &Receipt,
    rng: &mut Xof,
) -> Result<Vec<u8>, DropError> {
    pickup_dpf_tcp_admitted(replicas, [Some(credentials[0]), Some(credentials[1])], receipt, rng)
}

fn pickup_dpf_tcp_admitted(
    replicas: [SocketAddr; 2],
    credentials: [Option<&[u8]>; 2],
    receipt: &Receipt,
    rng: &mut Xof,
) -> Result<Vec<u8>, DropError> {
    let (ep, n_slots, slot_bytes) = shape_for_both(replicas, receipt)?;
    let keys = dpf_gen(n_slots, receipt.slot, rng)?;
    let mut bodies = Vec::with_capacity(2);
    for (key, cred) in keys.iter().zip(credentials) {
        let mut body = Vec::with_capacity(8 + key.wire_bytes());
        body.extend_from_slice(&ep.to_le_bytes());
        body.extend_from_slice(&key.to_bytes());
        bodies.push(with_credential(cred, &body)?);
    }
    let (a0, a1) = both(
        || request(replicas[0], "POST", "/pir-dpf", &bodies[0]),
        || request(replicas[1], "POST", "/pir-dpf", &bodies[1]),
    );
    let (a0, a1) = (a0?, a1?);
    if a0.len() != 32 + slot_bytes || a1.len() != 32 + slot_bytes {
        return Err(DropError::Protocol("DPF answer has the wrong length"));
    }
    Ok(open_slot(&xor_reconstruct(&a0[32..], &a1[32..]), receipt)?)
}

/// Batched L2-cache-tiled cohort BGI16 DPF-XOR PIR pickup over TCP (`/pir-dpf-batch`).
/// All `receipts` must belong to the same frozen epoch, at most [`MAX_PIR_BATCH_QUERIES`] of them.
pub fn pickup_dpf_batch_tcp(
    replicas: [SocketAddr; 2],
    receipts: &[Receipt],
    rng: &mut Xof,
) -> Result<Vec<Vec<u8>>, DropError> {
    pickup_dpf_batch_tcp_admitted(replicas, [None, None], receipts, rng)
}

/// An empty batch spends nothing. A nonempty batch uses one credential
/// on each replica, regardless of the number of receipts in the batch.
pub fn pickup_dpf_batch_tcp_with_credentials(
    replicas: [SocketAddr; 2], credentials: [&[u8]; 2], receipts: &[Receipt], rng: &mut Xof,
) -> Result<Vec<Vec<u8>>, DropError> {
    pickup_dpf_batch_tcp_admitted(replicas, credentials.map(Some), receipts, rng)
}

fn pickup_dpf_batch_tcp_admitted(
    replicas: [SocketAddr; 2], credentials: [Option<&[u8]>; 2], receipts: &[Receipt], rng: &mut Xof,
) -> Result<Vec<Vec<u8>>, DropError> {
    if receipts.is_empty() {
        return Ok(Vec::new());
    }
    if receipts.len() > MAX_PIR_BATCH_QUERIES {
        return Err(DropError::Protocol("more receipts than MAX_PIR_BATCH_QUERIES"));
    }
    let (ep, n_slots, slot_bytes) = shape_for_both(replicas, &receipts[0])?;
    if receipts.iter().any(|r| r.epoch != ep || r.slot >= n_slots) {
        return Err(DropError::Protocol("all batched receipts must share one valid epoch"));
    }

    let mut bodies = [Vec::new(), Vec::new()];
    for b in &mut bodies {
        b.extend_from_slice(&ep.to_le_bytes());
        b.extend_from_slice(&(receipts.len() as u32).to_le_bytes());
    }
    for r in receipts {
        let [k0, k1] = dpf_gen(n_slots, r.slot, rng)?;
        for (body, k) in bodies.iter_mut().zip([k0, k1]) {
            let kb = k.to_bytes();
            body.extend_from_slice(&(kb.len() as u16).to_le_bytes());
            body.extend_from_slice(&kb);
        }
    }

    for (body, credential) in bodies.iter_mut().zip(credentials) {
        if credential.is_some() {
            *body = with_credential(credential, body)?;
        }
    }
    let (a0, a1) = both(
        || request(replicas[0], "POST", "/pir-dpf-batch", &bodies[0]),
        || request(replicas[1], "POST", "/pir-dpf-batch", &bodies[1]),
    );
    let (a0, a1) = (a0?, a1?);
    let want_len = 32 + 4 + receipts.len() * slot_bytes;
    if a0.len() != want_len || a1.len() != want_len {
        return Err(DropError::Protocol("batched DPF answer length mismatch"));
    }
    let mut out = Vec::with_capacity(receipts.len());
    for (qi, receipt) in receipts.iter().enumerate() {
        let lo = 36 + qi * slot_bytes;
        let hi = lo + slot_bytes;
        let raw = xor_reconstruct(&a0[lo..hi], &a1[lo..hi]);
        out.push(open_slot(&raw, receipt)?);
    }
    Ok(out)
}

/// Single-server `StreamReinsPIRe-PIR` over TCP (`/hint-rlwe` + `/pir-rlwe`), reusing
/// `dark-pouw::stream_reinspire`'s 58-bit `Q_STREAM` (`~29 KiB` epoch hint on `4 KiB` boards —
/// `>550×` smaller than SimplePIR's `16 MiB` hint).
pub fn pickup_rlwe_tcp(replica: SocketAddr, receipt: &Receipt, rng: &mut Xof) -> Result<Vec<u8>, DropError> {
    pickup_rlwe_tcp_admitted(replica, None, receipt, rng)
}

/// Use one credential for the RLWE query, after checking the public hint.
pub fn pickup_rlwe_tcp_with_credential(
    replica: SocketAddr, credential: &[u8], receipt: &Receipt, rng: &mut Xof,
) -> Result<Vec<u8>, DropError> {
    pickup_rlwe_tcp_admitted(replica, Some(credential), receipt, rng)
}

fn pickup_rlwe_tcp_admitted(
    replica: SocketAddr, credential: Option<&[u8]>, receipt: &Receipt, rng: &mut Xof,
) -> Result<Vec<u8>, DropError> {
    let (ep, n_slots, slot_bytes) = shape_for(replica, receipt)?;
    let hint_raw = request(replica, "GET", &format!("/hint-rlwe?epoch={ep}"), &[])?;
    let hint = StreamRlweHint::from_bytes(&hint_raw)?;
    if hint.epoch != ep
        || hint.n_slots != n_slots
        || hint.slot_bytes != slot_bytes
        || hint.seed != stream_pir_seed(ep, n_slots, slot_bytes)
    {
        return Err(DropError::Protocol("server proposed non-standard StreamReinsPIRe-PIR parameters"));
    }
    let params = hint.params;
    let n_cols = hint.n_cols();
    let client = StreamReinsPirePirClient::new(hint);
    let (ksk, query, state) = client.query(receipt.slot, rng)?;

    let ksk_bytes = ksk.to_bytes(&params);
    let query_bytes = query.to_bytes();
    let mut body = Vec::with_capacity(12 + ksk_bytes.len() + query_bytes.len());
    body.extend_from_slice(&ep.to_le_bytes());
    body.extend_from_slice(&(ksk_bytes.len() as u32).to_le_bytes());
    body.extend_from_slice(&ksk_bytes);
    body.extend_from_slice(&query_bytes);

    if credential.is_some() {
        body = with_credential(credential, &body)?;
    }
    let resp = request(replica, "POST", "/pir-rlwe", &body)?;
    if resp.len() < 32 {
        return Err(DropError::Protocol("truncated /pir-rlwe answer"));
    }
    let b_star = unpack_bits(&resp[32..], STREAM_Q_BITS, n_cols)
        .ok_or(DropError::Protocol("corrupt 58-bit b* in /pir-rlwe answer"))?;
    if b_star.iter().any(|&v| v >= Q_STREAM) {
        return Err(DropError::Protocol("non-canonical b* residue"));
    }
    let raw = client.recover(&state, &b_star)?;
    Ok(open_slot(&raw, receipt)?)
}

// ---------------------------------------------------------------------------------------------
// dregg-onion (DRGHOR03 + DRGCONV01 + DRGSTMP2) Transport Wrapper & Fixed-Cadence Retry
// ---------------------------------------------------------------------------------------------

const ONION_OP_POST: u8 = 1;
const ONION_OP_PIR_DPF: u8 = 2;
const ONION_OP_PIR_RLWE: u8 = 3;
const ONION_OP_DISCOVERY_DEPOSIT: u8 = 4;
const ONION_OP_DISCOVERY_PIR_DPF: u8 = 5;
const ONION_OP_HANDSHAKE_DEPOSIT: u8 = 6;
const ONION_OP_HANDSHAKE_PIR_DPF: u8 = 7;

const ONION_STATUS_OK: u8 = 0;
const ONION_STATUS_STAMP_REJECTED: u8 = 1;
const ONION_STATUS_BOARD_ERR: u8 = 2;
const ONION_STATUS_MALFORMED: u8 = 3;

/// Fixed-cadence retry discipline closing active corruption reaction-attack timing oracles:
/// on [`DeadDropError::Integrity`] or transport failure, never retries immediately; waits strictly
/// until the next scheduled metronome cadence slot (`cadence`). With [`Self::run_with_cover`] the
/// client also keeps emitting cover queries at the same cadence for a random number of slots
/// after it gives up, so an attacker who corrupts every attempt cannot tell from the traffic when
/// the client stopped trying.
#[derive(Clone, Copy, Debug)]
pub struct FixedCadenceRetryPolicy {
    pub cadence: Duration,
    pub max_attempts: usize,
    /// Upper bound of the random cover tail after give-up (`0` disables it).
    pub cover_tail_max: usize,
}

impl FixedCadenceRetryPolicy {
    pub fn new(cadence: Duration, max_attempts: usize) -> Self {
        let max_attempts = max_attempts.max(1);
        Self { cadence, max_attempts, cover_tail_max: max_attempts }
    }

    pub fn with_cover_tail_max(mut self, cover_tail_max: usize) -> Self {
        self.cover_tail_max = cover_tail_max;
        self
    }

    fn retryable(e: &DropError) -> bool {
        matches!(
            e,
            DropError::Board(DeadDropError::Integrity)
                | DropError::ReplicaMismatch
                | DropError::Io(_)
                | DropError::Onion(_)
                | DropError::Hornet(_)
        )
    }

    fn wait_rest_of_slot(&self, slot_start: Instant) {
        let elapsed = slot_start.elapsed();
        if elapsed < self.cadence {
            std::thread::sleep(self.cadence - elapsed);
        }
    }

    /// Execute `op(attempt)` with fixed-cadence spacing between attempts on retryable failures.
    pub fn run<T, F>(&self, mut op: F) -> Result<T, DropError>
    where
        F: FnMut(usize) -> Result<T, DropError>,
    {
        self.run_with_cover(&mut (), |_, attempt| op(attempt), |_, _| {}, 0)
    }

    /// [`Self::run`], then, if every attempt failed, `cover(state, slot)` for `tail` further
    /// cadence slots (callers draw `tail` uniformly from `1..=cover_tail_max`). `state` is shared
    /// by `op` and `cover` (typically the client's connections and randomness).
    pub fn run_with_cover<S, T>(
        &self,
        state: &mut S,
        mut op: impl FnMut(&mut S, usize) -> Result<T, DropError>,
        mut cover: impl FnMut(&mut S, usize),
        tail: usize,
    ) -> Result<T, DropError> {
        let mut last_err = DropError::Protocol("no attempts executed");
        let mut used = 0usize;
        let tail_slots = tail.min(self.cover_tail_max);
        for attempt in 0..self.max_attempts {
            let slot_start = Instant::now();
            used = attempt + 1;
            match op(state, attempt) {
                Ok(val) => return Ok(val),
                Err(e) => {
                    let retryable = Self::retryable(&e);
                    last_err = e;
                    if !retryable {
                        break;
                    }
                    if attempt + 1 >= self.max_attempts {
                        if tail_slots > 0 {
                            self.wait_rest_of_slot(slot_start);
                        }
                        break;
                    }
                    self.wait_rest_of_slot(slot_start);
                }
            }
        }
        for j in 0..tail_slots {
            let slot_start = Instant::now();
            cover(state, used + j);
            self.wait_rest_of_slot(slot_start);
        }
        Err(last_err)
    }
}

/// One input cell of a gateway tick after pass 1.
enum GatewayCell {
    /// Not an authentic request: answered with a cover packet.
    Cover,
    /// Fully answered in pass 1.
    Reply(SurbEnvelope, Vec<u8>),
    /// A PIR request whose keys are scanned in pass 2 (`target: None` is the board).
    Dpf { surb: SurbEnvelope, target: Option<DropDirectory>, epoch: u64, keys: Vec<DpfKey> },
}

/// `epoch_le8 || k_u8 || [bucket_le4]*k || row` with `1 <= k <= SPILL_BUCKETS`.
fn parse_directory_deposit(body: &[u8], row_bytes: usize) -> Option<(u64, Vec<u32>, &[u8])> {
    let epoch = read_u64_le(body, 0)?;
    let k = usize::from(*body.get(8)?);
    if k == 0 || k > SPILL_BUCKETS || body.len() != 9 + 4 * k + row_bytes {
        return None;
    }
    let buckets = (0..k).map(|i| read_u32_le(body, 9 + 4 * i)).collect::<Option<Vec<u32>>>()?;
    Some((epoch, buckets, &body[9 + 4 * k..]))
}

/// `epoch_le8 || k_u8 || [len_le2 || DpfKey]*k` with `1 <= k <= SPILL_BUCKETS`.
fn parse_directory_pir(body: &[u8]) -> Option<(u64, Vec<DpfKey>)> {
    let epoch = read_u64_le(body, 0)?;
    let k = usize::from(*body.get(8)?);
    if k == 0 || k > SPILL_BUCKETS {
        return None;
    }
    let mut off = 9usize;
    let mut keys = Vec::with_capacity(k);
    for _ in 0..k {
        let len = usize::from(read_u16_le(body, off)?);
        off += 2;
        keys.push(DpfKey::from_bytes(body.get(off..off.checked_add(len)?)?).ok()?);
        off += len;
    }
    (off == body.len()).then_some((epoch, keys))
}

/// Live 3-hop `DRGHOR03` + `DRGCONV01` + `DRGSTMP2` post-quantum anonymous conveyor gateway wrapping a dead-drop
/// [`Replica`]. Each incoming cell is sealed end-to-end under the gateway's hybrid PQ `worker_pk`
/// (`ML-KEM-768 + Decaf448` + `ChaCha20-Poly1305`) carrying an embedded `3,692 B` PQ `SURB-AHDR`,
/// a length-prefixed relay-bound `DRGSTMP2` PQ-ZK Mode B stamp, and the dead-drop operation
/// (`OP_POST`, `OP_PIR_DPF`, `OP_PIR_RLWE`), so exit relay `R_3` observes only uniform opaque cells.
pub struct OnionDeadDropGateway {
    pub conveyor: LiveTcpConveyor,
    pub replica: Arc<Replica>,
    pub stamp_verifier: Arc<Mutex<RelayStampVerifier>>,
    pub worker_pk: WorkerPublicKey,
    pub class: CellClass,
}

impl OnionDeadDropGateway {
    /// Start a live 3-relay loopback TCP HORNET Conveyor fronting `replica` and enforcing
    /// `DRGSTMP2` [`StampTier::StatelessDeadDropPir`] stamps through `stamp_verifier`.
    pub fn start(
        relays: [RelayNode; HOPS],
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        worker_id: u32,
        batch_size: usize,
        class: CellClass,
        faults: ConveyorFaults,
        replica: Arc<Replica>,
        stamp_verifier: RelayStampVerifier,
    ) -> Result<Self, DropError> {
        let rep = replica.clone();
        let verifier = Arc::new(Mutex::new(stamp_verifier));
        let ver_worker = verifier.clone();
        let worker_kp = generate_worker_keypair();
        let worker_pk = worker_kp.public.clone();
        let cover_return_pool =
            CoverReturnPool::provision(&relays, cohort_id, t_start, t_end, batch_size, class)?;

        let conveyor = LiveTcpConveyor::start_with_config(
            relays,
            cohort_id,
            t_start,
            t_end,
            worker_id,
            batch_size,
            class,
            ConveyorConfig {
                faults,
                cover_format: CoverPayloadFormat::SealedPq,
                ..Default::default()
            },
            move |tick_id, cells| {
                let mut replies = Vec::with_capacity(cells.len());
                let mut cover_idx = 0usize;
                let cover_pool_len = cover_return_pool.len().max(1);

                let mut emit_cover = |out: &mut Vec<BackwardPacket>| {
                    if let Ok(cov) =
                        cover_return_pool.build_cover_reply(tick_id, cover_idx % cover_pool_len)
                    {
                        out.push(cov);
                    }
                    cover_idx += 1;
                };

                let seal_fixed_reply = |surb: SurbEnvelope, plain: &[u8]| -> Option<BackwardPacket> {
                    let reply_cell = pack_reply_data_cell(class, plain)
                        .or_else(|_| pack_reply_data_cell(class, &[ONION_STATUS_BOARD_ERR]))
                        .ok()?;
                    surb.try_seal_reply(tick_id, cohort_id, &reply_cell).ok()
                };

                // Pass 1: authenticate, spend stamps and run every non-scan operation; keep the
                // DPF keys of PIR cells aside so pass 2 scans each (board, epoch) once per tick.
                let mut pending: Vec<GatewayCell> = Vec::with_capacity(cells.len());
                for cell in cells {
                    let Ok(Some(msg)) = unpack_sealed_e2e_cell(
                        &worker_kp,
                        tick_id,
                        cohort_id,
                        class,
                        &cell,
                    ) else {
                        pending.push(GatewayCell::Cover);
                        continue;
                    };
                    if msg.len() < SURB_ENVELOPE_LEN + 4 + 1 {
                        pending.push(GatewayCell::Cover);
                        continue;
                    }
                    let Ok(surb) = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN]) else {
                        pending.push(GatewayCell::Cover);
                        continue;
                    };
                    let stamp_len = u32::from_le_bytes(
                        msg[SURB_ENVELOPE_LEN..SURB_ENVELOPE_LEN + 4].try_into().unwrap(),
                    ) as usize;
                    let stamp_start = SURB_ENVELOPE_LEN + 4;
                    let Some(stamp_end) = stamp_start.checked_add(stamp_len) else {
                        pending.push(GatewayCell::Cover);
                        continue;
                    };
                    if stamp_len > MAX_BLIND_STAMP_WIRE_BYTES || stamp_end + 1 > msg.len() {
                        pending.push(GatewayCell::Reply(surb, vec![ONION_STATUS_MALFORMED]));
                        continue;
                    }
                    let stamp_slice = &msg[stamp_start..stamp_end];
                    let op = msg[stamp_end];
                    let body = &msg[stamp_end + 1..];

                    let Ok(stamp) = BlindStamp::from_bytes(stamp_slice) else {
                        pending.push(GatewayCell::Reply(surb, vec![ONION_STATUS_MALFORMED]));
                        continue;
                    };
                    let spent = match ver_worker.lock() {
                        Ok(mut v) => {
                            if v.verify_and_spend_compact(&stamp, StampTier::StatelessDeadDropPir).is_ok() {
                                Ok(())
                            } else {
                                Err(ONION_STATUS_STAMP_REJECTED)
                            }
                        }
                        Err(_) => Err(ONION_STATUS_BOARD_ERR),
                    };
                    if let Err(status) = spent {
                        pending.push(GatewayCell::Reply(surb, vec![status]));
                        continue;
                    }

                    pending.push(match op {
                        ONION_OP_POST => GatewayCell::Reply(
                            surb,
                            match rep.post_request(body) {
                                Ok(receipt) => {
                                    let mut out = Vec::with_capacity(1 + Receipt::BYTES);
                                    out.push(ONION_STATUS_OK);
                                    out.extend_from_slice(&receipt.to_bytes());
                                    out
                                }
                                Err(_) => vec![ONION_STATUS_BOARD_ERR],
                            },
                        ),
                        ONION_OP_PIR_DPF => match (read_u64_le(body, 0), DpfKey::from_bytes(body.get(8..).unwrap_or(&[]))) {
                            (Some(epoch), Ok(key)) => GatewayCell::Dpf { surb, target: None, epoch, keys: vec![key] },
                            _ => GatewayCell::Reply(surb, vec![ONION_STATUS_MALFORMED]),
                        },
                        ONION_OP_PIR_RLWE => GatewayCell::Reply(
                            surb,
                            match (read_u64_le(body, 0), read_u32_le(body, 8)) {
                                (Some(ep), Some(ksk_len_u32)) => {
                                    let ksk_len = ksk_len_u32 as usize;
                                    if ksk_len > body.len().saturating_sub(12) {
                                        vec![ONION_STATUS_MALFORMED]
                                    } else {
                                        match rep.rlwe_answer_direct(
                                            ep,
                                            &body[12..12 + ksk_len],
                                            &body[12 + ksk_len..],
                                        ) {
                                            Ok((digest, packed_b_star)) => {
                                                let mut out =
                                                    Vec::with_capacity(1 + 32 + packed_b_star.len());
                                                out.push(ONION_STATUS_OK);
                                                out.extend_from_slice(&digest);
                                                out.extend_from_slice(&packed_b_star);
                                                out
                                            }
                                            Err(_) => vec![ONION_STATUS_BOARD_ERR],
                                        }
                                    }
                                }
                                _ => vec![ONION_STATUS_MALFORMED],
                            },
                        ),
                        ONION_OP_DISCOVERY_DEPOSIT | ONION_OP_HANDSHAKE_DEPOSIT => {
                            let which = if op == ONION_OP_DISCOVERY_DEPOSIT {
                                DropDirectory::Notes
                            } else {
                                DropDirectory::Handshake
                            };
                            GatewayCell::Reply(
                                surb,
                                match parse_directory_deposit(body, which.row_bytes()) {
                                    Some((epoch, buckets, row)) => {
                                        match rep.directory_deposit_direct(which, epoch, &buckets, row) {
                                            Ok(epoch) => {
                                                let mut out = vec![ONION_STATUS_OK];
                                                out.extend_from_slice(&epoch.to_le_bytes());
                                                out
                                            }
                                            Err(_) => vec![ONION_STATUS_BOARD_ERR],
                                        }
                                    }
                                    None => vec![ONION_STATUS_MALFORMED],
                                },
                            )
                        }
                        ONION_OP_DISCOVERY_PIR_DPF | ONION_OP_HANDSHAKE_PIR_DPF => {
                            let which = if op == ONION_OP_DISCOVERY_PIR_DPF {
                                DropDirectory::Notes
                            } else {
                                DropDirectory::Handshake
                            };
                            match parse_directory_pir(body) {
                                Some((epoch, keys)) => GatewayCell::Dpf { surb, target: Some(which), epoch, keys },
                                None => GatewayCell::Reply(surb, vec![ONION_STATUS_MALFORMED]),
                            }
                        }
                        _ => GatewayCell::Reply(surb, vec![ONION_STATUS_MALFORMED]),
                    });
                }

                // Pass 2: one cache-tiled scan per (board, epoch) for all of this tick's keys.
                let mut groups: BTreeMap<(Option<DropDirectory>, u64), Vec<(usize, usize)>> = BTreeMap::new();
                for (ci, p) in pending.iter().enumerate() {
                    if let GatewayCell::Dpf { target, epoch, keys, .. } = p {
                        let g = groups.entry((*target, *epoch)).or_default();
                        g.extend((0..keys.len()).map(|ki| (ci, ki)));
                    }
                }
                let scan = |target: Option<DropDirectory>, epoch: u64, keys: &[DpfKey]| match target {
                    None => rep.dpf_answer_batch_direct(epoch, keys),
                    Some(which) => rep.directory_dpf_answer_batch_direct(which, epoch, keys),
                };
                let mut answers: Vec<Vec<Option<([u8; 32], Vec<u8>)>>> = pending
                    .iter()
                    .map(|p| match p {
                        GatewayCell::Dpf { keys, .. } => vec![None; keys.len()],
                        _ => Vec::new(),
                    })
                    .collect();
                for ((target, epoch), members) in &groups {
                    let key_of = |&(ci, ki): &(usize, usize)| match &pending[ci] {
                        GatewayCell::Dpf { keys, .. } => keys[ki].clone(),
                        _ => unreachable!("groups index DPF cells only"),
                    };
                    let keys: Vec<DpfKey> = members.iter().map(key_of).collect();
                    match scan(*target, *epoch, &keys) {
                        Ok((digest, outs)) => {
                            for (&(ci, ki), a) in members.iter().zip(outs) {
                                answers[ci][ki] = Some((digest, a));
                            }
                        }
                        // One malformed key (wrong depth) must not fail its cohort: answer the
                        // group key by key instead.
                        Err(_) => {
                            for (m, key) in members.iter().zip(&keys) {
                                if let Ok((digest, mut outs)) = scan(*target, *epoch, std::slice::from_ref(key)) {
                                    answers[m.0][m.1] = outs.pop().map(|a| (digest, a));
                                }
                            }
                        }
                    }
                }

                // Pass 3: exactly one fixed-size BackwardPacket per input cell, in order.
                for (p, ans) in pending.into_iter().zip(answers) {
                    let sealed = match p {
                        GatewayCell::Cover => None,
                        GatewayCell::Reply(surb, plain) => seal_fixed_reply(surb, &plain),
                        GatewayCell::Dpf { surb, .. } => {
                            let plain = match ans.into_iter().collect::<Option<Vec<_>>>() {
                                Some(parts) => {
                                    let mut out = vec![ONION_STATUS_OK];
                                    out.extend_from_slice(&parts[0].0);
                                    for (_, a) in &parts {
                                        out.extend_from_slice(a);
                                    }
                                    out
                                }
                                None => vec![ONION_STATUS_BOARD_ERR],
                            };
                            seal_fixed_reply(surb, &plain)
                        }
                    };
                    match sealed {
                        Some(bpkt) => replies.push(bpkt),
                        None => emit_cover(&mut replies),
                    }
                }
                replies
            },
        )?;

        Ok(Self {
            conveyor,
            replica,
            stamp_verifier: verifier,
            worker_pk,
            class,
        })
    }

    pub fn shutdown(self) {
        self.conveyor.shutdown();
    }
}

fn onion_request_payload(stamp: &BlindStamp, op: u8, body: &[u8]) -> Vec<u8> {
    let stamp_bytes = stamp.to_bytes();
    let mut msg = Vec::with_capacity(4 + stamp_bytes.len() + 1 + body.len());
    msg.extend_from_slice(&(stamp_bytes.len() as u32).to_le_bytes());
    msg.extend_from_slice(&stamp_bytes);
    msg.push(op);
    msg.extend_from_slice(body);
    msg
}

fn onion_open_reply(
    circuit: &ClientCircuit,
    state: &SurbState,
    class: CellClass,
    bwd_replies: &[BackwardPacket],
) -> Result<Vec<u8>, DropError> {
    for bwd in bwd_replies {
        if let Ok(raw_plain) = circuit.open_surb_reply(state, bwd) {
            let plain = match unpack_reply_cell(class, &raw_plain) {
                Ok(Some(p)) => p,
                _ => return Err(DropError::Protocol("malformed fixed-size onion dead-drop reply")),
            };
            if plain.is_empty() {
                return Err(DropError::Protocol("empty onion dead-drop reply"));
            }
            return match plain[0] {
                ONION_STATUS_OK => Ok(plain[1..].to_vec()),
                ONION_STATUS_STAMP_REJECTED => Err(DropError::Stamp(StampError::InvalidSignature)),
                ONION_STATUS_BOARD_ERR => Err(DropError::Protocol("dead-drop board rejected onion request")),
                _ => Err(DropError::Protocol("malformed onion dead-drop request")),
            };
        }
    }
    Err(DropError::Protocol("no authenticated SURB reply received on tick"))
}

fn onion_roundtrip(
    client: &mut TcpConveyorClient,
    circuit: &ClientCircuit,
    worker_pk: &WorkerPublicKey,
    tick_id: u64,
    class: CellClass,
    stamp: &BlindStamp,
    op: u8,
    body: &[u8],
) -> Result<Vec<u8>, DropError> {
    let (surb, state) = circuit.build_surb_envelope(tick_id, class.payload_bytes());
    let payload = onion_request_payload(stamp, op, body);
    let mut msg = Vec::with_capacity(SURB_ENVELOPE_LEN + payload.len());
    msg.extend_from_slice(&surb.to_bytes());
    msg.extend_from_slice(&payload);
    let cell = pack_sealed_e2e_data_cell(worker_pk, tick_id, circuit.cohort_id, class, &msg)?;
    let pkt = circuit.build_forward(tick_id, &cell);
    let bwd_replies = client.send_tick(tick_id, &[pkt])?;
    onion_open_reply(circuit, &state, class, &bwd_replies)
}

/// One-cell-per-tick anonymous sealed-PQ client for [`OnionDeadDropGateway`]. The epoch scheduler
/// calls [`Self::idle_tick`] whenever no request is ready; both methods use `send_paced_tick`.
pub struct PacedOnionDeadDropClient {
    client: TcpConveyorClient,
    pacer: EpochLockedPacer,
    class: CellClass,
    clock: ManualTickClock,
}

impl PacedOnionDeadDropClient {
    pub fn connect(gateway: &OnionDeadDropGateway, circuit: ClientCircuit) -> Result<Self, DropError> {
        let client = gateway.conveyor.connect()?;
        let clock = gateway.conveyor.tick_clock();
        let pacer = EpochLockedPacer::new_sealed(circuit, gateway.class, gateway.worker_pk.clone());
        Ok(Self { client, pacer, class: gateway.class, clock })
    }

    fn send(
        &mut self,
        msg: Option<&[u8]>,
        with_surb: bool,
    ) -> Result<(u64, Vec<BackwardPacket>, Option<SurbState>), DropError> {
        let tick = self.pacer.next_tick();
        self.clock.advance_to(tick);
        let sent = self.client.send_paced_tick(&mut self.pacer, msg, with_surb)?;
        Ok(sent)
    }

    pub fn idle_tick(&mut self) -> Result<u64, DropError> {
        let (tick, _replies, _) = self.send(None, false)?;
        Ok(tick)
    }

    fn roundtrip(&mut self, stamp: &BlindStamp, op: u8, body: &[u8]) -> Result<Vec<u8>, DropError> {
        let payload = onion_request_payload(stamp, op, body);
        let (_tick, replies, state) = self.send(Some(&payload), true)?;
        let state = state.ok_or(DropError::Protocol("paced request omitted its SURB state"))?;
        onion_open_reply(self.pacer.circuit(), &state, self.class, &replies)
    }

    pub fn post(&mut self, stamp: &BlindStamp, payload: &[u8]) -> Result<Receipt, DropError> {
        let raw = self.roundtrip(stamp, ONION_OP_POST, payload)?;
        Receipt::from_bytes(&raw).ok_or(DropError::Protocol("bad receipt from paced onion post"))
    }

    pub fn pacer_counts(&self) -> (u64, u64) {
        self.pacer.counts()
    }
}

/// Post a payload to a dead-drop replica anonymously through a 3-hop `DRGHOR03` PQ HORNET Conveyor
/// using end-to-end hybrid PQ sealed encryption to `worker_pk` and a relay-bound `DRGSTMP2` stamp.
pub fn onion_post(
    client: &mut TcpConveyorClient,
    circuit: &ClientCircuit,
    worker_pk: &WorkerPublicKey,
    tick_id: u64,
    class: CellClass,
    stamp: &BlindStamp,
    payload: &[u8],
) -> Result<Receipt, DropError> {
    let raw = onion_roundtrip(
        client,
        circuit,
        worker_pk,
        tick_id,
        class,
        stamp,
        ONION_OP_POST,
        payload,
    )?;
    Receipt::from_bytes(&raw).ok_or(DropError::Protocol("bad receipt from onion post"))
}

/// `epoch_le8 || DpfKey` bodies for the two shares of a board DPF query for `slot`.
fn board_dpf_bodies(epoch: u64, n_slots: usize, slot: usize, rng: &mut Xof) -> Result<[Vec<u8>; 2], DropError> {
    let keys = dpf_gen(n_slots, slot, rng)?;
    Ok(keys.map(|k| {
        let mut body = Vec::with_capacity(8 + k.wire_bytes());
        body.extend_from_slice(&epoch.to_le_bytes());
        body.extend_from_slice(&k.to_bytes());
        body
    }))
}

/// Send share 0 through conveyor 0 and share 1 through conveyor 1 at once, on two threads, so the
/// replicas (and anyone watching the uplinks) see the two shares in the same tick window rather
/// than one after the other's reply.
#[allow(clippy::too_many_arguments)]
fn onion_roundtrip_pair(
    clients: [&mut TcpConveyorClient; 2],
    circuits: [&ClientCircuit; 2],
    worker_pks: [&WorkerPublicKey; 2],
    ticks: [u64; 2],
    class: CellClass,
    stamps: [&BlindStamp; 2],
    op: u8,
    bodies: [&[u8]; 2],
) -> Result<[Vec<u8>; 2], DropError> {
    let [c0, c1] = clients;
    let (r0, r1) = both(
        || onion_roundtrip(c0, circuits[0], worker_pks[0], ticks[0], class, stamps[0], op, bodies[0]),
        || onion_roundtrip(c1, circuits[1], worker_pks[1], ticks[1], class, stamps[1], op, bodies[1]),
    );
    Ok([r0?, r1?])
}

/// Anonymous 2-server BGI16 DPF-XOR PIR pickup routed through two independent 3-hop `DRGHOR03` PQ
/// HORNET Conveyors with hybrid PQ sealed encryption, `DRGSTMP2` stamps, and
/// [`FixedCadenceRetryPolicy`] retry discipline. Both shares of every attempt leave at once; after
/// the last failed attempt the client keeps sending pickups of random slots at the same cadence for
/// a random `1..=cover_tail_max` slots, so giving up is not visible on the wire.
#[allow(clippy::too_many_arguments)]
pub fn onion_pickup_dpf<S: FnMut(usize) -> [BlindStamp; 2]>(
    clients: [&mut TcpConveyorClient; 2],
    circuits: [&[ClientCircuit]; 2],
    worker_pks: [&WorkerPublicKey; 2],
    start_ticks: [u64; 2],
    class: CellClass,
    stamps_for_attempt: S,
    receipt: &Receipt,
    n_slots: usize,
    retry: FixedCadenceRetryPolicy,
    rng: &mut Xof,
) -> Result<Vec<u8>, DropError> {
    let [c0, c1] = clients;
    let required_circuits = retry.max_attempts.saturating_add(retry.cover_tail_max);
    if circuits.iter().any(|pool| pool.len() < required_circuits) {
        return Err(DropError::Protocol(
            "DPF retry requires one unused circuit per attempt and cover-tail slot",
        ));
    }
    let tail = if retry.cover_tail_max == 0 { 0 } else { 1 + rng.below(retry.cover_tail_max as u64) as usize };
    let mut state = (c0, c1, rng, stamps_for_attempt);
    let round = |state: &mut (&mut TcpConveyorClient, &mut TcpConveyorClient, &mut Xof, S), attempt: usize, slot: usize| {
        let (c0, c1, rng, stamps) = state;
        let [s0, s1] = stamps(attempt);
        let bodies = board_dpf_bodies(receipt.epoch, n_slots, slot, rng)?;
        let ticks = start_ticks.map(|t| t + attempt as u64);
        let (Some(circuit0), Some(circuit1)) = (circuits[0].get(attempt), circuits[1].get(attempt))
        else {
            return Err(DropError::Protocol("fresh DPF retry circuit pool exhausted"));
        };
        onion_roundtrip_pair(
            [&mut **c0, &mut **c1],
            [circuit0, circuit1],
            worker_pks,
            ticks,
            class,
            [&s0, &s1],
            ONION_OP_PIR_DPF,
            [&bodies[0], &bodies[1]],
        )
    };
    retry.run_with_cover(
        &mut state,
        |state, attempt| {
            let [r0, r1] = round(state, attempt, receipt.slot)?;
            if r0.len() < 32 || r0.len() != r1.len() {
                return Err(DropError::Protocol("onion DPF reply length mismatch"));
            }
            // No whole-board digest gate: the receipt's content address checks the slot.
            Ok(open_slot(&xor_reconstruct(&r0[32..], &r1[32..]), receipt)?)
        },
        |state, attempt| {
            let slot = state.2.below(n_slots as u64) as usize;
            let _ = round(state, attempt, slot);
        },
        tail,
    )
}

/// Anonymous single-server `StreamReinsPIRe-PIR` pickup routed through a 3-hop `DRGHOR03` PQ HORNET
/// Conveyor with hybrid PQ sealed encryption, a `DRGSTMP2` stamp, and [`FixedCadenceRetryPolicy`].
#[allow(clippy::too_many_arguments)]
pub fn onion_pickup_rlwe(
    client: &mut TcpConveyorClient,
    circuits: &[ClientCircuit],
    worker_pk: &WorkerPublicKey,
    start_tick: u64,
    class: CellClass,
    mut stamp_for_attempt: impl FnMut(usize) -> BlindStamp,
    hint: &StreamRlweHint,
    receipt: &Receipt,
    retry: FixedCadenceRetryPolicy,
    rng: &mut Xof,
) -> Result<Vec<u8>, DropError> {
    if hint.epoch != receipt.epoch || receipt.slot >= hint.n_slots {
        return Err(DropError::Protocol("hint does not match receipt epoch or slot range"));
    }
    if circuits.len() < retry.max_attempts {
        return Err(DropError::Protocol(
            "RLWE retry requires one unused circuit per attempt",
        ));
    }
    let params = hint.params;
    let n_cols = hint.n_cols();
    let rlwe_client = StreamReinsPirePirClient::new(hint.clone());
    retry.run(|attempt| {
        let circuit = circuits
            .get(attempt)
            .ok_or(DropError::Protocol("fresh RLWE retry circuit pool exhausted"))?;
        let stamp = stamp_for_attempt(attempt);
        let (ksk, query, state) = rlwe_client.query(receipt.slot, rng)?;
        let ksk_bytes = ksk.to_bytes(&params);
        let query_bytes = query.to_bytes();
        let mut body = Vec::with_capacity(12 + ksk_bytes.len() + query_bytes.len());
        body.extend_from_slice(&receipt.epoch.to_le_bytes());
        body.extend_from_slice(&(ksk_bytes.len() as u32).to_le_bytes());
        body.extend_from_slice(&ksk_bytes);
        body.extend_from_slice(&query_bytes);

        let resp = onion_roundtrip(
            client,
            circuit,
            worker_pk,
            start_tick + attempt as u64,
            class,
            &stamp,
            ONION_OP_PIR_RLWE,
            &body,
        )?;
        if resp.len() < 32 {
            return Err(DropError::Protocol("truncated onion RLWE reply"));
        }
        let b_star = unpack_bits(&resp[32..], STREAM_Q_BITS, n_cols)
            .ok_or(DropError::Protocol("corrupt 58-bit b* in onion RLWE reply"))?;
        if b_star.iter().any(|&v| v >= Q_STREAM) {
            return Err(DropError::Protocol("non-canonical b* residue in onion RLWE reply"));
        }
        let raw = rlwe_client.recover(&state, &b_star)?;
        Ok(open_slot(&raw, receipt)?)
    })
}

/// Deposit one row sealed for `epoch` into the first of the spill `buckets` with room in a
/// directory replica, through a 3-hop `dregg-onion` conveyor (sealed end-to-end to the gateway,
/// `DRGSTMP2`-stamped); returns the epoch the replica accepted it into. A replica whose open epoch
/// is not `epoch` refuses the row instead of storing a row nobody can open.
#[allow(clippy::too_many_arguments)]
fn onion_directory_deposit(
    client: &mut TcpConveyorClient,
    circuit: &ClientCircuit,
    worker_pk: &WorkerPublicKey,
    tick_id: u64,
    class: CellClass,
    stamp: &BlindStamp,
    which: DropDirectory,
    epoch: u64,
    buckets: &[u32],
    row: &[u8],
) -> Result<u64, DropError> {
    let raw = onion_roundtrip(
        client,
        circuit,
        worker_pk,
        tick_id,
        class,
        stamp,
        which.deposit_op(),
        &directory_deposit_body(which, epoch, buckets, row)?,
    )?;
    read_u64_le(&raw, 0).ok_or(DropError::Protocol("bad directory deposit reply"))
}

fn directory_deposit_body(which: DropDirectory, epoch: u64, buckets: &[u32], row: &[u8]) -> Result<Vec<u8>, DropError> {
    if row.len() != which.row_bytes() {
        return Err(DropError::Protocol("directory row has the wrong length"));
    }
    if buckets.is_empty() || buckets.len() > SPILL_BUCKETS {
        return Err(DropError::Protocol("a deposit names 1..=SPILL_BUCKETS buckets"));
    }
    let mut body = Vec::with_capacity(9 + 4 * buckets.len() + row.len());
    body.extend_from_slice(&epoch.to_le_bytes());
    body.push(buckets.len() as u8);
    for b in buckets {
        body.extend_from_slice(&b.to_le_bytes());
    }
    body.extend_from_slice(row);
    Ok(body)
}

/// Deposit the identical `row` on both replicas at once, each of which must accept it into `epoch`.
#[allow(clippy::too_many_arguments)]
fn onion_directory_deposit_replicated(
    clients: [&mut TcpConveyorClient; 2],
    circuits: [&ClientCircuit; 2],
    worker_pks: [&WorkerPublicKey; 2],
    ticks: [u64; 2],
    class: CellClass,
    stamps: [&BlindStamp; 2],
    which: DropDirectory,
    epoch: u64,
    buckets: &[u32],
    row: &[u8],
) -> Result<(), DropError> {
    let body = directory_deposit_body(which, epoch, buckets, row)?;
    let replies = onion_roundtrip_pair(clients, circuits, worker_pks, ticks, class, stamps, which.deposit_op(), [&body, &body])?;
    for raw in replies {
        if read_u64_le(&raw, 0).ok_or(DropError::Protocol("bad directory deposit reply"))? != epoch {
            return Err(DropError::Protocol("replica open epoch differs from the sealed epoch"));
        }
    }
    Ok(())
}

/// Fetch the rows of all spill `buckets` of frozen `epoch` of a directory from two replicas by DPF
/// PIR through two independent 3-hop `dregg-onion` conveyors, all buckets in one request per
/// replica and both requests at once. Replica `i` receives only DPF shares `i`, independent of the
/// buckets. Each bucket is checked against its content address; no whole-board digest gate.
#[allow(clippy::too_many_arguments)]
fn onion_directory_pickup(
    clients: [&mut TcpConveyorClient; 2],
    circuits: [&ClientCircuit; 2],
    worker_pks: [&WorkerPublicKey; 2],
    ticks: [u64; 2],
    class: CellClass,
    stamps: [&BlindStamp; 2],
    which: DropDirectory,
    epoch: u64,
    n_buckets: usize,
    rows_per_bucket: usize,
    buckets: &[u32; SPILL_BUCKETS],
    rng: &mut Xof,
) -> Result<Vec<u8>, DropError> {
    let mut bodies = [Vec::new(), Vec::new()];
    for body in &mut bodies {
        body.extend_from_slice(&epoch.to_le_bytes());
        body.push(SPILL_BUCKETS as u8);
    }
    for &b in buckets {
        let keys = dpf_gen(n_buckets, b as usize, rng)?;
        for (body, k) in bodies.iter_mut().zip(&keys) {
            let kb = k.to_bytes();
            body.extend_from_slice(&(kb.len() as u16).to_le_bytes());
            body.extend_from_slice(&kb);
        }
    }
    let [r0, r1] =
        onion_roundtrip_pair(clients, circuits, worker_pks, ticks, class, stamps, which.pir_op(), [&bodies[0], &bodies[1]])?;
    let slot_bytes = crate::dead_drop::SLOT_HEADER + rows_per_bucket * which.row_bytes();
    let want = 32 + SPILL_BUCKETS * slot_bytes;
    if r0.len() != want || r1.len() != want {
        return Err(DropError::Protocol("directory PIR reply length mismatch"));
    }
    let mut rows: Vec<Vec<u8>> = Vec::with_capacity(SPILL_BUCKETS * rows_per_bucket);
    for j in 0..SPILL_BUCKETS {
        let lo = 32 + j * slot_bytes;
        let raw = xor_reconstruct(&r0[lo..lo + slot_bytes], &r1[lo..lo + slot_bytes]);
        let got = bucket_rows_of(epoch, rows_per_bucket, which.row_bytes(), &raw)?;
        rows.extend(got.chunks_exact(which.row_bytes()).filter(|r| r.iter().any(|&b| b != 0)).map(<[u8]>::to_vec));
    }
    // A spill set may name one bucket twice; each stored row counts once.
    rows.sort_unstable();
    rows.dedup();
    Ok(rows.concat())
}

/// Deposit `row` (sealed for `epoch`) into the first of `buckets` with room on one directory
/// replica through a 3-hop `dregg-onion` conveyor (sealed end-to-end to the gateway,
/// `DRGSTMP2`-stamped); returns the epoch the replica accepted it into. Every replica must
/// receive the same row.
#[allow(clippy::too_many_arguments)]
pub fn onion_discovery_deposit(
    client: &mut TcpConveyorClient,
    circuit: &ClientCircuit,
    worker_pk: &WorkerPublicKey,
    tick_id: u64,
    class: CellClass,
    stamp: &BlindStamp,
    epoch: u64,
    buckets: &[u32],
    row: &[u8; DISCOVERY_ROW_BYTES],
) -> Result<u64, DropError> {
    onion_directory_deposit(client, circuit, worker_pk, tick_id, class, stamp, DropDirectory::Notes, epoch, buckets, row)
}

/// Seal `note` on `channel` for `epoch` and deposit the identical row on both replicas. Returns
/// the channel's anchor bucket.
#[allow(clippy::too_many_arguments)]
pub fn onion_discovery_deposit_replicated(
    clients: [&mut TcpConveyorClient; 2],
    circuits: [&ClientCircuit; 2],
    worker_pks: [&WorkerPublicKey; 2],
    ticks: [u64; 2],
    class: CellClass,
    stamps: [&BlindStamp; 2],
    channel: &BushelDiscoveryDrop,
    epoch: u64,
    n_buckets: usize,
    note: &DiscoveryNote,
    rng: &mut Xof,
) -> Result<u32, DropError> {
    let (buckets, row) = channel.seal_row(epoch, n_buckets, note, rng)?;
    onion_directory_deposit_replicated(
        clients,
        circuits,
        worker_pks,
        ticks,
        class,
        stamps,
        DropDirectory::Notes,
        epoch,
        &buckets,
        &row,
    )?;
    Ok(buckets[0])
}

/// Fetch and open `channel`'s spill buckets of frozen discovery `epoch` from two directory
/// replicas by DPF PIR through two independent 3-hop `dregg-onion` conveyors.
#[allow(clippy::too_many_arguments)]
pub fn onion_discovery_pickup(
    clients: [&mut TcpConveyorClient; 2],
    circuits: [&ClientCircuit; 2],
    worker_pks: [&WorkerPublicKey; 2],
    ticks: [u64; 2],
    class: CellClass,
    stamps: [&BlindStamp; 2],
    channel: &BushelDiscoveryDrop,
    epoch: u64,
    n_buckets: usize,
    rows_per_bucket: usize,
    rng: &mut Xof,
) -> Result<Vec<DiscoveryNote>, DropError> {
    let buckets = channel.spill_buckets(epoch, n_buckets);
    let rows = onion_directory_pickup(
        clients,
        circuits,
        worker_pks,
        ticks,
        class,
        stamps,
        DropDirectory::Notes,
        epoch,
        n_buckets,
        rows_per_bucket,
        &buckets,
        rng,
    )?;
    Ok(channel.open_bucket(epoch, buckets[0], &rows))
}

/// First contact with a recipient known only by its published static `ML-KEM-768 + Decaf448`
/// key: seal `offer` in one capsule row for `epoch` and deposit the identical row on both
/// first-contact directory replicas. Returns the recipient's anchor bucket and the channel secret
/// the recipient derives when it opens the row.
#[allow(clippy::too_many_arguments)]
pub fn onion_handshake_deposit_replicated(
    clients: [&mut TcpConveyorClient; 2],
    circuits: [&ClientCircuit; 2],
    worker_pks: [&WorkerPublicKey; 2],
    ticks: [u64; 2],
    class: CellClass,
    stamps: [&BlindStamp; 2],
    recipient: &WorkerPublicKey,
    epoch: u64,
    n_buckets: usize,
    offer: &FirstContactOffer,
) -> Result<(u32, [u8; 32]), DropError> {
    let (buckets, row, channel_secret) = seal_first_contact(recipient, epoch, n_buckets, offer)?;
    onion_directory_deposit_replicated(
        clients,
        circuits,
        worker_pks,
        ticks,
        class,
        stamps,
        DropDirectory::Handshake,
        epoch,
        &buckets,
        &row,
    )?;
    Ok((buckets[0], channel_secret))
}

/// Fetch the first-contact spill buckets `recipient`'s key hashes to in frozen `epoch` from two
/// directory replicas by DPF PIR, and open the capsules sealed to it. Neither replica learns
/// which buckets were read.
#[allow(clippy::too_many_arguments)]
pub fn onion_handshake_pickup(
    clients: [&mut TcpConveyorClient; 2],
    circuits: [&ClientCircuit; 2],
    worker_pks: [&WorkerPublicKey; 2],
    ticks: [u64; 2],
    class: CellClass,
    stamps: [&BlindStamp; 2],
    recipient: &WorkerKeypair,
    epoch: u64,
    n_buckets: usize,
    rows_per_bucket: usize,
    rng: &mut Xof,
) -> Result<Vec<OpenedFirstContact>, DropError> {
    let buckets = handshake_buckets(&recipient_pk_hash(&recipient.public), epoch, n_buckets);
    let rows = onion_directory_pickup(
        clients,
        circuits,
        worker_pks,
        ticks,
        class,
        stamps,
        DropDirectory::Handshake,
        epoch,
        n_buckets,
        rows_per_bucket,
        &buckets,
        rng,
    )?;
    Ok(open_first_contacts(recipient, epoch, n_buckets, &rows))
}

// ---------------------------------------------------------------------------------------------
// Sealed results
// ---------------------------------------------------------------------------------------------

/// Bytes [`seal`] adds to a plaintext.
pub const SEAL_OVERHEAD: usize = 12 + 16;

/// `nonce || ChaCha20-Poly1305(key, plaintext)`, bound to the epoch.
pub fn seal(key: &[u8; 32], epoch: u64, plaintext: &[u8]) -> Vec<u8> {
    let rand_bytes = os_random();
    let mut nonce = [0u8; 12];
    nonce.copy_from_slice(&rand_bytes[..12]);
    let ct = ChaCha20Poly1305::new(key.into())
        .encrypt(Nonce::from_slice(&nonce), Payload { msg: plaintext, aad: &epoch.to_le_bytes() })
        .expect("plaintext within the cipher's limit");
    [&nonce[..], &ct].concat()
}

pub fn unseal(key: &[u8; 32], epoch: u64, sealed: &[u8]) -> Result<Vec<u8>, DropError> {
    if sealed.len() < SEAL_OVERHEAD {
        return Err(DropError::Protocol("sealed result too short"));
    }
    ChaCha20Poly1305::new(key.into())
        .decrypt(Nonce::from_slice(&sealed[..12]), Payload { msg: &sealed[12..], aad: &epoch.to_le_bytes() })
        .map_err(|_| DropError::Protocol("sealed result failed authentication"))
}

/// What the owner of a result needs to fetch and read it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ticket {
    pub receipt: Receipt,
    pub key: [u8; 32],
}

impl Ticket {
    pub const BYTES: usize = Receipt::BYTES + 32;
    pub fn to_bytes(&self) -> Vec<u8> {
        [&self.receipt.to_bytes()[..], &self.key].concat()
    }
    pub fn from_bytes(b: &[u8]) -> Option<Ticket> {
        if b.len() != Self::BYTES {
            return None;
        }
        Some(Ticket {
            receipt: Receipt::from_bytes(&b[..Receipt::BYTES])?,
            key: b[Receipt::BYTES..].try_into().ok()?,
        })
    }
}

/// Seal `result` under a fresh key and post it to both replicas.
pub fn submit(replicas: [SocketAddr; 2], result: &[u8]) -> Result<Ticket, DropError> {
    let epoch = epoch_meta(replicas[0])?.epoch;
    let key = os_random();
    let receipt = post_replicated_at(replicas, None, epoch, &seal(&key, epoch, result))?;
    Ok(Ticket { receipt, key })
}

/// Paid/stamped variant of [`submit`], using the same credential on both replicas.
pub fn submit_with_credential(replicas: [SocketAddr; 2], credential: &[u8], result: &[u8]) -> Result<Ticket, DropError> {
    let epoch = epoch_meta(replicas[0])?.epoch;
    let key = os_random();
    let receipt = post_replicated_at(replicas, Some(credential), epoch, &seal(&key, epoch, result))?;
    Ok(Ticket { receipt, key })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dead_drop::os_rng;
    use dregg_onion::conveyor::CohortSize;
    use dregg_onion::stamps::{PqStampMint, StampMsg, TierMintKeys};

    /// Distinct per-replica tokens: replica `i` accepts only `TEST_TOKENS[i]`.
    const TEST_TOKENS: [ReplicaTokens; 2] = [
        ReplicaTokens { admin: [0xA7; 32], sync: [0x5A; 32] },
        ReplicaTokens { admin: [0xB7; 32], sync: [0x5B; 32] },
    ];
    const TEST_ADMIN_TOKEN: [u8; 32] = TEST_TOKENS[0].admin;

    fn with_test_tokens(rep: Replica, i: usize) -> Replica {
        rep.with_admin_tokens(TEST_TOKENS[i].admin, TEST_TOKENS[i].sync).unwrap()
    }

    fn spawn_configured_replica(rep: Replica) -> (SocketAddr, Arc<Replica>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let rep = Arc::new(rep);
        let rep_bg = rep.clone();
        std::thread::spawn(move || {
            let _ = rep_bg.serve(listener);
        });
        (addr, rep)
    }

    fn spawn_replica(board: Board, rlwe_params: StreamParams) -> (SocketAddr, Arc<Replica>) {
        spawn_configured_replica(Replica::with_rlwe_params(board, None, rlwe_params))
    }

    fn spawn_admin_replica(board: Board, rlwe_params: StreamParams, i: usize) -> (SocketAddr, Arc<Replica>) {
        spawn_configured_replica(with_test_tokens(Replica::with_rlwe_params(board, None, rlwe_params), i))
    }

    fn spawn_full_admin_replica(epoch: u64, i: usize) -> (SocketAddr, Arc<Replica>) {
        spawn_configured_replica(
            with_test_tokens(
                Replica::with_rlwe_params(Board::new(epoch, 32, 512).unwrap(), None, StreamParams::insecure_test(8)),
                i,
            )
                .with_discovery(16, 4)
                .unwrap()
                .with_handshake(8, 2)
                .unwrap(),
        )
    }

    /// DD-1: stray single-replica writes (unauthenticated first-free post, a pinned post that only
    /// reached one replica, a directory row on one replica) never shift another entry's slot; the
    /// operator rollover reconciles both replicas and every honest ticket then picks up by
    /// two-server XOR, DPF and batched DPF PIR, including while writes keep landing on one
    /// replica's open epoch mid-pickup.
    #[test]
    fn dd1_single_replica_writes_cannot_make_a_reconciled_epoch_unreadable() {
        let (a, rep_a) = spawn_full_admin_replica(70, 0);
        let (b, rep_b) = spawn_full_admin_replica(70, 1);
        let replicas = [a, b];
        let mut tickets = Vec::new();
        for i in 0..5u8 {
            let p = vec![i; 200];
            tickets.push((submit(replicas, &p).unwrap(), p));
        }
        post(a, b"stray first-free junk on A").unwrap();
        rep_b.post_at_direct(70, 31, b"pinned leg that only reached B").ok();
        rep_a.directory_deposit_direct(DropDirectory::Notes, 70, &[3], &[0x42; DISCOVERY_ROW_BYTES]).unwrap();
        for i in 5..10u8 {
            let p = vec![i; 150];
            tickets.push((submit(replicas, &p).unwrap(), p));
        }
        assert_ne!(rep_a.state_digest().unwrap(), rep_b.state_digest().unwrap());

        let roll = rollover_replicated_with_admin_token(replicas, &TEST_TOKENS).unwrap();
        assert_eq!((roll.frozen_epoch, roll.active_epoch), (70, 71));
        let (ma, mb) = (epoch_meta(a).unwrap(), epoch_meta(b).unwrap());
        assert_eq!(ma.frozen_epochs, mb.frozen_epochs);

        // Writes keep landing on A's open epoch while epoch 70 is being picked up.
        let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let writer = {
            let stop = stop.clone();
            std::thread::spawn(move || {
                let mut n = 0u32;
                while !stop.load(Ordering::Relaxed) && n < 8 {
                    let _ = post(a, &n.to_le_bytes());
                    n += 1;
                }
            })
        };
        let mut rng = os_rng();
        for _ in 0..3 {
            for (t, p) in &tickets {
                assert_eq!(&unseal(&t.key, 70, &pickup_dpf_tcp(replicas, &t.receipt, &mut rng).unwrap()).unwrap(), p);
                assert_eq!(&unseal(&t.key, 70, &pickup_xor_tcp(replicas, &t.receipt, &mut rng).unwrap()).unwrap(), p);
            }
        }
        let receipts: Vec<Receipt> = tickets.iter().map(|(t, _)| t.receipt).collect();
        for (got, (t, p)) in pickup_dpf_batch_tcp(replicas, &receipts, &mut rng).unwrap().iter().zip(&tickets) {
            assert_eq!(&unseal(&t.key, 70, got).unwrap(), p);
        }
        stop.store(true, Ordering::Relaxed);
        writer.join().unwrap();

        // The open epoch is never served by two-server PIR.
        let live = submit(replicas, b"open epoch").unwrap();
        assert!(matches!(pickup_dpf_tcp(replicas, &live.receipt, &mut rng), Err(DropError::Protocol(_))));
        // Sealed replicas refuse public writes until the rollover reopens them.
        rep_a.seal_direct().unwrap();
        assert!(matches!(post(a, b"while sealed"), Err(DropError::Http { status: 503, .. })));
        // A fence that does not match the replica's state is refused.
        let wrong_fence = [ROLLOVER_AUTH_MAGIC.as_slice(), &TEST_ADMIN_TOKEN, &[0u8; 32]].concat();
        assert!(matches!(rollover_request(a, &wrong_fence), Err(DropError::Http { status: 409, .. })));
        // Every operator route is refused without the token.
        for route in ["/seal", "/sync-state", "/sync-quarantine", "/sync-digests", "/sync-fetch", "/sync-merge"] {
            assert!(matches!(request(b, "POST", route, &[0u8]), Err(DropError::Http { status: 403, .. })));
        }
    }

    /// DD-3: batch count and body length are bounded before any key is parsed, and PIR scans past
    /// the permit cap are turned away instead of queuing unbounded work.
    #[test]
    fn dd3_pir_batch_bounds_and_scan_permits() {
        let rep = Replica::with_rlwe_params(Board::new(5, 64, 256).unwrap(), None, StreamParams::insecure_test(8))
            .with_limits(4, 1);
        rep.post_direct(b"x").unwrap();
        rep.rollover_direct().unwrap();
        let batch = |q: u32, keys: usize| {
            let mut b = 5u64.to_le_bytes().to_vec();
            b.extend_from_slice(&q.to_le_bytes());
            let mut x = os_rng();
            for _ in 0..keys {
                let [k, _] = dpf_gen(64, 1, &mut x).unwrap();
                let kb = k.to_bytes();
                b.extend_from_slice(&(kb.len() as u16).to_le_bytes());
                b.extend_from_slice(&kb);
            }
            b
        };
        assert_eq!(rep.route("POST", "/pir-dpf-batch", &batch(MAX_PIR_BATCH_QUERIES as u32 + 1, 0)).status, 400);
        assert_eq!(rep.route("POST", "/pir-dpf-batch", &batch(3, 2)).status, 400);
        assert_eq!(rep.route("POST", "/pir-dpf-batch", &batch(0, 0)).status, 400);
        assert_eq!(rep.route("POST", "/pir-dpf-batch", &batch(2, 2)).status, 200);
        let held = Permit::try_acquire(&rep.pir_inflight, rep.max_pir_inflight).unwrap();
        assert_eq!(rep.route("POST", "/pir-dpf-batch", &batch(2, 2)).status, 503);
        drop(held);
        assert_eq!(rep.route("POST", "/pir-dpf-batch", &batch(2, 2)).status, 200);
    }

    /// Read a whole HTTP response (or what arrived before the server closed) within `limit`.
    fn read_reply(s: &mut TcpStream, limit: Duration) -> (String, Duration) {
        let t = Instant::now();
        s.set_read_timeout(Some(limit)).unwrap();
        let mut out = Vec::new();
        let _ = s.read_to_end(&mut out);
        (String::from_utf8_lossy(&out).into_owned(), t.elapsed())
    }

    /// GLM A1 (+A8): a client that sends `POST /post HTTP/1.1\r\n` and then dribbles header
    /// bytes, or a declared body, far faster than any per-read timeout is cut at the absolute
    /// request deadline with `408`, its connection slot comes back, and the replica serves the
    /// next client although both connection slots were taken by dribblers.
    #[test]
    fn glm_a1_dribbling_request_is_cut_at_the_absolute_deadline() {
        let deadlines = RequestDeadlines {
            head: Duration::from_millis(400),
            transfer_base: Duration::from_millis(400),
            min_bytes_per_s: 1 << 20,
            transfer_max: Duration::from_secs(1),
        };
        let (addr, rep) = spawn_configured_replica(
            Replica::with_rlwe_params(Board::new(1, 8, 128).unwrap(), None, StreamParams::insecure_test(8))
                .with_limits(2, 1)
                .with_request_deadlines(deadlines),
        );
        let dribble = |first: &'static [u8]| {
            let mut s = TcpStream::connect(addr).unwrap();
            s.write_all(first).unwrap();
            let mut w = s.try_clone().unwrap();
            std::thread::spawn(move || {
                // One byte per 100 ms: every single read returns well inside any timeout.
                for _ in 0..100 {
                    if w.write_all(b"X").is_err() {
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(100));
                }
            });
            s
        };
        let mut head = dribble(b"POST /post HTTP/1.1\r\n");
        let mut body = dribble(b"POST /post HTTP/1.1\r\nContent-Length: 4096\r\n\r\n");
        // Both connection slots are held by dribblers.
        let t = Instant::now();
        while rep.connections.load(Ordering::Acquire) < 2 {
            assert!(t.elapsed() < Duration::from_secs(2), "dribblers were never admitted");
            std::thread::sleep(Duration::from_millis(5));
        }
        let (head_reply, head_took) = read_reply(&mut head, Duration::from_secs(5));
        let (body_reply, body_took) = read_reply(&mut body, Duration::from_secs(5));
        assert!(head_reply.starts_with("HTTP/1.1 408"), "{head_reply:?}");
        assert!(body_reply.starts_with("HTTP/1.1 408"), "{body_reply:?}");
        assert!(head_took < Duration::from_secs(2), "head held for {head_took:?}");
        assert!(body_took < Duration::from_secs(2), "body held for {body_took:?}");
        let t = Instant::now();
        while rep.connections.load(Ordering::Acquire) != 0 && t.elapsed() < Duration::from_secs(2) {
            std::thread::sleep(Duration::from_millis(10));
        }
        assert_eq!(rep.connections.load(Ordering::Acquire), 0, "connection slots leaked");
        assert_eq!(epoch_meta(addr).unwrap().epoch, 1);
        assert_eq!(post(addr, b"after the dribblers").unwrap().epoch, 1);
    }

    /// GLM A4: replica B is corrupt. After an entry X was receipted at slot `s` on both replicas,
    /// B swaps its slot `s` for a different well-formed entry Y. The operators' reconcile masks
    /// `s` on both boards, so the frozen boards still agree, and A keeps X in its quarantine,
    /// where the receipt opens it. B's side of the tokens cannot seal or roll A over, and a merge
    /// into A outside the sealed window is refused.
    #[test]
    fn glm_a4_corrupt_replica_cannot_erase_a_receipted_entry_or_drive_the_peer_operator_routes() {
        let (a, rep_a) = spawn_full_admin_replica(80, 0);
        let (b, rep_b) = spawn_full_admin_replica(80, 1);
        let replicas = [a, b];
        let x = submit(replicas, b"receipted X").unwrap();
        let other = submit(replicas, b"an unrelated honest entry").unwrap();
        let s = x.receipt.slot;
        let honest_raw = rep_a.sync_fetch_direct(SYNC_BOARD, 80, &[s as u32]).unwrap()[0].1.clone();
        rep_b.manager.lock().unwrap().active_mut_for_test().overwrite_slot_for_test(s, b"planted Y");
        let planted_raw = rep_b.sync_fetch_direct(SYNC_BOARD, 80, &[s as u32]).unwrap()[0].1.clone();
        assert_ne!(honest_raw, planted_raw);

        let roll = rollover_replicated_with_admin_token(replicas, &TEST_TOKENS).unwrap();
        assert_eq!((roll.frozen_epoch, roll.active_epoch), (80, 81));
        assert_eq!(epoch_meta(a).unwrap().frozen_epochs, epoch_meta(b).unwrap().frozen_epochs);

        // X survives on A, quarantined and recoverable with its receipt.
        let qa = quarantine_tcp(a, &TEST_TOKENS[0].admin).unwrap();
        assert_eq!(qa, vec![QuarantinedSlot { epoch: 80, slot: s, local: honest_raw.clone(), peer: planted_raw.clone() }]);
        let recovered = open_slot(&qa[0].local, &x.receipt).unwrap();
        assert_eq!(unseal(&x.key, 80, &recovered).unwrap(), b"receipted X");
        let qb = quarantine_tcp(b, &TEST_TOKENS[1].admin).unwrap();
        assert_eq!((qb[0].local.clone(), qb[0].peer.clone()), (planted_raw, honest_raw));
        // The PIR slot is masked on both; every other receipt still picks up.
        let mut rng = os_rng();
        assert!(pickup_dpf_tcp(replicas, &x.receipt, &mut rng).is_err());
        assert_eq!(unseal(&other.key, 80, &pickup_dpf_tcp(replicas, &other.receipt, &mut rng).unwrap()).unwrap(),
            b"an unrelated honest entry");

        // What B's side holds for A is A's sync token; it drives no operator route of A.
        for token in [&TEST_TOKENS[0].sync, &TEST_TOKENS[1].admin, &TEST_TOKENS[1].sync] {
            for route in ["/seal", "/rollover", "/sync-state", "/sync-quarantine"] {
                assert!(
                    matches!(admin_request(a, route, token, &[]), Err(DropError::Http { status: 403, .. })),
                    "{route} accepted a token that is not A's admin token"
                );
            }
        }
        assert_eq!(epoch_meta(a).unwrap().epoch, 81);
        let live = post(a, b"A still takes writes").expect("A was sealed by a peer token");
        // The sync token reaches the data plane only, and merges need A's own seal.
        let entry = rep_a.sync_fetch_direct(SYNC_BOARD, 81, &[live.slot as u32]).unwrap()[0].1.clone();
        assert!(!entry.is_empty());
        let free = (0..32u32).find(|&i| rep_a.sync_fetch_direct(SYNC_BOARD, 81, &[i]).unwrap()[0].1.is_empty()).unwrap();
        let mut rest = vec![SYNC_BOARD];
        rest.extend_from_slice(&81u64.to_le_bytes());
        rest.extend_from_slice(&encode_entries(&[(free, entry)]));
        assert!(matches!(admin_request(a, "/sync-merge", &TEST_TOKENS[1].sync, &rest), Err(DropError::Http { status: 403, .. })));
        assert!(matches!(admin_request(a, "/sync-merge", &TEST_TOKENS[0].sync, &rest), Err(DropError::Http { status: 409, .. })));
        // Equal admin and sync tokens are refused at configuration time.
        assert!(Replica::new(Board::new(1, 4, 64).unwrap(), None).with_admin_tokens([1; 32], [1; 32]).is_err());
    }

    /// GLM A5: while an RLWE server build is running, cold `/hint-rlwe` requests wait for it
    /// without holding any PIR scan permit, so `/pir-dpf` is still answered at
    /// `.with_limits(_, 1)`; past the waiter cap a cold request gets `503` at once; the waiters
    /// share one build; the open epoch's cache follows the board revision.
    #[test]
    fn glm_a5_cold_hint_builds_do_not_starve_pir_scans_and_share_one_build() {
        let rep = Arc::new(
            Replica::with_rlwe_params(Board::new(5, 64, 256).unwrap(), None, StreamParams::insecure_test(8))
                .with_limits(8, 1),
        );
        rep.post_direct(b"x").unwrap();
        rep.rollover_direct().unwrap();
        let mut dpf = 5u64.to_le_bytes().to_vec();
        let [k, _] = dpf_gen(64, 1, &mut os_rng()).unwrap();
        dpf.extend_from_slice(&k.to_bytes());

        let build_in_progress = rep.rlwe_build.lock().unwrap();
        let hints: Vec<_> = (0..MAX_RLWE_BUILD_WAITERS)
            .map(|_| {
                let rep = rep.clone();
                std::thread::spawn(move || {
                    let r = rep.route("GET", "/hint-rlwe?epoch=5", &[]);
                    (r.status, r.body)
                })
            })
            .collect();
        let t = Instant::now();
        while rep.rlwe_build_waiters.load(Ordering::Acquire) < MAX_RLWE_BUILD_WAITERS {
            assert!(t.elapsed() < Duration::from_secs(5), "hint requests never queued for the build");
            std::thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(rep.route("POST", "/pir-dpf", &dpf).status, 200, "cold hints starved the DPF scan");
        assert_eq!(rep.route("GET", "/hint-rlwe?epoch=5", &[]).status, 503);
        drop(build_in_progress);
        let got: Vec<(u16, Vec<u8>)> = hints.into_iter().map(|h| h.join().unwrap()).collect();
        assert!(got.iter().all(|(st, body)| *st == 200 && *body == got[0].1));
        assert_eq!(rep.rlwe_builds.load(Ordering::Relaxed), 1, "concurrent cold requests built more than once");

        // The open epoch rebuilds when its content changes and not otherwise.
        assert_eq!(rep.route("GET", "/hint-rlwe?epoch=6", &[]).status, 200);
        assert_eq!(rep.route("GET", "/hint-rlwe?epoch=6", &[]).status, 200);
        assert_eq!(rep.rlwe_builds.load(Ordering::Relaxed), 2);
        rep.post_direct(b"y").unwrap();
        assert_eq!(rep.route("GET", "/hint-rlwe?epoch=6", &[]).status, 200);
        assert_eq!(rep.rlwe_builds.load(Ordering::Relaxed), 3);
    }

    /// DD-4: the two shares are in flight at once. Each side waits for the other to have started;
    /// sequential dispatch would time out.
    #[test]
    fn dd4_both_shares_are_in_flight_at_once() {
        let (tx0, rx0) = std::sync::mpsc::channel();
        let (tx1, rx1) = std::sync::mpsc::channel();
        let wait = Duration::from_secs(5);
        let (a, b) = both(
            move || {
                tx0.send(()).unwrap();
                rx1.recv_timeout(wait).is_ok()
            },
            move || {
                tx1.send(()).unwrap();
                rx0.recv_timeout(wait).is_ok()
            },
        );
        assert!(a && b);
    }

    /// DD-7: after the last failed attempt the client keeps emitting cover at the same cadence
    /// for the requested tail, so the moment it gave up is not visible.
    #[test]
    fn dd7_retry_give_up_is_followed_by_cadenced_cover() {
        let policy = FixedCadenceRetryPolicy::new(Duration::from_millis(10), 2);
        let mut log: Vec<(char, usize, Instant)> = Vec::new();
        let r: Result<(), DropError> = policy.run_with_cover(
            &mut log,
            |log, attempt| {
                log.push(('q', attempt, Instant::now()));
                Err(DropError::Board(DeadDropError::Integrity))
            },
            |log, slot| log.push(('c', slot, Instant::now())),
            2,
        );
        assert!(r.is_err());
        let kinds: Vec<(char, usize)> = log.iter().map(|(k, i, _)| (*k, *i)).collect();
        assert_eq!(kinds, vec![('q', 0), ('q', 1), ('c', 2), ('c', 3)]);
        for w in log.windows(2) {
            assert!(w[1].2 - w[0].2 >= Duration::from_millis(9), "cover keeps the retry cadence");
        }
        // The tail is capped by the policy.
        let mut n = 0usize;
        let _ = FixedCadenceRetryPolicy::new(Duration::ZERO, 1).with_cover_tail_max(1).run_with_cover(
            &mut n,
            |_, _| Err::<(), _>(DropError::ReplicaMismatch),
            |n, _| *n += 1,
            5,
        );
        assert_eq!(n, 1);
    }

    #[test]
    fn http_rollover_refuses_missing_and_wrong_operator_tokens() {
        let params = StreamParams::insecure_test(8);
        let (open_addr, open_rep) = spawn_replica(Board::new(10, 8, 64).unwrap(), params);
        assert!(matches!(rollover_tcp(open_addr), Err(DropError::Http { status: 403, .. })));
        assert_eq!(epoch_meta(open_addr).unwrap().epoch, 10);
        // Local automation and unit tests can still roll over without exposing the HTTP privilege.
        open_rep.rollover_direct().unwrap();
        assert_eq!(epoch_meta(open_addr).unwrap().epoch, 11);

        let (admin_addr, _) = spawn_admin_replica(Board::new(20, 8, 64).unwrap(), params, 0);
        let wrong = [0x11; 32];
        assert!(matches!(
            rollover_tcp_with_admin_token(admin_addr, &wrong),
            Err(DropError::Http { status: 403, .. })
        ));
        assert_eq!(epoch_meta(admin_addr).unwrap().epoch, 20);
        assert_eq!(
            rollover_tcp_with_admin_token(admin_addr, &TEST_ADMIN_TOKEN).unwrap().active_epoch,
            21
        );
    }

    #[test]
    fn http_deposit_admission_rejects_an_unpaid_post() {
        let verifier = TabTickVerifier::new([1; 32], [2; 32], [3; 32], [4; 32], 16, 1, 1).unwrap();
        let (addr, rep) = spawn_configured_replica(
            Replica::with_rlwe_params(Board::new(30, 8, 64).unwrap(), None, StreamParams::insecure_test(8))
                .with_tab_tick_admission(verifier),
        );
        assert!(matches!(post(addr, b"unpaid deposit"), Err(DropError::Http { status: 402, .. })));
        assert!(matches!(
            post_with_credential(addr, b"not a DTIK0001 tick", b"still unpaid"),
            Err(DropError::Http { status: 402, .. })
        ));
        assert!(rep.sync_digests_direct(SYNC_BOARD).unwrap().1.iter().all(|h| *h == [0u8; 32]));
        // DD-3: the PIR routes cost the same credential as a post.
        for route in ["/pir-dpf", "/pir-dpf-batch", "/pir-xor?epoch=30", "/pir-rlwe"] {
            assert!(
                matches!(request(addr, "POST", route, &[0u8; 64]), Err(DropError::Http { status: 402, .. })),
                "{route} must require admission"
            );
        }
    }

    #[test]
    fn tcp_immutable_epoch_rollover_dpf_batch_and_rlwe_pir_under_concurrent_posts() {
        let b0 = Board::new(10, 64, 4096).unwrap();
        let b1 = Board::new(10, 64, 4096).unwrap();
        let params = StreamReinsPireProfile::Everyday80.params();
        let (addr0, _r0) = spawn_admin_replica(b0, params, 0);
        let (addr1, _r1) = spawn_admin_replica(b1, params, 1);
        let replicas = [addr0, addr1];

        // Post 20 4 KiB-class sealed payloads into epoch 10.
        let mut tickets = Vec::new();
        let mut expected = Vec::new();
        for i in 0..20usize {
            let payload = vec![(i as u8).wrapping_mul(17).wrapping_add(3); 3000];
            let ticket = submit(replicas, &payload).unwrap();
            assert_eq!(ticket.receipt.epoch, 10);
            tickets.push(ticket);
            expected.push(payload);
        }

        // Roll over epoch 10 -> frozen immutable epoch 10; open active epoch 11.
        let roll = rollover_replicated_with_admin_token(replicas, &TEST_TOKENS).unwrap();
        assert_eq!((roll.frozen_epoch, roll.active_epoch, roll.filled), (10, 11, 20));

        // Legacy /hint and /pir-lwe routes are permanently removed (404).
        let mut rng = os_rng();
        assert!(matches!(request(addr0, "GET", "/hint", &[]), Err(DropError::Http { status: 404, .. })));
        assert!(matches!(request(addr0, "POST", "/pir-lwe", &[]), Err(DropError::Http { status: 404, .. })));

        // Simultaneously flood active epoch 11 with new /post requests while picking up epoch 10
        // via /pir-dpf, /pir-dpf-batch, and /pir-rlwe -> zero 409 Conflict races.
        for j in 0..16usize {
            let r = post_replicated(replicas, &vec![0xCCu8; 256 + j]).unwrap();
            assert_eq!(r.epoch, 11);
        }

        // 1. Single /pir-dpf pickup from immutable frozen epoch 10.
        let got_single = pickup_dpf_tcp(replicas, &tickets[7].receipt, &mut rng).unwrap();
        assert_eq!(unseal(&tickets[7].key, 10, &got_single).unwrap(), expected[7]);

        // 2. Batched L2-tiled /pir-dpf-batch cohort pickup (Q = 12) from frozen epoch 10.
        let batch_receipts: Vec<Receipt> = tickets[0..12].iter().map(|t| t.receipt).collect();
        let batch_got = pickup_dpf_batch_tcp(replicas, &batch_receipts, &mut rng).unwrap();
        for i in 0..12 {
            assert_eq!(unseal(&tickets[i].key, 10, &batch_got[i]).unwrap(), expected[i]);
        }

        // 3. Single-server StreamReinsPIRe-PIR (/hint-rlwe + /pir-rlwe) at Everyday80 (n = 2048, 29 KiB hint)
        let got_rlwe = pickup_rlwe_tcp(addr0, &tickets[15].receipt, &mut rng).unwrap();
        assert_eq!(unseal(&tickets[15].key, 10, &got_rlwe).unwrap(), expected[15]);
    }

    #[test]
    fn paced_dead_drop_client_sends_one_cover_or_data_cell_each_tick() {
        let mint = PqStampMint::keygen_from_seed([0xACu8; 32]);
        let stamp_epoch = 55u64;
        let replica = Arc::new(Replica::new(Board::new(55, 4, 256).unwrap(), None));
        let relays = [RelayNode::new(301), RelayNode::new(302), RelayNode::new(303)];
        let class = CellClass::Stamped512KiB;
        let circuit = ClientCircuit::setup(&relays, 1000, 1, 0, 100).unwrap();
        let gateway = OnionDeadDropGateway::start(
            relays,
            1,
            0,
            100,
            1000,
            1,
            class,
            ConveyorFaults::default(),
            replica,
            RelayStampVerifier::new(
                1000,
                stamp_epoch,
                TierMintKeys::single(
                    StampTier::StatelessDeadDropPir,
                    mint.public_key().clone(),
                ),
                64,
                1024,
            ),
        )
        .unwrap();
        let stamp = mint
            .issue_blind_stamp(&StampMsg::random(
                stamp_epoch,
                1000,
                StampTier::StatelessDeadDropPir,
            ))
            .unwrap()
            .to_compact();
        let mut client = PacedOnionDeadDropClient::connect(&gateway, circuit).unwrap();
        assert_eq!(client.idle_tick().unwrap(), 0);
        let receipt = client.post(&stamp, b"paced-sealed-post").unwrap();
        assert_eq!(receipt.epoch, 55);
        assert_eq!(client.idle_tick().unwrap(), 2);
        assert_eq!(client.pacer_counts(), (1, 2));
        drop(client);
        gateway.shutdown();
    }

    #[test]
    fn onion_routed_dead_drop_post_dpf_pickup_stamp_rejection_and_fixed_cadence_retry() {
        let mint = PqStampMint::keygen_from_seed([0xABu8; 32]);
        let pk = mint.public_key().clone();
        let stamp_epoch = 55u64;

        let rep0 = Arc::new(Replica::with_rlwe_params(
            Board::new(55, 64, 4096).unwrap(),
            None,
            StreamParams::insecure_test(64),
        ));
        let rep1 = Arc::new(Replica::with_rlwe_params(
            Board::new(55, 64, 4096).unwrap(),
            None,
            StreamParams::insecure_test(64),
        ));

        let relays0 = [RelayNode::new(101), RelayNode::new(102), RelayNode::new(103)];
        let relays1 = [RelayNode::new(201), RelayNode::new(202), RelayNode::new(203)];
        let class = CellClass::Stamped512KiB;

        let circuit0 = ClientCircuit::setup(&relays0, 1000, 1, 0, 1000).unwrap();
        let circuit1 = ClientCircuit::setup(&relays1, 2000, 2, 0, 1000).unwrap();
        let retry_circuits0: Vec<ClientCircuit> = (0..4)
            .map(|_| ClientCircuit::setup(&relays0, 1000, 1, 0, 1000).unwrap())
            .collect();
        let retry_circuits1: Vec<ClientCircuit> = (0..4)
            .map(|_| ClientCircuit::setup(&relays1, 2000, 2, 0, 1000).unwrap())
            .collect();

        let gw0 = OnionDeadDropGateway::start(
            relays0,
            1,
            0,
            1000,
            1000,
            CohortSize::B32.as_usize(),
            class,
            ConveyorFaults::default(),
            rep0.clone(),
            RelayStampVerifier::new(1000, stamp_epoch, TierMintKeys::single(StampTier::StatelessDeadDropPir, pk.clone()), 64, 1024),
        )
        .unwrap();
        let gw1 = OnionDeadDropGateway::start(
            relays1,
            2,
            0,
            1000,
            2000,
            CohortSize::B32.as_usize(),
            class,
            ConveyorFaults::default(),
            rep1.clone(),
            RelayStampVerifier::new(2000, stamp_epoch, TierMintKeys::single(StampTier::StatelessDeadDropPir, pk.clone()), 64, 1024),
        )
        .unwrap();

        let mut cli0 = gw0.conveyor.connect().unwrap();
        let mut cli1 = gw1.conveyor.connect().unwrap();

        let issue = |rid: u32| -> BlindStamp {
            mint.issue_blind_stamp(&StampMsg::random(stamp_epoch, rid, StampTier::StatelessDeadDropPir))
                .unwrap()
                .to_compact()
        };

        // Relays refuse cells more than one tick ahead of their clock, so both gateways' clocks
        // move to each tick before it is used.
        let advance = |tick: u64| {
            gw0.conveyor.advance_tick(tick);
            gw1.conveyor.advance_tick(tick);
        };

        // 1. Wrong-relay DRGSTMP2 stamp must be rejected by gateway 1000.
        advance(1);
        let wrong_relay_stamp = issue(2000);
        assert!(matches!(
            onion_post(&mut cli0, &circuit0, &gw0.worker_pk, 1, class, &wrong_relay_stamp, b"unauthorized"),
            Err(DropError::Stamp(StampError::InvalidSignature))
        ));

        // 2. Honest onion-routed post to both replicas using relay-bound stamps.
        let secret_msg = vec![0x4Du8; 2048];
        let key = os_random();
        let sealed = seal(&key, 55, &secret_msg);
        let post_s0 = issue(1000);
        let post_s1 = issue(2000);
        advance(2);
        let r0 = onion_post(&mut cli0, &circuit0, &gw0.worker_pk, 2, class, &post_s0, &sealed).unwrap();
        let r1 = onion_post(&mut cli1, &circuit1, &gw1.worker_pk, 2, class, &post_s1, &sealed).unwrap();
        assert_eq!(r0, r1);

        // 3. Double-spending the exact same DRGSTMP2 stamp must be rejected.
        advance(3);
        assert!(matches!(
            onion_post(&mut cli0, &circuit0, &gw0.worker_pk, 3, class, &post_s0, b"replay"),
            Err(DropError::Stamp(StampError::InvalidSignature))
        ));

        // 4. Freeze epoch 55 immutably on both replicas, then pick up via 3-hop onion DPF-XOR.
        rep0.rollover_direct().unwrap();
        rep1.rollover_direct().unwrap();
        let mut rng = os_rng();
        let retry = FixedCadenceRetryPolicy::new(Duration::from_millis(15), 2);
        advance(10);
        let picked = onion_pickup_dpf(
            [&mut cli0, &mut cli1],
            [retry_circuits0.as_slice(), retry_circuits1.as_slice()],
            [&gw0.worker_pk, &gw1.worker_pk],
            [10, 10],
            class,
            |_| [issue(1000), issue(2000)],
            &r0,
            64,
            retry,
            &mut rng,
        )
        .unwrap();
        assert_eq!(unseal(&key, 55, &picked).unwrap(), secret_msg);

        // 4b. Single-server StreamReinsPIRe-PIR pickup over the exact same 3-hop HORNET Conveyor.
        let hint_55 = StreamRlweHint::from_bytes(&rep0.rlwe_for_epoch(Some(55)).unwrap().hint_bytes).unwrap();
        advance(20);
        let picked_rlwe = onion_pickup_rlwe(
            &mut cli0,
            &retry_circuits0,
            &gw0.worker_pk,
            20,
            class,
            |_| issue(1000),
            &hint_55,
            &r0,
            retry,
            &mut rng,
        )
        .unwrap();
        assert_eq!(unseal(&key, 55, &picked_rlwe).unwrap(), secret_msg);

        // 5. Verify FixedCadenceRetryPolicy enforces cadence wait on Integrity error before succeeding.
        let policy = FixedCadenceRetryPolicy::new(Duration::from_millis(25), 3);
        let t0 = Instant::now();
        let mut calls = 0usize;
        let val = policy
            .run(|attempt| {
                calls += 1;
                if attempt < 2 {
                    Err(DropError::Board(DeadDropError::Integrity))
                } else {
                    Ok(42usize)
                }
            })
            .unwrap();
        assert_eq!((val, calls), (42, 3));
        assert!(
            t0.elapsed() >= Duration::from_millis(45),
            "retry policy must wait fixed cadence between Integrity retries"
        );

        drop(cli0);
        drop(cli1);
        gw0.shutdown();
        gw1.shutdown();
    }

    /// The entry relay hands a session one fixed-size reply cell per frame it forwarded, so reply
    /// volume on the client link is a function of forward volume alone: identical across real,
    /// cover, `PIR`, and error cells, and never the whole cohort batch per session.
    #[test]
    fn onion_gateway_reply_volume_tracks_only_forward_volume_across_real_cover_and_error_cells() {
        use std::collections::BTreeSet;
        use std::sync::atomic::Ordering;
        use dregg_onion::conveyor::pack_sealed_e2e_cover_cell;

        let mint = PqStampMint::keygen_from_seed([0xCDu8; 32]);
        let pk = mint.public_key().clone();
        let stamp_epoch = 77u64;
        let cohort_size = CohortSize::B32.as_usize();
        let class = CellClass::Stamped512KiB;
        let expected_bwd_wire = class.backward_wire_bytes();

        let rep = Arc::new(Replica::with_rlwe_params(
            Board::new(stamp_epoch, 64, 4096).unwrap(),
            None,
            StreamParams::insecure_test(64),
        ));
        let seed_receipt = rep.post_direct(&vec![0x7Au8; 512]).unwrap();
        rep.rollover_direct().unwrap();

        let relays = [RelayNode::new(301), RelayNode::new(302), RelayNode::new(303)];
        let circuits: Vec<ClientCircuit> = (0..cohort_size)
            .map(|_| ClientCircuit::setup(&relays, 3000, 9, 0, 1000).unwrap())
            .collect();

        let issue = |rid: u32| -> BlindStamp {
            mint.issue_blind_stamp(&StampMsg::random(
                stamp_epoch,
                rid,
                StampTier::StatelessDeadDropPir,
            ))
            .unwrap()
            .to_compact()
        };
        // Pre-mint the cohort's DRGSTMP2 stamp wallet before starting live conveyor TCP sockets
        // (matching real clients drawing stamps from a pre-minted batch wallet).
        let s_post = issue(3000);
        let s_dpf = issue(3000);
        let wrong_stamp = issue(9999);
        let full_stamps: Vec<BlindStamp> = (0..cohort_size).map(|_| issue(3000)).collect();

        let gw = OnionDeadDropGateway::start(
            relays,
            9,
            0,
            1000,
            3000,
            cohort_size,
            class,
            ConveyorFaults::default(),
            rep.clone(),
            RelayStampVerifier::new(3000, stamp_epoch, TierMintKeys::single(StampTier::StatelessDeadDropPir, pk), 128, 2048),
        )
        .unwrap();

        let worker_pk = gw.worker_pk.clone();
        let mk_onion_frame = |circuit: &ClientCircuit,
                              tick_id: u64,
                              stamp: &BlindStamp,
                              op: u8,
                              body: &[u8]| {
            let (surb, state) = circuit.build_surb_envelope(tick_id, class.payload_bytes());
            let stamp_bytes = stamp.to_bytes();
            let mut msg =
                Vec::with_capacity(SURB_ENVELOPE_LEN + 4 + stamp_bytes.len() + 1 + body.len());
            msg.extend_from_slice(&surb.to_bytes());
            msg.extend_from_slice(&(stamp_bytes.len() as u32).to_le_bytes());
            msg.extend_from_slice(&stamp_bytes);
            msg.push(op);
            msg.extend_from_slice(body);
            let cell =
                pack_sealed_e2e_data_cell(&worker_pk, tick_id, circuit.cohort_id, class, &msg)
                    .unwrap();
            // Exit relay R_3 sees only opaque sealed ciphertext (never SURB reply_key or stamp nullifier).
            assert!(!cell.windows(32).any(|w| w == surb.reply_key.as_slice()));
            assert!(!cell.windows(32).any(|w| w == &stamp.nullifier[..32]));
            (circuit.build_forward(tick_id, &cell), state)
        };

        let assert_reply_volume = |label: &str, sent: usize, replies: &[BackwardPacket], wire_bytes: usize| {
            assert_eq!(replies.len(), sent, "{label}: one reply cell per forwarded frame");
            assert_eq!(
                wire_bytes,
                4 + sent * (4 + expected_bwd_wire),
                "{label}: reply wire bytes are fixed by the forwarded frame count"
            );
            let mut ivs = BTreeSet::new();
            for (idx, bwd) in replies.iter().enumerate() {
                assert_eq!(
                    bwd.payload.len(),
                    class.payload_bytes(),
                    "{label}: reply {idx} payload length must equal class payload_bytes"
                );
                assert_eq!(
                    bwd.to_wire().len(),
                    expected_bwd_wire,
                    "{label}: reply {idx} wire length must equal class backward_wire_bytes"
                );
                assert!(
                    ivs.insert(bwd.iv),
                    "{label}: reply {idx} must carry a fresh distinct IV"
                );
            }
        };

        let mut cli = gw.conveyor.connect().unwrap();
        let mut rng = os_rng();

        // 1. An empty submission authenticates nothing: a 20 B sentinel, no reply cells to amplify.
        gw.conveyor.advance_tick(1);
        assert_eq!(
            cli.send_tick_measured(1, &[]).unwrap_err(),
            dregg_onion::conveyor::ConveyorError::Unauthenticated { tick: 1 }
        );

        // 2. 0 real queries (32 explicit client cover cells, sealed E2E to worker_pk).
        let cover_frames: Vec<_> = (0..cohort_size)
            .map(|i| {
                let cov =
                    pack_sealed_e2e_cover_cell(&worker_pk, 2, circuits[i].cohort_id, class).unwrap();
                circuits[i].build_forward(2, &cov)
            })
            .collect();
        gw.conveyor.advance_tick(2);
        let (rep_cov, wire_cov) = cli.send_tick_measured(2, &cover_frames).unwrap();
        assert_reply_volume("0 real queries (32 client cover cells)", cohort_size, &rep_cov, wire_cov);

        // 3. 1 real OP_POST query (+ 31 cover slots).
        let (f_post, st_post) = mk_onion_frame(&circuits[0], 3, &s_post, ONION_OP_POST, b"one-post");
        gw.conveyor.advance_tick(3);
        let (rep_one_post, wire_one_post) = cli.send_tick_measured(3, &[f_post]).unwrap();
        assert_reply_volume("1 real OP_POST", 1, &rep_one_post, wire_one_post);
        let post_matches: Vec<_> = rep_one_post
            .iter()
            .filter_map(|b| unpack_reply_cell(class, &circuits[0].open_surb_reply(&st_post, b).ok()?).ok()?)
            .collect();
        assert_eq!(post_matches.len(), 1);
        assert_eq!(post_matches[0][0], ONION_STATUS_OK);
        assert!(Receipt::from_bytes(&post_matches[0][1..]).is_some());

        // 4. 1 real OP_PIR_DPF query (+ 31 cover slots) — 4 KiB answer padded to identical wire size.
        let [k0, _k1] = dpf_gen(64, seed_receipt.slot, &mut rng).unwrap();
        let mut dpf_body = Vec::with_capacity(8 + k0.wire_bytes());
        dpf_body.extend_from_slice(&seed_receipt.epoch.to_le_bytes());
        dpf_body.extend_from_slice(&k0.to_bytes());
        let (f_dpf, st_dpf) = mk_onion_frame(&circuits[1], 4, &s_dpf, ONION_OP_PIR_DPF, &dpf_body);
        gw.conveyor.advance_tick(4);
        let (rep_one_dpf, wire_one_dpf) = cli.send_tick_measured(4, &[f_dpf]).unwrap();
        assert_reply_volume("1 real OP_PIR_DPF", 1, &rep_one_dpf, wire_one_dpf);
        let dpf_matches: Vec<_> = rep_one_dpf
            .iter()
            .filter_map(|b| unpack_reply_cell(class, &circuits[1].open_surb_reply(&st_dpf, b).ok()?).ok()?)
            .collect();
        assert_eq!(dpf_matches.len(), 1);
        assert_eq!(dpf_matches[0][0], ONION_STATUS_OK);
        assert_eq!(dpf_matches[0].len(), 1 + 32 + 4096);

        // 5. 1 rejected-stamp query (+ 31 cover slots) — error reply ALSO padded to identical wire size.
        let (f_rej, st_rej) = mk_onion_frame(&circuits[2], 5, &wrong_stamp, ONION_OP_POST, b"bad");
        gw.conveyor.advance_tick(5);
        let (rep_one_rej, wire_one_rej) = cli.send_tick_measured(5, &[f_rej]).unwrap();
        assert_reply_volume("1 rejected-stamp query", 1, &rep_one_rej, wire_one_rej);
        let rej_matches: Vec<_> = rep_one_rej
            .iter()
            .filter_map(|b| unpack_reply_cell(class, &circuits[2].open_surb_reply(&st_rej, b).ok()?).ok()?)
            .collect();
        assert_eq!(rej_matches, vec![vec![ONION_STATUS_STAMP_REJECTED]]);

        // 6. Full B = 32 real cohort (16 OP_POST + 16 OP_PIR_DPF).
        let mut full_frames = Vec::with_capacity(cohort_size);
        let mut full_states = Vec::with_capacity(cohort_size);
        for slot in 0..cohort_size {
            let stmp = &full_stamps[slot];
            let (frame, state) = if slot % 2 == 0 {
                mk_onion_frame(
                    &circuits[slot],
                    6,
                    stmp,
                    ONION_OP_POST,
                    format!("cohort-post-{slot}").as_bytes(),
                )
            } else {
                let [k, _] = dpf_gen(64, seed_receipt.slot, &mut rng).unwrap();
                let mut body = Vec::with_capacity(8 + k.wire_bytes());
                body.extend_from_slice(&seed_receipt.epoch.to_le_bytes());
                body.extend_from_slice(&k.to_bytes());
                mk_onion_frame(&circuits[slot], 6, stmp, ONION_OP_PIR_DPF, &body)
            };
            full_frames.push(frame);
            full_states.push((slot, state));
        }
        gw.conveyor.advance_tick(6);
        let (rep_full, wire_full) = cli.send_tick_measured(6, &full_frames).unwrap();
        assert_reply_volume("full 32-member real cohort", cohort_size, &rep_full, wire_full);

        // All 32 honest cohort members recover their exact authenticated replies.
        for (slot, state) in &full_states {
            let matches: Vec<_> = rep_full
                .iter()
                .filter_map(|b| {
                    unpack_reply_cell(class, &circuits[*slot].open_surb_reply(state, b).ok()?)
                        .ok()?
                })
                .collect();
            assert_eq!(matches.len(), 1, "cohort slot {slot} must recover exactly 1 reply");
            assert_eq!(matches[0][0], ONION_STATUS_OK);
            if slot % 2 == 0 {
                assert!(Receipt::from_bytes(&matches[0][1..]).is_some());
            } else {
                assert_eq!(matches[0].len(), 1 + 32 + 4096);
            }
        }

        // Same forward volume, same reply bytes: real vs cover, POST vs PIR vs stamp error.
        assert_eq!(wire_one_post, wire_one_dpf);
        assert_eq!(wire_one_post, wire_one_rej);
        assert_eq!(wire_cov, wire_full);
        assert_eq!(gw.conveyor.r3_drop_count.load(Ordering::Relaxed), 0);

        // Bonus DoS guard regression: absurd q_count = u32::MAX in /pir-dpf-batch must return 400 without OOM panic.
        let mut dos_body = Vec::new();
        dos_body.extend_from_slice(&stamp_epoch.to_le_bytes());
        dos_body.extend_from_slice(&u32::MAX.to_le_bytes());
        let dos_reply = rep.route("POST", "/pir-dpf-batch", &dos_body);
        assert_eq!(dos_reply.status, 400);

        drop(cli);
        gw.shutdown();
    }

    /// H4 adversarial regression test: a dead-drop gateway that decrypts two `SurbEnvelope`s from
    /// the SAME client circuit across consecutive ticks (knowing `dir=1`, `tick_id`, `cohort_id`,
    /// `iv_2`, and `R_3`'s public key, and even attempting the legacy public BLAKE3 XOF unmask)
    /// sees fresh, independent Decaf448 ephemeral points and ciphertexts with zero linkable prefix.
    #[test]
    fn dead_drop_gateway_cannot_link_same_client_surbs_across_ticks() {
        use dregg_onion::hornet::{
            generate_worker_keypair, open_worker_payload_anonymous, seal_worker_payload_anonymous,
            FS_PREAUTH_TAG_LEN, FS_WIRE_LEN, MLKEM_CT_LEN, SURB_E2E_TAG_LEN,
        };

        let relays = [RelayNode::new(501), RelayNode::new(502), RelayNode::new(503)];
        let cohort_id = 77u32;
        let circuit = ClientCircuit::setup(&relays, 5000, cohort_id, 0, 1000).unwrap();
        let gw_kp = generate_worker_keypair();

        let mint = PqStampMint::keygen_from_seed([0x5Fu8; 32]);
        let stamp_a = mint
            .issue_blind_stamp(&StampMsg::random(1, 5000, StampTier::StatelessDeadDropPir))
            .unwrap()
            .to_compact();
        let stamp_b = mint
            .issue_blind_stamp(&StampMsg::random(1, 5000, StampTier::StatelessDeadDropPir))
            .unwrap()
            .to_compact();

        // Client builds two anonymous dead-drop envelopes (POST at tick 10, FETCH at tick 11) on
        // the exact same ClientCircuit.
        let (surb_10, state_10) = circuit.build_surb_envelope(
            10,
            b"receipt-10".len() + SURB_E2E_TAG_LEN,
        );
        let (surb_11, state_11) = circuit.build_surb_envelope(
            11,
            b"answer-11".len() + SURB_E2E_TAG_LEN,
        );

        let sa_bytes = stamp_a.to_bytes();
        let mut msg_10 = Vec::new();
        msg_10.extend_from_slice(&surb_10.to_bytes());
        msg_10.extend_from_slice(&(sa_bytes.len() as u32).to_le_bytes());
        msg_10.extend_from_slice(&sa_bytes);
        msg_10.push(ONION_OP_POST);
        msg_10.extend_from_slice(b"post-body");

        let sb_bytes = stamp_b.to_bytes();
        let mut msg_11 = Vec::new();
        msg_11.extend_from_slice(&surb_11.to_bytes());
        msg_11.extend_from_slice(&(sb_bytes.len() as u32).to_le_bytes());
        msg_11.extend_from_slice(&sb_bytes);
        msg_11.push(ONION_OP_PIR_DPF);
        msg_11.extend_from_slice(b"fetch-body");

        let sealed_10 = seal_worker_payload_anonymous(&gw_kp.public, 10, cohort_id, &msg_10).unwrap();
        let sealed_11 = seal_worker_payload_anonymous(&gw_kp.public, 11, cohort_id, &msg_11).unwrap();

        // Gateway decrypts both payloads and extracts both SurbEnvelopes.
        let opened_10 = open_worker_payload_anonymous(&gw_kp, 10, cohort_id, &sealed_10).unwrap();
        let opened_11 = open_worker_payload_anonymous(&gw_kp, 11, cohort_id, &sealed_11).unwrap();
        let gw_surb_10 = SurbEnvelope::from_bytes(&opened_10[..SURB_ENVELOPE_LEN]).unwrap();
        let gw_surb_11 = SurbEnvelope::from_bytes(&opened_11[..SURB_ENVELOPE_LEN]).unwrap();

        // Gateway sees distinct ephemeral ML-KEM-768 ciphertexts, distinct preauth tags, and zero linkable prefix.
        assert_ne!(
            &gw_surb_10.ahdr_bwd[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + MLKEM_CT_LEN],
            &gw_surb_11.ahdr_bwd[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + MLKEM_CT_LEN]
        );
        assert_ne!(&gw_surb_10.ahdr_bwd[..FS_WIRE_LEN], &gw_surb_11.ahdr_bwd[..FS_WIRE_LEN]);
        assert_ne!(gw_surb_10.iv_2, gw_surb_11.iv_2);
        assert_ne!(gw_surb_10.reply_key, gw_surb_11.reply_key);

        assert!(!gw_surb_10.ahdr_bwd.windows(16).any(|w| w == &circuit.fs_bwd[2][..16]));
        assert!(!gw_surb_11.ahdr_bwd.windows(16).any(|w| w == &circuit.fs_bwd[2][..16]));

        // Both SURBs still route cleanly through R_3 -> R_2 -> R_1 -> Client.
        let mut r10 = gw_surb_10.seal_reply(10, cohort_id, b"receipt-10");
        let mut r11 = gw_surb_11.seal_reply(11, cohort_id, b"answer-11");
        for hop in (0..HOPS).rev() {
            relays[hop].process_backward_in_place(&mut r10).unwrap();
            relays[hop].process_backward_in_place(&mut r11).unwrap();
        }
        assert_eq!(circuit.open_surb_reply(&state_10, &r10).unwrap(), b"receipt-10");
        assert_eq!(circuit.open_surb_reply(&state_11, &r11).unwrap(), b"answer-11");
    }

    /// A maker deposits a `CoReceipt` note and a salted-leaf delta for a taker through two onion
    /// gateways; a stranger's row lands in the same bucket; after rollover the taker fetches its
    /// bucket by two-server DPF PIR over the onion and opens exactly its own notes.
    #[test]
    fn onion_discovery_maker_deposits_and_taker_retrieves_bucket_by_pir() {
        use crate::dead_drop::discovery::DIGEST50;
        use std::collections::BTreeSet;

        let mint = PqStampMint::keygen_from_seed([0xC3u8; 32]);
        let pk = mint.public_key().clone();
        let stamp_epoch = 61u64;
        let epoch = 61u64;
        let (n_buckets, rows_per_bucket) = (64usize, 8usize);
        let replica = || {
            Arc::new(
                Replica::with_rlwe_params(Board::new(epoch, 16, 4096).unwrap(), None, StreamParams::insecure_test(64))
                    .with_discovery(n_buckets, rows_per_bucket)
                    .unwrap()
                    .with_handshake(n_buckets, rows_per_bucket)
                    .unwrap(),
            )
        };
        let (rep0, rep1) = (replica(), replica());

        let relays0 = [RelayNode::new(301), RelayNode::new(302), RelayNode::new(303)];
        let relays1 = [RelayNode::new(401), RelayNode::new(402), RelayNode::new(403)];
        let class = CellClass::Stamped512KiB;
        let (w0, w1) = (3000u32, 4000u32);
        let maker = [
            ClientCircuit::setup(&relays0, w0, 1, 0, 1000).unwrap(),
            ClientCircuit::setup(&relays1, w1, 2, 0, 1000).unwrap(),
        ];
        let taker = [
            ClientCircuit::setup(&relays0, w0, 1, 0, 1000).unwrap(),
            ClientCircuit::setup(&relays1, w1, 2, 0, 1000).unwrap(),
        ];
        let verifier = |rid: u32| {
            RelayStampVerifier::new(
                rid,
                stamp_epoch,
                TierMintKeys::single(StampTier::StatelessDeadDropPir, pk.clone()),
                64,
                1024,
            )
        };
        let gw0 = OnionDeadDropGateway::start(
            relays0, 1, 0, 1000, w0, CohortSize::B32.as_usize(), class,
            ConveyorFaults::default(), rep0.clone(), verifier(w0),
        )
        .unwrap();
        let gw1 = OnionDeadDropGateway::start(
            relays1, 2, 0, 1000, w1, CohortSize::B32.as_usize(), class,
            ConveyorFaults::default(), rep1.clone(), verifier(w1),
        )
        .unwrap();
        let (mut m0, mut m1) = (gw0.conveyor.connect().unwrap(), gw1.conveyor.connect().unwrap());
        let (mut t0, mut t1) = (gw0.conveyor.connect().unwrap(), gw1.conveyor.connect().unwrap());
        let issue = |rid: u32| -> BlindStamp {
            mint.issue_blind_stamp(&StampMsg::random(stamp_epoch, rid, StampTier::StatelessDeadDropPir))
                .unwrap()
                .to_compact()
        };

        // The maker has never met the taker: it knows the taker's published key and nothing else.
        // Its first-contact capsule goes into the bucket that key hashes to, and the taker reads
        // that bucket by PIR after the rollover below.
        let taker_kp = generate_worker_keypair();
        let offer = FirstContactOffer {
            co_receipt: [0x5A; DIGEST50],
            expiry_era: Some(900),
            body: b"first contact".to_vec(),
        };
        // The epoch scheduler's step: relays refuse a tick more than one ahead of their conveyor's clock.
        let step = |tick: u64| [&gw0, &gw1].map(|gw| gw.conveyor.advance_tick(tick));
        let mut tick = 1u64;
        step(tick);
        let (s0, s1) = (issue(w0), issue(w1));
        let (hs_bucket, maker_secret) = onion_handshake_deposit_replicated(
            [&mut m0, &mut m1],
            [&maker[0], &maker[1]],
            [&gw0.worker_pk, &gw1.worker_pk],
            [tick, tick],
            class,
            [&s0, &s1],
            &taker_kp.public,
            epoch,
            n_buckets,
            &offer,
        )
        .unwrap();
        assert_eq!(hs_bucket, handshake_buckets(&recipient_pk_hash(&taker_kp.public), epoch, n_buckets)[0]);
        tick += 1;
        step(tick);
        let maker_ch = BushelDiscoveryDrop::new(&maker_secret, b"maker->taker");
        let bucket = maker_ch.bucket(epoch, n_buckets);
        let buckets: BTreeSet<u32> = (epoch..epoch + 8).map(|e| maker_ch.bucket(e, n_buckets)).collect();
        assert!(buckets.len() > 1, "the bucket rotates across epochs");

        let co_receipt = DiscoveryNote::CoReceipt {
            digest: [0x5A; DIGEST50],
            expiry_era: Some(900),
            body: b"half-turn instance 17".to_vec(),
        };
        let mut opening = 42u64.to_le_bytes().to_vec();
        opening.extend_from_slice(&[0x11; 32]);
        let leaf = DiscoveryNote::SaltedLeafDelta { index: 4242, new_leaf: [0xA5; DIGEST50], body: opening };

        let mut rng = os_rng();
        for note in [&co_receipt, &leaf] {
            let (s0, s1) = (issue(w0), issue(w1));
            let b = onion_discovery_deposit_replicated(
                [&mut m0, &mut m1],
                [&maker[0], &maker[1]],
                [&gw0.worker_pk, &gw1.worker_pk],
                [tick, tick],
                class,
                [&s0, &s1],
                &maker_ch,
                epoch,
                n_buckets,
                note,
                &mut rng,
            )
            .unwrap();
            assert_eq!(b, bucket);
            tick += 1;
            step(tick);
        }
        // A stranger's row in the same bucket: the taker's trial decryption skips it.
        let stranger = BushelDiscoveryDrop::new(&[0x99; 32], b"maker->taker");
        let (_, foreign) = stranger.seal_row(epoch, n_buckets, &leaf, &mut rng).unwrap();
        for (client, circuit, gw, rid) in [(&mut m0, &maker[0], &gw0, w0), (&mut m1, &maker[1], &gw1, w1)] {
            let s = issue(rid);
            let e = onion_discovery_deposit(client, circuit, &gw.worker_pk, tick, class, &s, epoch, &[bucket], &foreign)
                .unwrap();
            assert_eq!(e, epoch);
        }
        tick += 1;
        step(tick);

        rep0.rollover_direct().unwrap();
        rep1.rollover_direct().unwrap();

        // The taker reads its first-contact bucket by PIR and derives the maker's channel secret.
        let (s0, s1) = (issue(w0), issue(w1));
        let contacts = onion_handshake_pickup(
            [&mut t0, &mut t1],
            [&taker[0], &taker[1]],
            [&gw0.worker_pk, &gw1.worker_pk],
            [tick, tick],
            class,
            [&s0, &s1],
            &taker_kp,
            epoch,
            n_buckets,
            rows_per_bucket,
            &mut rng,
        )
        .unwrap();
        assert_eq!(contacts, vec![OpenedFirstContact { offer, channel_secret: maker_secret }]);
        let taker_secret = contacts[0].channel_secret;
        let taker_ch = BushelDiscoveryDrop::new(&taker_secret, b"maker->taker");
        tick += 1;
        step(tick);

        let fetch = |ch: &BushelDiscoveryDrop, t0: &mut TcpConveyorClient, t1: &mut TcpConveyorClient, tick: u64, rng: &mut Xof| {
            let (s0, s1) = (issue(w0), issue(w1));
            onion_discovery_pickup(
                [t0, t1],
                [&taker[0], &taker[1]],
                [&gw0.worker_pk, &gw1.worker_pk],
                [tick, tick],
                class,
                [&s0, &s1],
                ch,
                epoch,
                n_buckets,
                rows_per_bucket,
                rng,
            )
            .unwrap()
        };
        let mut got = fetch(&taker_ch, &mut t0, &mut t1, tick, &mut rng);
        got.sort();
        let mut want = vec![co_receipt, leaf];
        want.sort();
        assert_eq!(got, want);

        // The reverse direction of the same pair has nothing waiting.
        step(tick + 1);
        let reverse = BushelDiscoveryDrop::new(&taker_secret, b"taker->maker");
        assert!(fetch(&reverse, &mut t0, &mut t1, tick + 1, &mut rng).is_empty());

        drop((m0, m1, t0, t1));
        gw0.shutdown();
        gw1.shutdown();
    }
}
