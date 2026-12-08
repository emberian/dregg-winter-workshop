//! The dead drop over the network: an immutable-epoch [`EpochBoardManager`] replica behind an
//! HTTP/1.1 server (`dragon_dead_drop serve`) and an optional `dregg-onion` (`DRGHOR01` + `DRGCONV01`
//! + `DRGSTMP2`) 3-hop post-quantum anonymous conveyor gateway.
//!
//! | route | request body | response body |
//! |---|---|---|
//! | `GET /epoch-meta` | | JSON [`EpochMeta`] (active + `frozen_epochs`) |
//! | `POST /post` | payload, or `DRGDEP01 || credential_len_le4 || credential || payload` when admission is configured | [`Receipt`] (48 bytes) into active open epoch `E` |
//! | `POST /rollover` | `DRGROLL1 || operator_token_32` | JSON [`RolloverMeta`]; refuses `403` when no operator token is configured |
//! | `POST /pir-dpf` | `epoch_le8 \|\| DpfKey` | board digest (32) + XOR of DPF-selected slots |
//! | `POST /pir-dpf-batch` | `epoch_le8 \|\| Q_le4 \|\| [len_le2 \|\| DpfKey]*` | digest (32) + `Q_le4` + L2-tiled answers |
//! | `GET /hint-rlwe[?epoch=E]` | | compact 58-bit `StreamReinsPIRe-PIR` `(A_1, A_2)` hint (`~29 KiB` for `4 KiB` slots) |
//! | `POST /pir-rlwe` | `epoch_le8 \|\| ksk_len_le4 \|\| KskUpload \|\| StreamQuery` | digest (32) + 58-bit packed `b*` |
//! | `POST /pir-xor[?epoch=E]` | selection bit-vector | board digest (32) + XOR of selected slots |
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

use std::collections::BTreeMap;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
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
    LiveTcpConveyor, TcpConveyorClient,
};
use dregg_onion::hornet::{
    generate_worker_keypair, BackwardPacket, ClientCircuit, HornetError, RelayNode, SurbEnvelope,
    WorkerKeypair, WorkerPublicKey, HOPS, SURB_ENVELOPE_LEN,
};
use dregg_onion::stamps::{
    BlindStamp, RelayStampVerifier, StampError, StampTier, MAX_BLIND_STAMP_WIRE_BYTES,
};
use dregg_tab::TabTickVerifier;
use serde_json::{json, Value};

use crate::dead_drop::discovery::{
    bucket_rows_of, discovery_pir_bodies, handshake_bucket, open_first_contacts, recipient_pk_hash,
    seal_first_contact, BushelDiscoveryDrop, DeadDropPirDirectory, DiscoveryDirectoryManager,
    DiscoveryNote, FirstContactOffer, OpenedFirstContact, DISCOVERY_ROW_BYTES, HANDSHAKE_ROW_BYTES,
};
use crate::dead_drop::{
    dpf_answer, dpf_answer_batch, dpf_gen, open_slot, stream_pir_seed, xor_answer, xor_query,
    xor_reconstruct, Board, DeadDropError, DpfKey, EpochBoardManager, FrozenEpochBoard, Receipt,
    StreamReinsPirePirClient, StreamReinsPirePirServer, StreamRlweHint, XorQuery,
};
use crate::wire::os_random;

const TIMEOUT: Duration = Duration::from_secs(60);
const MAX_HEADER: u64 = 8 << 10;
const MAX_RESPONSE: usize = 1 << 30;
const ROLLOVER_AUTH_MAGIC: &[u8; 8] = b"DRGROLL1";
const DEPOSIT_CREDENTIAL_MAGIC: &[u8; 8] = b"DRGDEP01";

#[derive(Debug)]
pub enum DropError {
    Io(io::Error),
    Board(DeadDropError),
    Http { status: u16, body: String },
    Protocol(&'static str),
    /// The two replicas answered from different board contents.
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
    filled: usize,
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
    /// Remote rollover is refused unless this operator secret is explicitly configured.
    rollover_admin_token: Option<[u8; 32]>,
    deposit_admission: Option<DepositAdmission>,
    /// Immutable frozen-epoch `StreamReinsPIRe-PIR` servers keyed by epoch (built at most once!).
    rlwe_frozen: Mutex<BTreeMap<u64, Arc<CachedRlwe>>>,
    /// Serializes cold-miss frozen RLWE precomputation so concurrent `/hint-rlwe` or `/pir-rlwe`
    /// requests never stampede and build duplicate 256 MiB servers simultaneously.
    rlwe_frozen_build: Mutex<()>,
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
}

/// Which bucketed directory of a replica a deposit or a PIR query is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
            rollover_admin_token: None,
            deposit_admission: None,
            rlwe_frozen: Mutex::new(BTreeMap::new()),
            rlwe_frozen_build: Mutex::new(()),
            rlwe_active: Mutex::new(None),
            rlwe_params,
            rlwe_max_precomputed_blocks: usize::MAX,
            query_log: query_log.map(Mutex::new),
            discovery: None,
            handshake: None,
        }
    }

    /// Cap the number of precomputed unrolled NTT blocks (`256 MiB`/block at `n=2048`) per epoch.
    pub fn with_max_precomputed_blocks(mut self, max_precomputed_blocks: usize) -> Self {
        self.rlwe_max_precomputed_blocks = max_precomputed_blocks;
        self
    }

    /// Permit remote rollover only with this 32-byte operator token in the `DRGROLL1` request.
    /// Without it, every network `/rollover` is refused; [`Self::rollover_direct`] remains local.
    pub fn with_rollover_admin_token(mut self, token: [u8; 32]) -> Self {
        self.rollover_admin_token = Some(token);
        self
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

    fn rollover_authorized(&self, body: &[u8]) -> bool {
        let Some(expected) = &self.rollover_admin_token else {
            return false;
        };
        if body.len() != ROLLOVER_AUTH_MAGIC.len() + expected.len()
            || &body[..ROLLOVER_AUTH_MAGIC.len()] != ROLLOVER_AUTH_MAGIC
        {
            return false;
        }
        body[ROLLOVER_AUTH_MAGIC.len()..]
            .iter()
            .zip(expected)
            .fold(0u8, |diff, (&actual, &wanted)| diff | (actual ^ wanted))
            == 0
    }

    fn post_http(&self, body: &[u8]) -> Reply {
        let payload = if let Some(admission) = &self.deposit_admission {
            if body.len() < 12 || &body[..8] != DEPOSIT_CREDENTIAL_MAGIC {
                return fail(402, "deposit admission credential required");
            }
            let Some(credential_len) = read_u32_le(body, 8).map(|n| n as usize) else {
                return fail(400, "malformed deposit credential length");
            };
            if credential_len > body.len().saturating_sub(12) {
                return fail(400, "truncated deposit credential");
            }
            let credential = &body[12..12 + credential_len];
            let verdict = match admission {
                DepositAdmission::RelayStamp(verifier) => BlindStamp::from_bytes(credential)
                    .map_err(|e| e.to_string())
                    .and_then(|stamp| {
                        verifier
                            .lock()
                            .map_err(|_| "deposit stamp verifier lock poisoned".to_string())?
                            .verify_and_spend_compact(&stamp, StampTier::StatelessDeadDropPir)
                            .map_err(|e| e.to_string())
                    }),
                DepositAdmission::TabTick(verifier) => match verifier.lock() {
                    Ok(mut verifier) => verifier
                        .verify_wire_tick(credential)
                        .map(|_| ())
                        .map_err(|e| e.to_string()),
                    Err(_) => Err("deposit tick verifier lock poisoned".to_string()),
                },
            };
            if let Err(e) = verdict {
                return fail(402, format!("deposit admission refused: {e}"));
            }
            &body[12 + credential_len..]
        } else {
            body
        };
        match self.post_direct(payload) {
            Ok(r) => ok(r.to_bytes().to_vec()),
            Err(e @ DeadDropError::PayloadTooLarge { .. }) => fail(413, e),
            Err(e) => fail(409, e),
        }
    }

    /// Post directly into the active open epoch `E` (never touches frozen epochs).
    pub fn post_direct(&self, payload: &[u8]) -> Result<Receipt, DeadDropError> {
        lock_board(&self.manager)?.post(payload)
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

    /// Atomically freeze active epoch `E` into an immutable [`FrozenEpochBoard`] and open `E + 1`
    /// (the discovery and first-contact directories, if any, roll over with it).
    pub fn rollover_direct(&self) -> Result<Arc<FrozenEpochBoard>, DeadDropError> {
        let mut mgr = lock_board(&self.manager)?;
        for d in [&self.discovery, &self.handshake].into_iter().flatten() {
            lock_board(d)?.rollover()?;
        }
        mgr.rollover()
    }

    fn directory(&self, which: DropDirectory) -> Result<&Mutex<DiscoveryDirectoryManager>, DeadDropError> {
        let dir = match which {
            DropDirectory::Notes => self.discovery.as_ref(),
            DropDirectory::Handshake => self.handshake.as_ref(),
        };
        dir.ok_or(DeadDropError::BadParams("replica has no such directory"))
    }

    /// Deposit one sealed row into `bucket` of the open epoch of a directory; returns that epoch.
    pub fn directory_deposit_direct(&self, which: DropDirectory, bucket: u32, row: &[u8]) -> Result<u64, DeadDropError> {
        lock_board(self.directory(which)?)?.deposit(bucket, row)
    }

    /// Answer a DPF PIR query against frozen `epoch` of a directory: `(board digest, XOR of
    /// selected bucket slots)`. The scan touches every bucket.
    pub fn directory_dpf_answer_direct(
        &self,
        which: DropDirectory,
        epoch: u64,
        key: &DpfKey,
    ) -> Result<([u8; 32], Vec<u8>), DeadDropError> {
        let frozen = lock_board(self.directory(which)?)?
            .frozen_epoch(epoch)
            .ok_or(DeadDropError::BadParams("directory epoch not frozen"))?;
        Ok((frozen.digest(), frozen.dpf_answer(key)?))
    }

    /// Answer a single BGI16 DPF-XOR query against frozen `epoch` (lock-free once looked up) or
    /// the active board if `epoch` matches the active epoch.
    pub fn dpf_answer_direct(
        &self,
        epoch: u64,
        key: &DpfKey,
    ) -> Result<([u8; 32], Vec<u8>), DeadDropError> {
        let frozen_opt = lock_board(&self.manager)?.frozen_epoch(epoch);
        if let Some(frozen) = frozen_opt {
            let ans = frozen.dpf_answer(key)?;
            return Ok((frozen.digest(), ans));
        }
        let mgr = lock_board(&self.manager)?;
        let active = mgr.active();
        if active.epoch() != epoch {
            return Err(DeadDropError::BadParams("unknown epoch for DPF PIR"));
        }
        let ans = dpf_answer(active, key)?;
        Ok((active.digest(), ans))
    }

    /// Answer a cohort batch of `Q` simultaneous BGI16 DPF-XOR queries using L2-cache-tiled (`8 KiB`)
    /// scanning over frozen `epoch` (or active if un-frozen).
    pub fn dpf_answer_batch_direct(
        &self,
        epoch: u64,
        keys: &[DpfKey],
    ) -> Result<([u8; 32], Vec<Vec<u8>>), DeadDropError> {
        let frozen_opt = lock_board(&self.manager)?.frozen_epoch(epoch);
        if let Some(frozen) = frozen_opt {
            let answers = frozen.dpf_answer_batch(keys)?;
            return Ok((frozen.digest(), answers));
        }
        let mgr = lock_board(&self.manager)?;
        let active = mgr.active();
        if active.epoch() != epoch {
            return Err(DeadDropError::BadParams("unknown epoch for batched DPF PIR"));
        }
        let answers = dpf_answer_batch(active, keys)?;
        Ok((active.digest(), answers))
    }

    /// Retrieve (or build once for a frozen immutable epoch) the `StreamReinsPIRe-PIR` server & hint.
    fn rlwe_for_epoch(&self, epoch: Option<u64>) -> Result<Arc<CachedRlwe>, DeadDropError> {
        let (target_epoch, frozen_opt, active_board_opt) = {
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
                (ep, None, Some(mgr.active().clone()))
            } else {
                return Err(DeadDropError::BadParams("requested epoch not found"));
            }
        };

        // Fast immutable path: frozen epochs are built AT MOST ONCE and NEVER invalidated by /post!
        if let Some(frozen) = frozen_opt {
            {
                let cache = lock_board(&self.rlwe_frozen)?;
                if let Some(entry) = cache.get(&target_epoch) {
                    return Ok(entry.clone());
                }
            }
            // Serialize cold-miss builds and double-check cache so concurrent requests do not stampede.
            let _build_guard = lock_board(&self.rlwe_frozen_build)?;
            {
                let cache = lock_board(&self.rlwe_frozen)?;
                if let Some(entry) = cache.get(&target_epoch) {
                    return Ok(entry.clone());
                }
            }
            let b = frozen.board();
            let seed = stream_pir_seed(b.epoch(), b.n_slots(), b.slot_bytes());
            let (srv, hint) = StreamReinsPirePirServer::new_with_max_precomputed_blocks(
                b,
                seed,
                self.rlwe_params,
                self.rlwe_max_precomputed_blocks,
            )?;
            let entry = Arc::new(CachedRlwe {
                filled: b.filled(),
                server: Arc::new(srv),
                hint_bytes: hint.to_bytes(),
            });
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

        // Un-frozen active epoch fallback.
        let Some(b) = active_board_opt else {
            return Err(DeadDropError::BadParams("requested epoch not found"));
        };
        let mut cache = lock_board(&self.rlwe_active)?;
        if let Some((ep, entry)) = cache.as_ref() {
            if *ep == target_epoch && entry.filled == b.filled() {
                return Ok(entry.clone());
            }
        }
        let seed = stream_pir_seed(b.epoch(), b.n_slots(), b.slot_bytes());
        let (srv, hint) = StreamReinsPirePirServer::new_with_max_precomputed_blocks(
            &b,
            seed,
            self.rlwe_params,
            self.rlwe_max_precomputed_blocks,
        )?;
        let entry = Arc::new(CachedRlwe {
            filled: b.filled(),
            server: Arc::new(srv),
            hint_bytes: hint.to_bytes(),
        });
        *cache = Some((target_epoch, entry.clone()));
        Ok(entry)
    }

    /// Answer a `StreamReinsPIRe-PIR` request directly (shared by HTTP `/pir-rlwe` and onion gateway).
    pub fn rlwe_answer_direct(
        &self,
        epoch: u64,
        ksk_bytes: &[u8],
        query_bytes: &[u8],
    ) -> Result<([u8; 32], Vec<u8>), DeadDropError> {
        let entry = self.rlwe_for_epoch(Some(epoch))?;
        let params = entry.server.params();
        let ksk = KskUpload::from_bytes(ksk_bytes, &params)
            .ok_or(DeadDropError::BadParams("invalid 58-bit KskUpload"))?;
        let query = StreamQuery::from_bytes(query_bytes)
            .ok_or(DeadDropError::BadParams("invalid 58-bit StreamQuery"))?;
        let b_star = entry.server.answer(&query, &ksk)?;
        Ok((entry.server.board_digest(), pack_bits(&b_star, STREAM_Q_BITS)))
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
                            "filled": f.filled(),
                            "digest": hex_digest(&f.digest()),
                        })
                    })
                    .collect();
                let v = json!({
                    "epoch": b.epoch(),
                    "n_slots": b.n_slots(),
                    "slot_bytes": b.slot_bytes(),
                    "filled": b.filled(),
                    "digest": hex_digest(&b.digest()),
                    "frozen_epochs": frozen_json,
                });
                ok(v.to_string().into_bytes())
            }
            ("POST", "/post") => self.post_http(body),
            ("POST", "/rollover") if !self.rollover_authorized(body) => {
                fail(403, "remote rollover requires the configured operator token")
            }
            ("POST", "/rollover") => match self.rollover_direct() {
                Ok(frozen) => {
                    let Ok(mgr) = self.manager.lock() else {
                        return fail(500, "internal replica lock poisoned");
                    };
                    let active_epoch = mgr.active().epoch();
                    let v = json!({
                        "frozen_epoch": frozen.epoch(),
                        "active_epoch": active_epoch,
                        "n_slots": frozen.n_slots(),
                        "slot_bytes": frozen.slot_bytes(),
                        "filled": frozen.filled(),
                        "digest": hex_digest(&frozen.digest()),
                    });
                    ok(v.to_string().into_bytes())
                }
                Err(e) => fail(500, e),
            },
            ("POST", "/pir-xor") => {
                if let Err(e) = self.log(1, body) {
                    return fail(500, e);
                }
                if let Some(ep) = q_epoch {
                    let frozen_opt = match self.manager.lock() {
                        Ok(mgr) => mgr.frozen_epoch(ep),
                        Err(_) => return fail(500, "internal replica lock poisoned"),
                    };
                    if let Some(frozen) = frozen_opt {
                        return match xor_answer(frozen.board(), &XorQuery(body.to_vec())) {
                            Ok(a) => ok([&frozen.digest()[..], &a].concat()),
                            Err(e) => fail(400, e),
                        };
                    }
                }
                let Ok(mgr) = self.manager.lock() else {
                    return fail(500, "internal replica lock poisoned");
                };
                let b = mgr.active();
                if let Some(ep) = q_epoch {
                    if b.epoch() != ep {
                        return fail(404, "unknown epoch");
                    }
                }
                match xor_answer(b, &XorQuery(body.to_vec())) {
                    Ok(a) => ok([&b.digest()[..], &a].concat()),
                    Err(e) => fail(400, e),
                }
            }
            ("POST", "/pir-dpf") => {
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
            ("POST", "/pir-dpf-batch") => {
                let (Some(epoch), Some(q_count_u32)) = (read_u64_le(body, 0), read_u32_le(body, 8)) else {
                    return fail(400, "malformed batched DPF query");
                };
                if let Err(e) = self.log(3, body) {
                    return fail(500, e);
                }
                let q_count = q_count_u32 as usize;
                // Bound allocation strictly by body length (each key carries >= 2 B length header).
                if q_count > (body.len() - 12) / 2 {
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
                match self.dpf_answer_batch_direct(epoch, &keys) {
                    Ok((digest, answers)) => {
                        let mut out = Vec::with_capacity(32 + 4 + answers.iter().map(|a| a.len()).sum::<usize>());
                        out.extend_from_slice(&digest);
                        out.extend_from_slice(&(answers.len() as u32).to_le_bytes());
                        for a in answers {
                            out.extend_from_slice(&a);
                        }
                        ok(out)
                    }
                    Err(e) => fail(400, e),
                }
            }
            ("GET", "/hint-rlwe") => match self.rlwe_for_epoch(q_epoch) {
                Ok(entry) => ok(entry.hint_bytes.clone()),
                Err(e) => fail(404, e),
            },
            ("POST", "/pir-rlwe") => {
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
                let ksk_bytes = &body[12..12 + ksk_len];
                let query_bytes = &body[12 + ksk_len..];
                match self.rlwe_answer_direct(epoch, ksk_bytes, query_bytes) {
                    Ok((digest, packed_b_star)) => ok([&digest[..], &packed_b_star].concat()),
                    Err(e) => fail(400, e),
                }
            }
            _ => fail(404, "no such route"),
        }
    }

    fn handle(&self, stream: TcpStream) -> io::Result<()> {
        stream.set_nodelay(true)?;
        stream.set_read_timeout(Some(TIMEOUT))?;
        stream.set_write_timeout(Some(TIMEOUT))?;
        let max_body = {
            let mgr = self
                .manager
                .lock()
                .map_err(|_| io::Error::other("manager lock poisoned"))?;
            let b = mgr.active();
            (2 * 1024 * 1024).max(8 + 4 * b.n_slots()).max(b.slot_bytes())
        };
        let mut r = BufReader::new(stream.try_clone()?);
        let reply = match read_head(&mut r) {
            Ok((line, len)) if len <= max_body => {
                let mut body = vec![0; len];
                r.read_exact(&mut body)?;
                let mut parts = line.split_whitespace();
                match (parts.next(), parts.next()) {
                    (Some(m), Some(p)) => self.route(m, p, &body),
                    _ => fail(400, "malformed request line"),
                }
            }
            Ok(_) => fail(413, "request body too large"),
            Err(e) => fail(400, e),
        };
        let mut w = stream;
        let head = format!(
            "HTTP/1.1 {} X\r\nContent-Length: {}\r\nContent-Type: application/octet-stream\r\nConnection: close\r\n\r\n",
            reply.status,
            reply.body.len()
        );
        w.write_all(&[head.as_bytes(), &reply.body].concat())
    }

    /// Accept connections forever, one thread each.
    pub fn serve(self: Arc<Self>, listener: TcpListener) -> io::Result<()> {
        for stream in listener.incoming() {
            let stream = stream?;
            let me = self.clone();
            std::thread::spawn(move || {
                if let Err(e) = me.handle(stream) {
                    eprintln!("dead drop connection: {e}");
                }
            });
        }
        Ok(())
    }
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
    pub filled: usize,
    pub digest: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpochMeta {
    pub epoch: u64,
    pub n_slots: usize,
    pub slot_bytes: usize,
    pub filled: usize,
    /// Hex of [`Board::digest`].
    pub digest: String,
    /// Immutable frozen epochs available for concurrent PIR pickup.
    pub frozen_epochs: Vec<FrozenEpochMeta>,
}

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
                filled: n(item, "filled")? as usize,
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
        filled: n(&v, "filled")? as usize,
        digest: v["digest"].as_str().ok_or(DropError::Protocol("bad metadata"))?.to_string(),
        frozen_epochs,
    })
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

/// Unauthenticated rollover request, retained as the negative-path client and for old deployments.
/// Replicas built without an operator token always refuse it.
pub fn rollover_tcp(addr: SocketAddr) -> Result<RolloverMeta, DropError> {
    rollover_request(addr, &[])
}

pub fn rollover_tcp_with_admin_token(addr: SocketAddr, token: &[u8; 32]) -> Result<RolloverMeta, DropError> {
    rollover_request(addr, &[ROLLOVER_AUTH_MAGIC.as_slice(), token].concat())
}

/// Freeze the current epoch on both replicas and confirm identical frozen digests.
pub fn rollover_replicated(replicas: [SocketAddr; 2]) -> Result<RolloverMeta, DropError> {
    let a = rollover_tcp(replicas[0])?;
    let b = rollover_tcp(replicas[1])?;
    if a != b {
        return Err(DropError::ReplicaMismatch);
    }
    Ok(a)
}

pub fn rollover_replicated_with_admin_token(replicas: [SocketAddr; 2], token: &[u8; 32]) -> Result<RolloverMeta, DropError> {
    let a = rollover_tcp_with_admin_token(replicas[0], token)?;
    let b = rollover_tcp_with_admin_token(replicas[1], token)?;
    if a != b {
        return Err(DropError::ReplicaMismatch);
    }
    Ok(a)
}

pub fn post(addr: SocketAddr, payload: &[u8]) -> Result<Receipt, DropError> {
    Receipt::from_bytes(&request(addr, "POST", "/post", payload)?).ok_or(DropError::Protocol("bad receipt"))
}

pub fn post_with_credential(addr: SocketAddr, credential: &[u8], payload: &[u8]) -> Result<Receipt, DropError> {
    let credential_len = u32::try_from(credential.len()).map_err(|_| DropError::Protocol("deposit credential too large"))?;
    let mut body = Vec::with_capacity(12 + credential.len() + payload.len());
    body.extend_from_slice(DEPOSIT_CREDENTIAL_MAGIC);
    body.extend_from_slice(&credential_len.to_le_bytes());
    body.extend_from_slice(credential);
    body.extend_from_slice(payload);
    Receipt::from_bytes(&request(addr, "POST", "/post", &body)?).ok_or(DropError::Protocol("bad receipt"))
}

/// Post to both replicas and require identical receipts.
pub fn post_replicated(replicas: [SocketAddr; 2], payload: &[u8]) -> Result<Receipt, DropError> {
    let a = post(replicas[0], payload)?;
    let b = post(replicas[1], payload)?;
    if a != b {
        return Err(DropError::ReplicaMismatch);
    }
    Ok(a)
}

pub fn post_replicated_with_credential(replicas: [SocketAddr; 2], credential: &[u8], payload: &[u8]) -> Result<Receipt, DropError> {
    let a = post_with_credential(replicas[0], credential, payload)?;
    let b = post_with_credential(replicas[1], credential, payload)?;
    if a != b {
        return Err(DropError::ReplicaMismatch);
    }
    Ok(a)
}

/// Resolve board shape `(epoch, n_slots, slot_bytes)` for `receipt`, checking immutable frozen
/// epochs first and falling back to the active epoch.
fn shape_for(addr: SocketAddr, receipt: &Receipt) -> Result<(u64, usize, usize), DropError> {
    let m = epoch_meta(addr)?;
    if let Some(f) = m.frozen_epochs.iter().find(|f| f.epoch == receipt.epoch) {
        if receipt.slot >= f.n_slots {
            return Err(DropError::Protocol("receipt slot out of range for frozen epoch"));
        }
        return Ok((f.epoch, f.n_slots, f.slot_bytes));
    }
    if m.epoch == receipt.epoch && receipt.slot < m.n_slots {
        return Ok((m.epoch, m.n_slots, m.slot_bytes));
    }
    Err(DropError::Protocol("the receipt is not for this board"))
}

/// Two-server XOR PIR over TCP (supports both frozen rolled-over epochs and active epoch).
pub fn pickup_xor_tcp(replicas: [SocketAddr; 2], receipt: &Receipt, rng: &mut Xof) -> Result<Vec<u8>, DropError> {
    let (ep, n_slots, slot_bytes) = shape_for(replicas[0], receipt)?;
    let other = shape_for(replicas[1], receipt)?;
    if (ep, n_slots, slot_bytes) != other {
        return Err(DropError::ReplicaMismatch);
    }
    let queries = xor_query(n_slots, receipt.slot, rng)?;
    let path = format!("/pir-xor?epoch={ep}");
    let mut answers = Vec::new();
    for (addr, q) in replicas.iter().zip(&queries) {
        let a = request(*addr, "POST", &path, &q.0)?;
        if a.len() != 32 + slot_bytes {
            return Err(DropError::Protocol("answer has the wrong length"));
        }
        answers.push(a);
    }
    if answers[0][..32] != answers[1][..32] {
        return Err(DropError::ReplicaMismatch);
    }
    Ok(open_slot(&xor_reconstruct(&answers[0][32..], &answers[1][32..]), receipt)?)
}

/// Two-server AES-NI BGI16 DPF-XOR PIR over TCP (`0 B` hint, `120–256 B` query upload).
pub fn pickup_dpf_tcp(replicas: [SocketAddr; 2], receipt: &Receipt, rng: &mut Xof) -> Result<Vec<u8>, DropError> {
    let (ep, n_slots, slot_bytes) = shape_for(replicas[0], receipt)?;
    let other = shape_for(replicas[1], receipt)?;
    if (ep, n_slots, slot_bytes) != other {
        return Err(DropError::ReplicaMismatch);
    }
    let keys = dpf_gen(n_slots, receipt.slot, rng)?;
    let mut answers = Vec::with_capacity(2);
    for (addr, key) in replicas.iter().zip(&keys) {
        let mut body = Vec::with_capacity(8 + key.wire_bytes());
        body.extend_from_slice(&ep.to_le_bytes());
        body.extend_from_slice(&key.to_bytes());
        let a = request(*addr, "POST", "/pir-dpf", &body)?;
        if a.len() != 32 + slot_bytes {
            return Err(DropError::Protocol("DPF answer has the wrong length"));
        }
        answers.push(a);
    }
    if answers[0][..32] != answers[1][..32] {
        return Err(DropError::ReplicaMismatch);
    }
    Ok(open_slot(&xor_reconstruct(&answers[0][32..], &answers[1][32..]), receipt)?)
}

/// Batched L2-cache-tiled cohort BGI16 DPF-XOR PIR pickup over TCP (`/pir-dpf-batch`).
/// All `receipts` must belong to the same epoch; both replicas scan DRAM once for the entire batch!
pub fn pickup_dpf_batch_tcp(
    replicas: [SocketAddr; 2],
    receipts: &[Receipt],
    rng: &mut Xof,
) -> Result<Vec<Vec<u8>>, DropError> {
    if receipts.is_empty() {
        return Ok(Vec::new());
    }
    let first = &receipts[0];
    let (ep, n_slots, slot_bytes) = shape_for(replicas[0], first)?;
    let other = shape_for(replicas[1], first)?;
    if (ep, n_slots, slot_bytes) != other {
        return Err(DropError::ReplicaMismatch);
    }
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

    let a0 = request(replicas[0], "POST", "/pir-dpf-batch", &bodies[0])?;
    let a1 = request(replicas[1], "POST", "/pir-dpf-batch", &bodies[1])?;
    let want_len = 32 + 4 + receipts.len() * slot_bytes;
    if a0.len() != want_len || a1.len() != want_len {
        return Err(DropError::Protocol("batched DPF answer length mismatch"));
    }
    if a0[..32] != a1[..32] {
        return Err(DropError::ReplicaMismatch);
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
/// `>550×` smaller than SimplePIR's `16 MiB` hint!).
pub fn pickup_rlwe_tcp(replica: SocketAddr, receipt: &Receipt, rng: &mut Xof) -> Result<Vec<u8>, DropError> {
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
/// on [`DeadDropError::Integrity`] or transport failure, NEVER retries immediately; waits strictly
/// until the next scheduled metronome cadence slot (`cadence`).
#[derive(Clone, Copy, Debug)]
pub struct FixedCadenceRetryPolicy {
    pub cadence: Duration,
    pub max_attempts: usize,
}

impl FixedCadenceRetryPolicy {
    pub fn new(cadence: Duration, max_attempts: usize) -> Self {
        Self {
            cadence,
            max_attempts: max_attempts.max(1),
        }
    }

    /// Execute `op(attempt)` with fixed-cadence spacing between attempts on retryable failures.
    pub fn run<T, F>(&self, mut op: F) -> Result<T, DropError>
    where
        F: FnMut(usize) -> Result<T, DropError>,
    {
        let mut last_err = DropError::Protocol("no attempts executed");
        for attempt in 0..self.max_attempts {
            let slot_start = Instant::now();
            match op(attempt) {
                Ok(val) => return Ok(val),
                Err(e) => {
                    let retryable = matches!(
                        e,
                        DropError::Board(DeadDropError::Integrity)
                            | DropError::ReplicaMismatch
                            | DropError::Io(_)
                            | DropError::Onion(_)
                            | DropError::Hornet(_)
                    );
                    last_err = e;
                    if !retryable || attempt + 1 >= self.max_attempts {
                        break;
                    }
                    let elapsed = slot_start.elapsed();
                    if elapsed < self.cadence {
                        std::thread::sleep(self.cadence - elapsed);
                    }
                }
            }
        }
        Err(last_err)
    }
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

                // Emit exactly 1 indistinguishable fixed-size BackwardPacket per input batch slot
                // (whether real query, rejected stamp, malformed frame, or cover cell!) so the
                // return conveyor reveals 0 bits about the non-cover query count or operation type.
                for cell in cells {
                    let Ok(Some(msg)) = unpack_sealed_e2e_cell(
                        &worker_kp,
                        tick_id,
                        cohort_id,
                        class,
                        &cell,
                    ) else {
                        emit_cover(&mut replies);
                        continue;
                    };
                    if msg.len() < SURB_ENVELOPE_LEN + 4 + 1 {
                        emit_cover(&mut replies);
                        continue;
                    }
                    let Ok(surb) = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN]) else {
                        emit_cover(&mut replies);
                        continue;
                    };
                    let stamp_len = u32::from_le_bytes(
                        msg[SURB_ENVELOPE_LEN..SURB_ENVELOPE_LEN + 4].try_into().unwrap(),
                    ) as usize;
                    let stamp_start = SURB_ENVELOPE_LEN + 4;
                    let Some(stamp_end) = stamp_start.checked_add(stamp_len) else {
                        emit_cover(&mut replies);
                        continue;
                    };
                    if stamp_len > MAX_BLIND_STAMP_WIRE_BYTES || stamp_end + 1 > msg.len() {
                        match seal_fixed_reply(surb, &[ONION_STATUS_MALFORMED]) {
                            Some(bpkt) => replies.push(bpkt),
                            None => emit_cover(&mut replies),
                        }
                        continue;
                    }
                    let stamp_slice = &msg[stamp_start..stamp_end];
                    let op = msg[stamp_end];
                    let body = &msg[stamp_end + 1..];

                    let stamp = match BlindStamp::from_bytes(stamp_slice) {
                        Ok(s) => s,
                        Err(_) => {
                            match seal_fixed_reply(surb, &[ONION_STATUS_MALFORMED]) {
                                Some(bpkt) => replies.push(bpkt),
                                None => emit_cover(&mut replies),
                            }
                            continue;
                        }
                    };
                    {
                        let Ok(mut v) = ver_worker.lock() else {
                            match seal_fixed_reply(surb, &[ONION_STATUS_BOARD_ERR]) {
                                Some(bpkt) => replies.push(bpkt),
                                None => emit_cover(&mut replies),
                            }
                            continue;
                        };
                        if v.verify_and_spend_compact(&stamp, StampTier::StatelessDeadDropPir)
                            .is_err()
                        {
                            match seal_fixed_reply(surb, &[ONION_STATUS_STAMP_REJECTED]) {
                                Some(bpkt) => replies.push(bpkt),
                                None => emit_cover(&mut replies),
                            }
                            continue;
                        }
                    }

                    let resp_plain = match op {
                        ONION_OP_POST => match rep.post_direct(body) {
                            Ok(receipt) => {
                                let mut out = Vec::with_capacity(1 + Receipt::BYTES);
                                out.push(ONION_STATUS_OK);
                                out.extend_from_slice(&receipt.to_bytes());
                                out
                            }
                            Err(_) => vec![ONION_STATUS_BOARD_ERR],
                        },
                        ONION_OP_PIR_DPF => match read_u64_le(body, 0) {
                            None => vec![ONION_STATUS_MALFORMED],
                            Some(ep) => match DpfKey::from_bytes(&body[8..])
                                .and_then(|k| rep.dpf_answer_direct(ep, &k))
                            {
                                Ok((digest, ans)) => {
                                    let mut out = Vec::with_capacity(1 + 32 + ans.len());
                                    out.push(ONION_STATUS_OK);
                                    out.extend_from_slice(&digest);
                                    out.extend_from_slice(&ans);
                                    out
                                }
                                Err(_) => vec![ONION_STATUS_BOARD_ERR],
                            },
                        },
                        ONION_OP_PIR_RLWE => match (read_u64_le(body, 0), read_u32_le(body, 8)) {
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
                        ONION_OP_DISCOVERY_DEPOSIT | ONION_OP_HANDSHAKE_DEPOSIT => {
                            let which = if op == ONION_OP_DISCOVERY_DEPOSIT {
                                DropDirectory::Notes
                            } else {
                                DropDirectory::Handshake
                            };
                            match read_u32_le(body, 0) {
                                Some(bucket) if body.len() == 4 + which.row_bytes() => {
                                    match rep.directory_deposit_direct(which, bucket, &body[4..]) {
                                        Ok(epoch) => {
                                            let mut out = vec![ONION_STATUS_OK];
                                            out.extend_from_slice(&epoch.to_le_bytes());
                                            out
                                        }
                                        Err(_) => vec![ONION_STATUS_BOARD_ERR],
                                    }
                                }
                                _ => vec![ONION_STATUS_MALFORMED],
                            }
                        }
                        ONION_OP_DISCOVERY_PIR_DPF | ONION_OP_HANDSHAKE_PIR_DPF => match read_u64_le(body, 0) {
                            None => vec![ONION_STATUS_MALFORMED],
                            Some(ep) => match DpfKey::from_bytes(&body[8..]).and_then(|k| {
                                let which = if op == ONION_OP_DISCOVERY_PIR_DPF {
                                    DropDirectory::Notes
                                } else {
                                    DropDirectory::Handshake
                                };
                                rep.directory_dpf_answer_direct(which, ep, &k)
                            }) {
                                Ok((digest, ans)) => {
                                    let mut out = Vec::with_capacity(1 + 32 + ans.len());
                                    out.push(ONION_STATUS_OK);
                                    out.extend_from_slice(&digest);
                                    out.extend_from_slice(&ans);
                                    out
                                }
                                Err(_) => vec![ONION_STATUS_BOARD_ERR],
                            },
                        },
                        _ => vec![ONION_STATUS_MALFORMED],
                    };
                    match seal_fixed_reply(surb, &resp_plain) {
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
    let (surb, state) = circuit.build_surb_envelope(tick_id);
    let stamp_bytes = stamp.to_bytes();
    let mut msg = Vec::with_capacity(SURB_ENVELOPE_LEN + 4 + stamp_bytes.len() + 1 + body.len());
    msg.extend_from_slice(&surb.to_bytes());
    msg.extend_from_slice(&(stamp_bytes.len() as u32).to_le_bytes());
    msg.extend_from_slice(&stamp_bytes);
    msg.push(op);
    msg.extend_from_slice(body);

    let cell = pack_sealed_e2e_data_cell(worker_pk, tick_id, circuit.cohort_id, class, &msg)?;
    let pkt = circuit.build_forward(tick_id, &cell);
    let bwd_replies = client.send_tick(tick_id, &[pkt])?;
    for bwd in &bwd_replies {
        if let Ok(raw_plain) = circuit.open_surb_reply(&state, bwd) {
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

/// Anonymous 2-server BGI16 DPF-XOR PIR pickup routed through two independent 3-hop `DRGHOR03` PQ
/// HORNET Conveyors with hybrid PQ sealed encryption, `DRGSTMP2` stamps, and
/// [`FixedCadenceRetryPolicy`] retry discipline.
#[allow(clippy::too_many_arguments)]
pub fn onion_pickup_dpf(
    clients: [&mut TcpConveyorClient; 2],
    circuits: [&ClientCircuit; 2],
    worker_pks: [&WorkerPublicKey; 2],
    start_ticks: [u64; 2],
    class: CellClass,
    mut stamps_for_attempt: impl FnMut(usize) -> [BlindStamp; 2],
    receipt: &Receipt,
    n_slots: usize,
    retry: FixedCadenceRetryPolicy,
    rng: &mut Xof,
) -> Result<Vec<u8>, DropError> {
    let [c0, c1] = clients;
    retry.run(|attempt| {
        let [s0, s1] = stamps_for_attempt(attempt);
        let [k0, k1] = dpf_gen(n_slots, receipt.slot, rng)?;
        let mut body0 = Vec::with_capacity(8 + k0.wire_bytes());
        body0.extend_from_slice(&receipt.epoch.to_le_bytes());
        body0.extend_from_slice(&k0.to_bytes());
        let mut body1 = Vec::with_capacity(8 + k1.wire_bytes());
        body1.extend_from_slice(&receipt.epoch.to_le_bytes());
        body1.extend_from_slice(&k1.to_bytes());

        let r0 = onion_roundtrip(
            c0,
            circuits[0],
            worker_pks[0],
            start_ticks[0] + attempt as u64,
            class,
            &s0,
            ONION_OP_PIR_DPF,
            &body0,
        )?;
        let r1 = onion_roundtrip(
            c1,
            circuits[1],
            worker_pks[1],
            start_ticks[1] + attempt as u64,
            class,
            &s1,
            ONION_OP_PIR_DPF,
            &body1,
        )?;
        if r0.len() < 32 || r0.len() != r1.len() {
            return Err(DropError::Protocol("onion DPF reply length mismatch"));
        }
        if r0[..32] != r1[..32] {
            return Err(DropError::ReplicaMismatch);
        }
        let raw = xor_reconstruct(&r0[32..], &r1[32..]);
        Ok(open_slot(&raw, receipt)?)
    })
}

/// Anonymous single-server `StreamReinsPIRe-PIR` pickup routed through a 3-hop `DRGHOR03` PQ HORNET
/// Conveyor with hybrid PQ sealed encryption, a `DRGSTMP2` stamp, and [`FixedCadenceRetryPolicy`].
#[allow(clippy::too_many_arguments)]
pub fn onion_pickup_rlwe(
    client: &mut TcpConveyorClient,
    circuit: &ClientCircuit,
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
    let params = hint.params;
    let n_cols = hint.n_cols();
    let rlwe_client = StreamReinsPirePirClient::new(hint.clone());
    retry.run(|attempt| {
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

/// Deposit one sealed row into `bucket` of a directory replica through a 3-hop `dregg-onion`
/// conveyor (sealed end-to-end to the gateway, `DRGSTMP2`-stamped); returns the epoch the replica
/// accepted it into.
#[allow(clippy::too_many_arguments)]
fn onion_directory_deposit(
    client: &mut TcpConveyorClient,
    circuit: &ClientCircuit,
    worker_pk: &WorkerPublicKey,
    tick_id: u64,
    class: CellClass,
    stamp: &BlindStamp,
    which: DropDirectory,
    bucket: u32,
    row: &[u8],
) -> Result<u64, DropError> {
    if row.len() != which.row_bytes() {
        return Err(DropError::Protocol("directory row has the wrong length"));
    }
    let mut body = Vec::with_capacity(4 + row.len());
    body.extend_from_slice(&bucket.to_le_bytes());
    body.extend_from_slice(row);
    let raw = onion_roundtrip(client, circuit, worker_pk, tick_id, class, stamp, which.deposit_op(), &body)?;
    read_u64_le(&raw, 0).ok_or(DropError::Protocol("bad directory deposit reply"))
}

/// Deposit the identical `row` on both replicas, each of which must accept it into `epoch`.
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
    bucket: u32,
    row: &[u8],
) -> Result<(), DropError> {
    let [c0, c1] = clients;
    for (i, client) in [c0, c1].into_iter().enumerate() {
        let accepted =
            onion_directory_deposit(client, circuits[i], worker_pks[i], ticks[i], class, stamps[i], which, bucket, row)?;
        if accepted != epoch {
            return Err(DropError::Protocol("replica open epoch differs from the sealed epoch"));
        }
    }
    Ok(())
}

/// Fetch the rows of `bucket` of frozen `epoch` of a directory from two replicas by DPF PIR
/// through two independent 3-hop `dregg-onion` conveyors. Replica `i` receives only DPF share
/// `i`, which is independent of the bucket; the replicas' board digests must agree.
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
    bucket: u32,
    rng: &mut Xof,
) -> Result<Vec<u8>, DropError> {
    let bodies = discovery_pir_bodies(epoch, n_buckets, bucket, rng)?;
    let [c0, c1] = clients;
    let mut answers = Vec::with_capacity(2);
    for (i, client) in [c0, c1].into_iter().enumerate() {
        answers.push(onion_roundtrip(
            client,
            circuits[i],
            worker_pks[i],
            ticks[i],
            class,
            stamps[i],
            which.pir_op(),
            &bodies[i],
        )?);
    }
    let (r0, r1) = (&answers[0], &answers[1]);
    if r0.len() < 32 || r0.len() != r1.len() {
        return Err(DropError::Protocol("directory PIR reply length mismatch"));
    }
    if r0[..32] != r1[..32] {
        return Err(DropError::ReplicaMismatch);
    }
    let raw = xor_reconstruct(&r0[32..], &r1[32..]);
    Ok(bucket_rows_of(epoch, rows_per_bucket, which.row_bytes(), &raw)?)
}

/// Deposit `note` for the recipient of `channel` into one directory replica through a 3-hop
/// `dregg-onion` conveyor (sealed end-to-end to the gateway, `DRGSTMP2`-stamped). The row is sealed
/// for `epoch`, which must be the replica's open epoch; returns the epoch the replica accepted it
/// into. Every replica must receive the same row.
#[allow(clippy::too_many_arguments)]
pub fn onion_discovery_deposit(
    client: &mut TcpConveyorClient,
    circuit: &ClientCircuit,
    worker_pk: &WorkerPublicKey,
    tick_id: u64,
    class: CellClass,
    stamp: &BlindStamp,
    bucket: u32,
    row: &[u8; DISCOVERY_ROW_BYTES],
) -> Result<u64, DropError> {
    onion_directory_deposit(client, circuit, worker_pk, tick_id, class, stamp, DropDirectory::Notes, bucket, row)
}

/// Seal `note` on `channel` for `epoch` and deposit the identical row on both replicas.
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
    let (bucket, row) = channel.seal_row(epoch, n_buckets, note, rng)?;
    onion_directory_deposit_replicated(
        clients,
        circuits,
        worker_pks,
        ticks,
        class,
        stamps,
        DropDirectory::Notes,
        epoch,
        bucket,
        &row,
    )?;
    Ok(bucket)
}

/// Fetch and open `channel`'s bucket of frozen discovery `epoch` from two directory replicas by
/// DPF PIR through two independent 3-hop `dregg-onion` conveyors. Replica `i` receives only DPF
/// share `i`, which is independent of the bucket; the replicas' board digests must agree.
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
    let bucket = channel.bucket(epoch, n_buckets);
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
        bucket,
        rng,
    )?;
    Ok(channel.open_bucket(epoch, bucket, &rows))
}

/// First contact with a recipient known only by its published static `ML-KEM-768 + Decaf448`
/// key: seal `offer` in one capsule row for `epoch` and deposit the identical row on both
/// first-contact directory replicas. Returns the bucket and the channel secret the recipient
/// derives when it opens the row.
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
    let (bucket, row, channel_secret) = seal_first_contact(recipient, epoch, n_buckets, offer)?;
    onion_directory_deposit_replicated(
        clients,
        circuits,
        worker_pks,
        ticks,
        class,
        stamps,
        DropDirectory::Handshake,
        epoch,
        bucket,
        &row,
    )?;
    Ok((bucket, channel_secret))
}

/// Fetch the first-contact bucket `recipient`'s key hashes to in frozen `epoch` from two
/// directory replicas by DPF PIR, and open the capsules sealed to it. Neither replica learns
/// which bucket was read.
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
    let bucket = handshake_bucket(&recipient_pk_hash(&recipient.public), epoch, n_buckets);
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
        bucket,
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
    let receipt = post_replicated(replicas, &seal(&key, epoch, result))?;
    Ok(Ticket { receipt, key })
}

/// Paid/stamped variant of [`submit`], using the same credential on both replicas.
pub fn submit_with_credential(replicas: [SocketAddr; 2], credential: &[u8], result: &[u8]) -> Result<Ticket, DropError> {
    let epoch = epoch_meta(replicas[0])?.epoch;
    let key = os_random();
    let receipt = post_replicated_with_credential(replicas, credential, &seal(&key, epoch, result))?;
    Ok(Ticket { receipt, key })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dead_drop::os_rng;
    use dregg_onion::conveyor::CohortSize;
    use dregg_onion::stamps::{PqStampMint, StampMsg, TierMintKeys};

    const TEST_ADMIN_TOKEN: [u8; 32] = [0xA7; 32];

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

    fn spawn_admin_replica(board: Board, rlwe_params: StreamParams) -> (SocketAddr, Arc<Replica>) {
        spawn_configured_replica(
            Replica::with_rlwe_params(board, None, rlwe_params).with_rollover_admin_token(TEST_ADMIN_TOKEN),
        )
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

        let (admin_addr, _) = spawn_admin_replica(Board::new(20, 8, 64).unwrap(), params);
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
        let (addr, _) = spawn_configured_replica(
            Replica::with_rlwe_params(Board::new(30, 8, 64).unwrap(), None, StreamParams::insecure_test(8))
                .with_tab_tick_admission(verifier),
        );
        assert!(matches!(post(addr, b"unpaid deposit"), Err(DropError::Http { status: 402, .. })));
        assert!(matches!(
            post_with_credential(addr, b"not a DTIK0001 tick", b"still unpaid"),
            Err(DropError::Http { status: 402, .. })
        ));
        assert_eq!(epoch_meta(addr).unwrap().filled, 0);
    }

    #[test]
    fn tcp_immutable_epoch_rollover_dpf_batch_and_rlwe_pir_under_concurrent_posts() {
        let b0 = Board::new(10, 64, 4096).unwrap();
        let b1 = Board::new(10, 64, 4096).unwrap();
        let params = StreamReinsPireProfile::Everyday80.params();
        let (addr0, _r0) = spawn_admin_replica(b0, params);
        let (addr1, _r1) = spawn_admin_replica(b1, params);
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

        // Roll over epoch 10 -> frozen immutable epoch 10; open active epoch 11!
        let roll = rollover_replicated_with_admin_token(replicas, &TEST_ADMIN_TOKEN).unwrap();
        assert_eq!((roll.frozen_epoch, roll.active_epoch, roll.filled), (10, 11, 20));

        // Legacy /hint and /pir-lwe routes are permanently removed (404).
        let mut rng = os_rng();
        assert!(matches!(request(addr0, "GET", "/hint", &[]), Err(DropError::Http { status: 404, .. })));
        assert!(matches!(request(addr0, "POST", "/pir-lwe", &[]), Err(DropError::Http { status: 404, .. })));

        // Simultaneously flood active epoch 11 with new /post requests while picking up epoch 10
        // via /pir-dpf, /pir-dpf-batch, and /pir-rlwe -> ZERO 409 Conflict races!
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

        // 3. Single-server StreamReinsPIRe-PIR (/hint-rlwe + /pir-rlwe) at Everyday80 (n = 2048, 29 KiB hint!)
        let got_rlwe = pickup_rlwe_tcp(addr0, &tickets[15].receipt, &mut rng).unwrap();
        assert_eq!(unseal(&tickets[15].key, 10, &got_rlwe).unwrap(), expected[15]);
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

        // 1. Wrong-relay DRGSTMP2 stamp MUST be rejected by gateway 1000!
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
        let r0 = onion_post(&mut cli0, &circuit0, &gw0.worker_pk, 2, class, &post_s0, &sealed).unwrap();
        let r1 = onion_post(&mut cli1, &circuit1, &gw1.worker_pk, 2, class, &post_s1, &sealed).unwrap();
        assert_eq!(r0, r1);

        // 3. Double-spending the exact same DRGSTMP2 stamp MUST be rejected!
        assert!(matches!(
            onion_post(&mut cli0, &circuit0, &gw0.worker_pk, 3, class, &post_s0, b"replay"),
            Err(DropError::Stamp(StampError::InvalidSignature))
        ));

        // 4. Freeze epoch 55 immutably on both replicas, then pick up via 3-hop onion DPF-XOR!
        rep0.rollover_direct().unwrap();
        rep1.rollover_direct().unwrap();
        let mut rng = os_rng();
        let retry = FixedCadenceRetryPolicy::new(Duration::from_millis(15), 2);
        let picked = onion_pickup_dpf(
            [&mut cli0, &mut cli1],
            [&circuit0, &circuit1],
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

        // 4b. Single-server StreamReinsPIRe-PIR pickup over the exact same 3-hop HORNET Conveyor!
        let hint_55 = StreamRlweHint::from_bytes(&rep0.rlwe_for_epoch(Some(55)).unwrap().hint_bytes).unwrap();
        let picked_rlwe = onion_pickup_rlwe(
            &mut cli0,
            &circuit0,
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

    #[test]
    fn onion_gateway_emits_identical_reply_batch_count_and_wire_bytes_across_zero_one_and_full_cohort() {
        use std::collections::BTreeSet;
        use std::sync::atomic::Ordering;
        use dregg_onion::conveyor::pack_sealed_e2e_cover_cell;

        let mint = PqStampMint::keygen_from_seed([0xCDu8; 32]);
        let pk = mint.public_key().clone();
        let stamp_epoch = 77u64;
        let cohort_size = CohortSize::B32.as_usize();
        let class = CellClass::Stamped512KiB;
        let expected_bwd_wire = class.backward_wire_bytes();
        let expected_total_wire = 4 + cohort_size * (4 + expected_bwd_wire);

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
            let (surb, state) = circuit.build_surb_envelope(tick_id);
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

        let assert_uniform_batch = |label: &str, replies: &[BackwardPacket], wire_bytes: usize| {
            assert_eq!(
                replies.len(),
                cohort_size,
                "{label}: reply batch count must equal cohort size {cohort_size}"
            );
            assert_eq!(
                wire_bytes, expected_total_wire,
                "{label}: total TCP reply wire bytes must be strictly constant"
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

        // 1. 0 real queries (empty submission -> all 32 slots filled with R_2 cover frames).
        let (rep_zero, wire_zero) = cli.send_tick_measured(1, &[]).unwrap();
        assert_uniform_batch("0 real queries (idle)", &rep_zero, wire_zero);

        // 2. 0 real queries (32 explicit client cover cells, sealed E2E to worker_pk).
        let cover_frames: Vec<_> = (0..cohort_size)
            .map(|i| {
                let cov =
                    pack_sealed_e2e_cover_cell(&worker_pk, 2, circuits[i].cohort_id, class).unwrap();
                circuits[i].build_forward(2, &cov)
            })
            .collect();
        let (rep_cov, wire_cov) = cli.send_tick_measured(2, &cover_frames).unwrap();
        assert_uniform_batch("0 real queries (32 client cover cells)", &rep_cov, wire_cov);

        // 3. 1 real OP_POST query (+ 31 cover slots).
        let (f_post, st_post) = mk_onion_frame(&circuits[0], 3, &s_post, ONION_OP_POST, b"one-post");
        let (rep_one_post, wire_one_post) = cli.send_tick_measured(3, &[f_post]).unwrap();
        assert_uniform_batch("1 real OP_POST", &rep_one_post, wire_one_post);
        let post_matches: Vec<_> = rep_one_post
            .iter()
            .filter_map(|b| unpack_reply_cell(class, &circuits[0].open_surb_reply(&st_post, b).ok()?).ok()?)
            .collect();
        assert_eq!(post_matches.len(), 1);
        assert_eq!(post_matches[0][0], ONION_STATUS_OK);
        assert!(Receipt::from_bytes(&post_matches[0][1..]).is_some());

        // 4. 1 real OP_PIR_DPF query (+ 31 cover slots) — 4 KiB answer padded to identical wire size!
        let [k0, _k1] = dpf_gen(64, seed_receipt.slot, &mut rng).unwrap();
        let mut dpf_body = Vec::with_capacity(8 + k0.wire_bytes());
        dpf_body.extend_from_slice(&seed_receipt.epoch.to_le_bytes());
        dpf_body.extend_from_slice(&k0.to_bytes());
        let (f_dpf, st_dpf) = mk_onion_frame(&circuits[1], 4, &s_dpf, ONION_OP_PIR_DPF, &dpf_body);
        let (rep_one_dpf, wire_one_dpf) = cli.send_tick_measured(4, &[f_dpf]).unwrap();
        assert_uniform_batch("1 real OP_PIR_DPF", &rep_one_dpf, wire_one_dpf);
        let dpf_matches: Vec<_> = rep_one_dpf
            .iter()
            .filter_map(|b| unpack_reply_cell(class, &circuits[1].open_surb_reply(&st_dpf, b).ok()?).ok()?)
            .collect();
        assert_eq!(dpf_matches.len(), 1);
        assert_eq!(dpf_matches[0][0], ONION_STATUS_OK);
        assert_eq!(dpf_matches[0].len(), 1 + 32 + 4096);

        // 5. 1 rejected-stamp query (+ 31 cover slots) — error reply ALSO padded to identical wire size!
        let (f_rej, st_rej) = mk_onion_frame(&circuits[2], 5, &wrong_stamp, ONION_OP_POST, b"bad");
        let (rep_one_rej, wire_one_rej) = cli.send_tick_measured(5, &[f_rej]).unwrap();
        assert_uniform_batch("1 rejected-stamp query", &rep_one_rej, wire_one_rej);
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
        let (rep_full, wire_full) = cli.send_tick_measured(6, &full_frames).unwrap();
        assert_uniform_batch("full 32-member real cohort", &rep_full, wire_full);

        // All 32 honest cohort members recover their exact authenticated replies!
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

        // Exact wire-level indistinguishability across 0, 1, and B real queries!
        assert_eq!(wire_zero, wire_cov);
        assert_eq!(wire_zero, wire_one_post);
        assert_eq!(wire_zero, wire_one_dpf);
        assert_eq!(wire_zero, wire_one_rej);
        assert_eq!(wire_zero, wire_full);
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
            FS_PREAUTH_TAG_LEN, FS_WIRE_LEN, MLKEM_CT_LEN,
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
        // the EXACT same ClientCircuit.
        let (surb_10, state_10) = circuit.build_surb_envelope(10);
        let (surb_11, state_11) = circuit.build_surb_envelope(11);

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

        // Both SURBs still route cleanly through R_3 -> R_2 -> R_1 -> Client!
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
        let mut tick = 1u64;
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
        assert_eq!(hs_bucket, handshake_bucket(&recipient_pk_hash(&taker_kp.public), epoch, n_buckets));
        tick += 1;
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
        }
        // A stranger's row in the same bucket: the taker's trial decryption skips it.
        let stranger = BushelDiscoveryDrop::new(&[0x99; 32], b"maker->taker");
        let (_, foreign) = stranger.seal_row(epoch, n_buckets, &leaf, &mut rng).unwrap();
        for (client, circuit, gw, rid) in [(&mut m0, &maker[0], &gw0, w0), (&mut m1, &maker[1], &gw1, w1)] {
            let s = issue(rid);
            let e = onion_discovery_deposit(client, circuit, &gw.worker_pk, tick, class, &s, bucket, &foreign)
                .unwrap();
            assert_eq!(e, epoch);
        }
        tick += 1;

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
        let reverse = BushelDiscoveryDrop::new(&taker_secret, b"taker->maker");
        assert!(fetch(&reverse, &mut t0, &mut t1, tick + 1, &mut rng).is_empty());

        drop((m0, m1, t0, t1));
        gw0.shutdown();
        gw1.shutdown();
    }
}
