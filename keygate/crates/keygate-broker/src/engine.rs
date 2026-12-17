//! The broker engine: admission, ticketing, audit-before-effect, and the
//! upstream exchange for both buffered and streaming calls.
//!
//! Order of operations for every call, none of which may be reordered:
//!
//! 0. (transports) verify the token and the route before reading a body;
//! 1. admit the request against row policy, and release it on the token's grant
//!    (`keygate_core::token::Opened::release`, the Authmesh verifier);
//! 2. find or open the ticket (reserving budget) in the journal;
//! 3. claim the ticket `Live -> InFlight` (durable);
//! 4. append `Begin` to the audit log (durable) and stop here if that fails;
//! 5. only now touch the network.

use crate::provider::{
    admit_provider, metered_cost, stream_requested, ProviderAdmission, UsageSniffer,
};
use crate::vault::{ActiveSecret, Prices, RowEpoch, Upstream, Vault};
use crate::BootError;
use bytes::Bytes;
use keygate_core::audit::{AuditEvent, AuditFaults, AuditLog};
use keygate_core::config::{header_is_reserved, BrokerCfg, Config, Deployment};
use keygate_core::echo::{EchoAutomaton, EchoGuard};
use keygate_core::journal::{
    self, Begin, CallKind, Charge, ClosedBy, ErrorClass, Journal, JournalError, JournalFaults,
    NewTicket, RequestDigest32, Retained, StreamSummary, Ticket, TicketId, TicketState,
};
use keygate_core::token::{
    self, Caveat, Facts, GuardrailPolicy, Invocation, Issuer, Opened, Refused, SeatBinding, Token,
    TOKEN_PREFIX,
};
use keygate_core::path::{check_query, PlainPath};
use keygate_core::proto::{Call, Code, Refusal, RowInfo, StatusInfo};
use keygate_core::receipt::BrokerIdentity;
use keygate_core::seal::{write_atomic, MasterKey, SealStore};
use keygate_core::secret::SecretBytes;
use keygate_core::{unix_time, valid_name, Namespace};
use reqwest::header::{
    HeaderMap, HeaderName, HeaderValue, ACCEPT_ENCODING, CONNECTION, CONTENT_ENCODING,
};
use std::collections::BTreeMap;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use tokio::sync::{mpsc, watch, Semaphore};
use zeroize::Zeroize;

/// Caller headers forwarded on every row without configuration.
const SAFE_CALLER_HEADERS: &[&str] = &["accept", "content-type"];
const LAST_EVENT_ID: &str = "last-event-id";
const STREAM_CHANNEL_DEPTH: usize = 32;

pub const MASTER_KEY_FILE: &str = "master.key";
pub const CONFIG_FILE: &str = "keygate.toml";
pub const JOURNAL_FILE: &str = "journal.wal";
pub const AUDIT_FILE: &str = "audit.log";
const SEATS_FILE: &str = "seats.json";

/// Who is on the other end of the transport.
#[derive(Clone, Copy, Debug)]
pub struct Caller {
    /// Peer uid from `SO_PEERCRED` / `getpeereid`. `None` on the HTTP
    /// gateway, where TCP gives no peer identity; uid-bound tokens are
    /// therefore refused there.
    pub uid: Option<u32>,
}

/// What to do with a caller header the row does not allow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeaderMode {
    /// Refuse the request (the socket protocol: callers say what they mean).
    Strict,
    /// Drop it (the HTTP gateway: unmodified SDKs send many headers).
    Filter,
}

#[derive(Debug)]
pub struct Authorized {
    pub ticket: TicketId,
    pub state: &'static str,
    pub existing: bool,
    pub reserved_micro_usd: u64,
}

#[derive(Debug)]
pub struct BufferedReply {
    pub ticket: TicketId,
    pub status: u16,
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
    pub replayed: bool,
}

#[derive(Debug)]
pub enum StreamItem {
    Chunk(Bytes),
    /// Always the last item.
    End(StreamSummary),
}

#[derive(Debug)]
pub struct LiveStream {
    pub ticket: TicketId,
    pub status: u16,
    pub headers: Vec<(String, String)>,
    /// Dropping this aborts the upstream request.
    pub items: mpsc::Receiver<StreamItem>,
}

#[derive(Debug)]
pub enum StreamOutcome {
    Live(LiveStream),
    /// This exact stream request already ran; here is how it ended.
    Spent {
        ticket: TicketId,
        summary: StreamSummary,
    },
}

pub struct BrokerOptions {
    /// Use this audit log instead of opening `<state>/audit.log`.
    pub audit: Option<AuditLog>,
    /// Verifier for `Caveat::GuardrailPolicy` caveats. Defaults to
    /// [`crate::guardrail::PqGuardrailVerifier`] so tokens carrying a
    /// `GuardrailPolicy` caveat work out of the box; when explicitly set to
    /// `None`, any token carrying a `GuardrailPolicy` caveat fails closed with
    /// `Code::Denied`.
    pub guardrail_verifier: Option<Arc<dyn crate::guardrail::GuardrailVerifier>>,
    /// Externally retained per-channel `FsBeltWal` monotonic anti-rollback floors
    /// (`FsBeltWal::open_existing_at_least`) checked on broker boot.
    pub channel_belt_floors: BTreeMap<[u8; 32], qsag_core::LedgerCheckpoint>,
    /// Externally retained authenticated floor for the hash-chained `DRGPNFS2` anonymous-pool
    /// nullifier log, defeating deletion or whole-record truncation rollbacks across restarts.
    pub nullifier_log_floor: Option<crate::channel_vault::NullifierLogFloor>,
    /// Storage fault injection for the ticket journal (tests only).
    #[doc(hidden)]
    pub journal_faults: Option<Arc<JournalFaults>>,
    /// Storage fault injection for the audit log (tests only).
    #[doc(hidden)]
    pub audit_faults: Option<Arc<AuditFaults>>,
}

impl Default for BrokerOptions {
    fn default() -> Self {
        BrokerOptions {
            audit: None,
            guardrail_verifier: Some(Arc::new(crate::guardrail::PqGuardrailVerifier::new())),
            channel_belt_floors: BTreeMap::new(),
            nullifier_log_floor: None,
            journal_faults: None,
            audit_faults: None,
        }
    }
}

struct Inner {
    cfg: BrokerCfg,
    state_dir: PathBuf,
    vault: Vault,
    journal: Journal,
    audit: AuditLog,
    http: reqwest::Client,
    /// The broker's root of every token, bound to its receipt identity.
    issuer: Issuer,
    guardrail_verifier: Option<Arc<dyn crate::guardrail::GuardrailVerifier>>,
    operator_uids: Vec<u32>,
    /// The uid this process runs as: the uid that can read the master key.
    broker_uid: u32,
    seats: watch::Sender<Arc<BTreeMap<String, u64>>>,
    seat_admin: Mutex<()>,
    ref_readers: Mutex<crate::git_target::RefReaders>,
    solana_vaults: Mutex<BTreeMap<[u8; 32], Arc<crate::solana_vault::SolanaVaultSigner>>>,
    channels: crate::channel_vault::ChannelVault,
    disk_slots: Arc<Semaphore>,
    /// Flips to `true` once; every flight and stream watches it.
    shutdown: watch::Sender<bool>,
    /// Calls between a claimed ticket and its recorded outcome.
    flights: watch::Sender<usize>,
    started: Instant,
    // Last field: release exclusive directory ownership only after every
    // mutable state handle above has been dropped.
    /// The Ed448 identity that signs audit receipts.
    receipt_descriptor: dregg_id::node::NodeDescriptor,
    _state_lock: crate::harden::StateLock,
}

/// Async exchanges isolate durable operations on a bounded blocking pool.
/// Synchronous operator/diagnostic methods also perform disk I/O or acquire
/// its locks; embedders should call those from a blocking thread.
#[derive(Clone)]
pub struct Broker {
    inner: Arc<Inner>,
}

/// Non-owning handle held by idle transport connection loops so an idle
/// keep-alive peer neither pins decrypted secrets nor retains `StateLock`
/// after the broker has shut down and all active requests have finished.
#[derive(Clone)]
pub(crate) struct WeakBroker {
    inner: std::sync::Weak<Inner>,
}

impl WeakBroker {
    pub(crate) fn upgrade(&self) -> Option<Broker> {
        self.inner.upgrade().map(|inner| Broker { inner })
    }
}

/// Signals spawned connection tasks when a listener `serve` future is dropped.
pub(crate) struct StopOnDrop(pub watch::Sender<bool>);

impl Drop for StopOnDrop {
    fn drop(&mut self) {
        let _ = self.0.send(true);
    }
}

/// A request that passed every stateless check.
struct Prepared {
    ns: Namespace,
    row: String,
    kind: CallKind,
    seat: String,
    root_epoch: u64,
    uid: Option<u32>,
    digest: RequestDigest32,
    method: reqwest::Method,
    path: String,
    url: reqwest::Url,
    headers: HeaderMap,
    body: Bytes,
    reserve_micro_usd: u64,
    charges: Vec<Charge>,
    /// Token prices, present when the reply's usage should settle the reservation.
    prices: Option<Prices>,
    /// The token's earliest `ExpiresAtUnixS`, the integer wall-clock second
    /// it was admitted against, and the exact monotonic deadline bound at
    /// admission so durable delays never extend a capability's lifetime.
    expires_at_unix_s: Option<u64>,
    admitted_unix_s: u64,
    expires_at: Option<tokio::time::Instant>,
}

impl Prepared {
    fn check_expiry(&self) -> Result<(), Refusal> {
        if self
            .expires_at
            .is_some_and(|at| tokio::time::Instant::now() >= at)
        {
            return Err(Refusal::new(
                Code::Denied,
                "the token expired before the request could begin",
            ));
        }
        Ok(())
    }
}

/// What `begin` checks before a ticket may be claimed: the token has not
/// expired and the row has a live secret.
struct Armed {
    secret: Arc<ActiveSecret>,
    automaton: Arc<EchoAutomaton>,
    epoch: watch::Receiver<RowEpoch>,
}

/// A claimed ticket with its `Begin` audited: the network may now be used.
struct Flight {
    guard: FlightGuard,
    secret: Arc<ActiveSecret>,
    watch: CutWatch,
    automaton: Arc<EchoAutomaton>,
}

/// Why an exchange in progress must stop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cut {
    /// The row's secret or the token's seat was revoked.
    Revoked,
    /// The token's expiry passed (streams only).
    Expired,
    /// The broker is shutting down.
    Shutdown,
}

/// Everything that can cut a flight short. Waiting on it is pure in-memory
/// notification plus, for a stream with an expiring token, one timer; it
/// never polls and never touches disk.
struct CutWatch {
    epoch: watch::Receiver<RowEpoch>,
    generation: u64,
    seats: watch::Receiver<Arc<BTreeMap<String, u64>>>,
    seat: String,
    root_epoch: u64,
    shutdown: watch::Receiver<bool>,
    expires: Option<tokio::time::Instant>,
}

impl CutWatch {
    async fn cut(&mut self) -> Cut {
        loop {
            if self.epoch.borrow_and_update().revoked_floor > self.generation
                || self
                    .seats
                    .borrow_and_update()
                    .get(&self.seat)
                    .copied()
                    .unwrap_or(0)
                    > self.root_epoch
            {
                return Cut::Revoked;
            }
            if *self.shutdown.borrow_and_update() {
                return Cut::Shutdown;
            }
            if self
                .expires
                .is_some_and(|at| tokio::time::Instant::now() >= at)
            {
                return Cut::Expired;
            }
            let expiry = async {
                match self.expires {
                    Some(at) => tokio::time::sleep_until(at).await,
                    None => std::future::pending().await,
                }
            };
            tokio::select! {
                // A dropped sender means the broker itself is going away.
                result = self.epoch.changed() => if result.is_err() { return Cut::Shutdown; },
                result = self.seats.changed() => if result.is_err() { return Cut::Shutdown; },
                result = self.shutdown.changed() => if result.is_err() { return Cut::Shutdown; },
                _ = expiry => return Cut::Expired,
            }
        }
    }
}

/// Decrements the in-flight count when the flight's outcome is on disk.
struct InFlight(Broker);

impl Drop for InFlight {
    fn drop(&mut self) {
        self.0
            .inner
            .flights
            .send_modify(|n| *n = n.saturating_sub(1));
    }
}

/// Owns an `InFlight` ticket. If it is dropped without an explicit outcome
/// (the caller hung up and the exchange future was cancelled), the ticket
/// becomes `Uncertain`.
struct FlightGuard {
    broker: Broker,
    id: TicketId,
    armed: bool,
    counted: Option<InFlight>,
}

impl FlightGuard {
    async fn finish(mut self, state: TicketState) -> Result<(), Refusal> {
        let broker = self.broker.clone();
        broker
            .disk(move |_| {
                self.armed = false;
                self.broker.record(self.id, state)
            })
            .await
    }
}

impl Drop for FlightGuard {
    fn drop(&mut self) {
        if self.armed {
            let broker = self.broker.clone();
            let id = self.id;
            let counted = self.counted.take();
            let cleanup = move |broker: &Broker| {
                let _counted = counted;
                if let Err(e) = broker.record(id, TicketState::Uncertain) {
                    eprintln!("keygate: ticket {id} abandoned and not journaled: {e}");
                }
                broker.audit_lossy(&AuditEvent::Failed {
                    ticket: id,
                    reason: "abandoned mid-flight; marked uncertain",
                    error_class: None,
                });
            };
            // Cancellation must never block a relay worker. Until this durable
            // cleanup runs the ticket stays InFlight and cannot be re-sent.
            if let Ok(handle) = tokio::runtime::Handle::try_current() {
                handle.spawn(async move {
                    broker.disk(cleanup).await;
                });
            } else {
                cleanup(&broker);
            }
        }
    }
}

enum ExchangeError {
    /// The TCP/TLS connection was never established: nothing was sent.
    /// The class is absent when the request failed before any I/O.
    Connect(String, Option<ErrorClass>),
    Upstream(String, ErrorClass),
    TooLarge,
    Withheld {
        status: u16,
    },
    Cut(Cut),
}

impl Broker {
    /// The audit log, for the tool-call desk ([`crate::toolcall`]), which appends its admission
    /// before any upstream effect as `Begin` does.
    pub(crate) fn audit_log(&self) -> &AuditLog {
        &self.inner.audit
    }

    /// The value a service row's credential header carries (its prefix and live secret) and the
    /// secret's generation, for the tool-call desk, which puts it into one witnessed request and
    /// nowhere else.
    pub(crate) fn service_credential(
        &self,
        row: &str,
    ) -> Result<(zeroize::Zeroizing<Vec<u8>>, u64), Refusal> {
        let upstream = self.inner.vault.upstream(Namespace::Service, row)?;
        let Some((secret, _)) = self.inner.vault.snapshot(upstream) else {
            return Err(Refusal::new(Code::NoSecret, format!("service/{row} has no secret")));
        };
        let mut value = zeroize::Zeroizing::new(upstream.auth_prefix.as_bytes().to_vec());
        value.extend_from_slice(secret.expose());
        Ok((value, secret.generation))
    }

    /// Create the state directory skeleton and a fresh master key.
    pub fn init_state(state_dir: &Path) -> Result<(), BootError> {
        keygate_core::seal::create_dir_all_0700_synced(state_dir)?;
        let broker_uid = crate::harden::effective_uid();
        let state_dir = crate::harden::check_state_dir(state_dir, broker_uid)?;
        let _state_lock = crate::harden::StateLock::acquire(&state_dir, broker_uid)?;
        MasterKey::generate(&state_dir.join(MASTER_KEY_FILE))?;
        Ok(())
    }

    pub fn open(
        state_dir: &Path,
        config: Config,
        options: BrokerOptions,
    ) -> Result<Self, BootError> {
        config.validate()?;
        let broker_uid = crate::harden::effective_uid();
        // From here on only the canonical path is used: it is the one whose
        // every ancestor was just checked. Acquire exclusive state ownership
        // before reading or recovering any mutable file.
        let state_dir = &crate::harden::check_state_dir(state_dir, broker_uid)?;
        let state_lock = crate::harden::StateLock::acquire(state_dir, broker_uid)?;
        let master = MasterKey::load(&state_dir.join(MASTER_KEY_FILE))?;
        let vault = Vault::open(&config, SealStore::new(state_dir, &master))?;
        let journal = Journal::open_with_faults(
            &state_dir.join(JOURNAL_FILE),
            config.broker.compact_every,
            config.broker.retention_s,
            options.journal_faults,
        )?;
        journal.set_max_uncertain(config.broker.max_uncertain_tickets);
        journal.set_max_uncertain_per_seat(config.broker.max_uncertain_tickets_per_seat);
        let audit = match options.audit {
            Some(audit) => audit,
            None => AuditLog::open_with_faults(&state_dir.join(AUDIT_FILE), options.audit_faults)?,
        };
        // Every audit record from here on carries an Ed448 receipt from
        // the broker identity derived from the master key; a log whose
        // receipt chain is not this broker's refuses to boot.
        let identity = BrokerIdentity::from_master(&master);
        let receipt_descriptor = *identity.descriptor();
        audit.attach_receipts(identity)?;
        let seats = match crate::harden::read_state_file(
            &state_dir.join(SEATS_FILE),
            broker_uid,
            16 << 20,
        )? {
            Some(bytes) => serde_json::from_slice(&bytes)
                .map_err(|e| BootError::Config(format!("{SEATS_FILE}: {e}")))?,
            None => BTreeMap::new(),
        };
        // `validate` guarantees a separated deployment lists its operators;
        // only a development broker falls back to the state dir's owner.
        // The journal keeps its own copy of each seat's revocation floor,
        // because it decides from it when a no-resend record may be
        // dropped. Reconcile it with the seat file in case an earlier
        // revocation was persisted there but not journaled.
        let seats: BTreeMap<String, u64> = seats;
        for (seat, epoch) in &seats {
            if journal.seat_floor(seat) < *epoch {
                journal
                    .revoke_seat(seat, *epoch)
                    .map_err(keygate_core::journal::JournalError::Io)?;
            }
        }
        let channels = crate::channel_vault::ChannelVault::open(
            state_dir,
            &master,
            broker_uid,
            &options.channel_belt_floors,
            options.nullifier_log_floor,
            config
                .broker
                .channel_owners()
                .map_err(|e| BootError::Config(e.to_string()))?,
            config
                .broker
                .channel_passkey_root_ids()
                .map_err(|e| BootError::Config(e.to_string()))?,
        )?;
        let operator_uids = if config.broker.operator_uids.is_empty() {
            vec![std::fs::metadata(state_dir)?.uid()]
        } else {
            config.broker.operator_uids.clone()
        };
        // No redirects: a 3xx must never carry the injected credential to
        // another origin. No ambient proxy: the origin in the row is the
        // only place the secret goes.
        let http = reqwest::Client::builder()
            .use_rustls_tls()
            .redirect(reqwest::redirect::Policy::none())
            .no_proxy()
            .connect_timeout(Duration::from_millis(config.broker.connect_timeout_ms))
            .build()
            .map_err(|e| BootError::Config(format!("http client: {e}")))?;
        Ok(Broker {
            inner: Arc::new(Inner {
                cfg: config.broker,
                state_dir: state_dir.to_owned(),
                vault,
                journal,
                audit,
                http,
                issuer: {
                    let root_key = master.derive(token::ROOT_KEY_CONTEXT);
                    Issuer::new(
                        root_key.expose().try_into().expect("derived keys are 32 bytes"),
                        receipt_descriptor.operator_id.0,
                    )
                },
                guardrail_verifier: options.guardrail_verifier,
                operator_uids,
                broker_uid,
                seats: watch::Sender::new(Arc::new(seats)),
                seat_admin: Mutex::new(()),
                ref_readers: Mutex::default(),
                solana_vaults: Mutex::new(BTreeMap::new()),
                channels,
                disk_slots: Arc::new(Semaphore::new(16)),
                shutdown: watch::Sender::new(false),
                flights: watch::Sender::new(0),
                started: Instant::now(),
                receipt_descriptor,
                _state_lock: state_lock,
            }),
        })
    }

    /// Bound queued durable work before using Tokio's blocking pool. The
    /// permit remains owned by the job even if its async caller is cancelled.
    pub(crate) async fn disk<T: Send + 'static>(
        &self,
        work: impl FnOnce(&Broker) -> T + Send + 'static,
    ) -> T {
        let permit = self
            .inner
            .disk_slots
            .clone()
            .acquire_owned()
            .await
            .expect("disk semaphore stays open");
        let broker = self.clone();
        tokio::task::spawn_blocking(move || {
            let _permit = permit;
            work(&broker)
        })
        .await
        .expect("broker disk job panicked")
    }

    pub fn config(&self) -> &BrokerCfg {
        &self.inner.cfg
    }

    pub fn state_dir(&self) -> &Path {
        &self.inner.state_dir
    }

    pub fn is_operator(&self, uid: u32) -> bool {
        self.inner.operator_uids.contains(&uid)
    }

    pub fn namespaces(&self) -> Vec<Namespace> {
        let mut out = Vec::new();
        if self.inner.vault.provider_rows().is_some() {
            out.push(Namespace::Provider);
        }
        if self.inner.vault.service_rows().is_some() {
            out.push(Namespace::Service);
        }
        out
    }

    fn issuer(&self) -> &Issuer {
        &self.inner.issuer
    }

    fn seat_epoch(&self, seat: &str) -> u64 {
        self.inner.seats.borrow().get(seat).copied().unwrap_or(0)
    }

    pub fn deployment(&self) -> Deployment {
        self.inner.cfg.deployment
    }

    /// The deployment as it is named on the wire.
    pub fn status_deployment(&self) -> &'static str {
        deployment_name(self.inner.cfg.deployment)
    }

    /// Register an isolated non-possession [`crate::solana_vault::SolanaVaultSigner`]
    /// with this broker. Fails if a signer for the same `vault_id` is already
    /// registered.
    pub fn register_solana_vault(
        &self,
        signer: crate::solana_vault::SolanaVaultSigner,
    ) -> Result<[u8; 32], crate::solana_vault::SolanaVaultError> {
        let vault_id = signer.vault_id();
        let mut map = self
            .inner
            .solana_vaults
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if map.contains_key(&vault_id) {
            return Err(
                crate::solana_vault::SolanaVaultError::VaultAlreadyRegistered(hex::encode(
                    vault_id,
                )),
            );
        }
        map.insert(vault_id, Arc::new(signer));
        Ok(vault_id)
    }

    /// Admit and sign a raw dCBOR-encoded Solana agent vault action through
    /// the broker's policy & durable audit-before-effect boundary.
    pub fn sign_solana_vault_action(
        &self,
        caller: Caller,
        vault_id: &[u8; 32],
        raw_dcbor: &[u8],
        ctx: &keygate_solana_policy::EvaluationContext,
    ) -> Result<crate::solana_vault::SignedVaultAction, crate::solana_vault::SolanaVaultError> {
        let signer = {
            let map = self
                .inner
                .solana_vaults
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            map.get(vault_id).cloned().ok_or_else(|| {
                crate::solana_vault::SolanaVaultError::UnknownVault(hex::encode(vault_id))
            })?
        };
        signer.admit_and_sign_dcbor(raw_dcbor, ctx, Some((&self.inner.audit, caller.uid)))
    }

    /// Apply an owner-signed policy update to a registered Solana vault signer.
    pub fn update_solana_vault_policy(
        &self,
        caller: Caller,
        vault_id: &[u8; 32],
        next: keygate_solana_policy::SignedVaultPolicy,
    ) -> Result<(), crate::solana_vault::SolanaVaultError> {
        let signer = {
            let map = self
                .inner
                .solana_vaults
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            map.get(vault_id).cloned().ok_or_else(|| {
                crate::solana_vault::SolanaVaultError::UnknownVault(hex::encode(vault_id))
            })?
        };
        signer.update_policy(next, Some((&self.inner.audit, caller.uid)))
    }

    // ----- inference channels -----------------------------------------------

    /// The public authority key of the broker-held tab slot for `key_id`.
    /// This is the `broker_pubkey` committed into the `DRGDEL02` delegation
    /// challenge and `ChannelPolicy`.
    pub fn channel_public_key(
        &self,
        key_id: &[u8; 32],
    ) -> Result<[u8; 32], crate::channel_vault::ChannelVaultError> {
        self.inner.channels.public_key(key_id)
    }

    /// Derive the deterministic `DRGTAB01` PayWord `pay_root = H^{max_ticks}(pay_seed)` for
    /// `(key_id, tab_id, chain_id, settle_dom, max_ticks)` without ever exporting `pay_seed`.
    pub fn tab_pay_root(
        &self,
        key_id: &[u8; 32],
        tab_id: &[u8; 32],
        chain_id: &[u8; 32],
        settle_dom: &[u8; 32],
        max_ticks: u32,
    ) -> Result<[u8; 32], crate::channel_vault::ChannelVaultError> {
        self.inner
            .channels
            .tab_pay_root(key_id, tab_id, chain_id, settle_dom, max_ticks)
    }

    /// Install an owner-signed channel policy, or replace one with a higher
    /// version (audited first; fails closed). Operator surface: the policy's owner key must be
    /// one of the configured `channel_owner_pubkeys`, and the policy must not be expired on the
    /// broker's clock.
    pub fn set_channel_policy(
        &self,
        signed: keygate_solana_policy::SignedChannelPolicy,
        by: Caller,
    ) -> Result<(), crate::channel_vault::ChannelVaultError> {
        let now = channel_clock()?;
        self.inner
            .channels
            .set_policy(signed, now, &self.inner.audit, by.uid)
    }

    /// Pin an owner passkey and the ceilings its channels stay inside. Operator surface: the
    /// custody root id must be one of the configured `channel_passkey_roots`.
    pub fn pin_channel_passkey(
        &self,
        pin: keygate_solana_policy::PasskeyOwnerPin,
        by: Caller,
    ) -> Result<[u8; 32], crate::channel_vault::ChannelVaultError> {
        self.inner.channels.pin_passkey(pin, &self.inner.audit, by.uid)
    }

    /// Enroll a channel, or move it to a later epoch, under a pinned passkey's WebAuthn
    /// assertion over `(broker channel key, epoch)`. Operator surface: the assertion
    /// authenticates the owner, but not the agent uid or the limits, which the operator relays.
    pub fn enroll_passkey_channel(
        &self,
        enrollment: crate::channel_vault::PasskeyEnrollment,
        by: Caller,
    ) -> Result<(), crate::channel_vault::ChannelVaultError> {
        let now = channel_clock()?;
        self.inner
            .channels
            .enroll_passkey_channel(enrollment, now, &self.inner.audit, by.uid)
    }

    /// Durably pin an anonymous Merkle-pool policy (`pool_id`, `expected_depth`, `rp_id_hash`,
    /// `origin`, `ceilings`, and recent roots). Operator surface.
    pub fn pin_anon_pool(
        &self,
        policy: keygate_solana_policy::AnonPoolPolicy,
        by: Caller,
    ) -> Result<[u8; 32], crate::channel_vault::ChannelVaultError> {
        self.inner
            .channels
            .pin_anon_pool(policy, &self.inner.audit, by.uid)
    }

    /// Advance the rolling recent-root ring buffer of a pinned anonymous Merkle pool.
    pub fn update_anon_pool_roots(
        &self,
        pool_id: [u8; 32],
        valid_pool_roots: Vec<[u8; 32]>,
        by: Caller,
    ) -> Result<(), crate::channel_vault::ChannelVaultError> {
        self.inner
            .channels
            .update_anon_pool_roots(pool_id, valid_pool_roots, &self.inner.audit, by.uid)
    }

    /// Current authenticated monotone floor of the hash-chained `DRGPNFS2` anonymous-pool
    /// nullifier log for external anti-rollback pinning (`BrokerOptions::nullifier_log_floor`).
    pub fn nullifier_log_floor(&self) -> crate::channel_vault::NullifierLogFloor {
        self.inner.channels.nullifier_log_floor()
    }

    /// Enroll an unlinkable anonymous-pool channel from a `DRGDEL02` v3 `PoolDelegationBundle`
    /// against a durably pinned anonymous Merkle pool (`pool_id`).
    pub fn enroll_anon_pool_channel(
        &self,
        enrollment: crate::channel_vault::AnonPoolEnrollment,
        by: Caller,
    ) -> Result<keygate_solana_policy::VerifiedPoolDelegation, crate::channel_vault::ChannelVaultError>
    {
        let now = channel_clock()?;
        self.inner
            .channels
            .enroll_anon_pool_channel(enrollment, now, &self.inner.audit, by.uid)
    }

    pub fn channel_status(
        &self,
        channel_id: &[u8; 32],
    ) -> Result<crate::channel_vault::ChannelStatus, crate::channel_vault::ChannelVaultError> {
        self.inner.channels.status(channel_id)
    }

    /// Current durable `FsBeltWal` checkpoint (`LedgerCheckpoint { generation, tag }`) for
    /// external anti-rollback pinning (`BrokerOptions::channel_belt_floors`).
    pub fn channel_belt_checkpoint(
        &self,
        channel_id: &[u8; 32],
    ) -> Result<qsag_core::LedgerCheckpoint, crate::channel_vault::ChannelVaultError> {
        self.inner.channels.belt_checkpoint(channel_id)
    }

    /// Current `QSAGBLT1` [`qsag_core::belt_latch::BeltLatchFixedState`] and its wire bytes
    /// (`49 B` idle / `125 B` latched).
    pub fn channel_belt_state(
        &self,
        channel_id: &[u8; 32],
    ) -> Result<
        (qsag_core::belt_latch::BeltLatchFixedState, Vec<u8>),
        crate::channel_vault::ChannelVaultError,
    > {
        self.inner.channels.belt_state(channel_id)
    }

    /// Phase 1 of crash-safe `DRGTAB01` tick release: arms `125 B` latched `QSAGBLT1` in
    /// `FsBeltWal` (with optional external monotone tick floor) and returns the `108 B` `DTIK0001`
    /// PayWord frame plus persisted `retry_salt` / `aead_nonce`. Retrying the identical release
    /// after a mid-crash restart returns the exact same `retry_salt`, `aead_nonce`, and frame.
    pub fn begin_tab_release_latched(
        &self,
        caller: Caller,
        raw_dcbor: &[u8],
        external_tick_floor: Option<u64>,
    ) -> Result<crate::channel_vault::LatchedTabReleaseAttempt, crate::channel_vault::ChannelVaultError>
    {
        let (release, uid) = self.admit_channel_caller(caller, raw_dcbor)?;
        let now = channel_clock()?;
        self.inner.channels.begin_release_latched(
            release,
            now,
            &self.inner.audit,
            uid,
            external_tick_floor,
        )
    }

    /// Phase 2 of crash-safe `DRGTAB01` tick release: clears the in-flight `125 B` `QSAGBLT1`
    /// latch back to `49 B` idle in `FsBeltWal`. Requires authenticated peer `Caller` matching the
    /// tab's `agent_uid`, refuses during broker shutdown, and requires `ledger().last_tick >= tick`.
    pub fn commit_tab_release_latched(
        &self,
        caller: Caller,
        channel_id: &[u8; 32],
        tick: u64,
        msg_digest: &[u8; 32],
    ) -> Result<(Vec<u8>, qsag_core::LedgerCheckpoint), crate::channel_vault::ChannelVaultError> {
        use crate::channel_vault::ChannelVaultError;
        if *self.inner.shutdown.borrow() {
            return Err(ChannelVaultError::ShuttingDown);
        }
        let Some(uid) = caller.uid else {
            return Err(ChannelVaultError::CallerDenied(
                "this transport has no peer credentials".into(),
            ));
        };
        if !self.inner.channels.is_agent(channel_id, uid) {
            return Err(ChannelVaultError::NotYourChannel);
        }
        self.inner
            .channels
            .commit_release_latched(channel_id, tick, msg_digest, uid)
    }

    /// Safely abandon a stuck in-flight `125 B` `QSAGBLT1` belt latch (e.g., if the agent lost
    /// its copy of the released tick) once `ledger().last_tick >= tick`. Permanently burns `tick`
    /// (`next_epoch = tick + 1`, zero equivocation) and clears the latch back to `49 B` idle so
    /// `tick + 1` can proceed.
    pub fn abandon_channel_belt_latch(
        &self,
        caller: Caller,
        channel_id: &[u8; 32],
        tick: u64,
    ) -> Result<(Vec<u8>, qsag_core::LedgerCheckpoint), crate::channel_vault::ChannelVaultError> {
        use crate::channel_vault::ChannelVaultError;
        if *self.inner.shutdown.borrow() {
            return Err(ChannelVaultError::ShuttingDown);
        }
        let Some(uid) = caller.uid else {
            return Err(ChannelVaultError::CallerDenied(
                "this transport has no peer credentials".into(),
            ));
        };
        if !self.inner.channels.is_agent(channel_id, uid) {
            return Err(ChannelVaultError::NotYourChannel);
        }
        self.inner
            .channels
            .abandon_in_flight_latch(channel_id, tick, &self.inner.audit, uid)
    }

    /// Decode a canonical `TAG_RELEASE_TAB_TICK` (`4`) action, check it against
    /// the tab's stateful policy on the broker's clock, make the audit record
    /// and the new ledger durable, and release the `108 B` `DTIK0001` PayWord
    /// tick frame. Only the policy's `agent_uid` may ask.
    pub fn release_tab_tick(
        &self,
        caller: Caller,
        raw_dcbor: &[u8],
    ) -> Result<crate::channel_vault::ReleasedTabTick, crate::channel_vault::ChannelVaultError>
    {
        let (release, uid) = self.admit_channel_caller(caller, raw_dcbor)?;
        let now = channel_clock()?;
        self.inner
            .channels
            .release_tick(release, now, &self.inner.audit, uid)
    }

    /// The part of [`Self::release_tab_tick`] that touches no disk.
    pub(crate) fn admit_channel_caller(
        &self,
        caller: Caller,
        raw_dcbor: &[u8],
    ) -> Result<
        (keygate_solana_policy::TabTickRelease, u32),
        crate::channel_vault::ChannelVaultError,
    > {
        use crate::channel_vault::ChannelVaultError;
        if *self.inner.shutdown.borrow() {
            return Err(ChannelVaultError::ShuttingDown);
        }
        let Some(uid) = caller.uid else {
            return Err(ChannelVaultError::CallerDenied(
                "this transport has no peer credentials".into(),
            ));
        };
        if !self.may_call(Some(uid)) {
            return Err(ChannelVaultError::CallerDenied(
                "this peer runs as the broker's own uid, which can read the master key directly"
                    .into(),
            ));
        }
        let release = keygate_solana_policy::TabTickRelease::from_dcbor_bytes(raw_dcbor)?;
        if !self.inner.channels.is_agent(&release.tab_id, uid) {
            return Err(ChannelVaultError::NotYourChannel);
        }
        Ok((release, uid))
    }

    /// Whether `uid` is the agent of `channel_id`. Touches no disk.
    pub(crate) fn is_channel_agent(&self, channel_id: &[u8; 32], uid: u32) -> bool {
        self.inner.channels.is_agent(channel_id, uid)
    }

    /// May a peer with this uid make calls? In a separated deployment a
    /// peer running as the broker's own uid is refused: it could read the
    /// master key directly, so serving it would only disguise a deployment
    /// with no boundary at all.
    pub fn may_call(&self, uid: Option<u32>) -> bool {
        self.inner.cfg.deployment == Deployment::Development || uid != Some(self.inner.broker_uid)
    }

    /// The wall clock, or a refusal. There is no fallback reading: with no
    /// clock, expiries and daily budgets cannot be evaluated.
    fn now(&self) -> Result<u64, Refusal> {
        unix_time().map_err(|e| Refusal::new(Code::ClockFailed, e.to_string()))
    }

    fn record(&self, id: TicketId, state: TicketState) -> Result<(), Refusal> {
        // An outcome must be recorded even if the clock has just broken;
        // then the ticket is simply kept until a compaction with a working
        // clock, which errs on the side of never re-sending.
        let ttl = if state == TicketState::Live {
            self.inner.cfg.live_ttl_s
        } else {
            self.inner.cfg.retention_s
        };
        let deadline = unix_time().map_or(u64::MAX, |now| now.saturating_add(ttl));
        self.inner
            .journal
            .transition(id, state, deadline)
            .map_err(|e| Refusal::new(Code::JournalFailed, format!("journal write failed: {e}")))
    }

    /// For audit records written after the effect, where there is nothing
    /// left to fail closed. The journal already holds the outcome durably,
    /// so the record trails: the next synced append makes it durable.
    fn audit_lossy(&self, event: &AuditEvent<'_>) {
        if let Err(e) = self.inner.audit.append_trailing(event) {
            eprintln!("keygate: audit append failed after the fact: {e}");
        }
    }

    fn settle(&self, id: TicketId, actual: Option<u64>) {
        if let Some(actual) = actual {
            if let Err(e) = self.inner.journal.settle(id, actual) {
                eprintln!("keygate: ticket {id} keeps its reservation; settling failed: {e}");
            }
        }
    }

    // ----- operator surface -------------------------------------------------

    /// Mint a token for `seat`, optionally bound to a peer uid, whose first
    /// hop is narrowed by `caveats`.
    pub fn mint(
        &self,
        seat: &str,
        allowed_uid: Option<u32>,
        caveats: Vec<Caveat>,
        by: Caller,
    ) -> Result<String, Refusal> {
        if !valid_name(seat) {
            return Err(Refusal::new(
                Code::BadRequest,
                "seat must match [A-Za-z0-9][A-Za-z0-9_.-]{0,63}",
            ));
        }
        let mut nonce = [0u8; 16];
        keygate_core::random_bytes(&mut nonce)
            .map_err(|e| Refusal::new(Code::Internal, e.to_string()))?;
        let binding = SeatBinding {
            seat: seat.to_owned(),
            allowed_uid,
            root_epoch: self.seat_epoch(seat),
            nonce,
        };
        self.inner
            .audit
            .append(&AuditEvent::Admin {
                action: "mint",
                uid: by.uid,
                namespace: None,
                target: seat,
                detail: &format!("{} caveats", caveats.len()),
            })
            .map_err(audit_refusal)?;
        self.issuer()
            .mint(binding, caveats)
            .map(|token| token.encode())
            .map_err(|e| Refusal::new(Code::BadRequest, e.to_string()))
    }

    /// Add a hop narrowed by `caveats` to a token. Keyless; identical to
    /// doing it offline.
    pub fn attenuate(token: &str, caveats: Vec<Caveat>) -> Result<String, Refusal> {
        Token::decode(token)
            .map_err(|e| Refusal::new(Code::BadToken, e.to_string()))?
            .attenuate(caveats)
            .map(|token| token.encode())
            .map_err(|e| Refusal::new(Code::BadRequest, e.to_string()))
    }

    /// Load or rotate a row's secret (audited first; fails closed). The
    /// previous secret stays a retired guard pattern unless `forget_retired`.
    pub fn set(
        &self,
        ns: Namespace,
        row: &str,
        secret: SecretBytes,
        cut_existing: bool,
        forget_retired: bool,
        by: Caller,
    ) -> Result<RowEpoch, Refusal> {
        self.inner.vault.upstream(ns, row)?;
        let detail = match (cut_existing, forget_retired) {
            (true, true) => "cut-existing, forget-retired",
            (true, false) => "cut-existing",
            (false, true) => "rotate, forget-retired",
            (false, false) => "rotate",
        };
        self.inner
            .audit
            .append(&AuditEvent::Admin {
                action: "set",
                uid: by.uid,
                namespace: Some(ns),
                target: row,
                detail,
            })
            .map_err(audit_refusal)?;
        self.inner
            .vault
            .set(ns, row, secret, cut_existing, forget_retired)
    }

    /// Stop using a row's secret and cut its streams. Revocation is the one
    /// effect that happens *before* its audit record: failing to log must
    /// not keep a compromised key alive. The secret is kept sealed as a
    /// retired guard pattern unless `forget`.
    pub fn revoke(
        &self,
        ns: Namespace,
        row: &str,
        forget: bool,
        by: Caller,
    ) -> Result<RowEpoch, Refusal> {
        let epoch = self.inner.vault.revoke(ns, row, forget)?;
        self.inner
            .audit
            .append(&AuditEvent::Admin {
                action: "revoke",
                uid: by.uid,
                namespace: Some(ns),
                target: row,
                detail: if forget { "forget" } else { "" },
            })
            .map_err(|e| {
                Refusal::new(
                    Code::AuditFailed,
                    format!("{ns}/{row} IS revoked, but the audit record failed: {e}"),
                )
            })?;
        Ok(epoch)
    }

    /// Drop a row's retired secrets (audited first; fails closed). Returns
    /// how many were dropped.
    pub fn forget(&self, ns: Namespace, row: &str, by: Caller) -> Result<usize, Refusal> {
        self.inner.vault.upstream(ns, row)?;
        self.inner
            .audit
            .append(&AuditEvent::Admin {
                action: "forget",
                uid: by.uid,
                namespace: Some(ns),
                target: row,
                detail: "",
            })
            .map_err(audit_refusal)?;
        self.inner.vault.forget(ns, row)
    }

    /// Invalidate every token minted for `seat` so far.
    pub fn revoke_seat(&self, seat: &str, by: Caller) -> Result<u64, Refusal> {
        if !valid_name(seat) {
            return Err(Refusal::new(Code::BadRequest, "invalid seat name"));
        }
        let _admin = self
            .inner
            .seat_admin
            .lock()
            .unwrap_or_else(|p| p.into_inner());
        let mut next = (**self.inner.seats.borrow()).clone();
        let epoch = next
            .get(seat)
            .copied()
            .unwrap_or(0)
            .checked_add(1)
            .ok_or_else(|| Refusal::new(Code::Internal, "seat epoch exhausted"))?;
        next.insert(seat.to_owned(), epoch);
        // Cut live calls before disk I/O, just like row revocation.
        self.inner.seats.send_replace(Arc::new(next.clone()));
        let bytes = serde_json::to_vec_pretty(&next)
            .map_err(|e| Refusal::new(Code::Internal, e.to_string()))?;
        let persisted = write_atomic(&self.inner.state_dir.join(SEATS_FILE), &bytes);
        // Only once this floor is durable in the journal may the old
        // tokens' no-resend records be dropped. If it cannot be written
        // they are simply kept; the next start reconciles.
        let journaled = self.inner.journal.revoke_seat(seat, epoch);
        let audited = self.inner.audit.append(&AuditEvent::Admin {
            action: "revoke-seat",
            uid: by.uid,
            namespace: None,
            target: seat,
            detail: "",
        });
        persisted.map_err(|e| {
            Refusal::new(
                Code::Internal,
                format!("seat IS revoked in memory, but persisting its epoch failed: {e}"),
            )
        })?;
        audited.map_err(|e| {
            Refusal::new(
                Code::AuditFailed,
                format!("seat IS revoked, but the audit record failed: {e}"),
            )
        })?;
        journaled.map_err(|e| {
            Refusal::new(
                Code::JournalFailed,
                format!("seat IS revoked, but journaling its floor failed: {e}"),
            )
        })?;
        Ok(epoch)
    }

    pub fn rows(&self) -> Vec<RowInfo> {
        self.inner.vault.rows()
    }

    pub fn status(&self) -> StatusInfo {
        StatusInfo {
            version: env!("CARGO_PKG_VERSION").to_owned(),
            uptime_s: self.inner.started.elapsed().as_secs(),
            provider_rows: self.inner.vault.provider_rows(),
            service_rows: self.inner.vault.service_rows(),
            guarded_secrets: self.inner.vault.guarded_secrets(),
            guard_pattern_bytes: self.inner.vault.guard_pattern_bytes(),
            deployment: deployment_name(self.inner.cfg.deployment).to_owned(),
            in_flight: *self.inner.flights.borrow(),
            journal: self.inner.journal.stats(),
            http_listen: self.inner.cfg.http_listen.map(|a| a.to_string()),
            receipt_descriptor: hex::encode(self.inner.receipt_descriptor.to_bytes()),
        }
    }

    /// The broker's Ed448 `NodeDescriptor`: the key and `OperatorId` every
    /// receipt in `audit.log` is signed by (`audit::verify_receipts`).
    pub fn receipt_descriptor(&self) -> dregg_id::node::NodeDescriptor {
        self.inner.receipt_descriptor
    }

    /// Look at a ticket (tests and diagnostics).
    pub fn ticket(&self, id: TicketId) -> Option<Ticket> {
        self.inner.journal.get(id)
    }

    /// Micro-USD charged so far against a ledger key (see `journal::*_key`).
    pub fn spent(&self, ledger_key: &str) -> u64 {
        self.inner.journal.spent(ledger_key)
    }

    /// Calls currently between a claimed ticket and its recorded outcome.
    pub fn in_flight(&self) -> usize {
        *self.inner.flights.borrow()
    }

    /// Stop taking calls, cut every stream and in-flight exchange, and wait
    /// up to `grace` for their outcomes to reach the journal. Returns how
    /// many flights were still unrecorded at the deadline; those stay
    /// `InFlight` on disk and come back `Uncertain` at the next start.
    pub async fn shutdown(&self, grace: Duration) -> usize {
        self.inner.shutdown.send_replace(true);
        let mut flights = self.inner.flights.subscribe();
        let _ = tokio::time::timeout(grace, flights.wait_for(|open| *open == 0)).await;
        self.in_flight()
    }

    pub(crate) fn downgrade(&self) -> WeakBroker {
        WeakBroker {
            inner: Arc::downgrade(&self.inner),
        }
    }

    pub(crate) fn subscribe_shutdown(&self) -> watch::Receiver<bool> {
        self.inner.shutdown.subscribe()
    }

    // ----- admission --------------------------------------------------------

    /// Decide whether a call should be handled as a stream: a provider call
    /// whose JSON body says `"stream": true`, or a service call whose path
    /// lies under the row's `stream_paths`. Used by the HTTP gateway, where
    /// the caller cannot say which operation it means.
    pub fn classify(
        &self,
        ns: Namespace,
        row: &str,
        path: &str,
        body: &[u8],
    ) -> Result<CallKind, Refusal> {
        match ns {
            Namespace::Provider => {
                self.inner.vault.provider(row)?;
                Ok(Broker::provider_kind(body))
            }
            Namespace::Service => {
                let service = self.inner.vault.service(row)?;
                let path = PlainPath::parse(path)
                    .map_err(|e| Refusal::new(Code::PathRefused, e.to_string()))?;
                Ok(if path.under_any(&service.stream_paths) {
                    CallKind::Stream
                } else {
                    CallKind::Buffered
                })
            }
        }
    }

    /// Which operation a provider body asks for.
    pub fn provider_kind(body: &[u8]) -> CallKind {
        if stream_requested(body) {
            CallKind::Stream
        } else {
            CallKind::Buffered
        }
    }

    /// Everything about a token that does not depend on the request: its
    /// chain and key (`Opened::verify`), expiry at `now`, seat epoch, uid
    /// binding, and whether this peer may call.
    fn verify_token(&self, token: &str, caller: Caller, now: u64) -> Result<Opened<'_>, Refusal> {
        if *self.inner.shutdown.borrow() {
            return Err(Refusal::new(
                Code::ShuttingDown,
                "the broker is shutting down and takes no new calls",
            ));
        }
        if !self.may_call(caller.uid) {
            return Err(Refusal::new(
                Code::Denied,
                "this peer runs as the broker's own uid, which can read the master key directly. \
                 A separated deployment does not serve it as a caller; run callers under another \
                 uid, or declare the deployment \"development\"",
            ));
        }
        let token =
            Token::decode(token).map_err(|e| Refusal::new(Code::BadToken, e.to_string()))?;
        let verified = self
            .issuer()
            .open(&token)
            .map_err(|e| Refusal::new(Code::BadToken, e.to_string()))?;
        verified
            .verify(now)
            .map_err(|failure| token_refusal(Refused::Token(failure)))?;
        let seat = &verified.seat().seat;
        if verified.seat().root_epoch < self.seat_epoch(seat) {
            return Err(Refusal::new(
                Code::Denied,
                format!("seat {seat:?} was revoked after this token was minted"),
            ));
        }
        if let Some(bound) = verified.seat().allowed_uid {
            match caller.uid {
                Some(uid) if uid == bound => {}
                Some(uid) => {
                    return Err(Refusal::new(
                        Code::Denied,
                        format!("token is bound to uid {bound}; peer is uid {uid}"),
                    ))
                }
                None => {
                    return Err(Refusal::new(
                        Code::Denied,
                        "token is uid-bound and this transport has no peer credentials",
                    ))
                }
            }
        }
        Ok(verified)
    }

    /// Step 0, for transports: check the token and the route before any
    /// request body is read. Returns the largest body this caller may send
    /// to this row. Touches neither disk nor network.
    pub fn preauthorize(
        &self,
        ns: Namespace,
        row: &str,
        token: &str,
        caller: Caller,
    ) -> Result<usize, Refusal> {
        self.preauthorize_for_transport(ns, row, token, caller)
            .map(|(max_body, _)| max_body)
    }

    pub(crate) fn preauthorize_for_transport(
        &self,
        ns: Namespace,
        row: &str,
        token: &str,
        caller: Caller,
    ) -> Result<(usize, bool), Refusal> {
        let now = self.now()?;
        let verified = self.verify_token(token, caller, now)?;
        let upstream = self.inner.vault.upstream(ns, row)?;
        verified
            .admits_route(ns, row)
            .map_err(|why| Refusal::new(Code::Denied, why))?;
        let max_body = upstream
            .max_request_bytes
            .min(verified.max_request_bytes().unwrap_or(usize::MAX));
        let has_guardrail = !verified.guardrail_policies().is_empty();
        Ok((max_body, has_guardrail))
    }

    /// Largest request body any row accepts.
    pub fn max_request_bytes(&self) -> usize {
        self.inner.vault.max_request_bytes()
    }

    fn prepare(
        &self,
        ns: Namespace,
        caller: Caller,
        call: Call,
        invocation: Invocation,
        mode: HeaderMode,
    ) -> Result<Prepared, Refusal> {
        let kind = match invocation {
            Invocation::Forward(kind) => kind,
            Invocation::Reconcile => CallKind::Buffered,
        };
        // Capture both clocks up front so journal or audit contention never
        // grants extra lifetime to a short-lived capability.
        let admitted_at = tokio::time::Instant::now();
        let admitted_wall = keygate_core::clock_from(std::time::SystemTime::now())
            .map_err(|e| Refusal::new(Code::ClockFailed, e.to_string()))?;
        let vault = &self.inner.vault;
        let now = admitted_wall.as_secs();
        let verified = self.verify_token(&call.token, caller, now)?;
        let seat = verified.seat().seat.clone();

        let path = PlainPath::parse(&call.path)
            .map_err(|e| Refusal::new(Code::PathRefused, e.to_string()))?;
        let query = call.query.as_deref().filter(|q| !q.is_empty());
        if let Some(query) = query {
            check_query(query).map_err(|e| Refusal::new(Code::PathRefused, e.to_string()))?;
        }
        let method: reqwest::Method = match call.method.as_str() {
            "GET" | "HEAD" | "POST" | "PUT" | "PATCH" | "DELETE" => {
                call.method.parse().expect("standard method")
            }
            other => {
                return Err(Refusal::new(
                    Code::MethodRefused,
                    format!("method {other:?} is not supported (methods are uppercase)"),
                ))
            }
        };

        let (upstream, mut admission) = match ns {
            Namespace::Provider => {
                let row = vault.provider(&call.row)?;
                if call.body.len() > row.upstream.max_request_bytes {
                    return Err(too_large(
                        ns,
                        &call.row,
                        call.body.len(),
                        row.upstream.max_request_bytes,
                    ));
                }
                let admission = admit_provider(row, &seat, &method, &path, &call.body, kind, now)?;
                if !verified.spend_scopes().is_empty()
                    && admission.model.is_some()
                    && row.prices.is_zero()
                {
                    return Err(Refusal::new(
                        Code::Denied,
                        format!(
                            "this token carries MaxSpendMicroUsd, but provider/{} has no token \
                             prices, so its calls cost nothing here and the cap could not bind",
                            call.row
                        ),
                    ));
                }
                (&row.upstream, admission)
            }
            Namespace::Service => {
                let row = vault.service(&call.row)?;
                if !row.methods.iter().any(|m| m == method.as_str()) {
                    return Err(Refusal::new(
                        Code::MethodRefused,
                        format!("{ns}/{} does not allow {method}", call.row),
                    ));
                }
                let (paths, what) = match kind {
                    CallKind::Buffered => (&row.buffered_paths, "buffered_paths"),
                    CallKind::Stream => (&row.stream_paths, "stream_paths"),
                };
                if !path.under_any(paths) {
                    return Err(Refusal::new(
                        Code::PathRefused,
                        format!("{path} is not under {ns}/{}'s {what}", call.row),
                    ));
                }
                if call.body.len() > row.upstream.max_request_bytes {
                    return Err(too_large(
                        ns,
                        &call.row,
                        call.body.len(),
                        row.upstream.max_request_bytes,
                    ));
                }
                (&row.upstream, ProviderAdmission::default())
            }
        };

        let target = self
            .config()
            .git_land_targets
            .get(&call.row)
            .filter(|_| ns == Namespace::Service && call.path == "/git/land");
        let pod_seat = self
            .config()
            .pod_seats
            .get(&call.row)
            .filter(|_| ns == Namespace::Service);
        if let Some(principal) = pod_seat {
            if principal != &seat
                || !matches!(path.as_str(), "/pod/claim" | "/pod/done")
                || method != reqwest::Method::POST
                || kind != CallKind::Buffered
                || query.is_some()
            {
                return Err(Refusal::new(Code::Denied, "outside pod service grant"));
            }
            admission.reserve_micro_usd = self.config().pod_micro_usd;
        }
        let mut land = None;
        if let Some(repo) = target {
            if !repo.is_absolute()
                || method != reqwest::Method::POST
                || kind != CallKind::Buffered
                || query.is_some()
                || !call.headers.is_empty()
                || call.last_event_id.is_some()
            {
                return Err(Refusal::new(Code::BadRequest, "invalid Git land request"));
            }
            let body: keygate_core::git_land::GitLand = serde_json::from_slice(&call.body)
                .map_err(|_| Refusal::new(Code::BadRequest, "invalid Git land CAS body"))?;
            if !body.valid() || body.repo != call.row {
                return Err(Refusal::new(Code::BadRequest, "invalid Git land target"));
            }
            admission.reserve_micro_usd = self.config().git_land_micro_usd;
            land = Some(body);
        }
        // The release decision: the broker discharges each caveat body the
        // request satisfies, and the Authmesh verifier decides whether the
        // token then acts for the broker's root on this row and method.
        let guardrail = |policy: &GuardrailPolicy| -> Result<(), String> {
            let verifier = self.inner.guardrail_verifier.as_ref().ok_or(
                "token requires guardrail verification, but no guardrail verifier is configured",
            )?;
            let receipt = call
                .guardrail_receipt
                .as_deref()
                .ok_or("token requires a guardrail receipt (x-keygate-guardrail-receipt)")?;
            verifier.verify(policy, &call.body, receipt)
        };
        verified
            .release(
                &Facts {
                    namespace: ns,
                    row: &call.row,
                    method: method.as_str(),
                    path: &path,
                    model: admission.model.as_deref(),
                    body: &call.body,
                    git_land: land.as_ref(),
                    guardrail_receipt: call.guardrail_receipt.as_deref(),
                    invocation,
                },
                now,
                &guardrail,
            )
            .map_err(token_refusal)?;

        let headers = forwarded_headers(upstream, &call, mode)?;
        token_stays_home(&call, query, &headers)?;

        let mut url = format!("{}{}", upstream.origin, path);
        if let Some(query) = query {
            url.push('?');
            url.push_str(query);
        }
        let url = reqwest::Url::parse(&url)
            .map_err(|e| Refusal::new(Code::PathRefused, format!("url: {e}")))?;
        // The URL library must agree byte-for-byte with what was admitted.
        if url.path() != path.as_str() || url.query() != query {
            return Err(Refusal::new(
                Code::PathRefused,
                "path or query does not survive URL parsing unchanged",
            ));
        }

        let mut charges = admission.charges;
        if admission.reserve_micro_usd > 0 {
            charges.extend(verified.spend_scopes().iter().map(|scope| Charge {
                key: journal::scope_key(&scope.id),
                cap_micro_usd: Some(scope.cap_micro_usd),
            }));
        }

        let expires_at = verified
            .expires_at_unix_s()
            .map(|expiry| {
                let remaining = Duration::from_secs(expiry).saturating_sub(admitted_wall);
                admitted_at.checked_add(remaining).ok_or_else(|| {
                    Refusal::new(
                        Code::Denied,
                        "token expiry cannot be represented by the monotonic clock",
                    )
                })
            })
            .transpose()?;
        let (owner, scopes) = verified.ticket_identity(invocation);
        let mut digest = request_digest(
            ns,
            kind,
            &call,
            method.as_str(),
            query,
            &headers,
            (&owner, scopes),
        );
        if let Some(principal) = pod_seat {
            let binding = serde_json::to_vec(&(
                digest,
                &upstream.origin,
                principal,
                admission.reserve_micro_usd,
            ))
            .map_err(|e| Refusal::new(Code::Internal, e.to_string()))?;
            digest = blake3::derive_key("keygate pod endpoint v1", &binding);
        }
        if let Some(repo) = target {
            let binding =
                serde_json::to_vec(&(digest, &upstream.origin, repo, admission.reserve_micro_usd))
                    .map_err(|e| Refusal::new(Code::Internal, e.to_string()))?;
            digest = blake3::derive_key("keygate Git CAS endpoint v1", &binding);
        }
        Ok(Prepared {
            ns,
            row: call.row,
            kind,
            seat,
            root_epoch: verified.seat().root_epoch,
            uid: caller.uid,
            digest,
            method,
            path: call.path,
            url,
            headers,
            body: Bytes::from(call.body),
            reserve_micro_usd: admission.reserve_micro_usd,
            charges,
            prices: admission.prices,
            expires_at_unix_s: verified.expires_at_unix_s(),
            admitted_unix_s: now,
            expires_at,
        })
    }

    /// Probe the operator's authoritative local Git ref. No service call is sent.
    pub fn reconcile_git_push(
        &self,
        caller: Caller,
        call: Call,
        id: TicketId,
    ) -> Result<TicketState, Refusal> {
        use crate::git_target::{GitRefProbe, TargetStateProbe};
        let p = self.prepare(
            Namespace::Service,
            caller,
            call,
            Invocation::Reconcile,
            HeaderMode::Strict,
        )?;
        let path = self
            .config()
            .git_land_targets
            .get(&p.row)
            .filter(|_| p.path == "/git/land")
            .ok_or_else(|| {
                Refusal::new(Code::Denied, "no authoritative Git target for this call")
            })?;
        let ticket = self
            .ticket(id)
            .filter(|t| t.digest == p.digest && t.seat == p.seat)
            .ok_or_else(|| {
                Refusal::new(
                    Code::Denied,
                    "ticket does not bind this capability and Git CAS",
                )
            })?;
        if ticket.state != TicketState::Uncertain {
            return Ok(ticket.state);
        }
        let land = serde_json::from_slice(&p.body)
            .map_err(|_| Refusal::new(Code::BadRequest, "invalid Git land body"))?;
        let committed = self
            .inner
            .ref_readers
            .lock()
            .expect("ref readers")
            .committed(path, &land)
            .unwrap_or(false);
        let outcome = if committed {
            TicketState::Committed
        } else {
            GitRefProbe(path)
                .observe(&land)
                .map_err(|e| Refusal::new(Code::Uncertain, e.to_string()))?
        };
        if outcome == TicketState::Uncertain {
            return Ok(outcome);
        }
        self.inner
            .journal
            .reconcile(&ticket, outcome)
            .map_err(|e| Refusal::new(Code::JournalFailed, e.to_string()))
    }

    /// Open or find the ticket. With `in_flight`, a new ticket is committed
    /// already claimed (`Journal::authorize_in_flight`).
    fn open_ticket(&self, p: &Prepared, in_flight: bool) -> Result<(Ticket, bool), Refusal> {
        let new = NewTicket {
            seat: p.seat.clone(),
            digest: p.digest,
            namespace: p.ns,
            row: p.row.clone(),
            kind: p.kind,
            charges: p.charges.clone(),
            reserve_micro_usd: p.reserve_micro_usd,
            now_unix_s: p.admitted_unix_s,
            live_ttl_s: self.inner.cfg.live_ttl_s,
            owner_expires_unix_s: p.expires_at_unix_s,
            root_epoch: p.root_epoch,
        };
        let opened = if in_flight {
            self.inner.journal.authorize_in_flight(new)
        } else {
            self.inner.journal.authorize(new)
        };
        opened.map_err(|e| match e {
            JournalError::Budget { .. } => Refusal::new(Code::BudgetExceeded, e.to_string()),
            JournalError::UncertainFull { .. } | JournalError::SeatUncertainFull { .. } => {
                Refusal::new(Code::NoResendLedgerFull, e.to_string())
            }
            other => Refusal::new(Code::JournalFailed, other.to_string()),
        })
    }

    /// Check a call and reserve its ticket without sending anything.
    pub fn authorize(
        &self,
        ns: Namespace,
        caller: Caller,
        call: Call,
        kind: CallKind,
    ) -> Result<Authorized, Refusal> {
        let p = self.prepare(
            ns,
            caller,
            call,
            Invocation::Forward(kind),
            HeaderMode::Strict,
        )?;
        let (ticket, existing) = self.open_ticket(&p, false)?;
        Ok(Authorized {
            ticket: ticket.id,
            state: ticket.state.name(),
            existing,
            reserved_micro_usd: ticket.reserved_micro_usd,
        })
    }

    /// Steps 3 and 4: claim the ticket and audit `Begin`. No network yet.
    fn begin(&self, p: &Prepared, id: TicketId, armed: Armed) -> Result<Flight, Refusal> {
        self.claim(id)?;
        self.launch(p, id, armed)
    }

    fn arm(&self, p: &Prepared) -> Result<Armed, Refusal> {
        p.check_expiry()?;
        let upstream = self.inner.vault.upstream(p.ns, &p.row)?;
        let Some((secret, automaton)) = self.inner.vault.snapshot(upstream) else {
            let epoch = upstream.epoch();
            return Err(if epoch.revoked_floor > epoch.generation {
                Refusal::new(
                    Code::Revoked,
                    format!("{}/{} is revoked; `keygate set` a new secret", p.ns, p.row),
                )
            } else {
                Refusal::new(
                    Code::NoSecret,
                    format!(
                        "{}/{} has no secret; load one with `keygate set`",
                        p.ns, p.row
                    ),
                )
            });
        };
        Ok(Armed {
            secret,
            automaton,
            epoch: upstream.watch(),
        })
    }

    fn claim(&self, id: TicketId) -> Result<(), Refusal> {
        match self.inner.journal.begin(id) {
            Ok(Begin::Started) => {}
            Ok(Begin::NotLive(ticket)) => return Err(not_live(&ticket)),
            Ok(Begin::Missing) => {
                return Err(Refusal::new(
                    Code::Internal,
                    "ticket vanished before it could be claimed",
                ))
            }
            Err(e) => {
                return Err(Refusal::new(
                    Code::JournalFailed,
                    format!("journal write failed: {e}"),
                ))
            }
        }
        Ok(())
    }

    /// Count the claimed ticket in flight and audit `Begin`.
    fn launch(&self, p: &Prepared, id: TicketId, armed: Armed) -> Result<Flight, Refusal> {
        let Armed {
            secret,
            automaton,
            epoch,
        } = armed;
        self.inner
            .flights
            .send_modify(|open| *open = open.saturating_add(1));
        let mut guard = FlightGuard {
            broker: self.clone(),
            id,
            armed: true,
            counted: Some(InFlight(self.clone())),
        };

        let audited = self.inner.audit.append(&AuditEvent::Begin {
            ticket: id,
            seat: &p.seat,
            uid: p.uid,
            namespace: p.ns,
            row: &p.row,
            method: p.method.as_str(),
            path: &p.path,
            stream: p.kind == CallKind::Stream,
            generation: secret.generation,
            request_digest: blake3::Hash::from(p.digest).to_hex().to_string(),
            request_bytes: p.body.len(),
        });
        if let Err(e) = audited {
            // Nothing has been sent, so the ticket goes back to `Live`.
            guard.armed = false;
            self.record(id, TicketState::Live)?;
            return Err(audit_refusal(e));
        }
        // Admission, the journal commit and the Begin sync may all block.
        // Recheck before handing the flight to the network sender.
        if let Err(expired) = p.check_expiry() {
            guard.armed = false;
            self.record(id, TicketState::Live)?;
            self.audit_lossy(&AuditEvent::Failed {
                ticket: id,
                reason: "expired before send",
                error_class: None,
            });
            return Err(expired);
        }
        // Only streams are cut at expiry; a buffered call already in flight
        // is bounded by `buffered_timeout_ms`.
        let expires = p.expires_at.filter(|_| p.kind == CallKind::Stream);
        let watch = CutWatch {
            epoch,
            generation: secret.generation,
            seats: self.inner.seats.subscribe(),
            seat: p.seat.clone(),
            root_epoch: p.root_epoch,
            shutdown: self.inner.shutdown.subscribe(),
            expires,
        };
        Ok(Flight {
            guard,
            secret,
            watch,
            automaton,
        })
    }

    async fn send(
        &self,
        p: &Prepared,
        secret: &ActiveSecret,
        upstream: &Upstream,
    ) -> Result<reqwest::Response, ExchangeError> {
        let mut headers = p.headers.clone();
        let mut value = Vec::with_capacity(upstream.auth_prefix.len() + secret.expose().len());
        value.extend_from_slice(upstream.auth_prefix.as_bytes());
        value.extend_from_slice(secret.expose());
        let auth = HeaderValue::from_bytes(&value);
        value.zeroize();
        let mut auth = auth.map_err(|_| {
            ExchangeError::Connect("secret is not a valid header value".to_owned(), None)
        })?;
        auth.set_sensitive(true);
        headers.insert(upstream.auth_header.clone(), auth);
        // EchoGuard scans plaintext; a compressed echo would slip past it.
        headers.insert(ACCEPT_ENCODING, HeaderValue::from_static("identity"));

        let mut request = self
            .inner
            .http
            .request(p.method.clone(), p.url.clone())
            .headers(headers);
        if !p.body.is_empty() {
            request = request.body(p.body.clone());
        }
        if p.kind == CallKind::Buffered {
            request = request.timeout(Duration::from_millis(self.inner.cfg.buffered_timeout_ms));
        }
        request.send().await.map_err(|e| {
            let class = classify(&e);
            if e.is_connect() {
                ExchangeError::Connect(e.without_url().to_string(), Some(class))
            } else {
                ExchangeError::Upstream(e.without_url().to_string(), class)
            }
        })
    }

    async fn prepare_flight(
        &self,
        ns: Namespace,
        caller: Caller,
        call: Call,
        kind: CallKind,
        mode: HeaderMode,
    ) -> Result<(Prepared, Ticket, Option<Flight>), Refusal> {
        self.disk(move |broker| {
            let p = broker.prepare(ns, caller, call, Invocation::Forward(kind), mode)?;
            // Check what could refuse the send first, so a new ticket can be
            // opened and claimed in one durable commit.
            let armed = broker.arm(&p);
            let (ticket, existing) = broker.open_ticket(&p, armed.is_ok())?;
            let flight = match (&ticket.state, existing) {
                (TicketState::InFlight, false) => Some(broker.launch(&p, ticket.id, armed?)?),
                (TicketState::Live | TicketState::SafeToRetry, _) => {
                    Some(broker.begin(&p, ticket.id, armed?)?)
                }
                _ => None,
            };
            Ok((p, ticket, flight))
        })
        .await
    }

    // ----- buffered ---------------------------------------------------------

    /// Send a buffered call, or replay its retained reply on exact retry.
    pub async fn forward(
        &self,
        ns: Namespace,
        caller: Caller,
        call: Call,
        mode: HeaderMode,
    ) -> Result<BufferedReply, Refusal> {
        let (p, ticket, flight) = self
            .prepare_flight(ns, caller, call, CallKind::Buffered, mode)
            .await?;
        match ticket.state {
            _ if flight.is_some() => {}
            TicketState::Replayable(retained) => {
                return Ok(BufferedReply {
                    ticket: ticket.id,
                    status: retained.status,
                    headers: retained.headers,
                    body: retained.body,
                    replayed: true,
                })
            }
            _ => return Err(not_live(&ticket)),
        }

        let mut flight = flight.expect("Live ticket was claimed");
        let upstream = self.inner.vault.upstream(p.ns, &p.row)?;
        let outcome = tokio::select! {
            biased;
            cut = flight.watch.cut() => Err(ExchangeError::Cut(cut)),
            outcome = self.buffered_exchange(&p, &flight.secret, upstream, &flight.automaton) => outcome,
        };

        let id = ticket.id;
        match outcome {
            Ok(retained) => {
                let reply = BufferedReply {
                    ticket: id,
                    status: retained.status,
                    headers: retained.headers.clone(),
                    body: retained.body.clone(),
                    replayed: false,
                };
                flight
                    .guard
                    .finish(TicketState::Replayable(retained))
                    .await?;
                let actual = p
                    .prices
                    .and_then(|prices| metered_cost(&reply.body, prices));
                let status = reply.status;
                let bytes = reply.body.len() as u64;
                self.disk(move |broker| {
                    broker.settle(id, actual);
                    broker.audit_lossy(&AuditEvent::End {
                        ticket: id,
                        status,
                        bytes,
                        withheld: false,
                    });
                })
                .await;
                Ok(reply)
            }
            Err(ExchangeError::Connect(why, error_class)) => {
                flight.guard.finish(TicketState::Live).await?;
                self.disk(move |b| {
                    b.audit_lossy(&AuditEvent::Failed {
                        ticket: id,
                        reason: "connect failed; nothing sent",
                        error_class,
                    })
                })
                .await;
                Err(Refusal::new(
                    Code::UpstreamFailed,
                    format!(
                        "could not connect to upstream (nothing was sent; retry is safe): {why}"
                    ),
                ))
            }
            Err(ExchangeError::Withheld { status }) => {
                flight
                    .guard
                    .finish(TicketState::Withheld { status })
                    .await?;
                self.disk(move |b| {
                    b.audit_lossy(&AuditEvent::End {
                        ticket: id,
                        status,
                        bytes: 0,
                        withheld: true,
                    })
                })
                .await;
                Err(withheld_refusal())
            }
            Err(failure) => {
                let (code, reason, error_class) = match failure {
                    ExchangeError::Cut(cut) => (cut.code(), cut.reason().to_owned(), None),
                    ExchangeError::TooLarge => (
                        Code::TooLarge,
                        format!(
                            "upstream reply exceeds {} bytes",
                            self.inner.cfg.max_response_bytes
                        ),
                        None,
                    ),
                    ExchangeError::Upstream(why, class) => (Code::UpstreamFailed, why, Some(class)),
                    ExchangeError::Connect(..) | ExchangeError::Withheld { .. } => {
                        unreachable!("handled above")
                    }
                };
                flight.guard.finish(TicketState::Uncertain).await?;
                let audit_reason = reason.clone();
                self.disk(move |b| {
                    b.audit_lossy(&AuditEvent::Failed {
                        ticket: id,
                        reason: &audit_reason,
                        error_class,
                    })
                })
                .await;
                Err(Refusal::new(
                    code,
                    format!(
                        "{reason} (the request may have reached the upstream; ticket is uncertain)"
                    ),
                ))
            }
        }
    }

    async fn buffered_exchange(
        &self,
        p: &Prepared,
        secret: &ActiveSecret,
        upstream: &Upstream,
        automaton: &EchoAutomaton,
    ) -> Result<Retained, ExchangeError> {
        let mut response = self.send(p, secret, upstream).await?;
        let status = response.status().as_u16();
        if !head_is_clean(automaton, &response) {
            return Err(ExchangeError::Withheld { status });
        }
        let headers = caller_visible_headers(response.headers());
        let mut body = Vec::new();
        while let Some(chunk) = response.chunk().await.map_err(|e| {
            let class = classify(&e);
            ExchangeError::Upstream(e.without_url().to_string(), class)
        })? {
            if body.len() + chunk.len() > self.inner.cfg.max_response_bytes {
                body.zeroize();
                return Err(ExchangeError::TooLarge);
            }
            body.extend_from_slice(&chunk);
        }
        if automaton.contains(&body) {
            body.zeroize();
            return Err(ExchangeError::Withheld { status });
        }
        Ok(Retained {
            status,
            headers,
            body,
        })
    }

    // ----- streaming --------------------------------------------------------

    /// Open a stream, or report how this exact stream request already ended.
    pub async fn stream(
        &self,
        ns: Namespace,
        caller: Caller,
        call: Call,
        mode: HeaderMode,
    ) -> Result<StreamOutcome, Refusal> {
        let (p, ticket, flight) = self
            .prepare_flight(ns, caller, call, CallKind::Stream, mode)
            .await?;
        let id = ticket.id;
        match ticket.state {
            _ if flight.is_some() => {}
            TicketState::Closed(summary) => {
                return Ok(StreamOutcome::Spent {
                    ticket: id,
                    summary,
                })
            }
            _ => return Err(not_live(&ticket)),
        }

        let mut flight = flight.expect("Live ticket was claimed");
        let upstream = self.inner.vault.upstream(p.ns, &p.row)?;
        let sent = tokio::select! {
            biased;
            cut = flight.watch.cut() => Err(ExchangeError::Cut(cut)),
            sent = self.send(&p, &flight.secret, upstream) => sent,
        };
        let response = match sent {
            Ok(response) => response,
            Err(ExchangeError::Connect(why, error_class)) => {
                flight.guard.finish(TicketState::Live).await?;
                self.disk(move |b| {
                    b.audit_lossy(&AuditEvent::Failed {
                        ticket: id,
                        reason: "connect failed; nothing sent",
                        error_class,
                    })
                })
                .await;
                return Err(Refusal::new(
                    Code::UpstreamFailed,
                    format!(
                        "could not connect to upstream (nothing was sent; retry is safe): {why}"
                    ),
                ));
            }
            Err(ExchangeError::Cut(cut)) => {
                let summary = cut_summary(0, cut.closed_by());
                return Err(self
                    .close_refused(flight, summary, cut.code(), cut.reason())
                    .await);
            }
            Err(ExchangeError::Upstream(why, class)) => {
                flight.guard.finish(TicketState::Uncertain).await?;
                let error_class = Some(class);
                let audit_reason = why.clone();
                self.disk(move |b| {
                    b.audit_lossy(&AuditEvent::Failed {
                        ticket: id,
                        reason: &audit_reason,
                        error_class,
                    })
                })
                .await;
                return Err(Refusal::new(
                    Code::UpstreamFailed,
                    format!(
                        "{why} (the request may have reached the upstream; ticket is uncertain)"
                    ),
                ));
            }
            Err(ExchangeError::TooLarge | ExchangeError::Withheld { .. }) => {
                unreachable!("send does not read the reply")
            }
        };

        let status = response.status().as_u16();
        if !head_is_clean(&flight.automaton, &response) {
            drop(response);
            let summary = cut_summary(status, ClosedBy::Withheld);
            return Err(self
                .close_refused(
                    flight,
                    summary,
                    Code::Withheld,
                    "the upstream reply head contained a guarded secret; stream withheld",
                )
                .await);
        }
        let headers = caller_visible_headers(response.headers());

        let (items_tx, items) = mpsc::channel(STREAM_CHANNEL_DEPTH);
        tokio::spawn(
            self.clone()
                .relay(flight, response, p.prices, status, items_tx),
        );
        Ok(StreamOutcome::Live(LiveStream {
            ticket: id,
            status,
            headers,
            items,
        }))
    }

    /// Close a stream ticket that never produced a head, and refuse.
    async fn close_refused(
        &self,
        flight: Flight,
        summary: StreamSummary,
        code: Code,
        message: &str,
    ) -> Refusal {
        let id = flight.guard.id;
        if let Err(refusal) = flight
            .guard
            .finish(TicketState::Closed(summary.clone()))
            .await
        {
            return refusal;
        }
        let audit_summary = summary.clone();
        self.disk(move |b| {
            b.audit_lossy(&AuditEvent::StreamEnd {
                ticket: id,
                summary: &audit_summary,
            })
        })
        .await;
        Refusal {
            code,
            message: message.to_owned(),
            summary: Some(summary),
        }
    }

    /// The stream relay. One task per open stream; it parks in `select!`
    /// and performs no I/O other than the two sockets. It wakes for a cut
    /// (row or seat revocation, token expiry, shutdown), for the caller
    /// going away, and for the next upstream chunk.
    async fn relay(
        self,
        mut flight: Flight,
        mut response: reqwest::Response,
        prices: Option<Prices>,
        status: u16,
        items: mpsc::Sender<StreamItem>,
    ) {
        let id = flight.guard.id;
        let mut guard = EchoGuard::new(flight.automaton.clone());
        let mut usage = prices.map(|_| UsageSniffer::default());
        let mut delivered = 0u64;
        let mut safe = Vec::new();
        let mut error_class = None;

        let closed_by = loop {
            tokio::select! {
                biased;
                cut = flight.watch.cut() => break cut.closed_by(),
                _ = items.closed() => break ClosedBy::CallerDisconnect,
                chunk = response.chunk() => {
                    let last = match chunk {
                        Ok(Some(chunk)) => {
                            if let Some(usage) = &mut usage { usage.push(&chunk); }
                            if guard.push(&chunk, &mut safe).is_err() {
                                break ClosedBy::Withheld;
                            }
                            false
                        }
                        Ok(None) => {
                            if guard.finish(&mut safe).is_err() {
                                break ClosedBy::Withheld;
                            }
                            true
                        }
                        Err(e) => {
                            error_class = Some(classify(&e));
                            break ClosedBy::UpstreamError;
                        }
                    };
                    if !safe.is_empty() {
                        let len = safe.len() as u64;
                        let data = Bytes::from(std::mem::take(&mut safe));
                        let sent = tokio::select! {
                            biased;
                            cut = flight.watch.cut() => Err(cut.closed_by()),
                            sent = items.send(StreamItem::Chunk(data)) => sent.map_err(|_| ClosedBy::CallerDisconnect),
                        };
                        match sent {
                            Ok(()) => delivered += len,
                            Err(by) => break by,
                        }
                    }
                    if last {
                        break ClosedBy::UpstreamEof;
                    }
                }
            }
        };
        // Dropping the response aborts the upstream request.
        drop(response);
        drop(guard);
        safe.zeroize();

        let summary = StreamSummary {
            status,
            bytes: delivered,
            complete: closed_by == ClosedBy::UpstreamEof,
            withheld: closed_by == ClosedBy::Withheld,
            revoked: closed_by == ClosedBy::Revoked,
            closed_by,
            error_class,
        };
        if let Err(e) = flight
            .guard
            .finish(TicketState::Closed(summary.clone()))
            .await
        {
            eprintln!("keygate: stream ticket {id} closed but not journaled: {e}");
        }
        let actual = if summary.complete {
            usage.and_then(|u| u.cost(prices.expect("sniffer requires prices")))
        } else {
            None
        };
        let audit_summary = summary.clone();
        self.disk(move |b| {
            b.settle(id, actual);
            b.audit_lossy(&AuditEvent::StreamEnd {
                ticket: id,
                summary: &audit_summary,
            });
        })
        .await;
        let _ = items.send(StreamItem::End(summary)).await;
    }
}

impl Cut {
    fn closed_by(self) -> ClosedBy {
        match self {
            Cut::Revoked => ClosedBy::Revoked,
            Cut::Expired => ClosedBy::Expired,
            Cut::Shutdown => ClosedBy::Shutdown,
        }
    }

    fn code(self) -> Code {
        match self {
            Cut::Revoked => Code::Revoked,
            Cut::Expired => Code::Denied,
            Cut::Shutdown => Code::ShuttingDown,
        }
    }

    fn reason(self) -> &'static str {
        match self {
            Cut::Revoked => "secret or seat revoked mid-flight",
            Cut::Expired => "the token expired while the stream was open",
            Cut::Shutdown => "the broker shut down mid-flight",
        }
    }
}

/// The broker's clock for tab custody: expiry and the velocity window are judged against it.
fn channel_clock() -> Result<u64, crate::channel_vault::ChannelVaultError> {
    unix_time().map_err(|e| crate::channel_vault::ChannelVaultError::Clock(e.to_string()))
}

fn deployment_name(deployment: Deployment) -> &'static str {
    match deployment {
        Deployment::Separated => "separated",
        Deployment::Development => "development",
    }
}

fn too_large(ns: Namespace, row: &str, have: usize, max: usize) -> Refusal {
    Refusal::new(
        Code::TooLarge,
        format!("request body is {have} bytes; {ns}/{row} allows {max}"),
    )
}

fn cut_summary(status: u16, closed_by: ClosedBy) -> StreamSummary {
    StreamSummary {
        status,
        bytes: 0,
        complete: false,
        withheld: closed_by == ClosedBy::Withheld,
        revoked: closed_by == ClosedBy::Revoked,
        closed_by,
        error_class: None,
    }
}

/// The fixed class of an HTTP client failure, for the stream summary and
/// the audit log. The error's text is never recorded: it can carry a URL.
fn classify(e: &reqwest::Error) -> ErrorClass {
    // reqwest's own deadline (`buffered_timeout_ms`) is a private cause type
    // that only `is_timeout` recognises.
    if e.is_timeout() {
        return ErrorClass::Timeout;
    }
    if let Some(class) = cause_class(e) {
        return class;
    }
    if e.is_connect() {
        ErrorClass::Connect
    } else if e.is_body() || e.is_decode() {
        ErrorClass::Body
    } else {
        ErrorClass::Other
    }
}

/// The class named by the first recognised cause in `err`'s source chain,
/// `err` included.
fn cause_class(err: &(dyn std::error::Error + 'static)) -> Option<ErrorClass> {
    use std::io::ErrorKind;
    let mut next = Some(err);
    while let Some(err) = next {
        next = err.source();
        if let Some(io) = err.downcast_ref::<std::io::Error>() {
            match io.kind() {
                ErrorKind::TimedOut => return Some(ErrorClass::Timeout),
                ErrorKind::ConnectionReset
                | ErrorKind::ConnectionAborted
                | ErrorKind::BrokenPipe => return Some(ErrorClass::Reset),
                ErrorKind::UnexpectedEof => return Some(ErrorClass::Closed),
                // The TLS stream reports every rustls failure (alerts, bad
                // records, certificate refusals) as `InvalidData`; plain
                // HTTP parse failures arrive as `hyper::Error` instead.
                ErrorKind::InvalidData => return Some(ErrorClass::Tls),
                _ => {}
            }
            // `io::Error::source` skips a wrapped error; look inside it.
            if let Some(inner) = io.get_ref() {
                next = Some(inner);
            }
        } else if let Some(hyper) = err.downcast_ref::<hyper::Error>() {
            if hyper.is_timeout() {
                return Some(ErrorClass::Timeout);
            }
            if hyper.is_incomplete_message() {
                return Some(ErrorClass::Closed);
            }
        }
    }
    None
}

fn audit_refusal(e: std::io::Error) -> Refusal {
    Refusal::new(
        Code::AuditFailed,
        format!("audit log is not writable; refusing before any upstream I/O: {e}"),
    )
}

fn withheld_refusal() -> Refusal {
    Refusal::new(
        Code::Withheld,
        "the upstream reply contained a guarded secret and was withheld",
    )
}

/// Why a ticket that is not `Live` cannot be sent.
fn not_live(ticket: &Ticket) -> Refusal {
    match &ticket.state {
        TicketState::Committed => Refusal::new(Code::BadRequest,"Git ref already contains this update"),
        TicketState::InFlight => Refusal::new(Code::InFlight, "an identical request is in flight; use a distinct request_id for a deliberate repeat"),
        TicketState::Uncertain => Refusal::new(
            Code::Uncertain,
            "an earlier attempt may have reached the upstream. An uncertain ticket cannot be resent. Configured Git land services support reconcile-git-push.",
        ),
        TicketState::Withheld { .. } => withheld_refusal(),
        TicketState::Closed(summary) => {
            Refusal { code: Code::BadRequest, message: "this ticket is a finished stream".to_owned(), summary: Some(summary.clone()) }
        }
        TicketState::SafeToRetry | TicketState::Live | TicketState::Replayable(_) => Refusal::new(Code::Internal, "ticket state changed underneath the request; retry"),
    }
}

/// Scan the status line and every header, whole, before anything is
/// forwarded. Also refuses encoded bodies, which the guard cannot read.
fn head_is_clean(automaton: &EchoAutomaton, response: &reqwest::Response) -> bool {
    let encoded = response
        .headers()
        .get_all(CONTENT_ENCODING)
        .iter()
        .any(|v| !v.as_bytes().eq_ignore_ascii_case(b"identity"));
    if encoded {
        return false;
    }
    let mut head = Vec::with_capacity(512);
    head.extend_from_slice(response.status().as_str().as_bytes());
    head.push(b' ');
    head.extend_from_slice(
        response
            .status()
            .canonical_reason()
            .unwrap_or("")
            .as_bytes(),
    );
    for (name, value) in response.headers() {
        head.extend_from_slice(b"\r\n");
        head.extend_from_slice(name.as_str().as_bytes());
        head.extend_from_slice(b": ");
        head.extend_from_slice(value.as_bytes());
    }
    let clean = !automaton.contains(&head);
    head.zeroize();
    clean
}

/// Upstream reply headers a caller gets to see. Dropped: hop-by-hop
/// headers, including any the upstream names in `Connection`; and anything
/// in keygate's own `x-keygate-*` namespace, which only keygate may set.
fn caller_visible_headers(headers: &HeaderMap) -> Vec<(String, String)> {
    let hop_by_hop: Vec<String> = headers
        .get_all(CONNECTION)
        .iter()
        .filter_map(|v| v.to_str().ok())
        .flat_map(|v| v.split(','))
        .map(|token| token.trim().to_ascii_lowercase())
        .collect();
    headers
        .iter()
        .filter(|(name, _)| {
            !header_is_reserved(name.as_str()) && !hop_by_hop.iter().any(|h| h == name.as_str())
        })
        .map(|(name, value)| {
            (
                name.as_str().to_owned(),
                String::from_utf8_lossy(value.as_bytes()).into_owned(),
            )
        })
        .collect()
}

/// A keygate token is a credential for keygate only. Refuse a request that
/// would carry one to the upstream in its query, a forwarded header, or
/// (the presented token itself) its body.
fn token_stays_home(call: &Call, query: Option<&str>, headers: &HeaderMap) -> Result<(), Refusal> {
    let marker = TOKEN_PREFIX.as_bytes();
    let has = |hay: &[u8], needle: &[u8]| hay.windows(needle.len()).any(|w| w == needle);
    if query.is_some_and(|q| has(q.as_bytes(), marker)) {
        return Err(Refusal::new(
            Code::PathRefused,
            "the query contains a keygate token (kga_); tokens are never forwarded upstream",
        ));
    }
    if let Some((name, _)) = headers.iter().find(|(_, v)| has(v.as_bytes(), marker)) {
        return Err(Refusal::new(
            Code::HeaderRefused,
            format!("header {name:?} contains a keygate token (kga_); tokens are never forwarded upstream"),
        ));
    }
    if has(&call.body, call.token.as_bytes()) {
        return Err(Refusal::new(
            Code::BadRequest,
            "the request body contains the presented keygate token; it would be sent upstream",
        ));
    }
    Ok(())
}

fn forwarded_headers(
    upstream: &Upstream,
    call: &Call,
    mode: HeaderMode,
) -> Result<HeaderMap, Refusal> {
    let allowed = |name: &str| {
        SAFE_CALLER_HEADERS.contains(&name) || upstream.caller_headers.iter().any(|h| h == name)
    };
    let value = |name: &str, raw: &str| {
        HeaderValue::from_str(raw).map_err(|_| {
            Refusal::new(
                Code::HeaderRefused,
                format!("header {name:?} has an invalid value"),
            )
        })
    };
    let mut headers = HeaderMap::new();
    for (name, raw) in &call.headers {
        let lower = name.to_ascii_lowercase();
        if !allowed(&lower) {
            match mode {
                HeaderMode::Strict => {
                    return Err(Refusal::new(
                        Code::HeaderRefused,
                        format!(
                            "header {lower:?} is not in {}/{}'s caller_headers",
                            upstream.namespace, upstream.name
                        ),
                    ))
                }
                HeaderMode::Filter => continue,
            }
        }
        let header = HeaderName::from_bytes(lower.as_bytes()).map_err(|_| {
            Refusal::new(
                Code::HeaderRefused,
                format!("header name {lower:?} is invalid"),
            )
        })?;
        headers.append(header, value(&lower, raw)?);
    }
    if let Some(id) = &call.last_event_id {
        if !allowed(LAST_EVENT_ID) {
            return Err(Refusal::new(
                Code::HeaderRefused,
                format!(
                    "{}/{} does not allow last-event-id; add it to caller_headers",
                    upstream.namespace, upstream.name
                ),
            ));
        }
        headers.insert(
            HeaderName::from_static(LAST_EVENT_ID),
            value(LAST_EVENT_ID, id)?,
        );
    }
    for (name, fixed) in &upstream.fixed_headers {
        headers.insert(name.clone(), fixed.clone());
    }
    Ok(headers)
}

/// A refused release as the wire states it: a chain, key or seat binding that
/// does not verify is a bad token; an expired grant or an unmet caveat,
/// scope or method is a denial.
fn token_refusal(refused: Refused) -> Refusal {
    match refused {
        Refused::Token(token::AuthFailure::GrantExpired) => {
            Refusal::new(Code::Denied, "the token has expired")
        }
        Refused::Token(failure) => Refusal::new(
            Code::BadToken,
            format!("the token does not verify ({failure:?})"),
        ),
        Refused::Denied(why) => Refusal::new(Code::Denied, why),
    }
}

/// Identity of a request: two calls with equal digests are the same
/// request from the same token, and the second is a retry.
fn request_digest(
    ns: Namespace,
    kind: CallKind,
    call: &Call,
    method: &str,
    query: Option<&str>,
    headers: &HeaderMap,
    (owner, spend_scopes): (&[u8; 32], &[token::SpendScope]),
) -> RequestDigest32 {
    fn field(hasher: &mut blake3::Hasher, bytes: &[u8]) {
        hasher.update(&(bytes.len() as u64).to_le_bytes());
        hasher.update(bytes);
    }
    let mut hasher = blake3::Hasher::new_derive_key("keygate-request/v2 digest");
    // Tickets belong to the exact token that opened them: a different
    // token, even of the same seat and even one attenuated from this one,
    // gets its own ticket, its own reservation and no view of this reply.
    field(&mut hasher, owner);
    let mut scopes: Vec<&[u8; 32]> = spend_scopes.iter().map(|s| &s.id).collect();
    scopes.sort_unstable();
    hasher.update(&(scopes.len() as u64).to_le_bytes());
    for scope in scopes {
        field(&mut hasher, scope);
    }
    field(&mut hasher, ns.as_str().as_bytes());
    field(
        &mut hasher,
        if kind == CallKind::Stream {
            b"stream"
        } else {
            b"buffered"
        },
    );
    field(&mut hasher, call.row.as_bytes());
    field(&mut hasher, method.as_bytes());
    field(&mut hasher, call.path.as_bytes());
    field(&mut hasher, query.unwrap_or("").as_bytes());
    let mut pairs: Vec<(&str, &[u8])> = headers
        .iter()
        .map(|(n, v)| (n.as_str(), v.as_bytes()))
        .collect();
    pairs.sort_unstable();
    hasher.update(&(pairs.len() as u64).to_le_bytes());
    for (name, value) in pairs {
        field(&mut hasher, name.as_bytes());
        field(&mut hasher, value);
    }
    field(&mut hasher, &call.body);
    field(
        &mut hasher,
        call.request_id.as_deref().unwrap_or("").as_bytes(),
    );
    *hasher.finalize().as_bytes()
}

#[cfg(test)]
mod tests {
    use super::*;

    async fn read_request_head(socket: &mut tokio::net::TcpStream) {
        use tokio::io::AsyncReadExt;
        let mut head = Vec::new();
        while !head.ends_with(b"\r\n\r\n") {
            assert!(head.len() < 8192);
            let mut byte = [0];
            socket.read_exact(&mut byte).await.unwrap();
            head.push(byte[0]);
        }
    }

    fn test_broker(origin: &str) -> (tempfile::TempDir, Broker) {
        let dir = tempfile::tempdir().unwrap();
        Broker::init_state(dir.path()).unwrap();
        let cfg = Config::parse(&format!(
            r#"
[broker]
deployment = "development"

[services.api]
origin = "{origin}"
buffered_paths = ["/"]
stream_paths = ["/events"]
"#
        ))
        .unwrap();
        let broker = Broker::open(dir.path(), cfg, BrokerOptions::default()).unwrap();
        broker
            .set(
                Namespace::Service,
                "api",
                SecretBytes::new(b"old-secret-123456".to_vec()),
                false,
                false,
                Caller { uid: None },
            )
            .unwrap();
        (dir, broker)
    }

    /// #tooth: capture g, rotate, then exchange; the response must still be
    /// checked against g, even though the shared guard now covers only g+1.
    #[tokio::test]
    async fn tooth_flight_snapshot_survives_rotation_before_buffered_exchange() {
        use tokio::io::AsyncWriteExt;
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let (_dir, broker) = test_broker(&format!("http://{}", listener.local_addr().unwrap()));
        let caller = Caller { uid: None };
        let token = broker.mint("seat", None, vec![], caller).unwrap();
        let call = Call {
            token,
            row: "api".into(),
            method: "GET".into(),
            path: "/".into(),
            query: None,
            headers: vec![],
            body: vec![],
            request_id: None,
            last_event_id: None,
            guardrail_receipt: None,
        };
        let (p, flight) = broker
            .disk(move |b| {
                let p = b
                    .prepare(
                        Namespace::Service,
                        caller,
                        call,
                        Invocation::Forward(CallKind::Buffered),
                        HeaderMode::Strict,
                    )
                    .unwrap();
                let ticket = b.open_ticket(&p, false).unwrap().0;
                let flight = b.begin(&p, ticket.id, b.arm(&p).unwrap()).unwrap();
                (p, flight)
            })
            .await;
        broker
            .disk(|b| {
                b.set(
                    Namespace::Service,
                    "api",
                    SecretBytes::new(b"new-secret-123456".to_vec()),
                    false,
                    false,
                    Caller { uid: None },
                )
            })
            .await
            .unwrap();
        let upstream = broker.inner.vault.upstream(p.ns, &p.row).unwrap();
        let shared = |b: &Broker| b.inner.vault.snapshot(upstream).unwrap().1;
        // Rotation retires the old secret into the shared guard...
        assert!(shared(&broker).contains(flight.secret.expose()));
        // ...and once the operator forgets it, only this flight's own
        // snapshot still guards the secret it was actually sent with.
        let forgotten = broker
            .disk(|b| b.forget(Namespace::Service, "api", Caller { uid: None }))
            .await
            .unwrap();
        assert_eq!(forgotten, 1);
        assert!(!shared(&broker).contains(flight.secret.expose()));
        let serve = tokio::spawn(async move {
            let (mut socket, _) = listener.accept().await.unwrap();
            read_request_head(&mut socket).await;
            socket.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 17\r\nConnection: close\r\n\r\nold-secret-123456").await.unwrap();
        });
        assert!(matches!(
            broker
                .buffered_exchange(&p, &flight.secret, upstream, &flight.automaton)
                .await,
            Err(ExchangeError::Withheld { .. })
        ));
        flight
            .guard
            .finish(TicketState::Withheld { status: 200 })
            .await
            .unwrap();
        serve.await.unwrap();
    }

    fn cut_watch(
        row: &watch::Sender<RowEpoch>,
        seats: &watch::Sender<Arc<BTreeMap<String, u64>>>,
        shutdown: &watch::Sender<bool>,
        expires: Option<tokio::time::Instant>,
    ) -> CutWatch {
        CutWatch {
            epoch: row.subscribe(),
            generation: 1,
            seats: seats.subscribe(),
            seat: "seat".into(),
            root_epoch: 0,
            shutdown: shutdown.subscribe(),
            expires,
        }
    }

    /// #tooth: every cut source wakes the same pending wait by in-memory
    /// notification, and a condition that already holds is seen on the
    /// first poll. The 100 microsecond bound is a measurement of the wake
    /// itself (send to ready), not of a whole stream teardown.
    #[tokio::test]
    async fn tooth_cut_sources_wake_without_io() {
        use std::future::Future;
        use std::task::Poll;
        let row = watch::Sender::new(RowEpoch {
            generation: 1,
            revoked_floor: 0,
        });
        let seats = watch::Sender::new(Arc::new(BTreeMap::new()));
        let shutdown = watch::Sender::new(false);

        let wake = |fire: &dyn Fn()| {
            let mut watch = cut_watch(&row, &seats, &shutdown, None);
            let mut wait = Box::pin(async move { watch.cut().await });
            let waker = std::task::Waker::noop();
            let mut cx = std::task::Context::from_waker(waker);
            assert!(wait.as_mut().poll(&mut cx).is_pending());
            let start = Instant::now();
            fire();
            let Poll::Ready(cut) = wait.as_mut().poll(&mut cx) else {
                panic!("cut source did not wake the wait")
            };
            (cut, start.elapsed())
        };
        let (cut, elapsed) = wake(&|| {
            seats.send_replace(Arc::new(BTreeMap::from([("seat".into(), 1)])));
        });
        assert_eq!(cut, Cut::Revoked);
        assert!(
            elapsed < Duration::from_micros(100),
            "seat wake took {elapsed:?}"
        );
        seats.send_replace(Arc::new(BTreeMap::new()));

        let (cut, elapsed) = wake(&|| {
            row.send_replace(RowEpoch {
                generation: 1,
                revoked_floor: 2,
            });
        });
        assert_eq!(cut, Cut::Revoked);
        assert!(
            elapsed < Duration::from_micros(100),
            "row wake took {elapsed:?}"
        );
        row.send_replace(RowEpoch {
            generation: 1,
            revoked_floor: 0,
        });

        let (cut, _) = wake(&|| {
            shutdown.send_replace(true);
        });
        assert_eq!(cut, Cut::Shutdown);

        // Already cut: no send can start.
        let mut watch = cut_watch(&row, &seats, &shutdown, None);
        tokio::select! {
            biased;
            cut = watch.cut() => assert_eq!(cut, Cut::Shutdown),
            _ = std::future::ready(()) => panic!("a shut-down broker could start an upstream send"),
        }
    }

    /// #tooth: a stream's wait ends at the token's expiry, by timer, and
    /// not before it.
    #[tokio::test(start_paused = true)]
    async fn tooth_cut_watch_expires_on_the_token_deadline() {
        let row = watch::Sender::new(RowEpoch {
            generation: 1,
            revoked_floor: 0,
        });
        let seats = watch::Sender::new(Arc::new(BTreeMap::new()));
        let shutdown = watch::Sender::new(false);
        let deadline = tokio::time::Instant::now() + Duration::from_secs(30);
        let mut watch = cut_watch(&row, &seats, &shutdown, Some(deadline));
        assert!(tokio::time::timeout(Duration::from_secs(29), watch.cut())
            .await
            .is_err());
        assert_eq!(watch.cut().await, Cut::Expired);
        assert!(tokio::time::Instant::now() >= deadline);
        // Without an expiry there is no timer at all.
        let mut forever = cut_watch(&row, &seats, &shutdown, None);
        assert!(
            tokio::time::timeout(Duration::from_secs(86_400 * 365), forever.cut())
                .await
                .is_err()
        );
    }

    /// #tooth: even a stalled disk job cannot occupy the sole async worker.
    /// A live stream still relays bytes while durable work waits on a gate.
    #[tokio::test(flavor = "multi_thread", worker_threads = 1)]
    async fn tooth_blocked_disk_work_does_not_starve_relay() {
        use tokio::io::AsyncWriteExt;
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let (_dir, broker) = test_broker(&format!("http://{}", listener.local_addr().unwrap()));
        let (send, receive) = tokio::sync::oneshot::channel();
        let upstream = tokio::spawn(async move {
            let (mut socket, _) = listener.accept().await.unwrap();
            read_request_head(&mut socket).await;
            socket
                .write_all(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n")
                .await
                .unwrap();
            receive.await.unwrap();
            socket
                .write_all(b"9\r\ndata: x\n\n\r\n0\r\n\r\n")
                .await
                .unwrap();
        });
        let caller = Caller { uid: None };
        let token = broker.mint("seat", None, vec![], caller).unwrap();
        let call = Call {
            token,
            row: "api".into(),
            method: "GET".into(),
            path: "/events".into(),
            query: None,
            headers: vec![],
            body: vec![],
            request_id: None,
            last_event_id: None,
            guardrail_receipt: None,
        };
        let StreamOutcome::Live(mut live) = broker
            .stream(Namespace::Service, caller, call, HeaderMode::Strict)
            .await
            .unwrap()
        else {
            panic!()
        };
        let (started, mut ready) = tokio::sync::mpsc::unbounded_channel();
        let mut releases = Vec::new();
        let mut jobs = Vec::new();
        for _ in 0..16 {
            let (release, gate) = std::sync::mpsc::channel();
            releases.push(release);
            let broker = broker.clone();
            let started = started.clone();
            jobs.push(tokio::spawn(async move {
                broker
                    .disk(move |_| {
                        started.send(()).unwrap();
                        // Bounded blocking waits stand in for stalled fdatasync.
                        gate.recv_timeout(Duration::from_secs(5)).unwrap();
                    })
                    .await;
            }));
        }
        for _ in 0..16 {
            ready.recv().await.unwrap();
        }
        assert_eq!(broker.inner.disk_slots.available_permits(), 0);
        send.send(()).unwrap();
        let next = tokio::time::timeout(Duration::from_secs(1), live.items.recv()).await;
        for release in releases {
            release.send(()).unwrap();
        }
        assert!(
            matches!(next.unwrap().unwrap(), StreamItem::Chunk(bytes) if bytes == b"data: x\n\n".as_slice())
        );
        for job in jobs {
            job.await.unwrap();
        }
        upstream.await.unwrap();
        assert!(
            matches!(live.items.recv().await, Some(StreamItem::End(summary)) if summary.complete)
        );
    }

    /// #tooth (K-A5): durable delays after `prepare` never restart a token's
    /// expiry countdown. A call whose token expires before `begin` runs is
    /// refused before claiming or auditing `Begin`, and a stream whose bound
    /// deadline elapses after `begin` cuts immediately on the first poll.
    #[tokio::test]
    async fn tooth_begin_and_cut_watch_do_not_restart_expiry_after_admission_delay() {
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let (_dir, broker) = test_broker(&format!("http://{}", listener.local_addr().unwrap()));
        let caller = Caller { uid: None };
        let wall = keygate_core::clock_from(std::time::SystemTime::now()).unwrap();
        let expires = wall.as_secs() + 2 + u64::from(wall.subsec_millis() >= 500);
        let wait_past = Duration::from_secs(expires) - wall + Duration::from_millis(50);
        let token = broker
            .mint("seat", None, vec![Caveat::ExpiresAtUnixS(expires)], caller)
            .unwrap();
        let call = Call {
            token,
            row: "api".into(),
            method: "GET".into(),
            path: "/events".into(),
            query: None,
            headers: vec![],
            body: vec![],
            request_id: None,
            last_event_id: None,
            guardrail_receipt: None,
        };
        let p = broker
            .prepare(
                Namespace::Service,
                caller,
                call,
                Invocation::Forward(CallKind::Stream),
                HeaderMode::Strict,
            )
            .unwrap();
        let armed = broker.arm(&p).unwrap();
        // Stand in for journal/audit contention after admission.
        tokio::time::sleep(wait_past).await;
        assert!(unix_time().unwrap() >= expires);
        let err = broker
            .disk(move |b| {
                let (ticket, _) = b.open_ticket(&p, true).unwrap();
                let result = b.launch(&p, ticket.id, armed).map(|_| ());
                assert_eq!(
                    b.inner.journal.get(ticket.id).unwrap().state,
                    TicketState::Live
                );
                result
            })
            .await
            .unwrap_err();
        assert_eq!(err.code, Code::Denied);

        // Even if `begin` ran just before the deadline and the runtime only
        // polls `CutWatch` after it has passed, the first poll cuts without
        // waiting on a fresh countdown.
        let wall2 = keygate_core::clock_from(std::time::SystemTime::now()).unwrap();
        let expires_soon = wall2.as_secs() + 3 + u64::from(wall2.subsec_millis() >= 500);
        let wait_past2 = Duration::from_secs(expires_soon) - wall2 + Duration::from_millis(50);
        let token2 = broker
            .mint(
                "seat",
                None,
                vec![Caveat::ExpiresAtUnixS(expires_soon)],
                caller,
            )
            .unwrap();
        let call2 = Call {
            token: token2,
            row: "api".into(),
            method: "GET".into(),
            path: "/events".into(),
            query: None,
            headers: vec![],
            body: vec![],
            request_id: Some("second".into()),
            last_event_id: None,
            guardrail_receipt: None,
        };
        let mut flight = broker
            .disk(move |b| {
                let p = b
                    .prepare(
                        Namespace::Service,
                        caller,
                        call2,
                        Invocation::Forward(CallKind::Stream),
                        HeaderMode::Strict,
                    )
                    .unwrap();
                let (ticket, _) = b.open_ticket(&p, false).unwrap();
                b.begin(&p, ticket.id, b.arm(&p).unwrap()).unwrap()
            })
            .await;
        tokio::time::sleep(wait_past2).await;
        assert_eq!(
            tokio::time::timeout(Duration::from_millis(5), flight.watch.cut())
                .await
                .expect("expired watch must cut on first poll"),
            Cut::Expired
        );
        flight.guard.finish(TicketState::Uncertain).await.unwrap();
    }

    struct MacGuardrailVerifier;

    impl MacGuardrailVerifier {
        fn sign(policy: &keygate_core::token::GuardrailPolicy, body: &[u8]) -> Vec<u8> {
            let mut hasher = blake3::Hasher::new_keyed(&policy.verifier_pk);
            hasher.update(b"test-guardrail-v1");
            hasher.update(&policy.policy_id);
            hasher.update(&policy.descriptor_pin);
            hasher.update(body);
            hasher.finalize().as_bytes().to_vec()
        }
    }

    impl crate::guardrail::GuardrailVerifier for MacGuardrailVerifier {
        fn verify(
            &self,
            policy: &keygate_core::token::GuardrailPolicy,
            body: &[u8],
            receipt: &[u8],
        ) -> Result<(), String> {
            let expected = Self::sign(policy, body);
            if receipt.len() == expected.len()
                && blake3::Hash::from(<[u8; 32]>::try_from(receipt).unwrap())
                    == blake3::Hash::from(<[u8; 32]>::try_from(expected.as_slice()).unwrap())
            {
                Ok(())
            } else {
                Err("invalid guardrail receipt".into())
            }
        }
    }

    /// #tooth: `Caveat::GuardrailPolicy` fails closed when unconfigured, when
    /// the receipt is absent, invalid, bound to a different body, or fails any
    /// chained policy — always before ticketing, `AuditEvent::Begin`, or any
    /// upstream connection.
    #[tokio::test]
    async fn tooth_guardrail_policy_fails_closed_before_ticketing_audit_and_network() {
        use keygate_core::token::GuardrailPolicy;
        use std::sync::atomic::{AtomicUsize, Ordering};
        use tokio::io::AsyncWriteExt;

        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let hits = Arc::new(AtomicUsize::new(0));
        let hits_bg = hits.clone();
        let server = tokio::spawn(async move {
            loop {
                let Ok((mut socket, _)) = listener.accept().await else {
                    return;
                };
                hits_bg.fetch_add(1, Ordering::SeqCst);
                read_request_head(&mut socket).await;
                let _ = socket
                    .write_all(
                        b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok",
                    )
                    .await;
            }
        });

        let policy_a = GuardrailPolicy {
            policy_id: [0x11; 32],
            descriptor_pin: [0x22; 32],
            verifier_pk: [0x33; 32],
        };
        let policy_b = GuardrailPolicy {
            policy_id: [0x44; 32],
            descriptor_pin: [0x55; 32],
            verifier_pk: [0x66; 32],
        };
        let cfg_text = format!(
            "[broker]\ndeployment = \"development\"\n[services.api]\norigin = \"http://{addr}\"\nmethods = [\"POST\"]\nbuffered_paths = [\"/\"]\n"
        );
        let caller = Caller { uid: None };

        // 1. No verifier configured -> fails closed before ticketing/audit/network.
        let dir_none = tempfile::tempdir().unwrap();
        Broker::init_state(dir_none.path()).unwrap();
        let broker_none = Broker::open(
            dir_none.path(),
            Config::parse(&cfg_text).unwrap(),
            BrokerOptions {
                guardrail_verifier: None,
                ..BrokerOptions::default()
            },
        )
        .unwrap();
        broker_none
            .set(
                Namespace::Service,
                "api",
                SecretBytes::new(b"secret-key-for-guardrail".to_vec()),
                false,
                false,
                caller,
            )
            .unwrap();
        let tok_none = broker_none
            .mint(
                "seat",
                None,
                vec![Caveat::GuardrailPolicy(policy_a)],
                caller,
            )
            .unwrap();
        let err = broker_none
            .forward(
                Namespace::Service,
                caller,
                Call {
                    token: tok_none,
                    row: "api".into(),
                    method: "POST".into(),
                    path: "/check".into(),
                    query: None,
                    headers: vec![],
                    body: b"hello".to_vec(),
                    request_id: Some("r0".into()),
                    last_event_id: None,
                    guardrail_receipt: Some(MacGuardrailVerifier::sign(&policy_a, b"hello")),
                },
                HeaderMode::Strict,
            )
            .await
            .unwrap_err();
        assert_eq!(err.code, Code::Denied);
        assert!(err.message.contains("no guardrail verifier"), "{err}");
        assert_eq!(broker_none.status().journal.tickets, 0);
        assert_eq!(hits.load(Ordering::SeqCst), 0);
        let audit_none = std::fs::read_to_string(dir_none.path().join(AUDIT_FILE)).unwrap();
        assert!(!audit_none.contains("\"begin\""), "{audit_none}");

        // 2. Verifier configured: missing, wrong, tampered-body, and multi-policy
        //    refusals all fail closed before ticketing/audit/network; valid receipt passes.
        let dir = tempfile::tempdir().unwrap();
        Broker::init_state(dir.path()).unwrap();
        let broker = Broker::open(
            dir.path(),
            Config::parse(&cfg_text).unwrap(),
            BrokerOptions {
                guardrail_verifier: Some(Arc::new(MacGuardrailVerifier)),
                ..BrokerOptions::default()
            },
        )
        .unwrap();
        broker
            .set(
                Namespace::Service,
                "api",
                SecretBytes::new(b"secret-key-for-guardrail".to_vec()),
                false,
                false,
                caller,
            )
            .unwrap();
        let tok_a = broker
            .mint(
                "seat",
                None,
                vec![Caveat::GuardrailPolicy(policy_a)],
                caller,
            )
            .unwrap();
        let make_call = |token: &str, body: &[u8], receipt: Option<Vec<u8>>, req_id: &str| Call {
            token: token.to_owned(),
            row: "api".into(),
            method: "POST".into(),
            path: "/check".into(),
            query: None,
            headers: vec![],
            body: body.to_vec(),
            request_id: Some(req_id.to_owned()),
            last_event_id: None,
            guardrail_receipt: receipt,
        };

        // Missing receipt
        let err = broker
            .forward(
                Namespace::Service,
                caller,
                make_call(&tok_a, b"hello", None, "r1"),
                HeaderMode::Strict,
            )
            .await
            .unwrap_err();
        assert_eq!(err.code, Code::Denied);
        assert!(
            err.message.contains("requires a guardrail receipt"),
            "{err}"
        );

        // Wrong receipt
        let err = broker
            .forward(
                Namespace::Service,
                caller,
                make_call(&tok_a, b"hello", Some(vec![0u8; 32]), "r2"),
                HeaderMode::Strict,
            )
            .await
            .unwrap_err();
        assert_eq!(err.code, Code::Denied);
        assert!(err.message.contains("caveat 0 refuses"), "{err}");

        // Valid receipt for "hello" replayed on tampered body "evil"
        let valid_a = MacGuardrailVerifier::sign(&policy_a, b"hello");
        let err = broker
            .forward(
                Namespace::Service,
                caller,
                make_call(&tok_a, b"evil", Some(valid_a.clone()), "r3"),
                HeaderMode::Strict,
            )
            .await
            .unwrap_err();
        assert_eq!(err.code, Code::Denied);

        // Chained attenuation with a second policy: satisfying only policy_a fails closed.
        let tok_ab = Broker::attenuate(&tok_a, vec![Caveat::GuardrailPolicy(policy_b)]).unwrap();
        let err = broker
            .forward(
                Namespace::Service,
                caller,
                make_call(&tok_ab, b"hello", Some(valid_a.clone()), "r4"),
                HeaderMode::Strict,
            )
            .await
            .unwrap_err();
        assert_eq!(err.code, Code::Denied);
        assert!(err.message.contains("caveat 1 refuses"), "{err}");

        // None of the four refused calls opened a ticket, audited Begin, or hit upstream.
        assert_eq!(broker.status().journal.tickets, 0);
        assert_eq!(hits.load(Ordering::SeqCst), 0);
        let audit_before = std::fs::read_to_string(dir.path().join(AUDIT_FILE)).unwrap();
        assert!(!audit_before.contains("\"begin\""), "{audit_before}");

        // Valid receipt admits and forwards cleanly.
        let reply = broker
            .forward(
                Namespace::Service,
                caller,
                make_call(&tok_a, b"hello", Some(valid_a), "r5"),
                HeaderMode::Strict,
            )
            .await
            .unwrap();
        assert_eq!(reply.status, 200);
        assert_eq!(reply.body, b"ok");
        assert_eq!(hits.load(Ordering::SeqCst), 1);
        assert_eq!(broker.status().journal.tickets, 1);

        server.abort();
    }

    /// The error class is a fixed mapping from I/O kinds and hyper states
    /// found anywhere in the cause chain.
    #[test]
    fn error_class_mapping_is_pinned() {
        use std::io::{Error, ErrorKind};

        #[derive(Debug)]
        struct Wrap(Error);
        impl std::fmt::Display for Wrap {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("wrapped")
            }
        }
        impl std::error::Error for Wrap {
            fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
                Some(&self.0)
            }
        }

        let cases = [
            (ErrorKind::TimedOut, Some(ErrorClass::Timeout)),
            (ErrorKind::ConnectionReset, Some(ErrorClass::Reset)),
            (ErrorKind::ConnectionAborted, Some(ErrorClass::Reset)),
            (ErrorKind::BrokenPipe, Some(ErrorClass::Reset)),
            (ErrorKind::UnexpectedEof, Some(ErrorClass::Closed)),
            (ErrorKind::InvalidData, Some(ErrorClass::Tls)),
            (ErrorKind::ConnectionRefused, None),
            (ErrorKind::Other, None),
        ];
        for (kind, class) in cases {
            assert_eq!(cause_class(&Error::from(kind)), class, "{kind:?}");
            assert_eq!(
                cause_class(&Wrap(Error::from(kind))),
                class,
                "{kind:?} as a source"
            );
            assert_eq!(
                cause_class(&Error::other(Error::from(kind))),
                class,
                "{kind:?} wrapped"
            );
        }

        // The names are part of the summary and audit record formats.
        let names: Vec<String> = [
            ErrorClass::Timeout,
            ErrorClass::Connect,
            ErrorClass::Reset,
            ErrorClass::Closed,
            ErrorClass::Tls,
            ErrorClass::Body,
            ErrorClass::Other,
        ]
        .iter()
        .map(|c| serde_json::to_string(c).unwrap())
        .collect();
        assert_eq!(
            names,
            [
                r#""timeout""#,
                r#""connect""#,
                r#""reset""#,
                r#""closed""#,
                r#""tls""#,
                r#""body""#,
                r#""other""#
            ]
        );
    }

    /// Real client failures land in their classes.
    #[tokio::test]
    async fn client_failures_are_classified() {
        let http = reqwest::Client::new();

        // Nothing listens.
        let addr = std::net::TcpListener::bind("127.0.0.1:0")
            .unwrap()
            .local_addr()
            .unwrap();
        let e = http
            .get(format!("http://{addr}/"))
            .send()
            .await
            .unwrap_err();
        assert_eq!(classify(&e), ErrorClass::Connect, "{e:?}");

        // Accepts and never answers.
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let held = tokio::spawn(async move {
            let (socket, _) = listener.accept().await.unwrap();
            tokio::time::sleep(Duration::from_secs(30)).await;
            drop(socket);
        });
        let e = http
            .get(format!("http://{addr}/"))
            .timeout(Duration::from_millis(100))
            .send()
            .await
            .unwrap_err();
        assert_eq!(classify(&e), ErrorClass::Timeout, "{e:?}");
        held.abort();

        // Reads the request and hangs up without a reply.
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let server = tokio::spawn(async move {
            let (mut socket, _) = listener.accept().await.unwrap();
            read_request_head(&mut socket).await;
        });
        let e = http
            .get(format!("http://{addr}/"))
            .send()
            .await
            .unwrap_err();
        assert_eq!(classify(&e), ErrorClass::Closed, "{e:?}");
        server.await.unwrap();
    }
}
