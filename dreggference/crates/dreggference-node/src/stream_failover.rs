// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Griefless projection failover across untrusted `StreamReinsPIRe` GPU workers.
//!
//! A worker holds only the public weights `W` of a layer and no key, KV or SSM state, so any one
//! projection `(layer, x)` can be answered by any worker that holds that layer. When the worker a
//! projection was sent to misses its deadline, sends a response whose signed receipt does not bind
//! the client's `QAUTH`, or sends a `b*` the [`DirectStreamSketch`] rejects, the pool sends the
//! projection to the next live worker and the user's token completes.
//!
//! # Every attempt is a fresh session
//!
//! Each attempt encrypts `x` under its own [`StreamSession`]: fresh ternary row secrets `s`, fresh
//! noise seed (so fresh `e`), and the matching fresh Galois-key upload staged at that worker. The
//! layer mask `A` and the key-switch `a` are public and derived from the CRS and the layer index, so
//! they are the same for every session; what is never repeated is `(s, e)`. A session that has been
//! shown to a worker that then failed is dropped (and zeroized) and never encrypts again, a
//! consumed `StreamPending` is never decrypted twice, and a response is only ever verified against
//! the query of its own attempt. Two workers that collude therefore hold two independent
//! encryptions of `x` under independent keys, which is what a fresh client would have sent.
//!
//! To keep key generation and the `rows x ell x n` upload off the failover path, [`prepare`]
//! stages a warm spare session at every live worker between tokens. A spare that has not encrypted
//! anything stays valid for every layer, so a standby's spare is uploaded once and replaced only
//! after a failover consumes it.
//!
//! # Sketches
//!
//! The first failed relation retires a [`DirectStreamSketch`]; verifying with it again would hand
//! the worker an oracle on the probes. The pool replaces a retired sketch from a [`SketchSupply`]
//! before the next response for that layer is checked. A rejected receipt is caught before the
//! sketch is read, so it does not cost a sketch.
//!
//! # Slashing
//!
//! A `b*` that fails the sketch while its [`SignedStreamReceipt`] verifies against the client's
//! [`SignedStreamQueryAuth`] is not yet proof against the worker: a bad sketch from its supplier
//! also rejects an honest `b*`. The pool recomputes `Y + H' ksk_b` from the public
//! [`StreamModelCommitments`] exactly as the court does ([`StreamDisputeChallenger::locate_bad_col`]).
//! That recomputation costs far more than a projection, so it is not on the token's path: the
//! rejected worker is suspended, the next worker answers, and [`GrieflessStreamWorkerPool::judge`]
//! runs between tokens (or at once, if no other worker is live). If a cell differs, the worker is
//! quarantined and [`SlashEvidence`] (receipt, `QAUTH`, query, upload, response, located cell)
//! goes to the [`PendingSlashOutbox`]; [`SlashEvidence::package`] builds the `Dispute58`
//! `OPEN_BOND_DISPUTE` arguments. If every cell matches, the sketch was at fault and the worker is
//! live again. Timeouts, transport errors, and staging failures make the worker suspect: after a
//! cooldown that doubles with each strike, a successful reconnect and fresh stage re-admit it.
//! Strikes reset on a verified answer and decay after a quiet period longer than every recovery
//! cooldown, so unrelated standby blips do not accumulate forever. [`MAX_SUSPECT_STRIKES`] failures
//! in one active episode quarantine a flapping worker permanently. A receipt that does not bind the
//! client's query, a malformed response, or a located sketch fault quarantines the worker
//! permanently, and no later judgement, recovery, or strike decay brings a quarantined worker back.
//!
//! # Slots
//!
//! Receipts carry the worker's `issued_slot` and are accepted within `max_skew` of the slot the
//! client observes. With a [`SlotClock`] attached ([`GrieflessStreamWorkerPool::set_slot_clock`])
//! every attempt reads the live slot; a receipt that fails only the observed-slot window refreshes
//! the clock and is checked again, and if it still misses the worker is suspect for
//! [`QuarantineReason::SlotSkew`], never quarantined for it.
//!
//! [`prepare`]: GrieflessStreamWorkerPool::prepare

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{
    ksk_upload_dispute58_root, DirectStreamSketch, KskUpload, StreamError, StreamLayerParams,
    StreamMaskPublic, StreamParams, StreamPending, StreamQuery, StreamReject, StreamResponse,
    StreamSession,
};
use dark_pouw::xof::{Digest, SeedSource};
use dregg_id::ed448::Ed448SigningKey;
use dreggference_wire::receipt::OpenBondDisputeArgs;
use dreggference_wire::col_dispute::dispute58::addq58;
use ed25519_dalek::SigningKey;
use rayon::prelude::*;
use thiserror::Error;

use crate::stream_dispute::{
    SignedStreamQueryAuth, SignedStreamReceipt, StreamDisputeChallenger, StreamModelCommitments,
};
use crate::slot_clock::SlotClock;
use crate::verified_receipt::{
    sketch_verify_direct, ReceiptExpectation, ReceiptProof, VerifiedPayment, VerifiedReceipt,
};
use crate::worker_ed448::{WorkerQueryAuth, WorkerStreamReceipt};

pub mod colshard;

/// Transient failures (timeouts, transport, staging, slot skew) in one failure episode after which a
/// worker that never answers verifiably is quarantined as [`QuarantineReason::Flapping`].
pub const MAX_SUSPECT_STRIKES: u32 = 5;

/// Greatest cooldown multiplier (`2^4`) for a repeatedly suspect worker.
const MAX_COOLDOWN_SHIFT: u32 = 4;

/// `max_skew` used to ask whether a receipt failed only the observed-slot window: every other check,
/// including `issued_slot >= QAUTH.min_slot`, still applies.
pub(crate) const SLOT_WINDOW_PROBE_SKEW: u64 = u64::MAX / 4;

/// Cooldown for a suspect with `strikes` strikes in this episode: `base * 2^(strikes - 1)`, capped.
pub(crate) fn suspect_cooldown(base: Duration, strikes: u32) -> Duration {
    base.saturating_mul(1u32 << strikes.saturating_sub(1).min(MAX_COOLDOWN_SHIFT))
}

/// A strike older than twice the greatest recovery cooldown belongs to an earlier failure episode.
/// Every cooldown between timely repeated failures is shorter than this window, so those failures
/// still accumulate through permanent flapping quarantine.
fn strike_decay_window(base: Duration) -> Duration {
    suspect_cooldown(base, MAX_SUSPECT_STRIKES).saturating_mul(2)
}

/// Authentication and signed-receipt scheme used between [`GrieflessStreamWorkerPool`] and its
/// [`StreamWorker`] instances.
///
/// - [`L1Ed25519Auth`] (default): in-process Solana L1 `Dispute58` `Ed25519SigVerify` precompile
///   frames (`216 B` [`SignedStreamQueryAuth`] + `296 B` [`SignedStreamReceipt`]).
/// - [`WorkerEd448Auth`]: off-chain TCP `dark-pouw-worker` RFC 8032 Ed448 frames (`291 B`
///   [`WorkerQueryAuth`] + `371 B` [`WorkerStreamReceipt`], `57 B` worker public key).
pub trait StreamAuthScheme:
    Clone + Copy + std::fmt::Debug + Default + PartialEq + Eq + Send + Sync + 'static
{
    type ClientSk: Send + Sync;
    type WorkerKey: Copy + Eq + Ord + std::fmt::Debug + Send + Sync;
    type QueryAuth: Clone + std::fmt::Debug + Send + Sync;
    /// Accepted only through [`VerifiedReceipt::verify`], against the worker's pinned keys.
    type Receipt: ReceiptProof<WorkerKey = Self::WorkerKey, QueryAuth = Self::QueryAuth>
        + std::fmt::Debug
        + Send
        + Sync;

    fn sign_query_auth(
        channel: [u8; 32],
        seq: u64,
        query: &StreamQuery,
        upload: &[KskUpload],
        min_slot: u64,
        fee: u64,
        client_sk: &Self::ClientSk,
    ) -> Result<Self::QueryAuth, String>;

    fn auth_roots(auth: &Self::QueryAuth) -> ([u8; 32], [u8; 32]);

    fn receipt_header(receipt: &Self::Receipt) -> (Self::WorkerKey, u64, u32, u32);
}

/// Solana L1 `Ed25519SigVerify` precompile auth (`216 B` `QAUTH` + `296 B` `SignedStreamReceipt`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct L1Ed25519Auth;

impl StreamAuthScheme for L1Ed25519Auth {
    type ClientSk = SigningKey;
    type WorkerKey = [u8; 32];
    type QueryAuth = SignedStreamQueryAuth;
    type Receipt = SignedStreamReceipt;

    fn sign_query_auth(
        channel: [u8; 32],
        seq: u64,
        query: &StreamQuery,
        upload: &[KskUpload],
        min_slot: u64,
        fee: u64,
        client_sk: &SigningKey,
    ) -> Result<SignedStreamQueryAuth, String> {
        SignedStreamQueryAuth::sign(channel, seq, query, upload, min_slot, fee, client_sk)
    }

    fn auth_roots(auth: &SignedStreamQueryAuth) -> ([u8; 32], [u8; 32]) {
        (auth.query_root, auth.ksk_root)
    }

    fn receipt_header(receipt: &SignedStreamReceipt) -> ([u8; 32], u64, u32, u32) {
        let r = &receipt.receipt;
        (r.worker, r.model_id, r.matrix_idx, r.m_rows)
    }
}

/// Off-chain TCP `dark-pouw-worker` strict RFC 8032 Ed448 auth (`291 B` `WorkerQueryAuth` +
/// `371 B` `WorkerStreamReceipt`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WorkerEd448Auth;

impl StreamAuthScheme for WorkerEd448Auth {
    type ClientSk = Ed448SigningKey;
    type WorkerKey = [u8; 57];
    type QueryAuth = WorkerQueryAuth;
    type Receipt = WorkerStreamReceipt;

    fn sign_query_auth(
        channel: [u8; 32],
        seq: u64,
        query: &StreamQuery,
        upload: &[KskUpload],
        min_slot: u64,
        fee: u64,
        client_sk: &Ed448SigningKey,
    ) -> Result<WorkerQueryAuth, String> {
        let query_root = query
            .dispute58_query_root()
            .ok_or_else(|| "failed to build Dispute58 query_root".to_string())?;
        let ksk_root = ksk_upload_dispute58_root(upload)
            .ok_or_else(|| "failed to build Dispute58 ksk_root".to_string())?;
        Ok(WorkerQueryAuth::sign(
            channel, seq, query_root, ksk_root, min_slot, fee, client_sk,
        ))
    }

    fn auth_roots(auth: &WorkerQueryAuth) -> ([u8; 32], [u8; 32]) {
        (auth.query_root, auth.ksk_root)
    }

    fn receipt_header(receipt: &WorkerStreamReceipt) -> ([u8; 57], u64, u32, u32) {
        (
            receipt.worker.0,
            receipt.model_id,
            receipt.matrix_idx,
            receipt.m_rows,
        )
    }
}

/// Maps a concrete client signing key (`SigningKey` or `Ed448SigningKey`) directly to its
/// canonical [`StreamAuthScheme`] so generic constructors infer `S` without turbofishes.
pub trait ClientSigningKey: Send + Sync + 'static {
    type Scheme: StreamAuthScheme<ClientSk = Self>;
    fn into_client_sk(self) -> <Self::Scheme as StreamAuthScheme>::ClientSk;
}

impl ClientSigningKey for SigningKey {
    type Scheme = L1Ed25519Auth;
    fn into_client_sk(self) -> SigningKey {
        self
    }
}

impl ClientSigningKey for Ed448SigningKey {
    type Scheme = WorkerEd448Auth;
    fn into_client_sk(self) -> Ed448SigningKey {
        self
    }
}

/// One untrusted GPU worker: public weights only.
pub trait StreamWorker<S: StreamAuthScheme = L1Ed25519Auth>: Send + Sync {
    /// The public key the worker signs receipts with (and is bonded under).
    fn worker_key(&self) -> S::WorkerKey;
    /// SHA-256 of the operator's bonded ML-DSA-44 receipt key, as the client pinned it (from the
    /// chain record or the verified worker directory), never as the worker reports it. Every
    /// receipt must carry this key; a zero pin rejects every reply.
    fn mldsa44_pin(&self) -> [u8; 32];
    /// Re-establish a transport after a timeout or worker error, before a recovery stage is attempted.
    /// In-process workers need no reconnect; transport-backed workers override this to clear broken I/O.
    fn reconnect(&self) -> Result<(), String> {
        Ok(())
    }
    /// Accept a session's Galois-key upload so the input-independent half can be prestaged.
    fn stage(&self, session_id: u64, upload: &[KskUpload]) -> Result<(), String>;
    /// Answer one projection of a staged session with `b*` and a receipt signed over it.
    fn query(
        &self,
        session_id: u64,
        query: &StreamQuery,
        auth: &S::QueryAuth,
    ) -> Result<WorkerReply<S>, String>;
    /// Forget a session. The pool calls this for every session it abandons.
    fn drop_session(&self, session_id: u64);
}

pub struct WorkerReply<S: StreamAuthScheme = L1Ed25519Auth> {
    pub resp: StreamResponse,
    pub receipt: S::Receipt,
}

/// Where replacement sketches come from once one retires.
pub trait SketchSupply: Send {
    fn fresh_sketch(&mut self, lp: &StreamLayerParams) -> Result<DirectStreamSketch, String>;
}

/// A finite stock of independent sketches per layer, as a sketch service or a client bundle
/// hands them out. Exhaustion is an error, never a reuse.
#[derive(Default)]
pub struct SketchStock {
    stock: BTreeMap<u64, Vec<DirectStreamSketch>>,
}

impl SketchStock {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(&mut self, sketch_layer: u64, sketch: DirectStreamSketch) {
        self.stock.entry(sketch_layer).or_default().push(sketch);
    }

    /// `count` independent sketches of one layer from its public weights and OS entropy.
    pub fn build_from_weights(
        &mut self,
        lp: &StreamLayerParams,
        w: &IntWeight,
        count: usize,
    ) -> Result<(), StreamError> {
        for _ in 0..count {
            self.push(lp.layer, DirectStreamSketch::build(lp, w, &SeedSource::OsEntropy)?);
        }
        Ok(())
    }

    pub fn remaining(&self, layer: u64) -> usize {
        self.stock.get(&layer).map_or(0, Vec::len)
    }
}

impl SketchSupply for SketchStock {
    fn fresh_sketch(&mut self, lp: &StreamLayerParams) -> Result<DirectStreamSketch, String> {
        self.stock
            .get_mut(&lp.layer)
            .and_then(Vec::pop)
            .ok_or_else(|| format!("sketch stock for layer {} is exhausted", lp.layer))
    }
}

#[derive(Clone, Debug)]
pub struct FailoverConfig {
    pub params: StreamParams,
    pub crs: Digest,
    pub rows: usize,
    pub channel: [u8; 32],
    pub model_id: u64,
    pub fee: u64,
    /// Slots a receipt's `issued_slot` may trail the slot the client observes.
    pub max_skew: u64,
    /// Hard per-attempt deadline; a worker that misses it becomes suspect.
    pub deadline: Duration,
    /// How long a transiently failed worker stays out before a reconnect and fresh stage can re-admit it.
    pub suspect_cooldown: Duration,
    /// Launch the next worker in parallel once the newest attempt has run this long (the
    /// primary's p95). `None` fails over only on a fault or the hard deadline.
    pub hedge_after: Option<Duration>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuarantineReason {
    /// `b*` failed the sketch under a receipt that binds the client's query, and recomputing
    /// `Y + H' ksk_b` from the public commitments located a wrong cell (slashable).
    SketchReject,
    /// The receipt does not bind this worker, model, matrix, or the client's `QAUTH` and `b*`.
    ReceiptRejected(String),
    /// The response failed the shape or mask-digest check.
    Malformed(StreamReject),
    WorkerError(String),
    StageFailed(String),
    Timeout,
    /// The sketch rejected `b*` and public recomputation was incomplete. This is neither slashable nor
    /// exonerating and is not a terminal quarantine: the judgement remains retryable.
    Unjudged,
    /// The receipt is valid except that its `issued_slot` lies outside `max_skew` of the client's
    /// slot even after a slot refresh. Transient: a clock disagreement, not a protocol fault.
    SlotSkew,
    /// [`MAX_SUSPECT_STRIKES`] transient failures in one failure episode without a verified answer.
    Flapping { strikes: u32 },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AttemptOutcome {
    Served,
    /// A transient transport, staging, or deadline failure; the worker can be re-admitted after cooldown.
    Suspect(QuarantineReason),
    /// A permanent protocol or cryptographic failure.
    Quarantined(QuarantineReason),
    /// The sketch rejected `b*`; the worker is suspended until [`GrieflessStreamWorkerPool::judge`]
    /// recomputes the response (between tokens, or at once when no other worker is live).
    AwaitingJudgement,
    /// Judged: `b*` matches the public recomputation in every cell, so the sketch was bad. The
    /// worker is exonerated and may be asked again under a fresh session and sketch.
    SketchFault,
    /// Still running when another worker's answer was accepted; the worker is moved to the back.
    HedgeLost,
}

#[derive(Clone, Debug)]
pub struct AttemptRecord<S: StreamAuthScheme = L1Ed25519Auth> {
    pub worker: S::WorkerKey,
    pub session_id: u64,
    pub layer: u64,
    /// The `QAUTH` roots of this attempt: distinct per attempt because each uses a fresh session.
    pub query_root: [u8; 32],
    pub ksk_root: [u8; 32],
    /// The session was a prestaged spare (no keygen or upload on the critical path).
    pub warm: bool,
    pub outcome: AttemptOutcome,
}

#[derive(Debug, Error)]
pub enum FailoverError<S: StreamAuthScheme = L1Ed25519Auth> {
    #[error("layer {0} is not registered with the pool")]
    UnknownLayer(u64),
    #[error("activation shape differs from the pool's rows")]
    Shape,
    #[error("stream session: {0:?}")]
    Session(StreamError),
    #[error("QAUTH: {0}")]
    Auth(String),
    #[error("model commitments: {0}")]
    Commitments(String),
    #[error("sketch supply: {0}")]
    SketchSupply(String),
    #[error("no live worker answered the projection ({} attempts)", attempts.len())]
    NoLiveWorker { attempts: Vec<AttemptRecord<S>> },
}

/// What the pool keeps of a rejected response: enough to open a `Dispute58` against the worker.
#[derive(Clone)]
pub struct SlashEvidence<S: StreamAuthScheme = L1Ed25519Auth> {
    pub worker: S::WorkerKey,
    pub layer: u64,
    /// The first cell whose `b*` differs from the public recomputation.
    pub row: usize,
    pub col: usize,
    pub receipt: S::Receipt,
    pub auth: S::QueryAuth,
    pub query: StreamQuery,
    pub upload: Vec<KskUpload>,
    pub resp: StreamResponse,
}

/// A located fault and the `OPEN_BOND_DISPUTE` arguments for it.
pub struct Dispute58Bundle {
    pub row: usize,
    pub col: usize,
    pub open: OpenBondDisputeArgs,
}

impl<S: StreamAuthScheme> SlashEvidence<S> {
    pub fn challenger<'a>(
        &self,
        model: &'a StreamModelCommitments,
    ) -> Result<StreamDisputeChallenger<'a>, String> {
        StreamDisputeChallenger::new(model, &self.query, &self.upload, &self.resp)
    }
}

impl SlashEvidence<L1Ed25519Auth> {
    /// The `OPEN_BOND_DISPUTE` arguments for the located cell, with its `b*` opening.
    pub fn package(&self, model: &StreamModelCommitments) -> Result<Dispute58Bundle, String> {
        let chal = self.challenger(model)?;
        let open = chal.build_open_bond_args(&self.receipt, &self.auth, self.row, self.col, None, None, true);
        Ok(Dispute58Bundle { row: self.row, col: self.col, open })
    }
}

impl SlashEvidence<WorkerEd448Auth> {
    /// Strict cryptographic admissibility check on captured Ed448 worker slash evidence:
    /// verifies worker Ed448 signature, client Ed448 `QAUTH` signature, `(query_root, ksk_root,
    /// b_star_root)` parity with `(query, upload, resp)`, worker key binding, and slot freshness.
    pub fn verify_admissibility(&self, observed_slot: u64, max_skew: u64) -> Result<(), String> {
        if self.receipt.worker.0 != self.worker {
            return Err("WorkerStreamReceipt worker key mismatch against evidence slot".into());
        }
        let b_root = self
            .resp
            .dispute58_b_star_root()
            .ok_or_else(|| "non-canonical or empty StreamResponse b*".to_string())?;
        self.receipt
            .verify_against_client_auth(&self.auth, &b_root, observed_slot, max_skew)
            .map_err(|e| e.to_string())?;
        let q_root = self
            .query
            .dispute58_query_root()
            .ok_or_else(|| "non-canonical query residues in evidence".to_string())?;
        if q_root != self.auth.query_root {
            return Err("evidence query_root mismatch against signed Ed448 QAUTH".into());
        }
        let k_root = ksk_upload_dispute58_root(&self.upload)
            .ok_or_else(|| "non-canonical KSK residues in evidence".to_string())?;
        if k_root != self.auth.ksk_root {
            return Err("evidence ksk_root mismatch against signed Ed448 QAUTH".into());
        }
        Ok(())
    }
}

#[derive(Default)]
pub struct PendingSlashOutbox<S: StreamAuthScheme = L1Ed25519Auth> {
    entries: Vec<SlashEvidence<S>>,
}

impl<S: StreamAuthScheme> PendingSlashOutbox<S> {
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = &SlashEvidence<S>> {
        self.entries.iter()
    }

    pub fn drain(&mut self) -> Vec<SlashEvidence<S>> {
        std::mem::take(&mut self.entries)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FailoverStats {
    pub projections: u64,
    /// Projections answered by a worker other than the first one asked.
    pub failovers: u64,
    /// Projections that returned an error to the caller.
    pub user_visible_aborts: u64,
    pub sessions_cold: u64,
    pub sessions_warm: u64,
    /// Galois-key bytes staged at workers.
    pub upload_bytes: u64,
    /// Query bytes sent to workers.
    pub query_bytes: u64,
    pub sketches_retired: u64,
    /// Sketch rejects of a `b*` the public recomputation found correct.
    pub sketch_faults: u64,
    /// Secret-key reads performed across verified decryptions.
    pub sk_reads: u64,
    /// Secret-key reads performed on rejected responses (must stay 0!).
    pub rejected_sk_reads: u64,
    /// Receipts that failed only the slot window and triggered a slot refresh.
    pub slot_refreshes: u64,
}

/// A projection answered and verified.
pub struct Projection<S: StreamAuthScheme = L1Ed25519Auth> {
    pub output: Vec<i64>,
    /// The serving worker's verified receipt bound to the sketch pass over the same response:
    /// the capability a payer consumes to pay this projection's fee, once.
    pub payment: VerifiedPayment,
    pub worker: S::WorkerKey,
    pub attempts: Vec<AttemptRecord<S>>,
    pub elapsed: Duration,
}

struct StagedSession {
    id: u64,
    session: StreamSession,
    used_layers: BTreeSet<u64>,
}

enum WorkerState {
    Live,
    AwaitingJudgement,
    Suspect {
        reason: QuarantineReason,
        since: Instant,
    },
    Quarantined(QuarantineReason),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WorkerStatus {
    Live,
    AwaitingJudgement,
    Suspect(QuarantineReason),
    Quarantined(QuarantineReason),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// A located wrong cell; the evidence is in the outbox and the worker is quarantined.
    Convicted { row: usize, col: usize },
    /// Every cell matched: the sketch was bad and the worker is live again.
    SketchFault,
    /// No wrong cell was located, but some cell could not be recomputed from the public commitments.
    /// That is not agreement: the worker remains awaiting judgement without evidence and retries later.
    Unjudged,
    /// The judgement itself failed. It was moved to the back of the queue and remains retryable.
    JudgeError(String),
}

#[derive(Clone, Debug)]
pub struct JudgementRecord<S: StreamAuthScheme = L1Ed25519Auth> {
    pub worker: S::WorkerKey,
    pub session_id: u64,
    pub layer: u64,
    pub verdict: Verdict,
}

struct PendingJudgement<S: StreamAuthScheme> {
    slot: usize,
    session_id: u64,
    layer: u64,
    receipt: S::Receipt,
    auth: S::QueryAuth,
    query: StreamQuery,
    upload: Vec<KskUpload>,
    resp: StreamResponse,
}

enum LaneCmd<S: StreamAuthScheme> {
    Stage {
        session_id: u64,
        upload: Vec<KskUpload>,
        done: Arc<AtomicBool>,
        reply: mpsc::Sender<Result<(), String>>,
    },
    Query {
        attempt_id: usize,
        session_id: u64,
        query: Arc<StreamQuery>,
        auth: S::QueryAuth,
        done: Arc<AtomicBool>,
        reply: mpsc::Sender<Reply<S>>,
    },
}

struct AbandonedOp {
    done: Arc<AtomicBool>,
    deadline: Instant,
}

struct WorkerSlot<S: StreamAuthScheme> {
    worker: Arc<dyn StreamWorker<S>>,
    key: S::WorkerKey,
    /// Captured once with `key`: what every receipt of this worker is verified against.
    mldsa44_pin: [u8; 32],
    state: WorkerState,
    staged: Option<StagedSession>,
    /// Persistent single-worker dispatch channel (eliminates per-projection OS thread creation).
    lane: Option<mpsc::Sender<LaneCmd<S>>>,
    /// In-flight abandoned work (e.g. a lost hedge) still executing on this worker's lane.
    abandoned: Option<AbandonedOp>,
    /// Transient failures in the current episode; reset by a verified answer or quiet-period decay.
    strikes: u32,
    /// Last transient failure or active recovery, retained across re-admission so idle standby
    /// strikes can age out.
    last_strike: Option<Instant>,
}

impl<S: StreamAuthScheme> WorkerSlot<S> {
    fn decay_strikes(&mut self, cooldown: Duration, now: Instant) {
        // Zero cooldown requests immediate retry, not instantaneous expiry of the failure history.
        if cooldown.is_zero() || matches!(self.state, WorkerState::Quarantined(_)) {
            return;
        }
        if self
            .last_strike
            .is_some_and(|at| now.saturating_duration_since(at) >= strike_decay_window(cooldown))
        {
            self.strikes = 0;
            self.last_strike = None;
        }
    }

    fn stage_succeeded(&mut self, cooldown: Duration, started: Instant) {
        if matches!(self.state, WorkerState::Quarantined(_)) {
            return;
        }
        // Only idle time before this staging attempt counts as quiet. A slow active recovery cannot
        // decay its own recent failure streak merely by taking longer than the decay window.
        self.decay_strikes(cooldown, started);
        if self.strikes > 0 {
            self.last_strike = Some(Instant::now());
        }
    }

    fn verified_answer(&mut self) {
        self.strikes = 0;
        self.last_strike = None;
    }
    fn ensure_lane(&mut self) -> &mpsc::Sender<LaneCmd<S>> {
        if self.lane.is_none() {
            let (tx, rx) = mpsc::channel::<LaneCmd<S>>();
            let worker = Arc::clone(&self.worker);
            thread::spawn(move || {
                while let Ok(cmd) = rx.recv() {
                    match cmd {
                        LaneCmd::Stage { session_id, upload, done, reply } => {
                            let res = worker.stage(session_id, &upload);
                            done.store(true, Ordering::Release);
                            let _ = reply.send(res);
                        }
                        LaneCmd::Query { attempt_id, session_id, query, auth, done, reply } => {
                            let res = worker.query(session_id, &query, &auth);
                            done.store(true, Ordering::Release);
                            let _ = reply.send((attempt_id, res));
                        }
                    }
                }
            });
            self.lane = Some(tx);
        }
        self.lane.as_ref().expect("lane initialized")
    }
}

type CommitmentLoader = Box<dyn Fn() -> Result<Arc<StreamModelCommitments>, String> + Send + Sync>;

enum LayerModel {
    Ready(Arc<StreamModelCommitments>),
    Lazy(CommitmentLoader),
}

struct PoolLayer {
    lp: StreamLayerParams,
    mask: StreamMaskPublic,
    model: LayerModel,
}

impl PoolLayer {
    fn get_model(&mut self) -> Result<Arc<StreamModelCommitments>, String> {
        match &self.model {
            LayerModel::Ready(m) => Ok(Arc::clone(m)),
            LayerModel::Lazy(loader) => {
                let built = loader()?;
                self.model = LayerModel::Ready(Arc::clone(&built));
                Ok(built)
            }
        }
    }
}

struct Attempt<S: StreamAuthScheme> {
    id: usize,
    slot: usize,
    staged: StagedSession,
    pending: StreamPending,
    query: Arc<StreamQuery>,
    auth: S::QueryAuth,
    done: Arc<AtomicBool>,
    launched: Instant,
    warm: bool,
}

type Reply<S> = (usize, Result<WorkerReply<S>, String>);

/// Primary plus ordered standbys for one model.
pub struct GrieflessStreamWorkerPool<S: StreamAuthScheme = L1Ed25519Auth> {
    cfg: FailoverConfig,
    client_sk: S::ClientSk,
    workers: Vec<WorkerSlot<S>>,
    /// Preference order over `workers`; demoted workers move to the back.
    order: Vec<usize>,
    layers: BTreeMap<u64, PoolLayer>,
    sketches: BTreeMap<u64, DirectStreamSketch>,
    supply: Box<dyn SketchSupply>,
    outbox: PendingSlashOutbox<S>,
    judgements: VecDeque<PendingJudgement<S>>,
    next_seq: u64,
    next_session: u64,
    stats: FailoverStats,
    slot_clock: Option<SlotClock>,
}

impl<S: StreamAuthScheme> GrieflessStreamWorkerPool<S> {
    /// `workers[0]` is the primary, the rest are standbys in order.
    pub fn new(
        cfg: FailoverConfig,
        client_sk: S::ClientSk,
        workers: Vec<Arc<dyn StreamWorker<S>>>,
        supply: Box<dyn SketchSupply>,
    ) -> Self {
        let order = (0..workers.len()).collect();
        let workers = workers
            .into_iter()
            .map(|worker| WorkerSlot {
                key: worker.worker_key(),
                mldsa44_pin: worker.mldsa44_pin(),
                worker,
                state: WorkerState::Live,
                staged: None,
                lane: None,
                abandoned: None,
                strikes: 0,
                last_strike: None,
            })
            .collect();
        Self {
            cfg,
            client_sk,
            workers,
            order,
            layers: BTreeMap::new(),
            sketches: BTreeMap::new(),
            supply,
            outbox: PendingSlashOutbox::default(),
            judgements: VecDeque::new(),
            next_seq: 1,
            next_session: 1,
            stats: FailoverStats::default(),
            slot_clock: None,
        }
    }

    /// Read the observed slot from `clock` on every attempt instead of the caller's `slot`
    /// argument (which then only raises the clock).
    pub fn set_slot_clock(&mut self, clock: SlotClock) {
        self.slot_clock = Some(clock);
    }

    pub fn slot_clock(&self) -> Option<&SlotClock> {
        self.slot_clock.as_ref()
    }

    /// The `QAUTH` sequence number the next attempt signs. Persist it with the channel so a
    /// restarted client never reuses `(channel, seq)`.
    pub fn next_seq(&self) -> u64 {
        self.next_seq
    }

    /// Continue the channel's sequence from `seq` (a persisted [`Self::next_seq`]). Never moves the
    /// counter backward.
    pub fn resume_seq(&mut self, seq: u64) {
        self.next_seq = self.next_seq.max(seq);
    }

    /// The slot to sign and verify against now: the live clock (raised to `hint`), or `hint`.
    fn live_slot(&self, hint: u64) -> u64 {
        match &self.slot_clock {
            Some(c) => {
                c.observe(hint);
                c.now()
            }
            None => hint,
        }
    }

    /// Register a layer with its public mask and the `Dispute58` commitments (`W` and `H'_W`
    /// trees) a sketch reject is judged against.
    pub fn add_layer(&mut self, lp: StreamLayerParams, mask: StreamMaskPublic, model: Arc<StreamModelCommitments>) {
        self.layers.insert(lp.layer, PoolLayer { lp, mask, model: LayerModel::Ready(model) });
    }

    /// Register a layer whose `Dispute58` `(W, H'_W)` commitments are materialized lazily on the
    /// first sketch rejection (avoiding eager multi-GB `H'_W` materialization on large multi-layer
    /// models along the honest path).
    pub fn add_layer_lazy(
        &mut self,
        lp: StreamLayerParams,
        mask: StreamMaskPublic,
        loader: impl Fn() -> Result<Arc<StreamModelCommitments>, String> + Send + Sync + 'static,
    ) {
        self.layers.insert(lp.layer, PoolLayer { lp, mask, model: LayerModel::Lazy(Box::new(loader)) });
    }

    /// Quarantine worker slot `index` externally (for example, if it refuses layer registration
    /// during startup) while keeping all remaining standbys live.
    pub fn quarantine_worker(&mut self, index: usize, reason: QuarantineReason) {
        if index < self.workers.len() {
            self.quarantine(index, reason);
        }
    }

    /// Current status of worker slot `index` (in construction order, matching [`Self::quarantine_worker`]).
    pub fn worker_status(&self, index: usize) -> Option<WorkerStatus> {
        let w = self.workers.get(index)?;
        Some(match &w.state {
            WorkerState::Live => WorkerStatus::Live,
            WorkerState::AwaitingJudgement => WorkerStatus::AwaitingJudgement,
            WorkerState::Suspect { reason, .. } => WorkerStatus::Suspect(reason.clone()),
            WorkerState::Quarantined(r) => WorkerStatus::Quarantined(r.clone()),
        })
    }

    /// Update the active session row count (e.g., between multi-token prefill and single-token
    /// decode). Drops staged warm spares with mismatched row counts while preserving worker roster,
    /// quarantines, sketches, monotonic sequence counter, and pending slash evidence.
    pub fn set_rows(&mut self, rows: usize) {
        if self.cfg.rows == rows {
            return;
        }
        self.cfg.rows = rows;
        for w in &mut self.workers {
            if w.staged.as_ref().is_some_and(|s| s.session.rows() != rows) {
                if let Some(old) = w.staged.take() {
                    w.worker.drop_session(old.id);
                }
            }
        }
    }

    pub fn config(&self) -> &FailoverConfig {
        &self.cfg
    }

    pub fn pending_judgements(&self) -> usize {
        self.judgements.len()
    }

    pub fn stats(&self) -> FailoverStats {
        self.stats
    }

    pub fn outbox(&self) -> &PendingSlashOutbox<S> {
        &self.outbox
    }

    pub fn outbox_mut(&mut self) -> &mut PendingSlashOutbox<S> {
        &mut self.outbox
    }

    /// Reap completed abandoned operations and mark any abandoned operation that missed its hard
    /// deadline as `Suspect(Timeout)`.
    fn reap_abandoned(&mut self) {
        let now = Instant::now();
        let mut timed_out = Vec::new();
        for (i, w) in self.workers.iter_mut().enumerate() {
            if let Some(ref ab) = w.abandoned {
                if ab.done.load(Ordering::Acquire) {
                    w.abandoned = None;
                } else if now >= ab.deadline {
                    w.abandoned = None;
                    if matches!(w.state, WorkerState::Live) {
                        timed_out.push(i);
                    }
                }
            }
        }
        for i in timed_out {
            self.quarantine(i, QuarantineReason::Timeout);
        }
    }

    /// Workers in current preference order with their status.
    pub fn roster(&self) -> Vec<(S::WorkerKey, WorkerStatus)> {
        self.order
            .iter()
            .map(|&i| {
                let w = &self.workers[i];
                let st = match &w.state {
                    WorkerState::Live => WorkerStatus::Live,
                    WorkerState::AwaitingJudgement => WorkerStatus::AwaitingJudgement,
                    WorkerState::Suspect { reason, .. } => WorkerStatus::Suspect(reason.clone()),
                    WorkerState::Quarantined(r) => WorkerStatus::Quarantined(r.clone()),
                };
                (w.key, st)
            })
            .collect()
    }

    /// Judge every suspended worker: recompute each rejected response's `Y + H' ksk_b` from the
    /// public commitments, exactly as the `Dispute58` court does. A located wrong cell convicts
    /// (outbox + quarantine); a response correct in every cell exonerates the worker. If no wrong cell
    /// is located but some cell cannot be recomputed, [`Verdict::Unjudged`] keeps the worker awaiting
    /// judgement and retries later. Failed and incomplete judgements move to the back without
    /// preventing later judgements from running.
    pub fn judge(&mut self) -> Result<Vec<JudgementRecord<S>>, FailoverError<S>> {
        Ok(self.judge_slots().into_iter().map(|(_, r)| r).collect())
    }

    fn judge_slots(&mut self) -> Vec<(usize, JudgementRecord<S>)> {
        let pending = self.judgements.len();
        let mut out = Vec::with_capacity(pending);
        for _ in 0..pending {
            let Some(j) = self.judgements.pop_front() else {
                break;
            };
            let slot = j.slot;
            let session_id = j.session_id;
            let layer = j.layer;
            let worker = self.workers[slot].key;
            let located_res: Result<(Option<(usize, usize)>, bool), FailoverError<S>> = (|| {
                let model = self
                    .layers
                    .get_mut(&j.layer)
                    .ok_or(FailoverError::UnknownLayer(j.layer))?
                    .get_model()
                    .map_err(FailoverError::Commitments)?;
                let chal = StreamDisputeChallenger::new(&model, &j.query, &j.upload, &j.resp)
                    .map_err(FailoverError::Commitments)?;
                let dim_n = model.dim_n;
                let total_cells = j.query.rows * dim_n;
                // Parallel deterministic scan: returns the exact lowest (row, col) disagreeing cell among
                // the cells that recompute, and records whether any cell did not.
                let unknown = AtomicBool::new(false);
                let found = (0..total_cells).into_par_iter().find_map_first(|idx| {
                    let row = idx / dim_n;
                    let col = idx % dim_n;
                    match (chal.honest_y_cell(row, col), chal.honest_packing_cell(row, col)) {
                        (Some(y_h), Some(p_h)) => (chal.b_star[idx] != addq58(y_h, p_h)).then_some((row, col)),
                        _ => {
                            unknown.store(true, Ordering::Release);
                            None
                        }
                    }
                });
                Ok((found, unknown.load(Ordering::Acquire)))
            })();
            let (located, unknown) = match located_res {
                Ok(v) => v,
                Err(e) => {
                    let record = JudgementRecord {
                        worker,
                        session_id,
                        layer,
                        verdict: Verdict::JudgeError(e.to_string()),
                    };
                    out.push((slot, record));
                    self.judgements.push_back(j);
                    continue;
                }
            };
            let verdict = match located {
                Some((row, col)) => {
                    self.outbox.entries.push(SlashEvidence {
                        worker,
                        layer,
                        row,
                        col,
                        receipt: j.receipt,
                        auth: j.auth,
                        query: j.query,
                        upload: j.upload,
                        resp: j.resp,
                    });
                    self.quarantine(slot, QuarantineReason::SketchReject);
                    Verdict::Convicted { row, col }
                }
                None if unknown => {
                    // Incomplete public recomputation is fail-closed but retryable: keep the worker
                    // suspended and move this judgement behind the other pending entries. A worker
                    // quarantined meanwhile stays quarantined.
                    if !matches!(self.workers[slot].state, WorkerState::Quarantined(_)) {
                        self.workers[slot].state = WorkerState::AwaitingJudgement;
                    }
                    self.judgements.push_back(j);
                    Verdict::Unjudged
                }
                None => {
                    self.stats.sketch_faults += 1;
                    // Exonerates this response only: a worker quarantined since (another conviction,
                    // flapping, an external quarantine) is not brought back.
                    if matches!(self.workers[slot].state, WorkerState::AwaitingJudgement) {
                        self.workers[slot].state = WorkerState::Live;
                    }
                    Verdict::SketchFault
                }
            };
            out.push((slot, JudgementRecord { worker, session_id, layer, verdict }));
        }
        out
    }

    /// Between tokens: give every live idle worker an unused staged session in parallel under
    /// `cfg.deadline`, replacing sessions that already encrypted a layer. A standby that hangs
    /// during staging becomes suspect on timeout rather than blocking the pool. Due suspects first
    /// reconnect and stage a fresh session before re-admission. Returns upload bytes.
    pub fn prepare(&mut self) -> Result<u64, FailoverError<S>> {
        if self.cfg.rows == 0 {
            return Err(FailoverError::Shape);
        }
        self.reap_abandoned();
        if let Some(c) = &self.slot_clock {
            c.maybe_refresh();
        }
        let before = self.stats.upload_bytes;
        self.recover_suspects()?;
        let mut need = Vec::new();
        for i in 0..self.workers.len() {
            if !matches!(self.workers[i].state, WorkerState::Live) {
                continue;
            }
            if self.workers[i].abandoned.is_some() {
                continue;
            }
            if self.workers[i]
                .staged
                .as_ref()
                .is_some_and(|s| s.used_layers.is_empty() && s.session.rows() == self.cfg.rows)
            {
                continue;
            }
            if let Some(old) = self.workers[i].staged.take() {
                self.workers[i].worker.drop_session(old.id);
            }
            need.push(i);
        }
        if need.is_empty() {
            return Ok(self.stats.upload_bytes - before);
        }

        let params = self.cfg.params;
        let crs = self.cfg.crs;
        let rows = self.cfg.rows;
        let sessions: Result<Vec<(usize, StreamSession)>, FailoverError<S>> = if need.len() == 1 {
            let s = StreamSession::new(&params, &crs, rows, &SeedSource::OsEntropy)
                .map_err(FailoverError::Session)?;
            Ok(vec![(need[0], s)])
        } else {
            need.into_par_iter()
                .map(|i| {
                    let s = StreamSession::new(&params, &crs, rows, &SeedSource::OsEntropy)
                        .map_err(FailoverError::Session)?;
                    Ok((i, s))
                })
                .collect()
        };
        let sessions = sessions?;

        if sessions.len() == 1 {
            let (i, session) = sessions.into_iter().next().unwrap();
            let id = self.next_session;
            self.next_session += 1;
            let upload = session.upload().to_vec();
            let done = Arc::new(AtomicBool::new(false));
            let (stx, srx) = mpsc::channel::<Result<(), String>>();
            let stage_started = Instant::now();
            let lane = self.workers[i].ensure_lane().clone();
            if lane
                .send(LaneCmd::Stage { session_id: id, upload, done, reply: stx })
                .is_err()
            {
                self.quarantine(i, QuarantineReason::StageFailed("worker lane closed".into()));
                return Ok(0);
            }
            match srx.recv_timeout(self.cfg.deadline) {
                Ok(Ok(())) => {
                    self.stats.upload_bytes += session.upload_bytes() as u64;
                    self.workers[i].stage_succeeded(self.cfg.suspect_cooldown, stage_started);
                    self.workers[i].staged = Some(StagedSession { id, session, used_layers: BTreeSet::new() });
                }
                Ok(Err(e)) => self.quarantine(i, QuarantineReason::StageFailed(e)),
                Err(_) => self.quarantine(i, QuarantineReason::Timeout),
            }
            return Ok(self.stats.upload_bytes - before);
        }

        let (tx, rx) = mpsc::channel::<(usize, Result<(), String>)>();
        let mut pending: BTreeMap<usize, (u64, StreamSession)> = BTreeMap::new();
        let started = Instant::now();
        let helper_timeout = self.cfg.deadline + Duration::from_secs(1);
        for (i, session) in sessions {
            let id = self.next_session;
            self.next_session += 1;
            let upload = session.upload().to_vec();
            let done = Arc::new(AtomicBool::new(false));
            let (stx, srx) = mpsc::channel::<Result<(), String>>();
            let tx_c = tx.clone();
            let lane = self.workers[i].ensure_lane().clone();
            if lane
                .send(LaneCmd::Stage { session_id: id, upload, done, reply: stx })
                .is_err()
            {
                self.quarantine(i, QuarantineReason::StageFailed("worker lane closed".into()));
                continue;
            }
            pending.insert(i, (id, session));
            thread::spawn(move || {
                let r = srx
                    .recv_timeout(helper_timeout)
                    .unwrap_or_else(|_| Err("worker lane disconnected or stage forwarding timed out".into()));
                let _ = tx_c.send((i, r));
            });
        }
        drop(tx);

        let hard = started + self.cfg.deadline;
        while !pending.is_empty() {
            let rem = hard.saturating_duration_since(Instant::now());
            match rx.recv_timeout(rem) {
                Ok((i, Ok(()))) => {
                    if let Some((id, session)) = pending.remove(&i) {
                        self.stats.upload_bytes += session.upload_bytes() as u64;
                        self.workers[i].stage_succeeded(self.cfg.suspect_cooldown, started);
                        self.workers[i].staged = Some(StagedSession { id, session, used_layers: BTreeSet::new() });
                    }
                }
                Ok((i, Err(e))) => {
                    pending.remove(&i);
                    self.quarantine(i, QuarantineReason::StageFailed(e));
                }
                Err(_) => break,
            }
        }
        for (i, _) in pending {
            self.quarantine(i, QuarantineReason::Timeout);
        }
        Ok(self.stats.upload_bytes - before)
    }

    /// Run one projection of `x` (`rows x k`) through `layer`, failing over until a worker's answer
    /// verifies or no live worker is left. `slot` is the chain slot the client observes.
    pub fn project(&mut self, layer: u64, x: &[i8], slot: u64) -> Result<Projection<S>, FailoverError<S>> {
        let started = Instant::now();
        if self.cfg.rows == 0 {
            return Err(FailoverError::Shape);
        }
        let lp = self.layers.get(&layer).ok_or(FailoverError::UnknownLayer(layer))?.lp;
        if x.len() != self.cfg.rows * lp.k {
            return Err(FailoverError::Shape);
        }
        lp.check_window(x).map_err(FailoverError::Session)?;
        self.reap_abandoned();
        self.recover_suspects()?;
        self.stats.projections += 1;
        let result = self.run(&lp, x, slot, started);
        if result.is_err() {
            self.stats.user_visible_aborts += 1;
        }
        result
    }

    fn cleanup_inflight(&mut self, inflight: &mut Vec<Attempt<S>>) {
        for a in inflight.drain(..) {
            self.workers[a.slot].worker.drop_session(a.staged.id);
            if matches!(self.workers[a.slot].state, WorkerState::Live) {
                self.workers[a.slot].abandoned = Some(AbandonedOp {
                    done: a.done,
                    deadline: a.launched + self.cfg.deadline,
                });
            }
        }
    }

    fn run(
        &mut self,
        lp: &StreamLayerParams,
        x: &[i8],
        slot: u64,
        started: Instant,
    ) -> Result<Projection<S>, FailoverError<S>> {
        self.ensure_sketch(lp)?;
        let (tx, rx) = mpsc::channel::<Reply<S>>();
        let mut tried = BTreeSet::new();
        let mut inflight: Vec<Attempt<S>> = Vec::new();
        let mut records = Vec::new();
        let mut next_id = 0usize;
        loop {
            self.reap_abandoned();
            if inflight.is_empty() {
                self.recover_suspects()?;
            }
            if inflight.is_empty()
                && !self.launch_next(lp, x, slot, &tx, &mut tried, &mut inflight, &mut records, &mut next_id)?
            {
                if !self.judgements.is_empty() {
                    // Out of workers: judge each suspended worker once. Errors and incomplete
                    // recomputations stay queued without blocking another worker's exoneration.
                    let mut retry = false;
                    for (wslot, j) in self.judge_slots() {
                        let outcome = match j.verdict {
                            Verdict::Convicted { .. } => AttemptOutcome::Quarantined(QuarantineReason::SketchReject),
                            Verdict::SketchFault => {
                                tried.remove(&wslot);
                                retry = true;
                                AttemptOutcome::SketchFault
                            }
                            Verdict::Unjudged => AttemptOutcome::AwaitingJudgement,
                            Verdict::JudgeError(_) => continue,
                        };
                        if let Some(r) = records.iter_mut().find(|r| r.session_id == j.session_id && r.worker == j.worker) {
                            r.outcome = outcome;
                        }
                    }
                    if retry {
                        continue;
                    }
                }
                // If an untried live worker is still draining an earlier lost hedge within its deadline,
                // wait briefly for it to finish (or time out and get quarantined) rather than aborting early.
                let earliest_abandoned = self
                    .order
                    .iter()
                    .copied()
                    .filter(|i| !tried.contains(i) && matches!(self.workers[*i].state, WorkerState::Live))
                    .filter_map(|i| self.workers[i].abandoned.as_ref().map(|ab| ab.deadline))
                    .min();
                if let Some(dl) = earliest_abandoned {
                    let wait = dl.saturating_duration_since(Instant::now()).min(Duration::from_millis(5));
                    if !wait.is_zero() {
                        thread::sleep(wait);
                    }
                    continue;
                }
                return Err(FailoverError::NoLiveWorker { attempts: records });
            }
            let hard = inflight
                .iter()
                .map(|a| a.launched + self.cfg.deadline)
                .min()
                .expect("an attempt is in flight");
            let hedge = self
                .cfg
                .hedge_after
                .filter(|_| self.untried_live(&tried))
                .map(|h| inflight.iter().map(|a| a.launched).max().expect("in flight") + h);
            let wake = hedge.map_or(hard, |h| h.min(hard));
            match rx.recv_timeout(wake.saturating_duration_since(Instant::now())) {
                Ok((id, result)) => {
                    let Some(pos) = inflight.iter().position(|a| a.id == id) else {
                        continue;
                    };
                    let attempt = inflight.swap_remove(pos);
                    let (record, output) = match self.settle(lp, attempt, result, slot) {
                        Ok(v) => v,
                        Err(e) => {
                            self.cleanup_inflight(&mut inflight);
                            return Err(e);
                        }
                    };
                    let served = record.outcome == AttemptOutcome::Served;
                    let worker = record.worker;
                    records.push(record);
                    if let (true, Some((output, payment))) = (served, output) {
                        for loser in inflight.drain(..) {
                            self.workers[loser.slot].worker.drop_session(loser.staged.id);
                            self.workers[loser.slot].abandoned = Some(AbandonedOp {
                                done: loser.done.clone(),
                                deadline: loser.launched + self.cfg.deadline,
                            });
                            self.demote(loser.slot);
                            records.push(Self::record(&self.workers[loser.slot], &loser, lp.layer, AttemptOutcome::HedgeLost));
                        }
                        if records.len() > 1 {
                            self.stats.failovers += 1;
                        }
                        return Ok(Projection { output, payment, worker, attempts: records, elapsed: started.elapsed() });
                    }
                }
                Err(_) => {
                    let now = Instant::now();
                    let mut i = 0;
                    while i < inflight.len() {
                        if now >= inflight[i].launched + self.cfg.deadline {
                            let a = inflight.swap_remove(i);
                            self.workers[a.slot].worker.drop_session(a.staged.id);
                            self.quarantine(a.slot, QuarantineReason::Timeout);
                            let outcome = self.failure_outcome(a.slot, QuarantineReason::Timeout);
                            records.push(Self::record(&self.workers[a.slot], &a, lp.layer, outcome));
                        } else {
                            i += 1;
                        }
                    }
                    if hedge.is_some_and(|h| now >= h) {
                        if let Err(e) =
                            self.launch_next(lp, x, slot, &tx, &mut tried, &mut inflight, &mut records, &mut next_id)
                        {
                            self.cleanup_inflight(&mut inflight);
                            return Err(e);
                        }
                    }
                }
            }
        }
    }

    fn untried_live(&self, tried: &BTreeSet<usize>) -> bool {
        self.order.iter().any(|i| {
            !tried.contains(i)
                && matches!(self.workers[*i].state, WorkerState::Live)
                && self.workers[*i].abandoned.is_none()
        })
    }

    fn record(w: &WorkerSlot<S>, a: &Attempt<S>, layer: u64, outcome: AttemptOutcome) -> AttemptRecord<S> {
        let (query_root, ksk_root) = S::auth_roots(&a.auth);
        AttemptRecord {
            worker: w.key,
            session_id: a.staged.id,
            layer,
            query_root,
            ksk_root,
            warm: a.warm,
            outcome,
        }
    }

    /// Key generation and deadline-bounded staging of one fresh session at worker `i`. The outer
    /// error is local (the client could not draw a session); the inner one is the worker refusing
    /// or timing out on the upload.
    fn stage_fresh(&mut self, i: usize) -> Result<Result<StagedSession, QuarantineReason>, FailoverError<S>> {
        let session = StreamSession::new(&self.cfg.params, &self.cfg.crs, self.cfg.rows, &SeedSource::OsEntropy)
            .map_err(FailoverError::Session)?;
        let id = self.next_session;
        self.next_session += 1;
        let upload = session.upload().to_vec();
        let done = Arc::new(AtomicBool::new(false));
        let (tx, rx) = mpsc::channel::<Result<(), String>>();
        let stage_started = Instant::now();
        let lane = self.workers[i].ensure_lane().clone();
        if lane
            .send(LaneCmd::Stage { session_id: id, upload, done, reply: tx })
            .is_err()
        {
            return Ok(Err(QuarantineReason::StageFailed("worker lane closed".into())));
        }
        match rx.recv_timeout(self.cfg.deadline) {
            Ok(Ok(())) => {
                self.stats.upload_bytes += session.upload_bytes() as u64;
                self.workers[i].stage_succeeded(self.cfg.suspect_cooldown, stage_started);
                Ok(Ok(StagedSession { id, session, used_layers: BTreeSet::new() }))
            }
            Ok(Err(e)) => Ok(Err(QuarantineReason::StageFailed(e))),
            Err(_) => Ok(Err(QuarantineReason::Timeout)),
        }
    }

    /// Launch the projection at the next untried live idle worker. `false` when none is left.
    #[allow(clippy::too_many_arguments)]
    fn launch_next(
        &mut self,
        lp: &StreamLayerParams,
        x: &[i8],
        slot: u64,
        tx: &mpsc::Sender<Reply<S>>,
        tried: &mut BTreeSet<usize>,
        inflight: &mut Vec<Attempt<S>>,
        records: &mut Vec<AttemptRecord<S>>,
        next_id: &mut usize,
    ) -> Result<bool, FailoverError<S>> {
        loop {
            let Some(i) = self.order.iter().copied().find(|i| {
                !tried.contains(i)
                    && matches!(self.workers[*i].state, WorkerState::Live)
                    && self.workers[*i].abandoned.is_none()
            }) else {
                return Ok(false);
            };
            tried.insert(i);
            let (staged, warm) = match self.workers[i].staged.take() {
                Some(s) if !s.used_layers.contains(&lp.layer) && s.session.rows() == self.cfg.rows => {
                    self.stats.sessions_warm += 1;
                    (s, true)
                }
                other => {
                    if let Some(old) = other {
                        self.workers[i].worker.drop_session(old.id);
                    }
                    match self.stage_fresh(i)? {
                        Ok(s) => {
                            self.stats.sessions_cold += 1;
                            (s, false)
                        }
                        Err(reason) => {
                            self.quarantine(i, reason.clone());
                            records.push(AttemptRecord {
                                worker: self.workers[i].key,
                                session_id: 0,
                                layer: lp.layer,
                                query_root: [0; 32],
                                ksk_root: [0; 32],
                                warm: false,
                                outcome: self.failure_outcome(i, reason),
                            });
                            continue;
                        }
                    }
                }
            };
            let (query, pending) = staged.session.encrypt(lp, x).map_err(FailoverError::Session)?;
            let seq = self.next_seq;
            self.next_seq += 1;
            let attempt_slot = self.live_slot(slot);
            let auth = S::sign_query_auth(
                self.cfg.channel,
                seq,
                &query,
                staged.session.upload(),
                attempt_slot,
                self.cfg.fee,
                &self.client_sk,
            )
            .map_err(FailoverError::Auth)?;
            let (query_root, ksk_root) = S::auth_roots(&auth);
            self.stats.query_bytes += query.wire_bytes() as u64;
            let id = *next_id;
            *next_id += 1;
            let query = Arc::new(query);
            let done = Arc::new(AtomicBool::new(false));
            let lane = self.workers[i].ensure_lane().clone();
            if lane
                .send(LaneCmd::Query {
                    attempt_id: id,
                    session_id: staged.id,
                    query: Arc::clone(&query),
                    auth: auth.clone(),
                    done: Arc::clone(&done),
                    reply: tx.clone(),
                })
                .is_err()
            {
                let reason = QuarantineReason::WorkerError("worker lane closed".into());
                self.quarantine(i, reason.clone());
                records.push(AttemptRecord {
                    worker: self.workers[i].key,
                    session_id: staged.id,
                    layer: lp.layer,
                    query_root,
                    ksk_root,
                    warm,
                    outcome: self.failure_outcome(i, reason),
                });
                continue;
            }
            inflight.push(Attempt { id, slot: i, staged, pending, query, auth, done, launched: Instant::now(), warm });
            return Ok(true);
        }
    }

    /// Check one reply: response shape & receipt binding first (reading no probe or secret),
    /// then the direct sketch, then decrypt.
    fn settle(
        &mut self,
        lp: &StreamLayerParams,
        a: Attempt<S>,
        result: Result<WorkerReply<S>, String>,
        slot: u64,
    ) -> Result<(AttemptRecord<S>, Option<(Vec<i64>, VerifiedPayment)>), FailoverError<S>> {
        let key = self.workers[a.slot].key;
        let mldsa44_pin = self.workers[a.slot].mldsa44_pin;
        let reply = match result {
            Ok(r) => r,
            Err(e) => return Ok((self.fail(lp, a, QuarantineReason::WorkerError(e)), None)),
        };
        if reply.resp.rows != a.query.rows
            || reply.resp.n_cols != lp.n_cols
            || reply.resp.b_star.len() != a.query.rows * lp.n_cols
        {
            return Ok((self.fail(lp, a, QuarantineReason::Malformed(StreamReject::Shape)), None));
        }
        let (r_worker, r_model_id, r_matrix_idx, r_m_rows) = S::receipt_header(&reply.receipt);
        if r_worker != key
            || r_model_id != self.cfg.model_id
            || u64::from(r_matrix_idx) != lp.layer
            || u64::from(r_m_rows) != a.query.rows as u64
        {
            return Ok((
                self.fail(
                    lp,
                    a,
                    QuarantineReason::ReceiptRejected("receipt names another worker, model, matrix or row count".into()),
                ),
                None,
            ));
        }
        let slot = self.live_slot(slot);
        let clock = self.slot_clock.clone().unwrap_or_else(|| SlotClock::manual(slot));
        let Ok(matrix_idx) = u32::try_from(lp.layer) else {
            return Ok((self.fail(lp, a, QuarantineReason::ReceiptRejected("layer id exceeds u32".into())), None));
        };
        let expected = ReceiptExpectation {
            expected_worker_pk: key,
            expected_model_id: self.cfg.model_id,
            expected_matrix_idx: matrix_idx,
            expected_m_rows: r_m_rows,
            non_zero_mldsa44_pin: mldsa44_pin,
            max_slot_skew: self.cfg.max_skew,
        };
        // Only a failure of the observed-slot window alone triggers a refresh (inside `verify`);
        // a worker still outside the window after it is suspect (transient), never quarantined.
        let verified = match VerifiedReceipt::verify(&reply.receipt, expected, &a.auth, &reply.resp, &clock) {
            Ok(v) => {
                if v.slot_refreshed() {
                    self.stats.slot_refreshes += 1;
                }
                v
            }
            Err(e) if e.slot_skew_only => {
                self.stats.slot_refreshes += 1;
                return Ok((self.fail(lp, a, QuarantineReason::SlotSkew), None));
            }
            Err(e) => return Ok((self.fail(lp, a, QuarantineReason::ReceiptRejected(e.reason)), None)),
        };
        let before_reads = a.staged.session.sk_reads();
        let verdict = {
            let layer = &self.layers[&lp.layer];
            let sketch = self.sketches.get(&lp.layer).expect("sketch ensured before launch");
            sketch_verify_direct(&a.staged.session, a.pending, &layer.lp, &reply.resp, &layer.mask, sketch)
        };
        let reads_delta = a.staged.session.sk_reads() - before_reads;
        let Attempt { mut staged, query, auth, warm, slot: wslot, .. } = a;
        let (query_root, ksk_root) = S::auth_roots(&auth);
        match verdict {
            Ok((output, sketch_pass)) => {
                let payment = match verified.bind_decrypted_output(sketch_pass) {
                    Ok(p) => p,
                    Err(e) => {
                        self.workers[wslot].worker.drop_session(staged.id);
                        let reason = QuarantineReason::ReceiptRejected(e.reason);
                        self.quarantine(wslot, reason.clone());
                        let record = AttemptRecord {
                            worker: key,
                            session_id: staged.id,
                            layer: lp.layer,
                            query_root,
                            ksk_root,
                            warm,
                            outcome: AttemptOutcome::Quarantined(reason),
                        };
                        return Ok((record, None));
                    }
                };
                self.stats.sk_reads += reads_delta;
                self.workers[wslot].verified_answer();
                staged.used_layers.insert(lp.layer);
                let record = AttemptRecord {
                    worker: key,
                    session_id: staged.id,
                    layer: lp.layer,
                    query_root,
                    ksk_root,
                    warm,
                    outcome: AttemptOutcome::Served,
                };
                self.workers[wslot].staged = Some(staged);
                Ok((record, Some((output, payment))))
            }
            Err(StreamReject::Direct) => {
                self.stats.rejected_sk_reads += reads_delta;
                // The sketch is spent either way. Whether the worker or the sketch was wrong is
                // judged later by recomputing as the court does; until then the worker is suspended.
                self.sketches.remove(&lp.layer);
                self.stats.sketches_retired += 1;
                self.workers[wslot].worker.drop_session(staged.id);
                self.workers[wslot].state = WorkerState::AwaitingJudgement;
                self.demote(wslot);
                let record = AttemptRecord {
                    worker: key,
                    session_id: staged.id,
                    layer: lp.layer,
                    query_root,
                    ksk_root,
                    warm,
                    outcome: AttemptOutcome::AwaitingJudgement,
                };
                let query = Arc::try_unwrap(query).unwrap_or_else(|arc| (*arc).clone());
                self.judgements.push_back(PendingJudgement {
                    slot: wslot,
                    session_id: staged.id,
                    receipt: reply.receipt,
                    auth,
                    query,
                    upload: staged.session.upload().to_vec(),
                    resp: reply.resp,
                    layer: lp.layer,
                });
                drop(staged);
                self.ensure_sketch(lp)?;
                Ok((record, None))
            }
            Err(reject) => {
                self.stats.rejected_sk_reads += reads_delta;
                let reason = QuarantineReason::Malformed(reject);
                self.workers[wslot].worker.drop_session(staged.id);
                self.quarantine(wslot, reason.clone());
                let record = AttemptRecord {
                    worker: key,
                    session_id: staged.id,
                    layer: lp.layer,
                    query_root,
                    ksk_root,
                    warm,
                    outcome: self.failure_outcome(wslot, reason),
                };
                Ok((record, None))
            }
        }
    }

    fn fail(&mut self, lp: &StreamLayerParams, a: Attempt<S>, reason: QuarantineReason) -> AttemptRecord<S> {
        self.workers[a.slot].worker.drop_session(a.staged.id);
        self.quarantine(a.slot, reason.clone());
        let outcome = self.failure_outcome(a.slot, reason);
        Self::record(&self.workers[a.slot], &a, lp.layer, outcome)
    }

    fn ensure_sketch(&mut self, lp: &StreamLayerParams) -> Result<(), FailoverError<S>> {
        if self.sketches.get(&lp.layer).is_some_and(|s| !s.is_retired()) {
            return Ok(());
        }
        let s = self.supply.fresh_sketch(lp).map_err(FailoverError::SketchSupply)?;
        self.sketches.insert(lp.layer, s);
        Ok(())
    }

    fn is_permanent(reason: &QuarantineReason) -> bool {
        matches!(
            reason,
            QuarantineReason::SketchReject
                | QuarantineReason::ReceiptRejected(_)
                | QuarantineReason::Malformed(_)
                | QuarantineReason::Flapping { .. }
        )
    }

    /// The outcome of a failed attempt of worker `i` after [`Self::quarantine`] recorded `reason`:
    /// the state it ended in (a strike may have made it [`QuarantineReason::Flapping`]).
    fn failure_outcome(&self, i: usize, reason: QuarantineReason) -> AttemptOutcome {
        match &self.workers[i].state {
            WorkerState::Quarantined(r) => AttemptOutcome::Quarantined(r.clone()),
            _ => AttemptOutcome::Suspect(reason),
        }
    }

    /// Re-admit only suspects whose cooldown (doubling per strike) elapsed and whose transport
    /// reconnect and fresh stage both succeed. A failed probe starts a new cooldown and adds a strike;
    /// re-admission keeps recent strikes until a verified answer, while old ones age out on staging.
    fn recover_suspects(&mut self) -> Result<(), FailoverError<S>> {
        let now = Instant::now();
        let cooldown = self.cfg.suspect_cooldown;
        let due: Vec<usize> = self
            .workers
            .iter()
            .enumerate()
            .filter_map(|(i, w)| match &w.state {
                WorkerState::Suspect { since, .. }
                    if now.saturating_duration_since(*since) >= suspect_cooldown(cooldown, w.strikes) =>
                {
                    Some(i)
                }
                _ => None,
            })
            .collect();
        for i in due {
            if let Err(e) = self.workers[i].worker.reconnect() {
                self.quarantine(i, QuarantineReason::WorkerError(format!("reconnect: {e}")));
                continue;
            }
            match self.stage_fresh(i)? {
                Ok(staged) => {
                    self.workers[i].staged = Some(staged);
                    self.workers[i].state = WorkerState::Live;
                }
                Err(reason) => self.quarantine(i, reason),
            }
        }
        Ok(())
    }

    fn quarantine(&mut self, i: usize, reason: QuarantineReason) {
        if let Some(old) = self.workers[i].staged.take() {
            self.workers[i].worker.drop_session(old.id);
        }
        self.workers[i].abandoned = None;
        self.workers[i].lane = None;
        let now = Instant::now();
        self.workers[i].decay_strikes(self.cfg.suspect_cooldown, now);
        let w = &mut self.workers[i];
        // Quarantine is permanent: a later transient failure (a lost hedge timing out) never
        // downgrades it to suspect, and decay_strikes returns early for this state.
        if !matches!(w.state, WorkerState::Quarantined(_)) {
            w.state = if Self::is_permanent(&reason) {
                WorkerState::Quarantined(reason)
            } else {
                w.strikes = w.strikes.saturating_add(1);
                w.last_strike = Some(now);
                if w.strikes >= MAX_SUSPECT_STRIKES {
                    WorkerState::Quarantined(QuarantineReason::Flapping { strikes: w.strikes })
                } else {
                    WorkerState::Suspect { reason, since: now }
                }
            };
        }
        self.demote(i);
    }

    fn demote(&mut self, i: usize) {
        self.order.retain(|&j| j != i);
        self.order.push(i);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inference::{Ptq1MatrixWorker, StreamReinsPireServer};
    use crate::stream_dispute::{produce_signed_stream_receipt, StreamWorkerDefense};
    use dark_pouw::stream_reinspire::{extract_h_prime_block_ntt, PrestagedMask};
    use dreggference_sdk::dispute58_pda;
    use dreggference_wire::col_dispute::dispute58::host::sha256v;
    use dreggference_wire::col_dispute::dispute58::{
        addq58, apply_challenger_pick_chunk, apply_resolve_case_b_step, apply_select_case,
        apply_worker_open_y, apply_worker_post_coarse, apply_worker_post_fine, init_dispute_state,
        off, verify_b_star_opening, CaseKind, Dispute58Status, FaultKind, OpenDisputeParams,
        DISPUTE58_STATE_LEN, FINE_STEPS,
    };
    use dreggference_wire::col_dispute::{ptq1_0_encode, PTQ1_BLOCK_BYTES, TILE};
    use solana_address::Address;
    use std::collections::HashMap;
    use std::sync::Mutex;

    #[derive(Clone, Copy)]
    enum Fault {
        Honest,
        /// Corrupt `Y[row, col]` and `b*[row, col]` by `delta` and sign the result.
        Poison { row: usize, col: usize, delta: u64 },
        Straggle(Duration),
        /// Sign the honest `b*`, then send a different one.
        ForgedReceipt,
    }

    struct InProcessWorker {
        sk: SigningKey,
        model_id: u64,
        server: Arc<StreamReinsPireServer>,
        fault: Fault,
        staged: Mutex<HashMap<u64, (Vec<KskUpload>, PrestagedMask)>>,
        defenses: Mutex<HashMap<u64, StreamWorkerDefense>>,
        /// Live chain slot the worker signs at (`max(chain, QAUTH.min_slot)`); `None` signs `min_slot`.
        chain: Option<Arc<std::sync::atomic::AtomicU64>>,
    }

    impl InProcessWorker {
        fn new(seed: u8, server: &Arc<StreamReinsPireServer>, fault: Fault) -> Arc<Self> {
            Arc::new(Self {
                sk: SigningKey::from_bytes(&[seed; 32]),
                model_id: MODEL_ID,
                server: Arc::clone(server),
                fault,
                staged: Mutex::new(HashMap::new()),
                defenses: Mutex::new(HashMap::new()),
                chain: None,
            })
        }

        fn on_chain(seed: u8, server: &Arc<StreamReinsPireServer>, chain: &Arc<std::sync::atomic::AtomicU64>) -> Arc<Self> {
            let mut w = Arc::try_unwrap(Self::new(seed, server, Fault::Honest)).ok().expect("fresh worker");
            w.chain = Some(Arc::clone(chain));
            Arc::new(w)
        }
    }

    impl StreamWorker for InProcessWorker {
        fn worker_key(&self) -> [u8; 32] {
            self.sk.verifying_key().to_bytes()
        }

        fn mldsa44_pin(&self) -> [u8; 32] {
            crate::receipt_pq::ReceiptPqKey::from_ed25519(&self.sk).pk_hash()
        }

        fn stage(&self, session_id: u64, upload: &[KskUpload]) -> Result<(), String> {
            let pre = self.server.prestage(upload).map_err(|e| e.to_string())?;
            self.staged.lock().unwrap().insert(session_id, (upload.to_vec(), pre));
            Ok(())
        }

        fn query(&self, session_id: u64, query: &StreamQuery, auth: &SignedStreamQueryAuth) -> Result<WorkerReply, String> {
            if let Fault::Straggle(d) = self.fault {
                thread::sleep(d);
            }
            let staged = self.staged.lock().unwrap();
            let (upload, pre) = staged.get(&session_id).ok_or("unknown session")?;
            let (mut resp, scan) = self.server.respond(query, pre).map_err(|e| e.to_string())?;
            let mut y = scan.y().to_vec();
            if let Fault::Poison { row, col, delta } = self.fault {
                let cell = row * resp.n_cols + col;
                y[cell] = addq58(y[cell], delta);
                resp.b_star[cell] = addq58(resp.b_star[cell], delta);
            }
            let (receipt, defense) = produce_signed_stream_receipt(
                auth.channel,
                self.model_id,
                query.layer as u32,
                auth.seq,
                self.chain.as_ref().map_or(auth.min_slot, |c| c.load(Ordering::Acquire).max(auth.min_slot)),
                auth.fee,
                query,
                upload,
                &resp,
                &y,
                &self.sk,
                &crate::receipt_pq::ReceiptPqKey::from_ed25519(&self.sk),
            )?;
            if let Fault::ForgedReceipt = self.fault {
                resp.b_star[0] = addq58(resp.b_star[0], 1);
            }
            self.defenses.lock().unwrap().insert(auth.seq, defense);
            Ok(WorkerReply { resp, receipt })
        }

        fn drop_session(&self, session_id: u64) {
            self.staged.lock().unwrap().remove(&session_id);
        }
    }

    #[derive(Clone, Copy)]
    enum RecoveryFault {
        Transport,
        Straggle(Duration),
    }

    struct RecoverableWorker {
        inner: Arc<InProcessWorker>,
        fault: Mutex<Option<RecoveryFault>>,
        reconnects: std::sync::atomic::AtomicUsize,
    }

    impl StreamWorker for RecoverableWorker {
        fn worker_key(&self) -> [u8; 32] {
            self.inner.worker_key()
        }
        fn mldsa44_pin(&self) -> [u8; 32] {
            self.inner.mldsa44_pin()
        }

        fn reconnect(&self) -> Result<(), String> {
            self.reconnects.fetch_add(1, Ordering::Relaxed);
            *self.fault.lock().unwrap() = None;
            Ok(())
        }

        fn stage(&self, session_id: u64, upload: &[KskUpload]) -> Result<(), String> {
            self.inner.stage(session_id, upload)
        }

        fn query(&self, session_id: u64, query: &StreamQuery, auth: &SignedStreamQueryAuth) -> Result<WorkerReply, String> {
            match *self.fault.lock().unwrap() {
                Some(RecoveryFault::Transport) => Err("transient transport".into()),
                Some(RecoveryFault::Straggle(delay)) => {
                    thread::sleep(delay);
                    Err("late transport".into())
                }
                None => self.inner.query(session_id, query, auth),
            }
        }

        fn drop_session(&self, session_id: u64) {
            self.inner.drop_session(session_id);
        }
    }

    const MODEL_ID: u64 = 7;
    const CRS: [u8; 32] = [0x42; 32];
    const SLOT: u64 = 10_000;

    fn ptq1_tiles(k: usize, n: usize, seed_init: u64) -> Ptq1MatrixWorker {
        let mut s = seed_init;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            s
        };
        let mut tiles = Vec::with_capacity((k / TILE) * (n / TILE) * TILE * (PTQ1_BLOCK_BYTES + 1));
        for _ in 0..(k / TILE) * (n / TILE) {
            let mut qs = [0u8; TILE];
            for q_out in qs.iter_mut() {
                let mut trits = [0i8; 128];
                for t in &mut trits {
                    *t = ((next() % 3) as i8) - 1;
                }
                let q = ((next() % 7) as u16) + 1;
                tiles.extend_from_slice(&ptq1_0_encode(&trits, q));
                *q_out = q as u8;
            }
            tiles.extend_from_slice(&qs);
        }
        Ptq1MatrixWorker::new_with_k(4, k as u32, n as u32).unwrap().with_weight_tiles(tiles).unwrap()
    }

    struct Fixture {
        params: StreamParams,
        rows: usize,
        server: Arc<StreamReinsPireServer>,
        model: Arc<StreamModelCommitments>,
    }

    fn fixture_seeded(params: StreamParams, k: usize, n: usize, rows: usize, seed: u64) -> Fixture {
        let ptq = ptq1_tiles(k, n, seed);
        let server = Arc::new(StreamReinsPireServer::setup(&params, &CRS, 0, &ptq, rows).unwrap());
        let h_cols = extract_h_prime_block_ntt(&params, &CRS, 0, &server.weight, 0).unwrap();
        let model = Arc::new(StreamModelCommitments::from_ptq1_and_h_cols(ptq.weight_tiles(), k, n, h_cols).unwrap());
        Fixture { params, rows, server, model }
    }

    fn fixture(params: StreamParams, k: usize, n: usize, rows: usize) -> Fixture {
        fixture_seeded(params, k, n, rows, 0xFA11_0001)
    }

    fn small() -> Fixture {
        fixture(StreamParams::insecure_test(128), 512, 128, 4)
    }

    fn activations(f: &Fixture, salt: i64) -> Vec<i8> {
        let lp = &f.server.layer.public;
        let amp = lp.x_abs_max().clamp(1, 3);
        (0..f.rows * lp.k).map(|i| (((i as i64 * 17 + salt) % (2 * amp + 1)) - amp) as i8).collect()
    }

    fn pool(f: &Fixture, workers: Vec<Arc<dyn StreamWorker>>, sketches: usize, hedge: Option<Duration>, deadline: Duration) -> GrieflessStreamWorkerPool {
        let lp = f.server.layer.public;
        let mut stock = SketchStock::new();
        stock.build_from_weights(&lp, &f.server.weight, sketches).unwrap();
        let cfg = FailoverConfig {
            params: f.params,
            crs: CRS,
            rows: f.rows,
            channel: [0xC5; 32],
            model_id: MODEL_ID,
            fee: 5_000,
            max_skew: 10,
            deadline,
            suspect_cooldown: Duration::from_secs(30),
            hedge_after: hedge,
        };
        let mut p = GrieflessStreamWorkerPool::new(cfg, SigningKey::from_bytes(&[0x33; 32]), workers, Box::new(stock));
        p.add_layer(lp, f.server.mask_public.clone(), Arc::clone(&f.model));
        p
    }

    fn reference(f: &Fixture, x: &[i8]) -> Vec<i64> {
        let honest: Arc<dyn StreamWorker> = InProcessWorker::new(0x01, &f.server, Fault::Honest);
        let mut p = pool(f, vec![honest], 1, None, Duration::from_secs(30));
        p.project(0, x, SLOT).unwrap().output
    }

    #[test]
    fn stream_failover_poisoned_primary_is_slashed_and_the_token_completes() {
        let f = small();
        let x = activations(&f, 3);
        let expected = reference(&f, &x);
        let (bad_row, bad_col) = (2usize, 17usize);
        let poison = InProcessWorker::new(0x77, &f.server, Fault::Poison { row: bad_row, col: bad_col, delta: 1 });
        let honest = InProcessWorker::new(0x78, &f.server, Fault::Honest);
        let mut p = pool(&f, vec![poison.clone(), honest.clone()], 3, None, Duration::from_secs(30));
        p.prepare().unwrap();

        let out = p.project(0, &x, SLOT).expect("the standby completes the projection");
        assert_eq!(out.output, expected);
        assert_eq!(out.worker, honest.worker_key());
        assert_eq!(out.attempts.len(), 2);
        assert_eq!(out.attempts[0].outcome, AttemptOutcome::AwaitingJudgement);
        assert_eq!(out.attempts[1].outcome, AttemptOutcome::Served);
        assert!(out.attempts.iter().all(|a| a.warm));
        assert_ne!(out.attempts[0].ksk_root, out.attempts[1].ksk_root);
        assert_ne!(out.attempts[0].query_root, out.attempts[1].query_root);
        let st = p.stats();
        assert_eq!((st.user_visible_aborts, st.failovers, st.sketches_retired, st.sessions_cold), (0, 1, 1, 0));
        assert_eq!(p.roster()[1], (poison.worker_key(), WorkerStatus::AwaitingJudgement));
        assert!(p.outbox().is_empty());

        // Between tokens: the court recomputation convicts the poisoner.
        let verdicts = p.judge().unwrap();
        assert_eq!(verdicts.len(), 1);
        assert_eq!(verdicts[0].verdict, Verdict::Convicted { row: bad_row, col: bad_col });
        assert_eq!(
            p.roster()[1],
            (poison.worker_key(), WorkerStatus::Quarantined(QuarantineReason::SketchReject))
        );

        // The retired sketch was replaced: the next token on the same layer verifies.
        p.prepare().unwrap();
        let again = p.project(0, &activations(&f, 5), SLOT + 1).unwrap();
        assert_eq!(again.worker, honest.worker_key());
        assert_eq!(again.attempts.len(), 1);

        // The outbox bundle convicts the poisoner in the Dispute58 state machine.
        assert_eq!(p.outbox().len(), 1);
        let ev = p.outbox_mut().drain().pop().unwrap();
        assert_eq!(ev.worker, poison.worker_key());
        let model = &*f.model;
        let bundle = ev.package(model).unwrap();
        assert_eq!((bundle.row, bundle.col), (bad_row, bad_col));
        assert_eq!(bundle.open.receipt, ev.receipt.receipt);
        let (_, _, b_val, b_path) = bundle.open.b_star_opening.clone().unwrap();
        verify_b_star_opening(sha256v, &ev.receipt.receipt.b_star_root, f.rows as u32, 128, bad_row as u32, bad_col as u32, b_val, &b_path).unwrap();

        let court = Address::new_from_array([0xDD; 32]);
        let (_, bump) = dispute58_pda(&court, &Address::new_from_array(ev.receipt.receipt.worker), &ev.receipt.digest());
        let mut st = vec![0u8; DISPUTE58_STATE_LEN];
        init_dispute_state(
            &mut st,
            &OpenDisputeParams {
                bump,
                scale_mode: model.scale_mode,
                scale_shift_s: model.scale_shift_s,
                receipt_digest: ev.receipt.digest(),
                worker: ev.receipt.receipt.worker,
                challenger: [0x22; 32],
                source_record: [0u8; 32],
                w_matrix_root: model.w_mat_root(),
                h_matrix_root: model.h_mat_root(),
                query_root: ev.receipt.receipt.query_root,
                ksk_root: ev.receipt.receipt.ksk_root,
                y_root: ev.receipt.receipt.y_root,
                b_star_root: ev.receipt.receipt.b_star_root,
                m_rows: f.rows as u32,
                dim_k: 512,
                dim_n: 128,
                case_a_len: model.case_a_len as u32,
            },
            Some((bad_row as u32, bad_col as u32, b_val)),
            SLOT + 10,
        )
        .unwrap();
        let chal = ev.challenger(model).unwrap();
        let defense = poison.defenses.lock().unwrap().remove(&ev.auth.seq).unwrap();
        let (y_val, open_y) = defense.open_y_args(bad_row, bad_col).unwrap();
        apply_worker_open_y(sha256v, &mut st, &open_y, SLOT + 11).unwrap();
        let (case, sel) = chal.select_case_args(bad_row, bad_col, y_val, None).unwrap();
        assert_eq!(case, CaseKind::CaseBMatmul);
        apply_select_case(sha256v, &mut st, &sel, SLOT + 12).unwrap();
        // The worker defends its wrong Y with sums that hide the +1 at step 11.
        let mut dots = defense
            .case_b_dots(bad_row, &model.w_col_blocks[bad_col], model.scale_mode, model.scale_shift_s)
            .unwrap();
        dots[11] = addq58(dots[11], 1);
        let (prefix, _, coarse) = StreamWorkerDefense::post_coarse_args(&dots);
        apply_worker_post_coarse(&mut st, &coarse, SLOT + 13).unwrap();
        let (c_star, pick) = chal.pick_bad_chunk_args(&st, case, bad_row, bad_col).unwrap();
        apply_challenger_pick_chunk(&mut st, &pick, SLOT + 14).unwrap();
        let (_, fine) = StreamWorkerDefense::post_fine_args(&prefix, dots.len(), c_star);
        apply_worker_post_fine(&mut st, &fine, SLOT + 15).unwrap();
        let (s_local, res) = chal.resolve_bad_step_args(&st, case, bad_row, bad_col, c_star).unwrap();
        assert_eq!(c_star * FINE_STEPS + s_local, 11);
        apply_resolve_case_b_step(sha256v, &mut st, &res, SLOT + 16).unwrap();
        assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
        assert_eq!(st[off::FAULT_KIND], FaultKind::CaseBStepFault as u8);
    }

    #[test]
    fn stream_failover_straggler_is_hedged_then_demoted_or_quarantined_at_the_deadline() {
        let f = small();
        let x = activations(&f, 3);
        let expected = reference(&f, &x);

        // Hedged: the standby is launched after 50 ms and wins; the slow primary is demoted.
        let slow = InProcessWorker::new(0x41, &f.server, Fault::Straggle(Duration::from_millis(1500)));
        let honest = InProcessWorker::new(0x42, &f.server, Fault::Honest);
        let mut p = pool(&f, vec![slow.clone(), honest.clone()], 1, Some(Duration::from_millis(50)), Duration::from_secs(10));
        p.prepare().unwrap();
        let out = p.project(0, &x, SLOT).unwrap();
        assert_eq!(out.output, expected);
        assert_eq!(out.worker, honest.worker_key());
        assert!(out.elapsed < Duration::from_millis(1500), "hedge waited for the straggler: {:?}", out.elapsed);
        assert_eq!(out.attempts.last().unwrap().outcome, AttemptOutcome::HedgeLost);
        assert_eq!(p.roster(), vec![(honest.worker_key(), WorkerStatus::Live), (slow.worker_key(), WorkerStatus::Live)]);
        assert!(p.outbox().is_empty());
        assert_eq!(p.stats().sketches_retired, 0);

        // No hedge: the primary misses the hard deadline, is quarantined, and the standby answers.
        let slow = InProcessWorker::new(0x43, &f.server, Fault::Straggle(Duration::from_millis(2000)));
        let honest = InProcessWorker::new(0x44, &f.server, Fault::Honest);
        let mut p = pool(&f, vec![slow.clone(), honest.clone()], 1, None, Duration::from_millis(600));
        p.prepare().unwrap();
        let out = p.project(0, &x, SLOT).unwrap();
        assert_eq!(out.output, expected);
        assert_eq!(out.attempts[0].outcome, AttemptOutcome::Suspect(QuarantineReason::Timeout));
        assert!(out.elapsed < Duration::from_millis(1800));
        assert_eq!(p.roster()[1], (slow.worker_key(), WorkerStatus::Suspect(QuarantineReason::Timeout)));
        assert!(p.outbox().is_empty());
        assert_eq!(p.stats().user_visible_aborts, 0);
    }

    #[test]
    fn stream_failover_forged_receipt_is_quarantined_without_evidence_or_sketch_cost() {
        let f = small();
        let x = activations(&f, 3);
        let expected = reference(&f, &x);
        let forger = InProcessWorker::new(0x51, &f.server, Fault::ForgedReceipt);
        let honest = InProcessWorker::new(0x52, &f.server, Fault::Honest);
        let mut p = pool(&f, vec![forger.clone(), honest], 1, None, Duration::from_secs(30));
        let out = p.project(0, &x, SLOT).unwrap();
        assert_eq!(out.output, expected);
        assert!(matches!(
            out.attempts[0].outcome,
            AttemptOutcome::Quarantined(QuarantineReason::ReceiptRejected(_))
        ));
        assert!(out.attempts.iter().all(|a| !a.warm));
        assert!(p.outbox().is_empty());
        assert_eq!(p.stats().sketches_retired, 0);
        assert_eq!(p.stats().sessions_cold, 2);
        p.cfg.suspect_cooldown = Duration::ZERO;
        p.prepare().unwrap();
        assert!(
            matches!(
                p.worker_status(0),
                Some(WorkerStatus::Quarantined(QuarantineReason::ReceiptRejected(_)))
            ),
            "receipt rejection must not become recoverable even with a zero cooldown"
        );
    }

    #[test]
    fn stream_failover_all_workers_bad_is_a_typed_error() {
        let f = small();
        let x = activations(&f, 3);
        let poison = InProcessWorker::new(0x61, &f.server, Fault::Poison { row: 0, col: 0, delta: 5 });
        let forger = InProcessWorker::new(0x62, &f.server, Fault::ForgedReceipt);
        let mut p = pool(&f, vec![poison, forger], 2, None, Duration::from_secs(30));
        match p.project(0, &x, SLOT) {
            Err(FailoverError::NoLiveWorker { attempts }) => {
                assert_eq!(attempts.len(), 2);
                assert!(attempts.iter().all(|a| matches!(a.outcome, AttemptOutcome::Quarantined(_))));
            }
            other => panic!("expected NoLiveWorker, got {:?}", other.map(|o| o.worker)),
        }
        assert_eq!(p.stats().user_visible_aborts, 1);
        assert_eq!(p.outbox().len(), 1);
        // With every worker quarantined, the pool refuses instead of retrying anyone.
        assert!(matches!(p.project(0, &x, SLOT), Err(FailoverError::NoLiveWorker { attempts }) if attempts.is_empty()));

        // A second poisoner after the stock ran out: the supply error surfaces, typed.
        let p1 = InProcessWorker::new(0x63, &f.server, Fault::Poison { row: 1, col: 3, delta: 2 });
        let p2 = InProcessWorker::new(0x64, &f.server, Fault::Poison { row: 1, col: 4, delta: 2 });
        let mut p = pool(&f, vec![p1, p2], 1, None, Duration::from_secs(30));
        assert!(matches!(p.project(0, &x, SLOT), Err(FailoverError::SketchSupply(_))));
    }

    #[test]
    fn stream_failover_bad_sketch_exonerates_the_honest_worker() {
        let f = small();
        let x = activations(&f, 3);
        let expected = reference(&f, &x);
        // A sketch of the right shape built from other weights: it rejects honest answers.
        let other = fixture_seeded(StreamParams::insecure_test(128), 512, 128, 4, 0xBAD5_EED0);
        let lp = f.server.layer.public;
        let mut stock = SketchStock::new();
        stock.build_from_weights(&lp, &f.server.weight, 1).unwrap();
        let other_lp = other.server.layer.public;
        stock.push(0, DirectStreamSketch::build(&other_lp, &other.server.weight, &SeedSource::OsEntropy).unwrap());
        let honest = InProcessWorker::new(0x71, &f.server, Fault::Honest);
        let mut p = pool(&f, vec![honest.clone()], 0, None, Duration::from_secs(30));
        p.supply = Box::new(stock);
        p.prepare().unwrap();

        let out = p.project(0, &x, SLOT).expect("the honest worker is asked again");
        assert_eq!(out.output, expected);
        assert_eq!(out.attempts.len(), 2);
        assert_eq!(out.attempts[0].outcome, AttemptOutcome::SketchFault);
        assert_eq!(out.attempts[1].outcome, AttemptOutcome::Served);
        assert_eq!(out.attempts[0].worker, out.attempts[1].worker);
        assert_ne!(out.attempts[0].ksk_root, out.attempts[1].ksk_root);
        assert!(p.outbox().is_empty());
        assert_eq!(p.roster(), vec![(honest.worker_key(), WorkerStatus::Live)]);
        let st = p.stats();
        assert_eq!((st.sketch_faults, st.sketches_retired, st.user_visible_aborts), (1, 1, 0));
    }

    /// R2-5: the same honest worker and bad sketch, but the pool's commitments initially cannot
    /// recompute a cell (every `W` column lost a block). "Nothing differs" is not established, so the
    /// worker stays suspended without evidence; restoring the commitments later exonerates it.
    #[test]
    fn stream_failover_unrecomputable_response_waits_for_later_judgement() {
        let f = small();
        let x = activations(&f, 3);
        let expected = reference(&f, &x);
        let other = fixture_seeded(StreamParams::insecure_test(128), 512, 128, 4, 0xBAD5_EED0);
        let lp = f.server.layer.public;
        let mut stock = SketchStock::new();
        stock.build_from_weights(&lp, &f.server.weight, 1).unwrap();
        let other_lp = other.server.layer.public;
        stock.push(0, DirectStreamSketch::build(&other_lp, &other.server.weight, &SeedSource::OsEntropy).unwrap());
        let honest = InProcessWorker::new(0x72, &f.server, Fault::Honest);
        let mut p = pool(&f, vec![honest.clone()], 0, None, Duration::from_secs(30));
        p.supply = Box::new(stock);
        let mut blind = (*f.model).clone();
        for col in &mut blind.w_col_blocks {
            col.pop();
        }
        p.add_layer(lp, f.server.mask_public.clone(), Arc::new(blind));
        p.prepare().unwrap();

        match p.project(0, &x, SLOT) {
            Err(FailoverError::NoLiveWorker { attempts }) => {
                assert_eq!(attempts.len(), 1);
                assert_eq!(attempts[0].outcome, AttemptOutcome::AwaitingJudgement);
            }
            other => panic!("expected NoLiveWorker, got {:?}", other.map(|o| o.worker)),
        }
        assert!(p.outbox().is_empty(), "no located cell, no evidence");
        assert_eq!(p.roster(), vec![(honest.worker_key(), WorkerStatus::AwaitingJudgement)]);
        assert_eq!(p.stats().sketch_faults, 0);
        assert_eq!(p.pending_judgements(), 1);

        let retry = p.judge().unwrap();
        assert_eq!(retry.len(), 1, "one pending snapshot entry is judged once, not looped");
        assert_eq!(retry[0].verdict, Verdict::Unjudged);
        assert_eq!(p.pending_judgements(), 1);
        assert_eq!(p.worker_status(0), Some(WorkerStatus::AwaitingJudgement));

        p.add_layer(lp, f.server.mask_public.clone(), Arc::clone(&f.model));
        let resolved = p.judge().unwrap();
        assert_eq!(resolved.len(), 1);
        assert_eq!(resolved[0].verdict, Verdict::SketchFault);
        assert_eq!(p.pending_judgements(), 0);
        assert_eq!(p.worker_status(0), Some(WorkerStatus::Live));
        assert!(p.outbox().is_empty());
        let out = p.project(0, &x, SLOT + 1).expect("later successful recomputation unblocks projection");
        assert_eq!(out.output, expected);
    }

    /// Fable #10: the chain advances 500 slots during one generation while the caller keeps passing
    /// its startup slot. With a [`SlotClock`] the honest worker, signing at the live chain slot,
    /// stays live for every token; without one it becomes suspect for slot skew, never quarantined.
    #[test]
    fn stream_failover_honest_worker_stays_live_across_500_slots_of_chain_progress() {
        use std::sync::atomic::AtomicU64;
        let f = small();
        let x = activations(&f, 5);
        let expected = reference(&f, &x);
        let chain = Arc::new(AtomicU64::new(SLOT));
        let honest = InProcessWorker::on_chain(0x61, &f.server, &chain);
        let mut p = pool(&f, vec![honest.clone()], 1, None, Duration::from_secs(30));
        let feed = Arc::clone(&chain);
        p.set_slot_clock(SlotClock::sourced(SLOT, Duration::from_secs(3600), move || {
            Some(feed.load(Ordering::Acquire))
        }));
        p.prepare().unwrap();
        for step in 1..=25u64 {
            // 20 slots per token: twice `max_skew`, so every token needs the refresh path.
            chain.store(SLOT + 20 * step, Ordering::Release);
            let out = p.project(0, &x, SLOT).unwrap_or_else(|e| panic!("token {step}: {e}"));
            assert_eq!(out.output, expected);
            assert_eq!(out.attempts.len(), 1);
            assert_eq!(p.worker_status(0), Some(WorkerStatus::Live));
        }
        assert_eq!(chain.load(Ordering::Acquire), SLOT + 500);
        assert!(p.slot_clock().unwrap().now() >= SLOT + 500);
        assert_eq!(p.stats().slot_refreshes, 25);

        // The same progression without a clock: the receipt is valid but outside the window.
        let chain2 = Arc::new(AtomicU64::new(SLOT + 500));
        let honest2 = InProcessWorker::on_chain(0x62, &f.server, &chain2);
        let mut q = pool(&f, vec![honest2], 1, None, Duration::from_secs(30));
        q.prepare().unwrap();
        match q.project(0, &x, SLOT) {
            Err(FailoverError::NoLiveWorker { attempts }) => {
                assert_eq!(attempts[0].outcome, AttemptOutcome::Suspect(QuarantineReason::SlotSkew));
            }
            other => panic!("expected slot skew, got {:?}", other.map(|o| o.worker)),
        }
        assert_eq!(q.worker_status(0), Some(WorkerStatus::Suspect(QuarantineReason::SlotSkew)));
    }

    struct FutureRpcWorker {
        inner: Arc<InProcessWorker>,
        chain: Arc<std::sync::atomic::AtomicU64>,
        clock: SlotClock,
    }

    impl StreamWorker for FutureRpcWorker {
        fn worker_key(&self) -> [u8; 32] {
            self.inner.worker_key()
        }
        fn mldsa44_pin(&self) -> [u8; 32] {
            self.inner.mldsa44_pin()
        }
        fn stage(&self, session_id: u64, upload: &[KskUpload]) -> Result<(), String> {
            self.inner.stage(session_id, upload)
        }
        fn query(&self, session_id: u64, query: &StreamQuery, auth: &SignedStreamQueryAuth) -> Result<WorkerReply, String> {
            let reply = self.inner.query(session_id, query, auth)?;
            // The honest receipt was signed at SLOT. One future-dated RPC answer arrives before the
            // client verifies it; the next RPC answer is normal again.
            self.chain.store(SLOT + 1_000_000, Ordering::Release);
            assert_eq!(self.clock.refresh(), SLOT + 1_000_000);
            self.chain.store(SLOT, Ordering::Release);
            Ok(reply)
        }
        fn drop_session(&self, session_id: u64) {
            self.inner.drop_session(session_id);
        }
    }

    #[test]
    fn stream_failover_lower_rpc_refresh_clamps_future_outlier_before_striking_worker() {
        let f = small();
        let x = activations(&f, 7);
        let expected = reference(&f, &x);
        let chain = Arc::new(std::sync::atomic::AtomicU64::new(SLOT));
        let inner = InProcessWorker::on_chain(0x5C, &f.server, &chain);
        let feed = Arc::clone(&chain);
        let clock = SlotClock::sourced(SLOT, Duration::from_secs(3600), move || {
            Some(feed.load(Ordering::Acquire))
        });
        let worker: Arc<dyn StreamWorker> = Arc::new(FutureRpcWorker {
            inner,
            chain,
            clock: clock.clone(),
        });
        let mut p = pool(&f, vec![worker], 1, None, Duration::from_secs(30));
        p.set_slot_clock(clock);

        let out = p.project(0, &x, SLOT).expect("normal RPC re-anchor validates the honest receipt");
        assert_eq!(out.output, expected);
        assert_eq!(out.attempts.len(), 1);
        assert_eq!(out.attempts[0].outcome, AttemptOutcome::Served);
        assert_eq!(p.worker_status(0), Some(WorkerStatus::Live));
        assert_eq!(p.stats().slot_refreshes, 1);
        assert_eq!(p.slot_clock().unwrap().now(), SLOT);
    }

    #[test]
    fn stream_failover_successful_standby_stage_decays_old_transient_strikes() {
        let f = small();
        let primary = InProcessWorker::new(0x5D, &f.server, Fault::Honest);
        let standby = InProcessWorker::new(0x5E, &f.server, Fault::Honest);
        let mut p = pool(&f, vec![primary, standby], 1, None, Duration::from_secs(30));
        p.prepare().unwrap();

        // Build a real suspect history through the public state-machine entry point. Recovery below
        // successfully restages the standby, which has never answered a query.
        for _ in 0..MAX_SUSPECT_STRIKES - 1 {
            p.quarantine_worker(1, QuarantineReason::StageFailed("transient staging blip".into()));
        }
        assert_eq!(p.workers[1].strikes, MAX_SUSPECT_STRIKES - 1);
        assert!(matches!(p.worker_status(1), Some(WorkerStatus::Suspect(_))));

        let base = Duration::from_millis(20);
        p.cfg.suspect_cooldown = base;
        let old = Instant::now() - strike_decay_window(base) - Duration::from_millis(5);
        p.workers[1].last_strike = Some(old);
        match &mut p.workers[1].state {
            WorkerState::Suspect { since, .. } => *since = old,
            _ => panic!("transient staging blips did not leave the standby suspect"),
        }
        p.prepare().unwrap();
        assert_eq!(p.worker_status(1), Some(WorkerStatus::Live));
        assert_eq!(p.workers[1].strikes, 0, "successful recovery staging aged out the old episode");
        assert_eq!(p.workers[1].last_strike, None);
    }

    struct AlwaysFailing(Arc<InProcessWorker>);

    impl StreamWorker for AlwaysFailing {
        fn worker_key(&self) -> [u8; 32] {
            self.0.worker_key()
        }
        fn mldsa44_pin(&self) -> [u8; 32] {
            self.0.mldsa44_pin()
        }
        fn stage(&self, session_id: u64, upload: &[KskUpload]) -> Result<(), String> {
            self.0.stage(session_id, upload)
        }
        fn query(&self, _: u64, _: &StreamQuery, _: &SignedStreamQueryAuth) -> Result<WorkerReply, String> {
            Err("connection reset".into())
        }
        fn drop_session(&self, session_id: u64) {
            self.0.drop_session(session_id);
        }
    }

    /// Fable R3 #4: strikes are read. A worker that fails transiently on every query is re-admitted
    /// after each cooldown until `MAX_SUSPECT_STRIKES`, then quarantined as flapping for good.
    #[test]
    fn stream_failover_flapping_worker_is_quarantined_after_max_strikes() {
        let f = small();
        let x = activations(&f, 9);
        let flaky: Arc<dyn StreamWorker> = Arc::new(AlwaysFailing(InProcessWorker::new(0x63, &f.server, Fault::Honest)));
        let mut p = pool(&f, vec![flaky], 1, None, Duration::from_secs(30));
        let base = Duration::from_millis(20);
        p.cfg.suspect_cooldown = base;
        p.prepare().unwrap();
        for strike in 1..MAX_SUSPECT_STRIKES {
            if strike > 1 {
                thread::sleep(suspect_cooldown(base, strike - 1) + Duration::from_millis(5));
            }
            assert!(matches!(p.project(0, &x, SLOT), Err(FailoverError::NoLiveWorker { .. })));
            assert_eq!(p.workers[0].strikes, strike, "successful recovery stages must not erase an active query-failure streak");
            assert_eq!(
                p.worker_status(0),
                Some(WorkerStatus::Suspect(QuarantineReason::WorkerError("connection reset".into()))),
                "strike {strike}"
            );
        }
        thread::sleep(suspect_cooldown(base, MAX_SUSPECT_STRIKES - 1) + Duration::from_millis(5));
        match p.project(0, &x, SLOT) {
            Err(FailoverError::NoLiveWorker { attempts }) => assert_eq!(
                attempts.last().unwrap().outcome,
                AttemptOutcome::Quarantined(QuarantineReason::Flapping { strikes: MAX_SUSPECT_STRIKES })
            ),
            other => panic!("expected NoLiveWorker, got {:?}", other.map(|o| o.worker)),
        }
        let flapping = Some(WorkerStatus::Quarantined(QuarantineReason::Flapping { strikes: MAX_SUSPECT_STRIKES }));
        assert_eq!(p.worker_status(0), flapping);
        p.workers[0].last_strike = Some(Instant::now() - strike_decay_window(base) - Duration::from_millis(5));
        p.prepare().unwrap();
        assert!(p.project(0, &x, SLOT).is_err());
        assert_eq!(p.worker_status(0), flapping, "no cooldown or time-based decay re-admits a flapping worker");
        assert_eq!(suspect_cooldown(Duration::from_secs(30), 3), Duration::from_secs(120));
        assert_eq!(suspect_cooldown(Duration::from_secs(30), 40), Duration::from_secs(480));
    }

    /// Fable R3 #3: a delayed exoneration from an earlier pending judgement never brings a worker
    /// that was quarantined meanwhile back to live.
    #[test]
    fn stream_failover_late_exoneration_does_not_lift_quarantine() {
        let f = small();
        let x = activations(&f, 3);
        let other = fixture_seeded(StreamParams::insecure_test(128), 512, 128, 4, 0xBAD5_EED0);
        let lp = f.server.layer.public;
        let mut stock = SketchStock::new();
        stock.build_from_weights(&lp, &f.server.weight, 1).unwrap();
        stock.push(0, DirectStreamSketch::build(&other.server.layer.public, &other.server.weight, &SeedSource::OsEntropy).unwrap());
        let honest = InProcessWorker::new(0x64, &f.server, Fault::Honest);
        let mut p = pool(&f, vec![honest], 0, None, Duration::from_secs(30));
        p.supply = Box::new(stock);
        let mut blind = (*f.model).clone();
        for col in &mut blind.w_col_blocks {
            col.pop();
        }
        p.add_layer(lp, f.server.mask_public.clone(), Arc::new(blind));
        p.prepare().unwrap();
        assert!(p.project(0, &x, SLOT).is_err());
        assert_eq!(p.worker_status(0), Some(WorkerStatus::AwaitingJudgement));

        let reason = QuarantineReason::WorkerError("refused layer registration".into());
        p.quarantine_worker(0, QuarantineReason::Malformed(StreamReject::Shape));
        p.quarantine_worker(0, reason);
        let held = Some(WorkerStatus::Quarantined(QuarantineReason::Malformed(StreamReject::Shape)));
        assert_eq!(p.worker_status(0), held, "a transient reason never downgrades quarantine");
        assert_eq!(p.judge().unwrap()[0].verdict, Verdict::Unjudged);
        assert_eq!(p.worker_status(0), held);
        p.add_layer(lp, f.server.mask_public.clone(), Arc::clone(&f.model));
        assert_eq!(p.judge().unwrap()[0].verdict, Verdict::SketchFault);
        assert_eq!(p.worker_status(0), held);
    }

    #[test]
    fn stream_failover_timeout_and_transport_error_are_readmitted_after_cooldown_and_stage() {
        let f = small();
        let x = activations(&f, 23);
        let expected_output = reference(&f, &x);
        for (seed, fault) in [
            (0xA1, RecoveryFault::Transport),
            (0xA2, RecoveryFault::Straggle(Duration::from_millis(750))),
        ] {
            let inner = InProcessWorker::new(seed, &f.server, Fault::Honest);
            let worker = Arc::new(RecoverableWorker {
                inner,
                fault: Mutex::new(Some(fault)),
                reconnects: std::sync::atomic::AtomicUsize::new(0),
            });
            let as_worker: Arc<dyn StreamWorker> = worker.clone();
            let mut p = pool(&f, vec![as_worker], 1, None, Duration::from_millis(250));
            p.cfg.suspect_cooldown = Duration::from_millis(500);

            match p.project(0, &x, SLOT) {
                Err(FailoverError::NoLiveWorker { attempts }) => {
                    assert_eq!(attempts.len(), 1);
                    let reason = match fault {
                        RecoveryFault::Transport => QuarantineReason::WorkerError("transient transport".into()),
                        RecoveryFault::Straggle(_) => QuarantineReason::Timeout,
                    };
                    assert_eq!(attempts[0].outcome, AttemptOutcome::Suspect(reason.clone()));
                    assert_eq!(p.worker_status(0), Some(WorkerStatus::Suspect(reason)));
                }
                other => panic!("expected transient failure, got {:?}", other.map(|o| o.worker)),
            }
            p.prepare().unwrap();
            assert_eq!(worker.reconnects.load(Ordering::Relaxed), 0, "cooldown was not respected");

            match &mut p.workers[0].state {
                WorkerState::Suspect { since, .. } => *since = Instant::now() - Duration::from_millis(600),
                _ => panic!("transient failure did not leave the worker suspect"),
            }
            let out = p.project(0, &x, SLOT + 1).expect("successful recovery stage re-admits the worker");
            assert_eq!(out.output, expected_output);
            assert!(out.attempts[0].warm, "the successful recovery stage is reused");
            assert_eq!(worker.reconnects.load(Ordering::Relaxed), 1);
            assert_eq!(p.worker_status(0), Some(WorkerStatus::Live));
        }
    }

    #[test]
    fn stream_failover_judge_error_is_requeued_and_does_not_block_the_next_judgement() {
        let f = small();
        let x = activations(&f, 29);
        let poison = InProcessWorker::new(0xB1, &f.server, Fault::Poison { row: 2, col: 17, delta: 1 });
        let honest = InProcessWorker::new(0xB2, &f.server, Fault::Honest);
        let mut p = pool(&f, vec![poison, honest], 2, None, Duration::from_secs(30));
        p.project(0, &x, SLOT).unwrap();
        assert_eq!(p.pending_judgements(), 1);

        let good = p.judgements.pop_front().unwrap();
        let bad = PendingJudgement {
            slot: good.slot,
            session_id: good.session_id,
            layer: u64::MAX,
            receipt: good.receipt.clone(),
            auth: good.auth.clone(),
            query: good.query.clone(),
            upload: good.upload.clone(),
            resp: good.resp.clone(),
        };
        p.judgements.push_back(bad);
        p.judgements.push_back(good);

        let records = p.judge().unwrap();
        assert_eq!(records.len(), 2, "the failed first judgement must not block the second");
        assert!(matches!(records[0].verdict, Verdict::JudgeError(_)));
        assert_eq!(records[0].layer, u64::MAX);
        assert_eq!(records[1].verdict, Verdict::Convicted { row: 2, col: 17 });
        assert_eq!(p.outbox().len(), 1);
        assert_eq!(p.pending_judgements(), 1);
        assert_eq!(p.judgements.front().unwrap().layer, u64::MAX);

        let retry = p.judge().unwrap();
        assert_eq!(retry.len(), 1);
        assert!(matches!(retry[0].verdict, Verdict::JudgeError(_)));
        assert_eq!(p.pending_judgements(), 1);
    }

    fn median(mut v: Vec<Duration>) -> Duration {
        v.sort();
        v[v.len() / 2]
    }

    /// `cargo test --release -p dreggference-node --lib stream_failover_measure -- --ignored --nocapture`
    #[test]
    #[ignore]
    fn stream_failover_measure_everyday80() {
        use dark_pouw::stream_reinspire::StreamReinsPireProfile;
        let (k, n, rows, reps) = (2048usize, 2048usize, 4usize, 5usize);
        let f = fixture(StreamReinsPireProfile::Everyday80.params(), k, n, rows);
        let x = activations(&f, 3);
        let poison = |s: u8| -> Arc<dyn StreamWorker> { InProcessWorker::new(s, &f.server, Fault::Poison { row: 1, col: 9, delta: 1 }) };
        let honest = |s: u8| -> Arc<dyn StreamWorker> { InProcessWorker::new(s, &f.server, Fault::Honest) };

        // Before: one worker per projection, as the single-worker client runs today.
        let mut single = pool(&f, vec![poison(0x01)], 2, None, Duration::from_secs(60));
        single.prepare().unwrap();
        let before_abort = single.project(0, &x, SLOT).is_err();

        let mut clean = Vec::new();
        let mut cold = Vec::new();
        let mut warm = Vec::new();
        let mut judged = Vec::new();
        let (mut cold_up, mut warm_up, mut query_bytes) = (0, 0, 0);
        let mut aborts = 0;
        for r in 0..reps {
            let mut p = pool(&f, vec![honest(0x10 + r as u8)], 1, None, Duration::from_secs(60));
            p.prepare().unwrap();
            clean.push(p.project(0, &x, SLOT).unwrap().elapsed);

            // Cold standby: keygen + upload + prestage happen inside the failover.
            let mut p = pool(&f, vec![poison(0x20 + r as u8), honest(0x30 + r as u8)], 2, None, Duration::from_secs(60));
            p.workers[0].staged = p.stage_fresh(0).unwrap().ok();
            let up0 = p.stats().upload_bytes;
            match p.project(0, &x, SLOT) {
                Ok(o) => {
                    assert!(!o.attempts[1].warm);
                    cold.push(o.elapsed);
                }
                Err(_) => aborts += 1,
            }
            cold_up = p.stats().upload_bytes - up0;

            // Warm spare staged between tokens.
            let mut p = pool(&f, vec![poison(0x40 + r as u8), honest(0x50 + r as u8)], 2, None, Duration::from_secs(60));
            p.prepare().unwrap();
            let up0 = p.stats().upload_bytes;
            let q0 = p.stats().query_bytes;
            match p.project(0, &x, SLOT) {
                Ok(o) => {
                    assert!(o.attempts[1].warm);
                    warm.push(o.elapsed);
                }
                Err(_) => aborts += 1,
            }
            warm_up = p.stats().upload_bytes - up0;
            query_bytes = p.stats().query_bytes - q0;
            let t = Instant::now();
            let v = p.judge().unwrap();
            judged.push(t.elapsed());
            assert_eq!(v[0].verdict, Verdict::Convicted { row: 1, col: 9 });
        }
        eprintln!("Everyday80 k={k} n_cols={n} rows={rows}, median of {reps}");
        eprintln!("user-visible aborts per poisoned projection: single worker {} -> pool {}", before_abort as u8, aborts);
        eprintln!("clean projection (honest primary):        {:?}", median(clean));
        eprintln!("poisoned primary -> cold standby:          {:?} (upload on critical path {cold_up} B)", median(cold));
        eprintln!("poisoned primary -> warm spare standby:    {:?} (upload on critical path {warm_up} B)", median(warm));
        eprintln!("judgement between tokens (court recompute): {:?}", median(judged));
        eprintln!("query bytes per failover (both attempts):  {query_bytes} B");
        eprintln!("spare upload per standby (one-time):       {} B", rows * f.params.upload_bytes_per_row());
    }

    struct HungStageWorker {
        key: [u8; 32],
        delay: Duration,
    }

    impl StreamWorker for HungStageWorker {
        fn worker_key(&self) -> [u8; 32] {
            self.key
        }
        fn mldsa44_pin(&self) -> [u8; 32] {
            [0x5D; 32]
        }
        fn stage(&self, _session_id: u64, _upload: &[KskUpload]) -> Result<(), String> {
            thread::sleep(self.delay);
            Ok(())
        }
        fn query(&self, _session_id: u64, _query: &StreamQuery, _auth: &SignedStreamQueryAuth) -> Result<WorkerReply, String> {
            Err("unreachable".into())
        }
        fn drop_session(&self, _session_id: u64) {}
    }

    struct ForgedMRowsWorker {
        inner: Arc<InProcessWorker>,
        forged_m_rows: u32,
    }

    impl StreamWorker for ForgedMRowsWorker {
        fn worker_key(&self) -> [u8; 32] {
            self.inner.worker_key()
        }
        fn mldsa44_pin(&self) -> [u8; 32] {
            self.inner.mldsa44_pin()
        }
        fn stage(&self, session_id: u64, upload: &[KskUpload]) -> Result<(), String> {
            self.inner.stage(session_id, upload)
        }
        fn query(&self, session_id: u64, query: &StreamQuery, auth: &SignedStreamQueryAuth) -> Result<WorkerReply, String> {
            let mut reply = self.inner.query(session_id, query, auth)?;
            // Re-sign receipt with a forged m_rows != query.rows (would evade Dispute58 slashing if accepted!).
            let mut bad_receipt = reply.receipt.receipt;
            bad_receipt.m_rows = self.forged_m_rows;
            reply.receipt = SignedStreamReceipt::sign(bad_receipt, &self.inner.sk);
            Ok(reply)
        }
        fn drop_session(&self, session_id: u64) {
            self.inner.drop_session(session_id);
        }
    }

    /// A worker answering under an ML-DSA-44 receipt key other than the one the client pinned for
    /// it: its operator could disown the receipt in court. Every other binding is honest.
    struct MispinnedWorker(Arc<InProcessWorker>);

    impl StreamWorker for MispinnedWorker {
        fn worker_key(&self) -> [u8; 32] {
            self.0.worker_key()
        }
        fn mldsa44_pin(&self) -> [u8; 32] {
            crate::receipt_pq::ReceiptPqKey::from_ed25519(&SigningKey::from_bytes(&[0xEE; 32])).pk_hash()
        }
        fn stage(&self, session_id: u64, upload: &[KskUpload]) -> Result<(), String> {
            self.0.stage(session_id, upload)
        }
        fn query(&self, session_id: u64, query: &StreamQuery, auth: &SignedStreamQueryAuth) -> Result<WorkerReply, String> {
            self.0.query(session_id, query, auth)
        }
        fn drop_session(&self, session_id: u64) {
            self.0.drop_session(session_id);
        }
    }

    #[test]
    fn stream_failover_receipt_under_an_unpinned_mldsa_key_is_quarantined_and_the_payment_is_the_standbys() {
        let f = small();
        let x = activations(&f, 4);
        let expected = reference(&f, &x);
        let mispinned: Arc<dyn StreamWorker> =
            Arc::new(MispinnedWorker(InProcessWorker::new(0x71, &f.server, Fault::Honest)));
        let honest = InProcessWorker::new(0x72, &f.server, Fault::Honest);
        let honest_pin = honest.mldsa44_pin();
        let mut p = pool(&f, vec![mispinned, honest.clone()], 1, None, Duration::from_secs(30));
        let out = p.project(0, &x, SLOT).unwrap();
        assert_eq!(out.output, expected);
        assert_eq!(out.worker, honest.worker_key());
        assert!(matches!(
            out.attempts[0].outcome,
            AttemptOutcome::Quarantined(QuarantineReason::ReceiptRejected(_))
        ));
        assert_eq!(p.stats().sketches_retired, 0, "a pin mismatch is refused before the sketch");
        assert_eq!(p.stats().rejected_sk_reads, 0);
        // The capability returned is the standby's receipt, under the standby's pinned key.
        assert_ne!(honest_pin, [0; 32]);
        assert_ne!(out.payment.receipt_digest(), [0; 32]);
    }

    #[test]
    fn stream_failover_forged_m_rows_receipt_rejected_pre_sketch_without_burning_sketch() {
        let f = small();
        let x = activations(&f, 9);
        let expected = reference(&f, &x);
        // Primary poisons row 2 and signs receipt claiming m_rows = 1 (trying to burn the sketch unslashably!).
        let bad_inner = InProcessWorker::new(0x81, &f.server, Fault::Poison { row: 2, col: 5, delta: 1 });
        let forged: Arc<dyn StreamWorker> = Arc::new(ForgedMRowsWorker { inner: bad_inner, forged_m_rows: 1 });
        let honest: Arc<dyn StreamWorker> = InProcessWorker::new(0x82, &f.server, Fault::Honest);
        // Only ONE sketch in stock: if forged m_rows were allowed to reach the sketch, failover would abort!
        let mut p = pool(&f, vec![forged.clone(), honest.clone()], 1, None, Duration::from_secs(30));
        p.prepare().unwrap();
        let out = p.project(0, &x, SLOT).expect("forged m_rows quarantined pre-sketch; standby succeeds");
        assert_eq!(out.output, expected);
        assert_eq!(out.worker, honest.worker_key());
        assert!(matches!(
            out.attempts[0].outcome,
            AttemptOutcome::Quarantined(QuarantineReason::ReceiptRejected(_))
        ));
        assert_eq!(p.stats().sketches_retired, 0, "forged m_rows must NOT burn a sketch");
        assert_eq!(p.stats().rejected_sk_reads, 0, "forged m_rows must NOT touch secret key");
        assert_eq!(p.stats().user_visible_aborts, 0);
    }

    #[test]
    fn stream_failover_hung_stage_in_prepare_and_cold_failover_is_quarantined_at_deadline() {
        let f = small();
        let x = activations(&f, 11);
        let expected = reference(&f, &x);
        let hung: Arc<dyn StreamWorker> = Arc::new(HungStageWorker {
            key: [0x91; 32],
            delay: Duration::from_secs(5),
        });
        let honest: Arc<dyn StreamWorker> = InProcessWorker::new(0x92, &f.server, Fault::Honest);

        // 1. prepare() runs in parallel under deadline: hung standby is quarantined, honest worker is ready!
        let mut p = pool(&f, vec![hung.clone(), honest.clone()], 1, None, Duration::from_millis(250));
        let t0 = Instant::now();
        p.prepare().unwrap();
        assert!(
            t0.elapsed() < Duration::from_millis(1200),
            "prepare() stalled on hung standby: {:?}",
            t0.elapsed()
        );
        assert_eq!(
            p.roster(),
            vec![
                (honest.worker_key(), WorkerStatus::Live),
                (hung.worker_key(), WorkerStatus::Suspect(QuarantineReason::Timeout)),
            ]
        );
        let out = p.project(0, &x, SLOT).unwrap();
        assert_eq!(out.output, expected);

        // 2. Cold failover (no prepare()): hung primary times out in stage_fresh and fails over cleanly.
        let mut p2 = pool(&f, vec![hung, honest], 1, None, Duration::from_millis(250));
        let t1 = Instant::now();
        let out2 = p2.project(0, &x, SLOT).expect("cold failover past hung stage succeeds");
        assert_eq!(out2.output, expected);
        assert!(t1.elapsed() < Duration::from_millis(1500));
        assert_eq!(out2.attempts[0].outcome, AttemptOutcome::Suspect(QuarantineReason::Timeout));
        assert_eq!(out2.attempts[1].outcome, AttemptOutcome::Served);
    }

    #[test]
    fn stream_failover_hedged_straggler_does_not_stall_prepare_and_promotes_to_timeout() {
        let f = small();
        let x = activations(&f, 13);
        let expected = reference(&f, &x);
        // Straggler sleeps 1.5s > deadline 350ms, while hedge launches at 30ms.
        let slow: Arc<dyn StreamWorker> = InProcessWorker::new(0x95, &f.server, Fault::Straggle(Duration::from_millis(1500)));
        let fast: Arc<dyn StreamWorker> = InProcessWorker::new(0x96, &f.server, Fault::Honest);
        let mut p = pool(&f, vec![slow.clone(), fast.clone()], 1, Some(Duration::from_millis(30)), Duration::from_millis(350));
        p.prepare().unwrap();

        let out = p.project(0, &x, SLOT).unwrap();
        assert_eq!(out.output, expected);
        assert_eq!(out.worker, fast.worker_key());
        assert_eq!(out.attempts.last().unwrap().outcome, AttemptOutcome::HedgeLost);

        // Immediate prepare() MUST NOT block on the straggling worker!
        let tp = Instant::now();
        p.prepare().unwrap();
        assert!(tp.elapsed() < Duration::from_millis(250), "prepare() blocked on hedged straggler: {:?}", tp.elapsed());

        // Once the straggler's original deadline elapses, reaping promotes it to Quarantined(Timeout).
        thread::sleep(Duration::from_millis(400));
        p.prepare().unwrap();
        assert_eq!(
            p.roster(),
            vec![
                (fast.worker_key(), WorkerStatus::Live),
                (slow.worker_key(), WorkerStatus::Suspect(QuarantineReason::Timeout)),
            ]
        );
    }
}
