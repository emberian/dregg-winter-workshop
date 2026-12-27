// SPDX-License-Identifier: AGPL-3.0-or-later
//! Column-sharded projections across `n = k + r` untrusted workers
//! ([`dark_pouw::stream_reinspire::colshard`]).
//!
//! The client encrypts `x` once and sends the same packed query and Galois key to every live shard
//! worker, each under its own signed `QAUTH`. Replies are checked as they arrive, before any secret
//! is read: the worker's Ed448/`ML-DSA-44` receipt must bind the client's `QAUTH` and `b*`, then every
//! limb must pass the shard's [`PackedDirectStreamSketch`]. The projection decrypts as soon as `k`
//! shards verify; replies that have already arrived by then are still checked, so a fast liar is
//! caught. Stragglers are erasures and are not waited for.
//!
//! Only verified shards are paid. A shard whose receipt verifies but whose `b*` fails a sketch is
//! suspended; [`ColShardPool::judge`] recomputes the shard's `b*` from its public weights between
//! tokens. A differing cell quarantines the worker and queues [`ColShardEvidence`] against that
//! shard alone; a match means the sketch was at fault and the worker is live again, unless it was
//! quarantined meanwhile. A suspect shard's cooldown doubles per consecutive strike and
//! [`super::MAX_SUSPECT_STRIKES`] strikes without a verified reply quarantine it. A receipt that
//! fails only the slot window refreshes the attached [`SlotClock`] and, if still outside, makes the
//! shard suspect for [`ShardOutcome::SlotSkew`].

use std::collections::VecDeque;
use std::sync::mpsc;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::colshard::{ColShardError, ColShardedLayer, ColShardedSetup, VerifiedShard};
use dark_pouw::stream_reinspire::{
    ksk_upload_dispute58_root, KskUpload, PackedDirectStreamSketch, PackedStreamBatchQuery,
    PackedStreamResponse, PackedStreamServerLayer, StreamError, StreamMaskPublic, StreamReject,
    StreamSession,
};
use dregg_id::ed448::{Ed448SigningKey, Ed448VerifyingKey};

use super::{suspect_cooldown, MAX_SUSPECT_STRIKES};
use crate::slot_clock::SlotClock;
use crate::verified_receipt::{ReceiptExpectation, VerifiedReceipt, VerifiedReceiptError};
use thiserror::Error;

use crate::worker_ed448::{WorkerQueryAuth, WorkerStreamReceipt};

/// One limb's answer: `b*` and the worker's receipt over it.
#[derive(Clone, Debug)]
pub struct ShardLimbReply {
    pub resp: PackedStreamResponse,
    pub receipt: WorkerStreamReceipt,
}

/// One untrusted shard worker: the public limb weights of one shard, no key.
pub trait ColShardWorker: Send + Sync {
    fn worker_key(&self) -> Ed448VerifyingKey;
    /// SHA-256 of the shard operator's bonded ML-DSA-44 receipt key, as the client pinned it.
    fn mldsa44_pin(&self) -> [u8; 32];
    /// Answer the shared query once per limb, each with a receipt binding `auth`.
    fn query(
        &self,
        upload: &KskUpload,
        query: &PackedStreamBatchQuery,
        auth: &WorkerQueryAuth,
    ) -> Result<Vec<ShardLimbReply>, String>;
}

/// Recomputes an honest limb `b*` from public data, as the court would.
pub trait ShardRecompute: Send + Sync {
    fn honest_b_star(&self, shard: usize, limb: usize, query: &PackedStreamBatchQuery, upload: &KskUpload) -> Option<Vec<u64>>;
}

/// The public shard weights and their server records.
pub struct PublicShardWeights {
    pub servers: Vec<Vec<PackedStreamServerLayer>>,
    pub weights: Vec<Vec<IntWeight>>,
}

impl PublicShardWeights {
    pub fn from_setup(setup: ColShardedSetup) -> Self {
        Self { servers: setup.servers, weights: setup.weights }
    }
}

impl ShardRecompute for PublicShardWeights {
    fn honest_b_star(&self, shard: usize, limb: usize, query: &PackedStreamBatchQuery, upload: &KskUpload) -> Option<Vec<u64>> {
        let srv = self.servers.get(shard)?.get(limb)?;
        let w = self.weights.get(shard)?.get(limb)?;
        srv.respond_packed_rows(w, query, upload).map(|(r, _, _)| r.b_star)
    }
}

/// The client's state for one column-sharded layer: public records and masks, private sketches.
pub struct ColShardClientLayer {
    pub layer: ColShardedLayer,
    pub masks: Vec<Vec<StreamMaskPublic>>,
    pub sketches: Vec<Vec<PackedDirectStreamSketch>>,
    /// `matrix_idx` of limb `l` of shard `s` in receipts: `matrix_base + s * MAX_LIMBS + l`.
    pub matrix_base: u32,
}

impl ColShardClientLayer {
    pub fn matrix_idx(&self, shard: usize, limb: usize) -> u32 {
        self.matrix_base + (shard * dark_pouw::stream_reinspire::colshard::COLSHARD_MAX_LIMBS + limb) as u32
    }
}

#[derive(Clone, Debug)]
pub struct ColShardConfig {
    pub channel: [u8; 32],
    pub model_id: u64,
    pub fee: u64,
    pub max_skew: u64,
    /// Hard deadline for `k` shards to verify.
    pub deadline: Duration,
    /// How long a timed-out or transport-failed shard stays out before a verified reply can re-admit it.
    pub suspect_cooldown: Duration,
}

/// What became of one shard in one projection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShardOutcome {
    /// Verified and decrypted.
    Decoded,
    /// Verified, not needed for decoding (paid all the same).
    VerifiedSpare,
    /// Still running when `k` shards had verified: an erasure, not a fault.
    Straggler,
    /// No reply by the deadline while fewer than `k` had verified; the shard becomes suspect.
    Timeout,
    WorkerError(String),
    /// The receipt does not bind this worker, layer, the client's `QAUTH` or the `b*`.
    ReceiptRejected(String),
    /// The receipt is valid but its `issued_slot` is outside `max_skew` of the client's slot even
    /// after a slot refresh: transient, the shard becomes suspect.
    SlotSkew,
    /// Shape or mask-digest failure.
    Malformed(StreamReject),
    /// Signed `b*` failed a sketch: suspended until [`ColShardPool::judge`].
    AwaitingJudgement,
    /// Quarantined, suspended, or still cooling down before this projection.
    Skipped,
}

pub struct ColShardProjection {
    pub output: Vec<i64>,
    pub outcomes: Vec<ShardOutcome>,
    /// Shards whose replies were decrypted.
    pub decoded_from: Vec<usize>,
    /// Shards whose fee is owed (verified replies only).
    pub paid: Vec<usize>,
    /// For each shard in `paid`, the verified receipt of every limb, under that shard's pins.
    pub paid_receipts: Vec<(usize, Vec<VerifiedReceipt>)>,
    pub sk_reads: u64,
    /// Secret reads before the `k`-th verified shard: always `0`.
    pub sk_reads_before_decode: u64,
    pub elapsed: Duration,
}

#[derive(Debug, Error)]
pub enum ColShardPoolError {
    #[error("stream session: {0:?}")]
    Session(StreamError),
    #[error("query or upload has non-canonical residues")]
    Roots,
    #[error("only {verified} of the {needed} needed shards verified")]
    TooFewShards { verified: usize, needed: usize, outcomes: Vec<ShardOutcome> },
    #[error("column-shard decode: {0:?}")]
    Decode(ColShardError),
}

/// What the pool keeps against a shard worker whose signed `b*` differs from the recomputation.
#[derive(Clone)]
pub struct ColShardEvidence {
    pub shard: usize,
    pub limb: usize,
    pub worker: Ed448VerifyingKey,
    pub row: usize,
    pub col: usize,
    pub receipt: WorkerStreamReceipt,
    pub auth: WorkerQueryAuth,
    pub query: PackedStreamBatchQuery,
    pub upload: KskUpload,
    pub resp: PackedStreamResponse,
}

impl ColShardEvidence {
    /// The receipt is the worker's signature over this `b*`, under the client's `QAUTH` for this query.
    pub fn verify_admissibility(&self, observed_slot: u64, max_skew: u64) -> Result<(), String> {
        if self.receipt.worker != self.worker {
            return Err("receipt worker key mismatch".into());
        }
        let b_root = self.resp.dispute58_b_star_root().ok_or("non-canonical b*")?;
        self.receipt.verify_against_client_auth(&self.auth, &b_root, observed_slot, max_skew).map_err(|e| e.to_string())?;
        if self.query.dispute58_query_root() != Some(self.auth.query_root) {
            return Err("query_root mismatch against QAUTH".into());
        }
        if ksk_upload_dispute58_root(std::slice::from_ref(&self.upload)) != Some(self.auth.ksk_root) {
            return Err("ksk_root mismatch against QAUTH".into());
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ColShardVerdict {
    Convicted { shard: usize, limb: usize, row: usize, col: usize },
    SketchFault { shard: usize },
    /// No differing cell was found, but some limb could not be recomputed. The shard stays suspended and
    /// its reply stays queued for a later [`ColShardPool::judge`].
    Unjudged { shard: usize },
}

#[allow(clippy::too_many_arguments)]
/// Every limb's receipt through [`VerifiedReceipt::verify`]: this shard's pinned Ed448 and ML-DSA-44
/// keys, the model, the limb's matrix, the row count, the client's `QAUTH` and the limb's response.
fn check_receipts(
    cfg: &ColShardConfig,
    key: &Ed448VerifyingKey,
    mldsa44_pin: [u8; 32],
    layer: &ColShardClientLayer,
    shard: usize,
    auth: &WorkerQueryAuth,
    replies: &[ShardLimbReply],
    send_rows: usize,
    clock: &SlotClock,
) -> Result<Vec<VerifiedReceipt>, VerifiedReceiptError> {
    if replies.len() != layer.layer.limbs(shard) {
        return Err(VerifiedReceiptError { reason: "limb count".into(), slot_skew_only: false });
    }
    let m_rows = u32::try_from(send_rows)
        .map_err(|_| VerifiedReceiptError { reason: "row count".into(), slot_skew_only: false })?;
    replies
        .iter()
        .enumerate()
        .map(|(l, r)| {
            let expected = ReceiptExpectation {
                expected_worker_pk: key.0,
                expected_model_id: cfg.model_id,
                expected_matrix_idx: layer.matrix_idx(shard, l),
                expected_m_rows: m_rows,
                non_zero_mldsa44_pin: mldsa44_pin,
                max_slot_skew: cfg.max_skew,
            };
            VerifiedReceipt::verify(&r.receipt, expected, auth, &r.resp, clock)
        })
        .collect()
}

enum Arrival<'a> {
    Verified(VerifiedShard<'a>, Vec<VerifiedReceipt>),
    Failed(ShardOutcome, FailureState, Option<Suspect>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FailureState {
    Suspended,
    Suspect,
    Quarantined,
}

struct Suspect {
    shard: usize,
    auth: WorkerQueryAuth,
    query: PackedStreamBatchQuery,
    upload: KskUpload,
    replies: Vec<ShardLimbReply>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SlotState {
    Live,
    Suspended,
    Suspect { since: Instant, strikes: u32 },
    Quarantined,
}

pub struct ColShardPool {
    workers: Vec<Arc<dyn ColShardWorker>>,
    state: Vec<SlotState>,
    client_sk: Ed448SigningKey,
    cfg: ColShardConfig,
    seq: u64,
    suspects: VecDeque<Suspect>,
    outbox: Vec<ColShardEvidence>,
    slot_clock: Option<SlotClock>,
}

impl ColShardPool {
    /// `workers[s]` serves shard `s`.
    pub fn new(workers: Vec<Arc<dyn ColShardWorker>>, client_sk: Ed448SigningKey, cfg: ColShardConfig) -> Self {
        let state = vec![SlotState::Live; workers.len()];
        Self { workers, state, client_sk, cfg, seq: 0, suspects: VecDeque::new(), outbox: Vec::new(), slot_clock: None }
    }

    /// Read the observed slot from `clock` (raised to each call's `slot` argument).
    pub fn set_slot_clock(&mut self, clock: SlotClock) {
        self.slot_clock = Some(clock);
    }

    /// The next `QAUTH` sequence number; persist it with the channel.
    pub fn next_seq(&self) -> u64 {
        self.seq
    }

    /// Continue the channel's sequence from a persisted [`Self::next_seq`]; never moves backward.
    pub fn resume_seq(&mut self, seq: u64) {
        self.seq = self.seq.max(seq);
    }

    pub fn is_quarantined(&self, shard: usize) -> bool {
        self.state.get(shard) == Some(&SlotState::Quarantined)
    }

    pub fn outbox(&self) -> &[ColShardEvidence] {
        &self.outbox
    }

    pub fn is_live(&self, shard: usize) -> bool {
        self.state.get(shard) == Some(&SlotState::Live)
    }

    pub fn is_suspect(&self, shard: usize) -> bool {
        matches!(self.state.get(shard), Some(SlotState::Suspect { .. }))
    }

    /// A strike: strikes accumulate until a verified reply makes the shard live, and the
    /// [`MAX_SUSPECT_STRIKES`]-th quarantines it. Quarantine is never downgraded.
    fn mark_suspect(&mut self, shard: usize) {
        let strikes = match self.state[shard] {
            SlotState::Quarantined => return,
            SlotState::Suspect { strikes, .. } => strikes.saturating_add(1),
            _ => 1,
        };
        self.state[shard] = if strikes >= MAX_SUSPECT_STRIKES {
            SlotState::Quarantined
        } else {
            SlotState::Suspect { since: Instant::now(), strikes }
        };
    }

    fn apply_failure(&mut self, shard: usize, state: FailureState) {
        match state {
            FailureState::Suspended if self.state[shard] != SlotState::Quarantined => {
                self.state[shard] = SlotState::Suspended
            }
            FailureState::Suspended => {}
            FailureState::Suspect => self.mark_suspect(shard),
            FailureState::Quarantined => self.state[shard] = SlotState::Quarantined,
        }
    }

    /// One projection of `active_rows` rows of `x` through `layer` under `session`.
    pub fn project(
        &mut self,
        session: &StreamSession,
        layer: &ColShardClientLayer,
        x: &[i8],
        active_rows: usize,
        slot: u64,
    ) -> Result<ColShardProjection, ColShardPoolError> {
        let t0 = Instant::now();
        let slot = match &self.slot_clock {
            Some(c) => {
                c.observe(slot);
                c.now()
            }
            None => slot,
        };
        let n = layer.layer.n();
        let k = layer.layer.code.k();
        let reads0 = session.sk_reads();
        let (query, pending) =
            session.query_packed_rows(&layer.layer.query, x, active_rows).map_err(ColShardPoolError::Session)?;
        let upload = session.upload()[0].clone();
        let query_root = query.dispute58_query_root().ok_or(ColShardPoolError::Roots)?;
        let ksk_root = ksk_upload_dispute58_root(std::slice::from_ref(&upload)).ok_or(ColShardPoolError::Roots)?;
        let send_rows = query.packed_rows;
        let shared = Arc::new((query.clone(), upload.clone()));

        let mut outcomes = vec![ShardOutcome::Skipped; n];
        let mut auths = Vec::with_capacity(n);
        let (tx, rx) = mpsc::channel::<(usize, Result<Vec<ShardLimbReply>, String>)>();
        let mut in_flight = 0usize;
        for (s, worker) in self.workers.iter().enumerate().take(n) {
            let auth = WorkerQueryAuth::sign(
                self.cfg.channel,
                self.seq,
                query_root,
                ksk_root,
                slot,
                self.cfg.fee,
                &self.client_sk,
            );
            self.seq += 1;
            auths.push(auth);
            let eligible = match self.state[s] {
                SlotState::Live => true,
                SlotState::Suspect { since, strikes } => {
                    t0.saturating_duration_since(since) >= suspect_cooldown(self.cfg.suspect_cooldown, strikes)
                }
                SlotState::Suspended | SlotState::Quarantined => false,
            };
            if !eligible {
                continue;
            }
            outcomes[s] = ShardOutcome::Straggler;
            in_flight += 1;
            let (worker, tx, shared) = (worker.clone(), tx.clone(), shared.clone());
            thread::spawn(move || {
                let _ = tx.send((s, worker.query(&shared.1, &shared.0, &auth)));
            });
        }
        drop(tx);

        let deadline = t0 + self.cfg.deadline;
        let keys: Vec<(Ed448VerifyingKey, [u8; 32])> =
            self.workers.iter().map(|w| (w.worker_key(), w.mldsa44_pin())).collect();
        let cfg = self.cfg.clone();
        let clock = self.slot_clock.clone().unwrap_or_else(|| SlotClock::manual(slot));
        let arrive = |s: usize, res: Result<Vec<ShardLimbReply>, String>| {
            let replies = match res {
                Ok(r) => r,
                Err(e) => return Arrival::Failed(ShardOutcome::WorkerError(e), FailureState::Suspect, None),
            };
            // A failure of the observed-slot window alone refreshes the clock inside `verify`; a
            // shard still outside it is suspect (transient), never quarantined for it.
            let receipts = match check_receipts(&cfg, &keys[s].0, keys[s].1, layer, s, &auths[s], &replies, send_rows, &clock) {
                Ok(r) => r,
                Err(e) if e.slot_skew_only => {
                    return Arrival::Failed(ShardOutcome::SlotSkew, FailureState::Suspect, None)
                }
                Err(e) => {
                    return Arrival::Failed(ShardOutcome::ReceiptRejected(e.reason), FailureState::Quarantined, None)
                }
            };
            let resps: Vec<PackedStreamResponse> = replies.iter().map(|r| r.resp.clone()).collect();
            match session.verify_colshard_reply(&pending, &layer.layer, s, resps, &layer.masks[s], &layer.sketches[s]) {
                Ok(v) => Arrival::Verified(v, receipts),
                Err(rej) if rej.reject == StreamReject::Direct => {
                    let suspect = Suspect { shard: s, auth: auths[s], query: query.clone(), upload: upload.clone(), replies };
                    Arrival::Failed(ShardOutcome::AwaitingJudgement, FailureState::Suspended, Some(suspect))
                }
                Err(rej) => Arrival::Failed(ShardOutcome::Malformed(rej.reject), FailureState::Quarantined, None),
            }
        };

        let mut verified = Vec::with_capacity(n);
        let mut paid = Vec::new();
        let mut paid_receipts = Vec::new();
        let mut draining = false;
        loop {
            // Wait for replies until `k` verify or the deadline; then take only what has already arrived,
            // so a fast liar does not escape because `k` were enough.
            let (s, res) = if !draining && verified.len() < k && in_flight > 0 {
                let now = Instant::now();
                match deadline.checked_duration_since(now).map(|left| rx.recv_timeout(left)) {
                    Some(Ok(m)) => m,
                    _ => {
                        draining = true;
                        continue;
                    }
                }
            } else {
                match rx.try_recv() {
                    Ok(m) => m,
                    Err(_) => break,
                }
            };
            in_flight -= 1;
            match arrive(s, res) {
                Arrival::Verified(v, receipts) => {
                    outcomes[s] = ShardOutcome::VerifiedSpare;
                    self.state[s] = SlotState::Live;
                    paid.push(s);
                    paid_receipts.push((s, receipts));
                    verified.push(v);
                }
                Arrival::Failed(outcome, st, suspect) => {
                    outcomes[s] = outcome;
                    self.apply_failure(s, st);
                    self.suspects.extend(suspect);
                }
            }
        }
        if verified.len() < k {
            for (s, o) in outcomes.iter_mut().enumerate() {
                if *o == ShardOutcome::Straggler {
                    *o = ShardOutcome::Timeout;
                    self.mark_suspect(s);
                }
            }
        }
        let sk_reads_before_decode = session.sk_reads() - reads0;
        if verified.len() < k {
            return Err(ColShardPoolError::TooFewShards { verified: verified.len(), needed: k, outcomes });
        }
        verified.sort_by_key(VerifiedShard::shard);
        let decoded_from: Vec<usize> = verified.iter().take(k).map(VerifiedShard::shard).collect();
        let output = session.decrypt_colshard(&pending, &layer.layer, &verified).map_err(ColShardPoolError::Decode)?;
        for &s in &decoded_from {
            outcomes[s] = ShardOutcome::Decoded;
        }
        paid.sort_unstable();
        paid_receipts.sort_unstable_by_key(|(s, _)| *s);
        Ok(ColShardProjection {
            output,
            outcomes,
            decoded_from,
            paid,
            paid_receipts,
            sk_reads: session.sk_reads() - reads0,
            sk_reads_before_decode,
            elapsed: t0.elapsed(),
        })
    }

    /// Recompute every suspended shard's `b*` from public weights. A differing cell convicts that shard
    /// and queues [`ColShardEvidence`]; agreement of every limb exonerates it (the sketch was wrong). A limb
    /// that cannot be recomputed is not agreement: without a differing cell elsewhere the shard stays
    /// suspended and is judged again on the next call.
    pub fn judge(&mut self, recompute: &dyn ShardRecompute) -> Vec<ColShardVerdict> {
        let mut out = Vec::new();
        let mut unjudged = VecDeque::new();
        while let Some(sus) = self.suspects.pop_front() {
            let mut unavailable = false;
            let located = sus.replies.iter().enumerate().find_map(|(l, r)| {
                let Some(honest) = recompute.honest_b_star(sus.shard, l, &sus.query, &sus.upload) else {
                    unavailable = true;
                    return None;
                };
                if honest.len() != r.resp.b_star.len() {
                    unavailable = true;
                    return None;
                }
                let cell = r.resp.b_star.iter().zip(&honest).position(|(a, b)| a != b)?;
                Some((l, cell))
            });
            match located {
                Some((limb, cell)) => {
                    let r = &sus.replies[limb];
                    let n_cols = r.resp.n_cols.max(1);
                    let (row, col) = (cell / n_cols, cell % n_cols);
                    self.outbox.push(ColShardEvidence {
                        shard: sus.shard,
                        limb,
                        worker: self.workers[sus.shard].worker_key(),
                        row,
                        col,
                        receipt: r.receipt,
                        auth: sus.auth,
                        query: sus.query,
                        upload: sus.upload,
                        resp: r.resp.clone(),
                    });
                    self.state[sus.shard] = SlotState::Quarantined;
                    out.push(ColShardVerdict::Convicted { shard: sus.shard, limb, row, col });
                }
                None if unavailable => {
                    if self.state[sus.shard] != SlotState::Quarantined {
                        self.state[sus.shard] = SlotState::Suspended;
                    }
                    out.push(ColShardVerdict::Unjudged { shard: sus.shard });
                    unjudged.push_back(sus);
                }
                None => {
                    // Exonerates this reply only: a shard quarantined since stays quarantined.
                    if self.state[sus.shard] == SlotState::Suspended {
                        self.state[sus.shard] = SlotState::Live;
                    }
                    out.push(ColShardVerdict::SketchFault { shard: sus.shard });
                }
            }
        }
        self.suspects = unjudged;
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dark_pouw::stream_reinspire::colshard::ColShardCode;
    use dark_pouw::stream_reinspire::{PackedPrestagedMask, StreamParams, Q_STREAM};
    use dark_pouw::xof::SeedSource;
    use dregg_id::ed448::{Ed448Signature, SIGNATURE_LEN};
    use dreggference_wire::pq_receipt::PqAttestation;

    const CRS: [u8; 32] = [0x6d; 32];

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Behaviour {
        Honest { delay_ms: u64 },
        Stall,
        Liar,
    }

    struct Worker {
        shard: usize,
        sk: Ed448SigningKey,
        behaviour: std::sync::Mutex<Behaviour>,
        public: Arc<PublicShardWeights>,
        model_id: u64,
        matrix_base: u32,
    }

    impl ColShardWorker for Worker {
        fn worker_key(&self) -> Ed448VerifyingKey {
            self.sk.verifying_key()
        }

        fn mldsa44_pin(&self) -> [u8; 32] {
            crate::receipt_pq::ReceiptPqKey::from_ed448(&self.sk).pk_hash()
        }

        fn query(&self, upload: &KskUpload, query: &PackedStreamBatchQuery, auth: &WorkerQueryAuth) -> Result<Vec<ShardLimbReply>, String> {
            self.answer(upload, query, auth, None)
        }
    }

    impl Worker {
        fn answer(
            &self,
            upload: &KskUpload,
            query: &PackedStreamBatchQuery,
            auth: &WorkerQueryAuth,
            staged: Option<&[PackedPrestagedMask]>,
        ) -> Result<Vec<ShardLimbReply>, String> {
            let behaviour = *self.behaviour.lock().unwrap();
            match behaviour {
                Behaviour::Stall => thread::sleep(Duration::from_secs(5)),
                Behaviour::Honest { delay_ms } => thread::sleep(Duration::from_millis(delay_ms)),
                Behaviour::Liar => {}
            }
            let srvs = &self.public.servers[self.shard];
            let ws = &self.public.weights[self.shard];
            srvs.iter()
                .zip(ws)
                .enumerate()
                .map(|(l, (srv, w))| {
                    let mut resp = match staged {
                        Some(masks) => srv.apply_prestaged_scan(w, query, &masks[l]).ok_or("scan")?.0,
                        None => srv.respond_packed_rows(w, query, upload).ok_or("respond")?.0,
                    };
                    if behaviour == Behaviour::Liar && l + 1 == srvs.len() {
                        resp.b_star[11] = (resp.b_star[11] + 1) % Q_STREAM;
                    }
                    let receipt = WorkerStreamReceipt {
                        channel: auth.channel,
                        worker: self.sk.verifying_key(),
                        model_id: self.model_id,
                        matrix_idx: self.matrix_base + (self.shard * dark_pouw::stream_reinspire::colshard::COLSHARD_MAX_LIMBS + l) as u32,
                        m_rows: query.packed_rows as u32,
                        seq: auth.seq,
                        issued_slot: auth.min_slot,
                        query_root: auth.query_root,
                        ksk_root: auth.ksk_root,
                        y_root: resp.y_root,
                        b_star_root: resp.dispute58_b_star_root().ok_or("b* root")?,
                        fee: auth.fee,
                        signature: Ed448Signature([0; SIGNATURE_LEN]),
                        pq: PqAttestation::UNSIGNED,
                    }
                    .sign_with(&self.sk, &crate::receipt_pq::ReceiptPqKey::from_ed448(&self.sk));
                    Ok(ShardLimbReply { resp, receipt })
                })
                .collect()
        }
    }

    fn weight(k: usize, n: usize, seed: u64) -> IntWeight {
        let mut s = seed;
        let w = (0..k * n)
            .map(|_| {
                s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (((s >> 33) % 255) as i64 - 127) as i8
            })
            .collect();
        IntWeight::from_integers(k, n, w).unwrap()
    }

    /// `(k, r) = (2, 2)` over full-range weights: shard 1 stalls past the projection, shard 3 signs a corrupted
    /// `b*` and answers first. The liar is rejected before any secret read and is not paid, data shard 0 and
    /// parity shard 2 decode bit-exactly, and the judge convicts shard 3 alone.
    #[test]
    fn stall_plus_signed_liar_decodes_from_k_and_slashes_only_the_liar() {
        let p = StreamParams::insecure_test(128);
        let (k_in, n_cols, rows) = (32usize, 40usize, 4usize);
        let w = weight(k_in, n_cols, 0xC01_5A4D);
        let setup = ColShardedSetup::setup(&p, &CRS, 4, &w, ColShardCode::cauchy(2, 2).unwrap(), rows, None).unwrap();
        let entropy = SeedSource::OsEntropy;
        let client = ColShardClientLayer {
            sketches: setup.build_sketches(&entropy).unwrap(),
            masks: setup.masks.clone(),
            layer: setup.layer.clone(),
            matrix_base: 100,
        };
        let public = Arc::new(PublicShardWeights::from_setup(setup));
        let behaviours = [
            Behaviour::Honest { delay_ms: 200 },
            Behaviour::Stall,
            Behaviour::Honest { delay_ms: 200 },
            Behaviour::Liar,
        ];
        let workers: Vec<Arc<dyn ColShardWorker>> = behaviours
            .iter()
            .enumerate()
            .map(|(s, &behaviour)| {
                Arc::new(Worker {
                    shard: s,
                    sk: Ed448SigningKey::from_seed([0x40 + s as u8; 57]),
                    behaviour: std::sync::Mutex::new(behaviour),
                    public: public.clone(),
                    model_id: 7,
                    matrix_base: 100,
                }) as Arc<dyn ColShardWorker>
            })
            .collect();
        let cfg = ColShardConfig {
            channel: [0xC5; 32],
            model_id: 7,
            fee: 10,
            max_skew: 4,
            deadline: Duration::from_secs(3),
            suspect_cooldown: Duration::from_secs(30),
        };
        let mut pool = ColShardPool::new(workers, Ed448SigningKey::from_seed([0x11; 57]), cfg);
        let session = StreamSession::new_single(&p, &CRS, &entropy).unwrap();
        let x: Vec<i8> = (0..rows * k_in).map(|i| ((i * 7 + 3) % 31) as i8 - 15).collect();

        let proj = pool.project(&session, &client, &x, rows, 1_000).unwrap();
        let xi: Vec<i64> = x.iter().map(|&v| v as i64).collect();
        let truth: Vec<i64> = dark_pouw::proof_freivalds::exact_int_gemm(&xi, &w.w, rows, k_in, n_cols)
            .into_iter()
            .map(|v| v as i64)
            .collect();
        assert_eq!(proj.output, truth);
        assert_eq!(proj.decoded_from, vec![0, 2]);
        assert_eq!(proj.paid, vec![0, 2]);
        let paid_limbs: Vec<_> = proj.paid_receipts.iter().map(|(s, r)| (*s, r.len())).collect();
        assert_eq!(paid_limbs, vec![(0, client.layer.limbs(0)), (2, client.layer.limbs(2))]);
        assert_eq!(proj.sk_reads_before_decode, 0);
        assert_eq!(
            proj.outcomes,
            vec![ShardOutcome::Decoded, ShardOutcome::Straggler, ShardOutcome::Decoded, ShardOutcome::AwaitingJudgement]
        );
        assert!(proj.elapsed < Duration::from_secs(3), "did not wait for the straggler");
        assert!(client.sketches[3].last().unwrap().is_retired());
        assert!(!pool.is_live(3) && pool.is_live(1));

        // R2-5: a judge that cannot recompute establishes nothing. The liar is not re-admitted, nothing is
        // queued as evidence, and the reply waits for a judge that can.
        struct NoWeights;
        impl ShardRecompute for NoWeights {
            fn honest_b_star(&self, _: usize, _: usize, _: &PackedStreamBatchQuery, _: &KskUpload) -> Option<Vec<u64>> {
                None
            }
        }
        assert_eq!(pool.judge(&NoWeights), vec![ColShardVerdict::Unjudged { shard: 3 }]);
        assert!(!pool.is_live(3));
        assert!(pool.outbox().is_empty());

        let verdicts = pool.judge(public.as_ref());
        let last_limb = client.layer.limbs(3) - 1;
        assert_eq!(verdicts, vec![ColShardVerdict::Convicted { shard: 3, limb: last_limb, row: 0, col: 11 }]);
        assert_eq!(pool.outbox().len(), 1);
        let ev = &pool.outbox()[0];
        assert_eq!((ev.shard, ev.worker), (3, Ed448SigningKey::from_seed([0x43; 57]).verifying_key()));
        ev.verify_admissibility(1_000, 4).unwrap();
    }

    /// A shard worker whose receipts carry an ML-DSA-44 key other than its operator's pin.
    struct Mispinned(Arc<Worker>);

    impl ColShardWorker for Mispinned {
        fn worker_key(&self) -> Ed448VerifyingKey {
            self.0.worker_key()
        }
        fn mldsa44_pin(&self) -> [u8; 32] {
            crate::receipt_pq::ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed([0xEE; 57])).pk_hash()
        }
        fn query(&self, upload: &KskUpload, query: &PackedStreamBatchQuery, auth: &WorkerQueryAuth) -> Result<Vec<ShardLimbReply>, String> {
            self.0.query(upload, query, auth)
        }
    }

    #[test]
    fn colshard_receipts_under_an_unpinned_mldsa_key_quarantine_the_shard_before_its_sketch() {
        let p = StreamParams::insecure_test(128);
        let (k_in, n_cols, rows) = (32usize, 40usize, 4usize);
        let w = weight(k_in, n_cols, 0xC01_5A4E);
        let setup = ColShardedSetup::setup(&p, &CRS, 4, &w, ColShardCode::cauchy(2, 2).unwrap(), rows, None).unwrap();
        let entropy = SeedSource::OsEntropy;
        let client = ColShardClientLayer {
            sketches: setup.build_sketches(&entropy).unwrap(),
            masks: setup.masks.clone(),
            layer: setup.layer.clone(),
            matrix_base: 100,
        };
        let public = Arc::new(PublicShardWeights::from_setup(setup));
        let workers: Vec<Arc<dyn ColShardWorker>> = (0..4)
            .map(|s| {
                let w = Arc::new(Worker {
                    shard: s,
                    sk: Ed448SigningKey::from_seed([0x50 + s as u8; 57]),
                    // The mispinned shard answers first, so its receipts are checked before `k`
                    // honest shards could make it a straggler.
                    behaviour: std::sync::Mutex::new(Behaviour::Honest { delay_ms: if s == 1 { 0 } else { 300 } }),
                    public: public.clone(),
                    model_id: 7,
                    matrix_base: 100,
                });
                if s == 1 {
                    Arc::new(Mispinned(w)) as Arc<dyn ColShardWorker>
                } else {
                    w as Arc<dyn ColShardWorker>
                }
            })
            .collect();
        let cfg = ColShardConfig {
            channel: [0xC6; 32],
            model_id: 7,
            fee: 10,
            max_skew: 4,
            deadline: Duration::from_secs(3),
            suspect_cooldown: Duration::from_secs(30),
        };
        let mut pool = ColShardPool::new(workers, Ed448SigningKey::from_seed([0x12; 57]), cfg);
        let session = StreamSession::new_single(&p, &CRS, &entropy).unwrap();
        let x: Vec<i8> = (0..rows * k_in).map(|i| ((i * 5 + 1) % 29) as i8 - 14).collect();
        let proj = pool.project(&session, &client, &x, rows, 1_000).unwrap();
        assert!(matches!(proj.outcomes[1], ShardOutcome::ReceiptRejected(_)), "{:?}", proj.outcomes[1]);
        assert!(!proj.paid.contains(&1));
        assert!(proj.paid_receipts.iter().all(|(s, _)| *s != 1));
        assert!(!client.sketches[1].last().unwrap().is_retired(), "refused before its sketch");
        assert!(pool.is_quarantined(1));
    }

    #[test]
    fn colshard_strikes_cap_at_quarantine_and_quarantine_is_sticky() {
        let cfg = ColShardConfig {
            channel: [0xC7; 32],
            model_id: 9,
            fee: 10,
            max_skew: 4,
            deadline: Duration::from_millis(250),
            suspect_cooldown: Duration::from_millis(500),
        };
        let mut pool = ColShardPool::new(Vec::new(), Ed448SigningKey::from_seed([0x13; 57]), cfg);
        pool.state = vec![SlotState::Live];
        for strike in 1..MAX_SUSPECT_STRIKES {
            pool.apply_failure(0, FailureState::Suspect);
            assert!(matches!(pool.state[0], SlotState::Suspect { strikes, .. } if strikes == strike));
        }
        pool.apply_failure(0, FailureState::Suspect);
        assert!(pool.is_quarantined(0), "a flapping shard is quarantined");
        pool.apply_failure(0, FailureState::Suspended);
        pool.apply_failure(0, FailureState::Suspect);
        assert!(pool.is_quarantined(0), "no later failure downgrades quarantine");
        pool.resume_seq(41);
        pool.resume_seq(7);
        assert_eq!(pool.next_seq(), 41);
    }

    #[test]
    fn colshard_timed_out_shard_is_suspect_and_verified_probe_readmits_it() {
        let p = StreamParams::insecure_test(128);
        let (k_in, n_cols, rows) = (32usize, 40usize, 4usize);
        let w = weight(k_in, n_cols, 0xC01_5A4D);
        let setup = ColShardedSetup::setup(&p, &CRS, 3, &w, ColShardCode::cauchy(2, 1).unwrap(), rows, None).unwrap();
        let entropy = SeedSource::OsEntropy;
        let client = ColShardClientLayer {
            sketches: setup.build_sketches(&entropy).unwrap(),
            masks: setup.masks.clone(),
            layer: setup.layer.clone(),
            matrix_base: 200,
        };
        let public = Arc::new(PublicShardWeights::from_setup(setup));
        // Preparing masks can queue behind unrelated jobs on the process-wide pool.
        // Stage both sessions before either deadline. The scan and signed replies
        // still depend on the actual query, and the pool verifies every limb.
        struct StagedWorker {
            worker: Worker,
            ready: Vec<(KskUpload, Vec<PackedPrestagedMask>)>,
            release: std::sync::Mutex<mpsc::Receiver<()>>,
        }

        impl ColShardWorker for StagedWorker {
            fn worker_key(&self) -> Ed448VerifyingKey {
                self.worker.worker_key()
            }

            fn mldsa44_pin(&self) -> [u8; 32] {
                self.worker.mldsa44_pin()
            }

            fn query(&self, upload: &KskUpload, query: &PackedStreamBatchQuery, auth: &WorkerQueryAuth) -> Result<Vec<ShardLimbReply>, String> {
                let Some((_, masks)) = self.ready.iter().find(|(key, _)| key == upload) else {
                    // Keep the request in flight until the projection has returned.
                    let _ = self.release.lock().unwrap().recv_timeout(Duration::from_secs(5));
                    return Err("stall released".into());
                };
                self.worker.answer(upload, query, auth, Some(masks))
            }
        }

        let session = StreamSession::new_single(&p, &CRS, &entropy).unwrap();
        let session2 = StreamSession::new_single(&p, &CRS, &entropy).unwrap();
        let mut stalls = Vec::new();
        let workers: Vec<Arc<dyn ColShardWorker>> = (0..3)
            .map(|s| {
                let worker = Worker {
                    shard: s,
                    sk: Ed448SigningKey::from_seed([0x60 + s as u8; 57]),
                    behaviour: std::sync::Mutex::new(Behaviour::Honest { delay_ms: 0 }),
                    public: public.clone(),
                    model_id: 9,
                    matrix_base: 200,
                };
                let mut ready = Vec::new();
                for (round, answers) in [(&session, s == 2), (&session2, s != 1)] {
                    if answers {
                        let upload = &round.upload()[0];
                        let masks = public.servers[s].iter().zip(&public.weights[s])
                            .map(|(srv, w)| srv.prestage_mask(w, upload).unwrap())
                            .collect();
                        ready.push((upload.clone(), masks));
                    }
                }
                let (tx, rx) = mpsc::channel();
                stalls.push(tx);
                Arc::new(StagedWorker { worker, ready, release: std::sync::Mutex::new(rx) }) as Arc<dyn ColShardWorker>
            })
            .collect();
        let cfg = ColShardConfig {
            channel: [0xC6; 32],
            model_id: 9,
            fee: 10,
            max_skew: 4,
            deadline: Duration::from_millis(250),
            suspect_cooldown: Duration::from_millis(500),
        };
        let mut pool = ColShardPool::new(workers, Ed448SigningKey::from_seed([0x12; 57]), cfg);
        let x: Vec<i8> = (0..rows * k_in).map(|i| ((i * 7 + 3) % 31) as i8 - 15).collect();

        let started = Instant::now();
        match pool.project(&session, &client, &x, rows, 1_000) {
            Err(ColShardPoolError::TooFewShards { verified, needed, outcomes }) => {
                assert_eq!((verified, needed), (1, 2), "{outcomes:?}");
                assert_eq!(outcomes, vec![ShardOutcome::Timeout, ShardOutcome::Timeout, ShardOutcome::VerifiedSpare]);
            }
            other => panic!("expected two timeouts, got {:?}", other.map(|p| p.decoded_from)),
        }
        assert!(started.elapsed() >= pool.cfg.deadline, "returned before the timeout");
        drop(stalls);
        assert!(pool.is_suspect(0) && pool.is_suspect(1));
        assert!(!pool.is_live(0) && !pool.is_live(1) && pool.is_live(2));

        match &mut pool.state[0] {
            SlotState::Suspect { since, .. } => *since = Instant::now() - Duration::from_millis(600),
            _ => panic!("timeout did not leave shard 0 suspect"),
        }
        let proj = pool.project(&session2, &client, &x, rows, 1_001).expect("a verified recovery probe re-admits shard 0");
        let xi: Vec<i64> = x.iter().map(|&v| v as i64).collect();
        let truth: Vec<i64> = dark_pouw::proof_freivalds::exact_int_gemm(&xi, &w.w, rows, k_in, n_cols)
            .into_iter()
            .map(|v| v as i64)
            .collect();
        assert_eq!(proj.output, truth);
        assert_eq!(proj.decoded_from, vec![0, 2]);
        assert_eq!(proj.outcomes, vec![ShardOutcome::Decoded, ShardOutcome::Skipped, ShardOutcome::Decoded]);
        assert!(pool.is_live(0) && !pool.is_suspect(0));
        assert!(pool.is_suspect(1), "the still-stalling shard stays suspect, not permanently quarantined");
    }
}
