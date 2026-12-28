// SPDX-License-Identifier: AGPL-3.0-or-later
//! The roles that hold no promise of their own: the prover, the watchtower and the light client.

use std::collections::{BTreeMap, VecDeque};
use std::path::Path;

use dsig_solana_wire::bridge_vault::ANCHOR_SEAL_BYTES;
use dsig_solana_wire::finality::AnchorSeal;
use dsig_solana_wire::samasika::{Block as SignedBlock, Preconf};

use crate::l1::Evidence;
use panzk_zkvm::solana_squared::operator::{Fault, judge, signed_by};
use panzk_zkvm::solana_squared::step::settle::header_of;
use panzk_zkvm::solana_squared::step::narrow;

use super::{
    Block, Signed, signed_block, unhex, BroadcastTarget, Common, Effects, L1Action, L1VaultSnapshot, NodeEffect, PeerId, ProverJob, ProverOutput, ReplayState, Strip, Value, Wal, WalRecord,
    WireMsg, alert, decode_hex_exact, json, keep, send, strip_message, to_all, why,
};
use crate::anchor::{BATCHES_UNSETTLED, SeenAnchorSeals, batch_domain};
use crate::book::flows_of;
use crate::config::L1ExecutionKind;
use crate::durable::Records;

/// Slots of L1 after which a fault is shown there again, and how often at least: L1 may not have had it, or not what every stake behind the staker owes for it, or
/// this node may have lacked the statement before. After that it is shown for as long as the staker has something to lose.
const AGAIN: u64 = 150;
const TIMES: u32 = 4;
/// Slots of L1 for which a certified batch is left to who made it, before a prover settles it: some minutes, and many times what a settlement takes. No more than half of a lease, which is
/// also what an entry of L1's queue may wait: the sequencer makes a batch for an entry when half of that is over, and past the whole of it the vault refuses every batch that leaves the entry behind.
pub(super) const RESCUE: u64 = 1_500;
/// The number of the job in which a prover proves a batch by itself.
const OWN_JOB: u64 = 1 << 63;
/// For how long a prover says that it is still at a job. No proof takes so long on a machine that is any use for it, so after that another may have the job.
pub(super) const LONGEST_PROOF_MS: u64 = 600_000;

/// So many results a prover keeps. Each is some megabytes at most.
const KEPT: usize = 16;

// --- The prover ---

/// What came of a job, and when each was sent it last.
struct Done {
    id: u64,
    msg: WireMsg,
    sent: BTreeMap<PeerId, u64>,
}

/// Takes jobs from the sequencer one at a time, and beside a long one the proof that a new batch's members wait for: with one prover, everybody waited through the minutes of a name's proof. Anybody may settle what the committee certified, and when who made a batch does not ([`RESCUE`]), a prover does.
pub(super) struct Worker {
    id: u32,
    /// The job at hand and since when. It is that until the thread that proves says what came of it: a second one would wait behind the first.
    busy: Option<(u64, u64)>,
    /// The proof of a batch for its members that it is at, since when, and whose job that is.
    batch: Option<(u64, u64, PeerId)>,
    /// When it last said to who gave it the job that it is at it.
    said_ms: u64,
    /// Work on this job since assignment or the last renewal. A tick alone says nothing about the prover thread.
    moved: bool,
    /// The last results, for a maker that did not get one, or that wants the same proof as another did: every producer gives the jobs of a batch that waits for L1. With only the last of them kept, a
    /// quick proof put a directory's out of mind, and the four minutes of that were spent again.
    done: VecDeque<Done>,
    asked_ms: Option<u64>,
    /// Whom it asked and has no answer of yet, and when.
    open: BTreeMap<PeerId, u64>,
    /// How often it asked: where there are many producers, it asks one after another.
    asked: u64,
    /// Whose job it is on.
    of: PeerId,
    strips: BTreeMap<u64, Strip>,
    /// The number that L1 waits for, and the slot of L1 since when this prover knows it to.
    waits: Option<(u64, u64)>,
    /// The batch it settles itself, and when it last tried.
    rescue: Option<(u64, u64)>,
    /// The number of a batch it proved for L1, and what it submitted: submitted again, it goes on where L1 stopped.
    proved: Option<(u64, L1Action)>,
}

impl Worker {
    fn remember_strip(&mut self, mut msg: WireMsg, check: impl FnOnce(&Strip) -> Result<(), String>) -> Result<bool, String> {
        let WireMsg::PublishDaStrip { records, shown, .. } = &mut msg else { return Err("not a published batch".into()) };
        let (records, shown) = (std::mem::take(records), shown.take());
        let mut s = Strip { records, shown, ..Strip::read(&msg)? };
        if self.strips.contains_key(&s.header.seq) {
            return Ok(false);
        }
        check(&s)?;
        // A worker has no state to advance and retains no note records.
        s.script = None;
        s.records = Default::default();
        keep(&mut self.strips, s.header.seq, s);
        Ok(true)
    }

    pub(super) fn new(id: u32) -> Self {
        Worker { id, busy: None, batch: None, said_ms: 0, moved: false, done: VecDeque::new(), asked_ms: None, open: BTreeMap::new(), asked: 0, of: PeerId::Sequencer, strips: BTreeMap::new(), waits: None, rescue: None, proved: None }
    }

    /// The result of the job `id` goes to `of`, who gave it, and is kept.
    fn keep_result(&mut self, id: u64, of: PeerId, msg: WireMsg, now_ms: u64) {
        self.done.retain(|d| d.id != id);
        self.done.truncate(KEPT - 1);
        self.done.push_front(Done { id, msg, sent: BTreeMap::from([(of, now_ms)]) });
    }

    /// What `from` is sent for a job that is done already, or no message while it may be on its way there: a proof is megabytes, and is not sent once for every time that the job is given.
    fn result_for(&mut self, from: PeerId, id: u64, now_ms: u64, round_ms: u64) -> Option<Option<WireMsg>> {
        let d = self.done.iter_mut().find(|d| d.id == id)?;
        if d.sent.get(&from).is_some_and(|at| now_ms.saturating_sub(*at) < round_ms) {
            return Some(None);
        }
        d.sent.insert(from, now_ms);
        Some(Some(d.msg.clone()))
    }

    pub(super) fn status(&self) -> Value {
        json!({ "prover": self.id, "job": self.busy.map(|b| b.0.to_string()), "batch": self.batch.map(|b| b.0.to_string()), "rescues": self.rescue.map(|r| r.0) })
    }

    pub(super) fn progress(&mut self, job_id: u64) {
        if self.busy.is_some_and(|(id, _)| id == job_id) || self.batch.is_some_and(|(id, ..)| id == job_id) {
            self.moved = true;
        }
    }

    pub(super) fn tick(&mut self, c: &mut Common) -> Result<Effects, String> {
        let mut out = self.rescue(c)?;
        // Keep the lease through the last proof and its upload. Do not ask for the same advice again while settling.
        let submitting = matches!(&self.proved, Some((_, L1Action::SettleExternal { .. })));
        let at_it = submitting || self.busy.is_some_and(|(id, since)| {
            id & OWN_JOB == 0 && (c.manifest.execution.custody_room() || self.moved && c.now_ms.saturating_sub(since) < LONGEST_PROOF_MS)
        });
        let at_batch = self.batch.filter(|(_, since, _)| self.moved && c.now_ms.saturating_sub(*since) < LONGEST_PROOF_MS).map(|b| b.2);
        if (at_it || at_batch.is_some()) && c.now_ms.saturating_sub(self.said_ms) >= super::sequencer::lease_ms(c) / 4 {
            self.said_ms = c.now_ms;
            self.moved = false;
            for of in at_it.then_some(self.of).into_iter().chain(at_batch.filter(|of| !at_it || *of != self.of)) {
                out.push(send(of, WireMsg::AtProverJob { prover_id: self.id }));
            }
        }
        let long = submitting || self.busy.is_some();
        if self.batch.is_none() && self.asked_ms.is_none_or(|t| c.now_ms.saturating_sub(t) >= c.poll_ms) {
            // One question at a time for each. Who is behind reads them all at once, and would answer each with the same job of megabytes.
            self.open.retain(|_, at| c.now_ms.saturating_sub(*at) < c.retry_ms());
            let turns = self.asked + 1..=self.asked + c.makers()?.len().max(1) as u64;
            if let Some(turn) = turns.into_iter().find(|n| !self.open.contains_key(&c.maker(*n))) {
                (self.asked_ms, self.asked) = (Some(c.now_ms), turn);
                self.open.insert(c.maker(turn), c.now_ms);
                let prover_id = self.id;
                out.push(send(c.maker(turn), if long { WireMsg::PollBatchProof { prover_id } } else { WireMsg::PollProverJob { prover_id, within: None } }));
            }
        }
        Ok(out)
    }

    /// Settle the next batch when L1 has waited for that number for [`RESCUE`] and the batch is as old: one that was made just now, after a time in which there was nothing to do, is not late.
    /// A prover that lacks the batch asks the committee for it.
    fn rescue(&mut self, c: &mut Common) -> Result<Effects, String> {
        let Some(l1) = &c.l1 else { return Ok(vec![]) };
        // A custody prover can resume its own verifier upload, but the public strip alone has no committee approval.
        if c.manifest.execution.custody_room() {
            self.proved.take_if(|(seq, _)| *seq < c.custody_batch);
            if let Some((_, action)) = self.proved.as_ref().filter(|(seq, _)| *seq == c.custody_batch && !l1.frozen)
                && self.rescue.is_none_or(|(_, t)| c.now_ms.saturating_sub(t) >= 4 * c.retry_ms())
            {
                let L1Action::SettleExternal { frame, pair: Some((program, name)), .. } = action else { return Err("expected a custody receipt".into()) };
                if let Err(e) = super::custody::current(c, frame, *program, *name) {
                    self.proved = None;
                    return Err(e);
                }
                self.rescue = Some((l1.seq, c.now_ms));
                return Ok(vec![NodeEffect::SubmitL1(action.clone())]);
            }
            return Ok(vec![]);
        }
        let (_, since) = *self.waits.insert(self.waits.filter(|w| w.0 == l1.seq).unwrap_or((l1.seq, c.l1_slot)));
        let long = RESCUE.min(l1.lease_slots / 2);
        let made = self.strips.get(&l1.seq).map(|s| s.header.tip.slot);
        let late = c.l1_slot > since.saturating_add(long) && made.is_none_or(|at| c.l1_slot.checked_sub(long).and_then(|then| l1.slot_at(then)).is_some_and(|then| at < then));
        let wait = 4 * c.retry_ms();
        if !late || l1.frozen || self.rescue.is_some_and(|(s, t)| s == l1.seq && c.now_ms.saturating_sub(t) < wait) {
            return Ok(vec![]);
        }
        let seq = l1.seq;
        self.rescue = Some((seq, c.now_ms));
        if let Some((_, action)) = self.proved.as_ref().filter(|p| p.0 == seq) {
            return Ok(vec![NodeEffect::SubmitL1(action.clone())]);
        }
        let Some(s) = self.strips.get(&seq).filter(|s| s.header.prev_state[..] == l1.state[..]) else {
            return Ok(vec![to_all(BroadcastTarget::AllCommittee, WireMsg::SampleDa { seq, include_full_data: true })]);
        };
        let (header, cert) = (s.header, s.cert.clone());
        #[cfg(feature = "node-tests")]
        if !c.env.proved {
            return Ok(c.warrant(seq, &cert).map(|cert| NodeEffect::SubmitL1(L1Action::SimulatedCheck { header, cert })).into_iter().collect());
        }
        if c.warrant(seq, &cert).is_none() {
            return Ok(vec![]);
        }
        let L1ExecutionKind::L1ZkProof { room, .. } = &c.manifest.execution;
        // An ordinary step with recursive claims needs the child
        // proofs. Its published step data alone cannot settle it.
        if c.env.venues && !super::mosaic::has_walk(&s.data) {
            return Ok(vec![]);
        }
        let (deposits, exits) = flows_of(&s.data).ok_or("published data that is no batch's")?;
        let at = l1.place(c.env.instance, header.tip)?;
        let made = header_of(&at, l1.inbox, &header.prev_state, &header.post_state, &deposits, &exits, header.zoda).map_err(why)?;
        if made != header {
            return Err("the published batch does not take L1's deposits".into());
        }
        let root = |d: &[u8; 50]| narrow(d).ok_or("a digest of more than 32 bytes");
        let job = ProverJob::PermissionlessDaFallback {
            job_id: OWN_JOB | seq,
            seq,
            room_name: room.clone(),
            inst: c.env.inst,
            pre_root: root(&header.prev_state)?,
            header_bytes_hex: hex::encode(header.to_bytes()),
            cert_wire_hex: super::cert_to_hex(&cert),
            published_da_hex: hex::encode(&s.data),
            deposits,
            exits: exits.iter().map(|e| e.crossing()).collect(),
        };
        // It may be the sequencer's job for this very batch.
        if self.busy.is_some() || self.batch.is_some() {
            return Ok(vec![]);
        }
        self.busy = Some((OWN_JOB | seq, c.now_ms));
        Ok(vec![NodeEffect::RunProverJob(job)])
    }

    pub(super) fn on_output(&mut self, c: &mut Common, o: ProverOutput) -> Result<Effects, String> {
        let id = match &o {
            ProverOutput::Custody { job_id, .. } => *job_id,
            ProverOutput::OffchainStepBatch { job_id, .. } | ProverOutput::L1TransparentSpan { job_id, .. } | ProverOutput::PermissionlessSettledOnL1 { job_id, .. } | ProverOutput::Folded { job_id, .. } => *job_id,
        };
        if let ProverOutput::Custody { frame, proof, .. } = o {
            if self.busy.take_if(|b| b.0 == id).is_none() {
                return Ok(vec![]);
            }
            super::custody::current(c, &frame, proof.program, proof.circuit)?;
            let action = L1Action::SettleExternal { frame, proof: proof.bytes, state_size: proof.state, pair: Some((proof.program, proof.circuit)) };
            self.proved = Some((frame.batch, action.clone()));
            self.rescue = Some((frame.batch, c.now_ms));
            return Ok(vec![NodeEffect::SubmitL1(action)]);
        }
        if self.busy.is_some_and(|b| b.0 == id) {
            self.busy = None;
        }
        if let (true, ProverOutput::L1TransparentSpan { first_seq, proof_words, deposits, exits, .. }) = (id & OWN_JOB != 0, &o) {
            let s = self.strips.get(first_seq).ok_or("a batch it does not have")?;
            let [vk_words, book_words] = super::vault_key(&c.manifest)?;
            let action = L1Action::SettleTrustlessProof {
                header: s.header,
                between: vec![],
                cert: c.warrant(*first_seq, &s.cert).ok_or("a batch that the stake has not certified on L1")?,
                vk_words,
                book_words,
                proof_words: proof_words.clone(),
                deposits: deposits.clone(),
                exits: exits.clone(),
                shown: s.shown.clone(),
                keep: false,
            };
            self.proved = Some((*first_seq, action.clone()));
            return Ok(vec![NodeEffect::SubmitL1(action)]);
        }
        let of = self.batch.take_if(|b| b.0 == id).map_or(self.of, |b| b.2);
        let msg = WireMsg::SubmitProverOutput { output: o };
        self.keep_result(id, of, msg.clone(), c.now_ms);
        self.asked_ms = None;
        Ok(vec![send(of, msg)])
    }

    /// Nothing came of the job `id`. Whoever gave it gives it to another when the lease is over, and to this one again if it asked before that.
    pub(super) fn on_failed(&mut self, c: &Common, id: u64) {
        if self.busy.take_if(|b| b.0 == id).is_some() || self.batch.take_if(|b| b.0 == id).is_some() {
            self.asked_ms = Some(c.now_ms + super::sequencer::lease_ms(c));
        }
    }

    pub(super) fn on_msg(&mut self, c: &mut Common, from: PeerId, msg: WireMsg) -> Result<Effects, String> {
        match msg {
            WireMsg::ProverJobAssigned { job: None } => {
                self.open.remove(&from);
                Ok(vec![])
            }
            WireMsg::ProverJobAssigned { job: Some(job) } => {
                if !matches!(from, PeerId::Sequencer | PeerId::Producer(_)) {
                    return Err("jobs are the sequencer's to give".into());
                }
                self.open.remove(&from);
                if let ProverJob::Custody { seq, verifier, circuit, .. } = &job {
                    super::custody::current(c, &super::custody::frame(&job)?, *verifier, *circuit)?;
                    if self.proved.as_ref().is_some_and(|p| p.0 == *seq) {
                        return Ok(vec![]);
                    }
                }
                let id = job.id() & !OWN_JOB;
                if let Some(again) = self.result_for(from, id, c.now_ms, c.round_ms) {
                    return Ok(again.map(|msg| send(from, msg)).into_iter().collect());
                }
                let batch = matches!(job, ProverJob::OffchainStepBatch { .. });
                if self.batch.is_some() || self.busy.is_some() && !batch {
                    return Ok(vec![]);
                }
                let job = super::custody::local_job(&c.manifest, job)?;
                if batch {
                    self.batch = Some((id, c.now_ms, from));
                    if self.busy.is_none() {
                        (self.said_ms, self.moved) = (c.now_ms, false);
                    }
                    return Ok(vec![NodeEffect::RunProverJob(job)]);
                }
                (self.busy, self.said_ms, self.moved, self.of) = (Some((id, c.now_ms)), c.now_ms, false, from);
                Ok(vec![NodeEffect::RunProverJob(job)])
            }
            WireMsg::PublishDaStrip { .. } => {
                if !self.remember_strip(msg, |s| c.check_strip(s))? {
                    return Ok(vec![]);
                }
                // It may be the one it asked for.
                self.rescue = None;
                self.rescue(c)
            }
            WireMsg::DaSampleReply { .. } => Ok(vec![]),
            _ => Err("not a message for a prover".into()),
        }
    }
}

// --- The watchtower ---

#[derive(Default)]
pub(super) struct Tower {
    /// The first promise it was shown of each number.
    seen: BTreeMap<u64, (Preconf, [u8; 64])>,
    /// Two promises of one number.
    equivocation: Option<[(Preconf, [u8; 64]); 2]>,
    /// The number of a promise that L1 has broken.
    broken: Option<u64>,
    /// The slot in which it last showed L1 the operator's promises.
    shown: Option<u64>,
    wound: Option<u64>,
    /// The seals of the vault's log that it was shown or read on L1, near the log's end. Not in its log: what convicts is in `records`, and of a number that nobody sealed twice nothing is lost.
    seals: SeenAnchorSeals,
    /// The seals of batches' inputs that it was told, where the stake is in a program that takes a bond for two of one batch. They are under a name of their own and counted apart: a batch and an
    /// entry of the log with one number are no two seals of one thing.
    batches: SeenAnchorSeals,
    /// What stakers signed twice, one fault of each kind a staker.
    faults: BTreeMap<([u8; 32], &'static str), Shown>,
    /// The same on the disk, until nobody can lose anything by it any more: who saw it tells it once.
    records: Option<Records>,
}

/// Two signatures of one staker that convict it.
#[derive(Clone, Copy)]
enum Twice {
    /// Two blocks for one slot.
    Blocks([(SignedBlock, [u8; 64]); 2]),
    /// Two statements of one number.
    Statements([Signed; 2]),
    /// Two seals of one entry of the vault's log, or of one batch's inputs.
    Seals([(AnchorSeal, [u8; 64]); 2]),
}

struct Shown {
    twice: Twice,
    /// The slot of L1 in which this node last showed it there, and how often it did.
    at: u64,
    times: u32,
    over: bool,
}

impl Twice {
    const BLOCKS: &'static str = "blocks";
    const STATEMENTS: &'static str = "statements";
    const SEALS: &'static str = "seals";
    // An alert alone must not occupy the slot of a slashable log fault.
    const BATCH_ALERT: &'static str = "batch-alert";

    /// Whether the program that holds this network's stakes takes one for it. A vault that holds them itself does for each kind, but for the seals of a batch, which it does not read. The program that
    /// holds stakes and nothing else takes a bond for two seals of one number, of the log or of a batch, and for nothing else.
    fn is_taken(&self, c: &Common) -> bool {
        match (self, c.manifest.proof_programs().is_some()) {
            (Twice::Seals(_), true) => true,
            (Twice::Seals([(seal, _), _]), false) => seal.vault == c.env.instance,
            (_, own) => !own,
        }
    }

    fn kind(&self) -> &'static str {
        match self {
            Twice::Blocks(_) => Self::BLOCKS,
            Twice::Statements(_) => Self::STATEMENTS,
            Twice::Seals(_) => Self::SEALS,
        }
    }

    fn to_bytes(self) -> Vec<u8> {
        match self {
            Twice::Blocks(said) => said.iter().flat_map(|(b, s)| [&b.to_bytes()[..], s].concat()).collect(),
            Twice::Statements(said) => said.iter().flat_map(|s| s.to_bytes()).collect(),
            Twice::Seals(said) => said.iter().flat_map(|(a, s)| [&a.to_bytes()[..], s].concat()).collect(),
        }
    }

    fn from_bytes(kind: &str, b: &[u8]) -> Option<Self> {
        let (one, two) = b.split_at_checked(b.len() / 2)?;
        let block = |b: &[u8]| {
            let (b, s) = b.split_last_chunk::<64>()?;
            Some((SignedBlock::from_bytes(b)?, *s))
        };
        let seal = |b: &[u8]| {
            let (a, s) = b.split_last_chunk::<64>()?;
            Some((AnchorSeal::from_bytes(a)?, *s))
        };
        match kind {
            Self::SEALS => Some(Twice::Seals([seal(one)?, seal(two)?])),
            Self::BLOCKS => Some(Twice::Blocks([block(one)?, block(two)?])),
            Self::STATEMENTS => Some(Twice::Statements([Signed::from_bytes(one)?, Signed::from_bytes(two)?])),
            _ => None,
        }
    }

    /// Whether `staker` signed both of `instance`, and they are a fault.
    fn convicts(&self, instance: &[u8; 32], staker: &[u8; 32]) -> bool {
        match self {
            Twice::Blocks([a, b]) => {
                a.0.instance == *instance && b.0.instance == *instance && a.0.slot == b.0.slot && a.0 != b.0 && [a, b].iter().all(|(m, s)| signed_by(staker, &m.to_bytes(), s))
            }
            // Both under one name, the vault's or its batches': `conflicts` is of two seals with the same.
            Twice::Seals([a, b]) => {
                (a.0.vault == *instance || a.0.vault == batch_domain(instance)) && a.0.conflicts(&b.0) && [a, b].iter().all(|(m, s)| signed_by(staker, &m.to_bytes(), s))
            }
            Twice::Statements([a, b]) => {
                let (one, two) = (&a.named.statement, &b.named.statement);
                a.staker == *staker && b.staker == *staker && one.instance == *instance && one.conflicts(two) && a.holds() && b.holds()
            }
        }
    }
}

fn record_of(staker: &[u8; 32], kind: &str) -> String {
    format!("{}-{kind}", hex::encode(staker))
}

/// Whether `staker` still has a stake that a conviction takes, as far as L1's tables say.
fn at_risk(l1: &L1VaultSnapshot, staker: &[u8; 32]) -> bool {
    l1.stakers.iter().any(|s| s.key == *staker) || l1.voters.iter().any(|v| v.key == *staker && v.weights.iter().any(|w| w.1 > 0))
}

impl Tower {
    /// With the promises that are in its log, and the faults that are in `dir`.
    pub(super) fn open(replay: ReplayState, instance: &[u8; 32], dir: &Path) -> Result<Self, String> {
        let bad = |e: std::io::Error| format!("the faults this watchtower was told: {e}");
        let records = Records::open(dir).map_err(bad)?;
        let mut t = Tower::default();
        for name in records.names().map_err(bad)? {
            let bytes = records.get(&name).map_err(bad)?.unwrap_or_default();
            let read = || {
                let (staker, kind) = name.split_once('-')?;
                let staker = <[u8; 32]>::try_from(hex::decode(staker).ok()?).ok()?;
                Some((staker, Twice::from_bytes(kind, &bytes).filter(|f| f.convicts(instance, &staker))?))
            };
            let (staker, twice) = read().ok_or_else(|| format!("{}: not a fault this node wrote", dir.join(&name).display()))?;
            t.faults.insert((staker, twice.kind()), Shown { twice, at: 0, times: 0, over: false });
        }
        t.records = Some(records);
        for (p, sig) in replay.watchtower_preconfs {
            t.take(p, sig);
        }
        Ok(t)
    }

    pub(super) fn status(&self) -> Value {
        json!({
            "promises": self.seen.len(), "equivocation": self.equivocation.is_some(), "broken_promise": self.broken,
            // Double signatures that L1 takes a stake for, and has not taken it yet as far as this node sees.
            "faults_open": self.faults.values().filter(|f| !f.over).count(),
        })
    }

    /// Whether a promise says something new: it is the first of its number, or the first that conflicts with another.
    fn is_news(&self, p: &Preconf) -> bool {
        self.seen.get(&p.seq).is_none_or(|(was, _)| self.equivocation.is_none() && p.conflicts(was))
    }

    fn take(&mut self, p: Preconf, sig: [u8; 64]) {
        match self.seen.get(&p.seq) {
            None => drop(self.seen.insert(p.seq, (p, sig))),
            Some(was) if p.conflicts(&was.0) => self.equivocation = self.equivocation.or(Some([*was, (p, sig)])),
            Some(_) => {}
        }
    }

    fn promise(&mut self, c: &mut Common, wal: &mut Wal, p: Preconf, sig: [u8; 64]) -> Result<Effects, String> {
        if p.instance != c.env.instance || !c.makers()?.iter().any(|k| signed_by(k, &p.to_bytes(), &sig)) {
            return Err("not a promise of this operator".into());
        }
        // Further than any batch is made ahead: the last number of the epoch after L1's, and with many producers, whose blocks each have a slot, as many as there were slots.
        let end = match c.terms {
            Some(_) => c.env.shares.start(c.env.shares.epoch_of(c.l1.as_ref().map_or(0, |l| l.seq)) + 2),
            None => c.l1.as_ref().and_then(|l| l.slot_at(c.l1_slot)).map_or(0, |now| now + 2),
        };
        if p.seq >= end {
            return Err("a promise of a number that no batch will have".into());
        }
        if !self.is_news(&p) {
            return Ok(vec![]);
        }
        wal.append(&WalRecord::WatchtowerPreconf { preconf: p, signature: sig }).map_err(|e| e.to_string())?;
        let had = self.equivocation.is_some();
        self.take(p, sig);
        let mut out = vec![];
        if let (false, Some([(a, _), (b, _)])) = (had, &self.equivocation) {
            out.push(alert("equivocation", format!("the operator promised two batches at {}, in slots {} and {}: {} and {}", a.seq, a.slot, b.slot, hex::encode(a.digest), hex::encode(b.digest))));
        }
        out.extend(self.look(c)?);
        Ok(out)
    }

    /// The operator's promises that L1 takes its bond for.
    fn conviction(&mut self, staker: [u8; 32], l1: &L1VaultSnapshot, out: &mut Effects) -> Option<L1Action> {
        if let Some(evidence) = self.equivocation {
            return Some(L1Action::Slash { staker, evidence: Evidence::Equivocation(evidence) });
        }
        let evidence = *self.seen.range(l1.kept()).map(|s| s.1).find(|s| l1.breaks(&s.0))?;
        let seq = evidence.0.seq;
        if self.broken.replace(seq) != Some(seq) {
            out.push(alert("broken_preconf", format!("the operator promised {} at {seq}, and L1 settled another batch", hex::encode(evidence.0.digest))));
        }
        Some(L1Action::Slash { staker, evidence: Evidence::Broken(evidence) })
    }

    /// What L1 says of the operator's stake and of the vault. That the operator is silent is no fault: others go on.
    pub(super) fn look(&mut self, c: &mut Common) -> Result<Effects, String> {
        let operator = c.operator()?;
        let Some(l1) = &c.l1 else { return Ok(vec![]) };
        let (mut out, now) = (self.show_faults(c), c.l1_slot);
        // Once a fault. If L1 still has the stake a quarter of a lease later, the transaction was lost.
        let (held, lost) = (l1.bonded.saturating_add(l1.unbonding) > 0, |at: u64| now > at + (l1.lease_slots / 4).max(1));
        // A program that holds stakes and nothing else takes none for a promise: there the alert is all.
        let takes = c.manifest.proof_programs().is_none();
        if let Some(a) = self.conviction(operator, l1, &mut out).filter(|_| takes && held && self.shown.is_none_or(lost)) {
            self.shown = Some(now);
            out.push(NodeEffect::SubmitL1(a));
            return Ok(out);
        }
        if !l1.frozen && l1.freezes_after().is_some_and(|at| now > at) && self.wound.is_none_or(|at| now > at + 16) {
            self.wound = Some(now);
            out.push(NodeEffect::SubmitL1(L1Action::WindOut));
            out.push(alert("wind_out", format!("no batch since slot {}", l1.last_settled_slot)));
        }
        Ok(out)
    }

    /// Two statements of one number with one staker's signature take its stake.
    fn two_statements(&mut self, c: &Common, signed: &[String]) -> Result<Effects, String> {
        let read = |s: &String| Signed::from_bytes(&unhex("a statement", s)?).ok_or("not a signed statement".to_string());
        let said: [Signed; 2] = signed.iter().map(read).collect::<Result<Vec<_>, _>>()?.try_into().map_err(|_| "not two statements")?;
        let (staker, number) = (said[0].staker, said[0].named.statement.number);
        if !c.chain.as_ref().is_some_and(|k| k.has_staked(&staker)) {
            return Err("no fault of a staker".into());
        }
        self.fault(c, staker, Twice::Statements(said), || alert("two_statements", format!("staker {} signed two statements of number {number}", hex::encode(staker))))
    }

    /// A seal of the vault's log, and who signed it. Whoever signed another of the same number loses its stake; the rest is remembered. Anybody may send one, so a signer that has no stake is passed over and one bad
    /// signature takes nothing from the others.
    ///
    /// Batch and log numbers have separate windows. All vaults can report
    /// conflicting batch seals. Only stake.so takes a bond for them.
    fn sealed(&mut self, c: &Common, seal: &str, signers: &[(String, String)]) -> Result<Effects, String> {
        let seal = AnchorSeal::from_bytes(&decode_hex_exact::<ANCHOR_SEAL_BYTES>("a seal", seal)?).ok_or("not a seal")?;
        let own = c.manifest.proof_programs().is_some();
        let batch = seal.vault == batch_domain(&c.env.instance);
        if !batch && seal.vault != c.env.instance {
            return Err("not a seal of this vault's log".into());
        }
        if !own && !batch && c.chain.is_none() {
            return Err("nobody seals this vault's log with a stake".into());
        }
        let l1 = c.l1.as_ref().ok_or("L1 was not seen yet")?;
        // The numbers near which a seal is remembered. A vault whose stake is elsewhere keeps no log: its batches are the numbers there are, and they are sealed ahead of the one that L1 waits for by as
        // many as are made while one is proved, which the chain says where this node follows it.
        let (settled, next) = if own || batch {
            (l1.seq, c.chain.as_ref().map_or(0, |k| k.next_seq()).max(l1.seq.saturating_add(BATCHES_UNSETTLED)))
        } else {
            (l1.log_seq, l1.log_seq)
        };
        let mut out = vec![];
        for (key, signature) in signers {
            let (Ok(voter), Ok(signature)) = (decode_hex_exact::<32>("a key", key), decode_hex_exact::<64>("a signature", signature)) else { continue };
            // Of the stake's own program it is what the program can still take: nothing of a voter that it convicted, or that has left.
            let eligible = if own {
                at_risk(l1, &voter)
            } else if batch {
                c.roster.contains(&voter)
            } else {
                c.chain.as_ref().is_some_and(|k| k.has_staked(&voter))
            };
            let kind = if batch && !own { Twice::BATCH_ALERT } else { Twice::SEALS };
            if !eligible || self.faults.contains_key(&(voter, kind)) {
                continue;
            }
            let seen = if batch { &mut self.batches } else { &mut self.seals };
            let Some(e) = seen.see_until(settled, next, voter, seal, signature) else { continue };
            let read = |m: &[u8]| AnchorSeal::from_bytes(m).ok_or("not a seal");
            let said = [(read(&e.first_msg)?, e.first_sig), (read(&e.second_msg)?, e.second_sig)];
            let says = || match batch {
                true => alert("two_seals", format!("voter {key} sealed two inputs for batch {}", seal.log_seq)),
                false => alert("two_seals", format!("voter {key} sealed two anchors at {} of the log", seal.log_seq)),
            };
            out.extend(self.fault(c, voter, Twice::Seals(said), says)?);
        }
        Ok(out)
    }

    /// Two blocks for one slot with one producer's signature take its stake.
    fn two_blocks(&mut self, c: &Common, blocks: &[String]) -> Result<Effects, String> {
        let read = |b: &String| Block::from_bytes(&unhex("a block", b)?).ok_or("not a block".to_string());
        let [a, b]: [Block; 2] = blocks.iter().map(read).collect::<Result<Vec<_>, _>>()?.try_into().map_err(|_| "not two blocks")?;
        let (by, slot) = (a.producer, a.slot());
        if a.producer != b.producer || !c.chain.as_ref().ok_or("this network has one sequencer")?.is_producer(&by) {
            return Err("no fault of a producer".into());
        }
        let said = [&a, &b].map(|b| (signed_block(&c.env.instance, &b.header), b.signature));
        self.fault(c, by, Twice::Blocks(said), || alert("two_blocks", format!("producer {} signed two blocks for slot {slot}", hex::encode(by))))
    }

    /// Keep a fault that is new, on the disk before anything else, and show it to L1.
    fn fault(&mut self, c: &Common, staker: [u8; 32], twice: Twice, says: impl FnOnce() -> NodeEffect) -> Result<Effects, String> {
        let taken = twice.is_taken(c);
        let kind = if !taken && matches!(&twice, Twice::Seals(_)) { Twice::BATCH_ALERT } else { twice.kind() };
        let of = (staker, kind);
        if self.faults.contains_key(&of) {
            return Ok(vec![]);
        }
        if !twice.convicts(&c.env.instance, &staker) {
            return Err("two signatures that are no fault".into());
        }
        let mut out = vec![says()];
        // What L1 takes nothing for is said once to whoever listens, and is kept for no showing.
        // With a disk that takes nothing it is shown all the same, for as long as this node runs.
        if taken && let Some(Err(e)) = self.records.as_mut().map(|r| r.put(&record_of(&staker, of.1), &twice.to_bytes())) {
            out.push(alert("disk", format!("a fault that this node was told is not on its disk: {e}")));
        }
        self.faults.insert(of, Shown { twice, at: 0, times: 0, over: !taken });
        out.extend(self.show_faults(c));
        Ok(out)
    }

    /// Show L1 the faults it may not have taken yet.
    fn show_faults(&mut self, c: &Common) -> Effects {
        let mut out = vec![];
        let own = c.manifest.proof_programs().is_some();
        for ((staker, kind), f) in &mut self.faults {
            if f.over || !f.twice.is_taken(c) {
                continue;
            }
            let (due, has) = (f.times == 0 || c.l1_slot >= f.at + AGAIN, c.l1.as_ref().map(|l| at_risk(l, staker)));
            // A vault that holds the stakes may have more to take the next time, of those who stood behind the staker: it is shown at least `TIMES`. The stake's own program takes all there is at once
            // and leaves the record convicted, and whoever shows it the same again pays for a transaction that fails: there it is over with the first look at L1 that has nothing left to take.
            let over = if own { has == Some(false) } else { due && f.times >= TIMES && has != Some(true) };
            if over {
                // It stays known here, so that nobody who still tells it has it shown again.
                f.over = true;
                if let Some(Err(e)) = self.records.as_ref().map(|r| r.remove(&record_of(staker, kind))) {
                    out.push(alert("disk", format!("a fault that is dealt with stays on this node's disk: {e}")));
                }
                continue;
            }
            if !due || (own && has.is_none()) {
                continue;
            }
            (f.at, f.times) = (c.l1_slot, f.times.saturating_add(1));
            let evidence = match &f.twice {
                Twice::Blocks(said) => Evidence::TwoBlocks(*said),
                Twice::Seals(said) => Evidence::DoubleSeal(*said),
                Twice::Statements(said) => {
                    let before = said[0].named.statement.number.checked_sub(1).and_then(|n| c.finals.as_ref()?.statement(n));
                    Evidence::TwoStatements(said.map(|s| (s.named.statement, s.signature)), before)
                }
            };
            out.push(NodeEffect::SubmitL1(L1Action::Slash { staker: *staker, evidence }));
        }
        out
    }

    fn strip(&self, c: &Common, msg: &WireMsg) -> Result<Effects, String> {
        let s = Strip::read(msg)?;
        let (makers, signature, seq) = (c.makers()?, s.operator_sig, s.header.seq);
        let opens = |s: &Strip| (strip_message(&s.header, &s.data, &s.availability).to_vec(), s.availability.binds(&s.header, &s.data));
        let fault = Fault::ZodaStrip { strip: s, signature };
        if makers.iter().any(|k| judge(k, &c.env.instance, |_| None, opens, &fault)) {
            return Ok(vec![alert("zoda_strip", format!("the operator signed data of batch {seq} that does not open under its header"))]);
        }
        Ok(vec![])
    }

    pub(super) fn on_msg(&mut self, c: &mut Common, wal: &mut Wal, msg: WireMsg) -> Result<Effects, String> {
        match &msg {
            WireMsg::PreconfGossip { instance_hex, slot, seq, digest_hex, signature_hex } => {
                let p = Preconf { instance: decode_hex_exact("instance_hex", instance_hex)?, slot: *slot, seq: *seq, digest: decode_hex_exact("digest_hex", digest_hex)? };
                self.promise(c, wal, p, decode_hex_exact("signature_hex", signature_hex)?)
            }
            WireMsg::PublishDaStrip { .. } => self.strip(c, &msg),
            WireMsg::TwoBlocks { blocks_hex } => self.two_blocks(c, blocks_hex),
            WireMsg::TwoStatements { signed_hex } => self.two_statements(c, signed_hex),
            WireMsg::AnchorSigned { seal_hex, signers } => self.sealed(c, seal_hex, signers),
            _ => Err("not a message for a watchtower".into()),
        }
    }
}

// --- The light client ---

#[derive(Default)]
pub(super) struct Follower {
    asked_ms: u64,
    /// The batches before this one are all on the shelf.
    whole: u64,
    /// The pass through the batches after those, from the last settled one down: where it is, and the lowest that was not there.
    pass: Option<(u64, Option<u64>)>,
    /// When it last asked what opened a batch ([`super::standing`]).
    pub(super) opened_ms: u64,
    /// The number of a batch that came without its script.
    bare: Option<u64>,
}

/// Tell whoever listens of the batches whose states are new here.
pub(super) fn told(c: &Common, new: &[u64]) -> Effects {
    let ev = |v: &super::View| super::WsEvent::BatchCertified { seq: v.header.seq, post_state_hex: hex::encode(v.header.post_state), zoda_hex: hex::encode(v.header.zoda) };
    new.iter().filter_map(|n| c.views.get(n)).map(|v| NodeEffect::WsBroadcast(ev(v))).collect()
}

impl Follower {
    /// Ask for the batches after the last state that is here, until this node has the state that L1 has: a vault that is frozen now would end in that one. Then ask for each settled batch it lacks, one
    /// after another and each of one member. A batch is lost on its way when the sequencer goes down while it is publishing it. `me` is a member's number.
    pub(super) fn tick(&mut self, c: &mut Common, me: Option<u32>) -> Result<Effects, String> {
        let now = c.now_ms;
        // The parts of a whole state have their own times.
        if c.is_taking() && c.wants() < Self::until(c) {
            return Ok(c.take_whole(c.wants(), me));
        }
        if now.saturating_sub(self.asked_ms) < 2 * c.retry_ms() {
            return Ok(vec![]);
        }
        if c.wants() < Self::until(c) {
            self.asked_ms = now;
            // What is here already may have been waited for.
            let new = c.go_on()?;
            let mut out = told(c, &new);
            out.extend(self.next(c, c.maker(now / c.retry_ms()), true, me));
            return Ok(out);
        }
        c.wants_whole = None;
        let Some(settled) = c.last_settled() else { return Ok(vec![]) };
        let (at, lowest) = self.pass.unwrap_or((settled, None));
        let lacks = |seq: &u64| c.shelf.as_ref().is_some_and(|s| !s.has(*seq));
        let Some(seq) = (self.whole..at).rev().find(lacks) else {
            // What was asked for may be here by the next pass, which begins with it.
            (self.whole, self.pass) = (lowest.unwrap_or(settled.min(at.max(self.whole))), None);
            return Ok(vec![]);
        };
        (self.asked_ms, self.pass) = (c.now_ms, Some((seq, Some(seq))));
        // Another member every time.
        let n = c.roster.len() as u64;
        let of = (seq + c.now_ms / c.retry_ms()) % n;
        let of = if me == Some(of as u32) { (of + 1) % n } else { of };
        Ok(vec![send(PeerId::Committee(of as u32), WireMsg::SampleDa { seq, include_full_data: true })])
    }

    /// The first number whose state nobody waits for here.
    fn until(c: &Common) -> u64 {
        c.last_settled().map_or(0, |s| s + 1).max(c.until)
    }

    /// Ask for the batch after the last state that is here, or for a whole state where nobody has the script of that one or it is far behind. `all`: also of every member.
    fn next(&mut self, c: &mut Common, of: PeerId, all: bool, me: Option<u32>) -> Effects {
        let seq = c.wants();
        let settled = c.last_settled().map_or(0, |s| s + 1);
        // Another member may have it, so that is asked again after this.
        if self.bare.take_if(|b| *b == seq).is_some() || settled.saturating_sub(seq) > 2 * c.manifest.whole_every.get() {
            return c.take_whole(seq, me);
        }
        let ask = WireMsg::SampleDa { seq, include_full_data: true };
        let others = all.then(|| to_all(BroadcastTarget::AllCommittee, ask.clone()));
        std::iter::once(send(of, ask)).chain(others).collect()
    }

    /// Somebody asks a member about a batch that this one cannot check yet.
    pub(super) fn lacks(&mut self, c: &mut Common, of: PeerId) -> Result<Effects, String> {
        let new = c.go_on()?;
        let mut out = told(c, &new);
        if c.wants() < Self::until(c) && !c.is_taking() {
            out.extend(self.next(c, of, true, None));
        }
        Ok(out)
    }

    /// Take the checked batch `s`: whether it says anything new, and what is asked for after it.
    pub(super) fn take(&mut self, c: &mut Common, from: PeerId, s: &Strip, me: Option<u32>) -> Result<(bool, Effects), String> {
        let seq = s.header.seq;
        let mut out = c.begin_taking(s, me)?;
        let new = c.follow(s)?;
        out.extend(told(c, &new));
        if seq + 1 < c.wants() {
            // One of those that this node lacked: the next is asked for with the next look at the clock.
            self.asked_ms = 0;
        }
        if s.script.is_none() && seq == c.wants() {
            self.bare = Some(seq);
        }
        // One after another, and no more than one is on its way: the next is asked for when this one came.
        if (!new.is_empty() || self.bare == Some(c.wants())) && c.wants() < Self::until(c) && !c.is_taking() {
            self.asked_ms = c.now_ms;
            out.extend(self.next(c, from, false, me));
        }
        Ok((!new.is_empty(), out))
    }

    pub(super) fn on_msg(&mut self, c: &mut Common, from: PeerId, msg: WireMsg) -> Result<Effects, String> {
        match &msg {
            WireMsg::PublishDaStrip { .. } => {
                let s = Strip::read(&msg)?;
                if c.knows(&s) {
                    return Ok(vec![]);
                }
                c.check_strip(&s)?;
                self.take(c, from, &s, None).map(|t| t.1)
            }
            WireMsg::DaSampleReply { header_bytes_hex, cert_wire_hex, availability_wire_hex, .. } => {
                let (h, cert) = (super::header_of_hex(header_bytes_hex)?, super::cert_of_hex(cert_wire_hex)?);
                let a = super::decode_availability(&super::unhex("an opening", availability_wire_hex)?).ok_or("not an opening")?;
                if !c.certified(&h, &cert) || !a.sample_ok(&h) {
                    return Err("a sample that does not open under a certified header".into());
                }
                Ok(vec![])
            }
            WireMsg::OpenedBatch { batch_wire_hex, lock_cert_hex, slot_part_hex } => self.on_opened(c, batch_wire_hex, lock_cert_hex, slot_part_hex.as_deref()),
            // A member that is not the operator's asks this node for what it would ask another member.
            WireMsg::SampleDa { seq, include_full_data } => Ok(super::sample(c, from, *seq, *include_full_data)),
            WireMsg::FetchAdmission { floor_hex, circuit_hex } => c.admission(from, floor_hex, circuit_hex),
            WireMsg::PreconfGossip { .. } => Ok(vec![]),
            _ => Err("not a message for a light client".into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ed25519_dalek::{Signer as _, SigningKey};

    #[test]
    fn worker_checks_the_full_strip_before_reducing_it() {
        use dsig_solana_wire::bridge_vault::{Header, HEADER_BYTES};
        use panzk_zkvm::solana_squared::batch::{Availability, publish};
        use panzk_zkvm::solana_squared::operator::Certificate;
        use crate::again::After;
        let data = b"what a batch did".to_vec();
        let cert = Certificate { members: vec![[1; 32], [2; 32]], stakes: vec![], signatures: vec![(1, [3; 64])] };
        let strip = Strip {
            header: Header { seq: 12, ..Header::from_bytes(&[0; HEADER_BYTES]) },
            availability: Availability::open_under(&[7; 50], &data, &publish(&data).unwrap().1).unwrap(),
            cert: cert.clone(), data, operator_sig: [4; 64],
            after: After { made: [8; 50], records: [9; 50], whole: None },
            after_cert: cert, script: Some(vec![5; 100]), shown: None,
            records: crate::wire::BatchNotes {
                pool: vec![crate::wire::ShieldedRecordWire {
                    commitment_hex: "af".repeat(32), leaf_index: 5, ciphertext_hex: "12".repeat(40), body_hex: "45".into(), sealed_hex: None,
                }],
                markets: vec![],
            },
        };
        let mut worker = Worker::new(1);
        assert!(worker.remember_strip(strip.to_msg(), |_| Err("bad".into())).is_err());
        assert!(worker.strips.is_empty());
        let mut ptr = None;
        assert!(worker.remember_strip(strip.to_msg(), |s| {
            assert_eq!(s.script, strip.script);
            assert_eq!(s.records, strip.records);
            ptr = Some(s.data.as_ptr());
            Ok(())
        }).unwrap());
        let kept = &worker.strips[&12];
        assert!(kept.script.is_none() && kept.records.pool.is_empty());
        assert_eq!(Some(kept.data.as_ptr()), ptr);
        assert_eq!(kept.data, strip.data);
        assert!(!worker.remember_strip(strip.to_msg(), |_| panic!("checked twice")).unwrap());
    }

    /// Another producer asks for a proof that this prover made for the first, after quick ones of later batches: it is sent the one that is there.
    #[test]
    fn a_proof_made_for_one_producer_is_there_for_the_next() {
        let output = |job_id: u64| WireMsg::SubmitProverOutput {
            output: ProverOutput::Folded { job_id, prover_id: 1, first_seq: job_id, mid_seq: job_id, last_seq: job_id, child: vec![7; 9] },
        };
        let of = |m: Option<Option<WireMsg>>| match m.expect("the prover has it").expect("it is not on its way") {
            WireMsg::SubmitProverOutput { output: ProverOutput::Folded { job_id, .. } } => job_id,
            _ => panic!("something else"),
        };
        let (mut w, first, second) = (Worker::new(1), PeerId::Producer(1), PeerId::Producer(2));
        w.of = first;
        for id in 0..KEPT as u64 {
            w.keep_result(id, w.of, output(id), 1_000);
        }
        assert_eq!(of(w.result_for(second, 0, 1_001, 500)), 0);
        assert!(w.result_for(second, 0, 1_002, 500).unwrap().is_none() && w.result_for(first, 0, 1_002, 500).unwrap().is_none(), "sent to both a moment ago");
        assert_eq!(of(w.result_for(second, 0, 1_501, 500)), 0);
        // It keeps no more than so many, and lets go of the oldest.
        w.keep_result(99, w.of, output(99), 2_000);
        assert!(w.result_for(second, 0, 3_000, 500).is_none() && w.done.len() == KEPT);
        assert_eq!(of(w.result_for(second, 1, 3_000, 500)), 1);
    }

    /// A prover brought a batch's closing for L1 when the sequencer had to have it folded after all. It is asked for the child then, and does not answer with the closing, which it has. No two jobs that begin with one batch have
    /// one number.
    #[test]
    fn a_closing_for_l1_is_no_answer_to_who_asks_for_the_child() {
        use super::super::{roots::Task, sequencer::job_number};
        let (of, first) = (0x1234_5678_9ABC_DEF0, 3);
        let (closing, child) = (job_number(of, &Task::Child(first), true), job_number(of, &Task::Child(first), false));
        let output = WireMsg::SubmitProverOutput {
            output: ProverOutput::Folded { job_id: closing, prover_id: 1, first_seq: first, mid_seq: first, last_seq: first, child: vec![7; 9] },
        };
        let mut w = Worker::new(1);
        w.keep_result(closing, PeerId::Sequencer, output, 1_000);
        assert!(w.result_for(PeerId::Sequencer, closing, 2_000, 500).unwrap().is_some());
        assert!(w.result_for(PeerId::Sequencer, child, 3_000, 500).is_none(), "it has to make that one");

        let spans = (first..first + 64).flat_map(|last| {
            let folds = (first + 1..=last).map(move |mid| Task::Fold { first, mid, last });
            folds.chain([Task::Root { first, last }, Task::Span { first, last }])
        });
        let all: Vec<u64> = [Task::Committee(first), Task::Alone(first), Task::Child(first)].into_iter().chain(spans).map(|t| job_number(of, &t, false)).chain([closing]).collect();
        assert_eq!(all.iter().collect::<std::collections::BTreeSet<_>>().len(), all.len());
    }

    fn two_blocks(key: &SigningKey) -> Twice {
        let of = |digest| {
            let b = SignedBlock { instance: [7; 32], slot: 40, digest };
            (b, key.sign(&b.to_bytes()).to_bytes())
        };
        Twice::Blocks([of([1; 32]), of([2; 32])])
    }

    fn two_seals(key: &SigningKey) -> Twice {
        let of = |inputs_root| {
            let a = AnchorSeal { vault: [7; 32], log_seq: 3, inputs_root, zoda_da_root: [0; 32] };
            (a, key.sign(&a.to_bytes()).to_bytes())
        };
        Twice::Seals([of([1; 32]), of([2; 32])])
    }

    /// Two seals of one batch's inputs, under the name that the seats sign those by.
    fn two_batch_seals(key: &SigningKey) -> Twice {
        let Twice::Seals(said) = two_seals(key) else { unreachable!() };
        Twice::Seals(said.map(|(a, _)| {
            let a = AnchorSeal { vault: batch_domain(&[7; 32]), ..a };
            (a, key.sign(&a.to_bytes()).to_bytes())
        }))
    }

    /// A watchtower that goes down after it was told of a fault has it when it starts again, and one that L1 has nothing to take for any more is gone from the disk.
    #[test]
    fn a_fault_outlives_the_watchtower() {
        let dir = tempfile::tempdir().unwrap();
        let (key, open) = (SigningKey::from_bytes(&[1; 32]), || Tower::open(ReplayState::default(), &[7; 32], dir.path()).unwrap());
        for fault in [two_blocks(&key), two_seals(&key), two_batch_seals(&key)] {
            outlives(&key, fault, open);
        }
    }

    /// A seal of an entry of the log and one of a batch with the same number are two things, whatever is in them: nobody is convicted by one of each.
    #[test]
    fn a_seal_of_the_log_and_one_of_a_batch_are_no_fault() {
        let key = SigningKey::from_bytes(&[1; 32]);
        let who = key.verifying_key().to_bytes();
        let (Twice::Seals([log, _]), Twice::Seals([_, batch])) = (two_seals(&key), two_batch_seals(&key)) else { unreachable!() };
        assert_eq!((log.0.log_seq, batch.0.vault), (batch.0.log_seq, batch_domain(&[7; 32])));
        assert!(log.0.inputs_root != batch.0.inputs_root);
        assert!(!Twice::Seals([log, batch]).convicts(&[7; 32], &who) && !Twice::Seals([batch, log]).convicts(&[7; 32], &who));
    }

    fn outlives(key: &SigningKey, fault: Twice, open: impl Fn() -> Tower) {
        let who = key.verifying_key().to_bytes();
        assert!(fault.convicts(&[7; 32], &who) && !fault.convicts(&[8; 32], &who) && !fault.convicts(&[7; 32], &[9; 32]));
        let mut t = open();
        assert!(t.faults.is_empty());
        t.records.as_mut().unwrap().put(&record_of(&who, fault.kind()), &fault.to_bytes()).unwrap();
        drop(t);
        let t = open();
        let kept = &t.faults[&(who, fault.kind())];
        assert_eq!((kept.twice.to_bytes(), kept.times), (fault.to_bytes(), 0));
        t.records.as_ref().unwrap().remove(&record_of(&who, fault.kind())).unwrap();
        drop(t);
        assert!(open().faults.is_empty());
    }
}
