// SPDX-License-Identifier: AGPL-3.0-or-later
//! The sequencer and its desk.
//!
//! One batch is with the committee at a time ([`Flight`]); those it locked wait for their proofs, their certificates and L1 behind it
//! ([`Sequenced`]), and the next is taken in meanwhile. A bond that is fully at risk stops the promises and not the batches.
//!
//! A batch that L1 settled is in the log by its script ([`crate::again`]), and where the state may be had whole the log goes on from there. A proposal is in the log before anybody sees it, with its public
//! part. After a restart each batch that L1 has not settled is proposed
//! again as it was, the members answer as they did, and it opens to the same header. So the promise that is in the log is the one it would
//! make.
//!
//! **Many producers** ([`Turn`], [`super::producers`]). Then each node of this role takes actions and passes them on to the others, and makes a block in every slot that it wins, on the
//! tip it holds. It does not wait for a lock. Its block has what was sent if the one before is locked and this node has opened it ([`Sequencer::level`]), and otherwise nothing. The maker of the
//! last block asks for the votes, and the others when nothing comes of that ([`Sequencer::call`]). A lock is of all the blocks up to the one voted on, and every producer opens them one after another
//! and has the same state after them ([`Sequencer::follow`]). The maker of each promises it, has it proved, certified and settled. Another producer does that when the maker does not in time: they all have
//! what it takes.
//!
//! **Private orders and envelopes** are opened when a quorum has sealed what the batch takes in ([`Sealing`], [`crate::inputs`]). Where there are many producers the one that won the slot has that done before it
//! makes its block, and shows the seats that it won; the others leave it the number for a round ([`Turn::leaves`]). What is opened for a block that another one takes the place of is lost: its orders and
//! tickets are never opened again, and those who sent them are told. The seats say which those are ([`Sequencer::on_spent`]).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;

use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::ledger_run::Crossing;
use dsig_solana_wire::samasika::Preconf;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::checked;
use panzk_zkvm::solana_squared::batch::Availability;
use panzk_zkvm::solana_squared::blind_seq::{Ballot, Lane, MOST_SLOT_ORDERS, Phase, Reservation, SealedOrder, Vote, VoteCount};
use panzk_zkvm::solana_squared::economics::{Answer, Desk, Prices, Quote, Risk, Usage, quote, split, trace_bits};
use panzk_zkvm::solana_squared::operator::Bond;
use panzk_zkvm::solana_squared::flow_share_proof::{FlowShareProof, verify_flow_share};
use panzk_zkvm::solana_squared::focil::FocilInclusionList;
use panzk_zkvm::solana_squared::flow_curve::{FlowBatchShare, flow_share_signing_message, reconstruct_excess_demand};
use dsig_solana_wire::finality::AnchorSeal;
use panzk_zkvm::solana_squared::samasika::Win;
use panzk_zkvm::solana_squared::slot_encrypt::{Release, SingleUseTicketColumn, SingleUseTicketEnvelope, TicketLease};
use pqtr_sched::{PublishedTicketKey, TicketRelease};
use serde_json::to_value;

use super::producers::{Draws, Making, made_by};
use super::shelf::Shelf;
use super::roots::{self, Halves, Roots, Task};
use super::{
    Body, Digest, opening_of,     BlindBatch, BlindCert, Block, BroadcastTarget, Certificate, Common, DeskState, Effects, KEPT, L1Action, NodeEffect, PeerId, ProverJob, ProverOutput, ReplayState,
    RoleConfig, RpcResponse, SlotProof, Strip, Value, View, Wal, WalRecord, WireMsg, WsEvent, alert, cert_message, decode_hex_exact, digest_of, digest50_framed, json, keep,
    judged, lane_of_hex, send, signed_by, strip_message, to_all, unhex, why,
};
use crate::again::{After, Parts, Script};
use crate::markets::MarketAct;
use super::Checks;
use crate::book::{NO_ROOM, envelope_of, again, touches, Assembled, Draft, Entry, PublicPart, account_of, assemble, blind_fee, blind_fee_message, intent_of, spends};
use crate::config::{L1ExecutionKind, load_ed25519_signing_key};
use crate::l1_shown::Shown;
use crate::l1::RUN_SHOWN;
use crate::slots::{self, slot_fees};
use crate::anchor::{AnchorVote, SealVotes, MICRO_BATCH_VIEW_TIMEOUT_MS, SealWire, batch_seal};
use crate::inclusion::{Heard, Lists, listed};
use crate::inputs::{Inputs, Shows, won_for};
use crate::l1_proof::{self, Claimed, Takes, Words};
use crate::tickets::{self, Stock, Ticket, ticket_of};
use crate::wal::RecordedPreconf;
use crate::below::PROOF_FEE;
use crate::prove::is_stranger;
use crate::prover_market;
use crate::quorum_seat::{self, Quorum, Settlement};
use panzk_zkvm::solana_squared::step::approval::Approval;
use panzk_zkvm::solana_squared::step::{Signature, sig_ok};
use crate::purse::Purse;
use crate::wire::{
    self, BinReader, BinWriter, MempoolAction, PreconfReceipt, Sequencing, decode_settled_step_batch, decode_ticket_key, decode_vote,
    encode_blind_batch, encode_blind_cert, encode_ticket_key, encode_ticket_release,
};
use panzk_zkvm::solana_squared::evidence::Proof;
use panzk_zkvm::solana_squared::step::fold::{Child, Told};
use panzk_zkvm::solana_squared::step::{Root, narrow};
use panzk_zkvm::solana_squared::Account;

/// Keep proof traffic below half a public part. Always allow a pair to try
/// the draft's hard byte bound, since a single order cannot open. After a
/// miss halve the number actually attempted. Recover only on a flow seal.
#[derive(Clone, Copy)]
struct FlowLimit(usize);

impl FlowLimit {
    const FULL: Self = Self(MOST_WAITING);
    const BYTES: usize = crate::book::MOST_ITEMS / 2;

    fn missed(&mut self, n: usize) {
        if n >= crate::inputs::LEAST_ORDERS {
            self.0 = self.0.min((n / 2).max(crate::inputs::LEAST_ORDERS));
        }
    }

    fn sealed(&mut self, n: usize) {
        if n >= crate::inputs::LEAST_ORDERS {
            self.0 = (self.0 * 2).min(Self::FULL.0);
        }
    }

    fn fits(self, draft: &Draft, action: &MempoolAction) -> bool {
        fn bulk(a: &MempoolAction) -> Option<usize> {
            let MempoolAction::FlowCurveOrder { spend_wire_hex, flow_ciphertext_wire_hex, flow_admit_hex, admission_hex, .. } = a else { return None };
            Some(spend_wire_hex.len() + flow_ciphertext_wire_hex.len() + flow_admit_hex.as_ref().map_or(0, String::len) + admission_hex.as_ref().map_or(0, String::len))
        }
        let Some(next) = bulk(action) else { return true };
        let (n, bytes) = draft.items().iter().filter_map(|i| bulk(&i.action)).fold((0, next), |(n, sum), size| (n + 1, sum + size));
        n < crate::inputs::LEAST_ORDERS || n < self.0 && bytes <= Self::BYTES
    }
}

fn needs_seal(a: &MempoolAction) -> bool {
    matches!(a, MempoolAction::FlowCurveOrder { .. } | MempoolAction::SealedGgEnvelope { .. })
}

/// Actions whose proofs are being checked, at most. The others wait in the queue.
const MOST_CHECKING: usize = 64;
/// Batches sequenced and not settled, at most.
const MOST_UNSETTLED: usize = 2 * KEPT;
/// Milliseconds that a slot of L1 takes, at the least: what waits there is not thought younger than it is.
const LEAST_L1_SLOT_MS: u64 = 200;
/// The longest that batches waiting for L1 keep the next one open.
const MOST_GATHERED_MS: u64 = 30_000;
/// Requests that wait for the next draft, at most.
const MOST_WAITING: usize = 4_096;
/// What the answer to a request begins with that this node cannot say came to nothing.
pub const MAY_HAVE_RUN: &str = "it may have run";
/// What the owner of an order is told whose sum was sealed and is in no batch, or that is in another.
const SHUT: &str = "this order was in a sum that was opened, and no order is in two: if its note is not spent, offer it anew";

fn lost_ticket((_, j): Ticket) -> String {
    format!("the members gave their keys of ticket {j}, and too few of them came in time to open it in a batch. Nothing in it ran, and no batch opens it: seal it to another ticket")
}

/// How long somebody waits for the members' keys of a ticket, which they send at once when they are up.
const MOST_ASKED_MS: u64 = 60_000;
/// Rounds that the last batch of an epoch waits for the members of whom a quorum need not wait.
const HEIRS_ROUNDS: u64 = 20;
/// Rounds, and milliseconds at the least, that what a quorum sealed waits for the members who open it. The seal cannot be taken back: what it is for is in no other batch, so a member that is only slow
/// is waited for. A batch is locked by a quorum too, so while there is none this keeps nobody from anything.
const OPENS_ROUNDS: u64 = 20;
const OPENS_MS: u64 = 30_000;
/// Tickets whose keys are kept, at most: 13 kB each at four members.
const MOST_COLUMNS: usize = 1_024;
/// The members' keys of so many tickets are here before anybody asks for one.
const AHEAD: usize = 32;
/// L1's deposits a batch takes, at most.
const MOST_DEPOSITS: usize = 64;

/// How long a prover has for a job before another gets it. One that let a lease run out, or sent something else than a proof, is passed over for
/// that batch for as long again.
pub(super) fn lease_ms(c: &Common) -> u64 {
    (20 * c.round_ms).max(30_000)
}

/// Whether an action is answered with the desk's JSON when its batch is certified. `Shield` is not: a public account signs it as it does a transfer, and its wallet waits for the receipt.
fn desks(a: &MempoolAction) -> bool {
    matches!(
        a,
        MempoolAction::ShieldedFaucet { .. }
            | MempoolAction::FlowCurveOrder { .. }
            | MempoolAction::FlowSelfSettle { .. }
            | MempoolAction::SealedGgEnvelope { .. }
            | MempoolAction::ShieldedExit { .. }
            | MempoolAction::ShieldedRenew { .. }
            | MempoolAction::ShieldedConsolidate { .. }
            | MempoolAction::Market { .. }
            | MempoolAction::Door { .. }
            | MempoolAction::WalletAuthority { .. }
    )
}

/// Whoever waits for a batch.
#[derive(Clone, Debug)]
struct Waiting {
    /// `None`: another producer passed it on.
    req_id: Option<u64>,
    action: MempoolAction,
    /// Its item in the public part; `None` for a blind order.
    item: Option<usize>,
    /// Why the sequencer put it in by itself, if it did.
    own: Option<Own>,
    at_risk: u64,
    promised: bool,
    /// Answered with the desk's JSON when the batch is certified.
    desk: bool,
}

/// An action that nobody sent for this batch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Own {
    /// An intent of the window.
    Window,
    /// The house's answer to the action that is this item, or to a sealed order, which is none.
    Answer(Option<usize>),
}

/// What a draft that could not be proved had that no draft can have now.
struct HeldBack {
    /// The batch it was to be.
    seq: u64,
    since_ms: u64,
    /// The first entry of L1's queue that cannot be taken in; `None` when not even a batch with nothing in it can be made.
    entry: Option<u64>,
    why: String,
}

/// The first of `n` things in their order with which what was good before is not, and why. `good(k)` asks it of the first `k`; of all of them the answer is `why`, and it was no.
fn first_bad(n: usize, why: String, mut good: impl FnMut(usize) -> Result<(), String>) -> Result<(usize, String), String> {
    good(0)?;
    let (mut lo, mut hi, mut why) = (0, n, why);
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        match good(mid) {
            Ok(()) => lo = mid,
            Err(e) => (hi, why) = (mid, e),
        }
    }
    Ok((lo, why))
}

/// A batch as it was proposed: what the log has of it.
#[derive(Clone)]
struct Proposal {
    pub round: u8,
    pub blind: BlindBatch,
    pub availability: Availability,
    pub public: Vec<u8>,
    pub shows: Shows,
    /// The prevotes by which a batch of an earlier round may be voted on.
    pub polka: Option<BlindCert>,
    /// Its lock, once there is one. It is in the log before any member is asked for its keys: a member that gave them votes no more, so
    /// a lock that was lost then might never be gathered again.
    pub lock: Option<BlindCert>,
}

impl Proposal {
    /// The largest part of one, in bytes. A draft has less than half as much ([`crate::book::MOST_ITEMS`]).
    const MOST: usize = 32 << 20;

    pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
        let mut w = BinWriter::new();
        w.u8(self.round);
        for part in [&encode_blind_batch(&self.blind), &wire::encode_availability(&self.availability), &self.public] {
            // What is in the log has to read when the sequencer starts again.
            if part.len() > Self::MOST {
                return Err(format!("a proposal with a part of {} bytes", part.len()));
            }
            w.bytes(part);
        }
        let polka = self.polka.as_ref().map(encode_blind_cert).transpose()?;
        w.opt(polka.as_ref(), |w, p| w.bytes(p));
        let lock = self.lock.as_ref().map(encode_blind_cert).transpose()?;
        w.opt(lock.as_ref(), |w, p| w.bytes(p));
        w.bytes(&serde_json::to_vec(&self.shows).map_err(why)?);
        Ok(w.finish())
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        const MOST: usize = Proposal::MOST;
        let mut r = BinReader::new(b);
        let mut p = Proposal {
            round: r.u8()?,
            blind: wire::decode_blind_batch(r.slice(MOST)?)?,
            availability: wire::decode_availability(r.slice(MOST)?)?,
            public: r.vec(MOST)?,
            shows: Shows::default(),
            polka: r.opt(|r| wire::decode_blind_cert(r.slice(MOST)?))?,
            lock: r.opt(|r| wire::decode_blind_cert(r.slice(MOST)?))?,
        };
        p.shows = serde_json::from_slice(r.slice(MOST)?).ok()?;
        r.is_empty().then_some(p)
    }

    fn msg(&self, lane: &Lane) -> Result<WireMsg, String> {
        Ok(WireMsg::ProposeBlind {
            lane_hex: hex::encode(lane.bytes()),
            batch_wire_hex: hex::encode(encode_blind_batch(&self.blind)),
            availability_wire_hex: hex::encode(wire::encode_availability(&self.availability)),
            valid_polka_hex: self.polka.as_ref().map(encode_blind_cert).transpose()?.map(hex::encode),
        })
    }

    /// What asks the members for their keys. `lock` is of this batch.
    fn locked(&self) -> Result<WireMsg, String> {
        Sequencer::release_msg(&self.blind, self.lock.as_ref().ok_or("no lock")?)
    }
}

/// A block whose slot is being proved.
struct Made {
    making: Making,
    /// Its batch, if it is not empty, and who waits for it.
    body: Option<Body>,
    waiting: Vec<Waiting>,
}

/// An action that is not in the draft yet, and the request that brought it.
struct Waits {
    req_id: Option<u64>,
    action: MempoolAction,
    /// How often its proofs were checked since it began to wait.
    rounds: u32,
}

impl Waits {
    fn new((req_id, action): (Option<u64>, MempoolAction)) -> Self {
        Waits { req_id, action, rounds: 0 }
    }
}

/// A block for which this node gathers votes.
struct Asked {
    number: u64,
    round: u64,
    /// The roots of its header and of its batch.
    block: Root,
    batch: Digest,
    tally: Tally,
    since_ms: u64,
    sent_ms: u64,
    /// How often it was sent: each time it waits longer for the next, since there may be no quorum for days.
    sent: u32,
}

/// The votes for one batch, and what a quorum of them made.
#[derive(Default)]
struct Tally {
    votes: BTreeMap<(u64, Phase, u32), Vote>,
    counts: BTreeMap<(u64, Phase), (Ballot, Option<(u64, u64, Root, u64)>, VoteCount)>,
    polkas: BTreeMap<u64, BlindCert>,
}

impl Tally {
    /// Count the vote `v` where the batch with the root `root` is voted on. The certificate that it completed, and the member it convicts.
    fn take(&mut self, c: &Common, v: Vote, root: &Digest) -> (Option<BlindCert>, Option<NodeEffect>) {
        let (b, member, mut fault) = (v.ballot, v.signed.member, None);
        let at = (b.lane.round, b.phase, member);
        if let Some(was) = self.votes.get(&at) {
            let Some(m) = c.com.convicts_votes(was, &v) else { return (None, None) };
            fault = Some(alert("committee_double_vote", format!("member {m} voted for two batches at {}, round {}", b.lane.seq, b.lane.round)));
        }
        // Its vote for this batch counts, whatever else it voted for.
        if b.batch == *root || fault.is_none() {
            self.votes.insert(at, v);
        }
        if b.batch != *root || b.lane != c.com.round(b.lane.seq, b.lane.round) || b.phase == Phase::Prevote && self.polkas.contains_key(&b.lane.round) {
            return (None, fault);
        }
        let votes = self.votes.range((b.lane.round, b.phase, 0)..=(b.lane.round, b.phase, u32::MAX)).map(|v| v.1);
        let count = self.counts.entry((b.lane.round, b.phase)).or_insert((b, c.weighed, VoteCount::default()));
        if (count.0, count.1) != (b, c.weighed) {
            // A change of chain or stake may change what all earlier votes weigh.
            *count = (b, c.weighed, VoteCount::default());
            for v in votes.clone().filter(|v| v.ballot == b) {
                count.2.add_member(&c.com, b.lane.seq, v.signed.member);
            }
        } else {
            // A duplicate returned above. A replacement is for this batch and
            // displaced a vote for a different batch, which did not count.
            count.2.add_member(&c.com, b.lane.seq, member);
        }
        if !count.2.reached(&c.com, b.lane.seq) {
            return (None, fault);
        }
        // Only verified votes count in the certificate.
        let cert = BlindCert::gather_from(&c.com, b, votes).ok();
        if let Some(p) = cert.as_ref().filter(|_| b.phase == Phase::Prevote) {
            self.polkas.insert(b.lane.round, p.clone());
        }
        (cert, fault)
    }
}

/// A producer's side of the slots.
struct Turn {
    draws: Draws,
    making: Option<Made>,
    /// The block this node asks for votes for.
    asked: Option<Asked>,
    /// The batch of its last block that has what was sent, and who waits for it: until it is locked, or another is in its place.
    mine: Option<(u64, Digest, Vec<Waiting>)>,
    /// The tip it held last, and when the votes last came on: a new tip, a lock, or a quorum's prevotes.
    tip: Root,
    stirred_ms: u64,
    /// Rounds begun for one block since then without a slot that was won for it.
    again: u32,
    /// The number that another producer has a quorum's seal for, and until when this one makes no block for it.
    leaves: Option<(u64, u64)>,
    /// What it could not do in the last tick.
    trouble: Option<String>,
    /// When this one last asked the others for what it lacks: of the chain, and the body or the state for the next batch it opens.
    asked_ms: u64,
    lacks_ms: u64,
}

/// The batch that is with the committee.
struct Flight {
    p: Proposal,
    root: Digest,
    round_ms: u64,
    sent_ms: u64,
    tally: Tally,
    /// Its block, where there are many producers. Then the batch is locked, and it is with the members for their keys alone.
    block: Option<Block>,
    releases: BTreeMap<u32, TicketRelease>,
    slot_keys: BTreeMap<u32, Release>,
    waiting: Vec<Waiting>,
}

/// What opened a locked batch.
struct Opened {
    keys: BTreeMap<u32, Vec<PublishedTicketKey>>,
    releases: Vec<TicketRelease>,
    slot_part_hex: Option<String>,
}

/// A locked batch that cannot be proved ([`Assembled::provable`]). It is not promised, and no other is made on it. The members have signed no header at its number, so a node that makes
/// it otherwise, after a restart, goes on from it.
struct Stuck {
    seq: u64,
    why: String,
}

#[derive(Clone, Copy)]
struct Lease {
    to: u32,
    until: u64,
    since: u64,
}

/// A job that provers are given: who has it, until when and since when, and who is passed over for it and until when.
///
/// **No claim keeps out a proof**: the first good one is taken, whoever has the job and whoever brings it ([`crate::prover_market`]). A claim only says what the next that asks is given.
///
/// **The network's own provers** share the jobs among them, so that no two make one proof on the operator's machines: `own` is one of those. They are lent jobs as if there were no strangers, so whatever strangers
/// do, and however many keys they come with, a batch waits no longer than it would without them.
///
/// **A stranger** ([`is_stranger`]) may be at any job, beside whoever else is, and also beside one of the network's own that is gone. What it is given is drawn ([`prover_market::draw`]) and depends on no other
/// stranger's claims: keys cost nothing, so whoever claims under many of them would otherwise send the honest ones elsewhere. Or it says itself which batches it wants to prove.
#[derive(Default)]
struct Lent {
    /// Set and cleared within one assignment, preserving the planner's task order.
    wanted: bool,
    own: Option<Lease>,
    /// Those that are at it, the last [`KNOWN`] of them.
    strangers: Vec<Lease>,
    passed: BTreeMap<u32, u64>,
}

/// Strangers at one job who are remembered. Whoever is not may bring its proof all the same.
const KNOWN: usize = 64;

impl Lent {
    /// The lease of `id`. One that lost what it had asks again, and its lease goes on as it was.
    fn of(&self, id: u32) -> Option<Lease> {
        self.own.iter().chain(&self.strangers).find(|t| t.to == id).copied()
    }

    fn has(&self, id: u32) -> bool {
        self.of(id).is_some()
    }

    /// Whether somebody works at it.
    fn is_lent(&self) -> bool {
        self.own.is_some() || !self.strangers.is_empty()
    }

    /// Take it from whoever let the lease run out.
    fn expire(&mut self, now: u64, lease: u64) {
        if let Some(t) = self.own.take_if(|t| t.until <= now) {
            self.passed.insert(t.to, t.until + lease);
        }
        self.strangers.retain(|t| t.until > now);
        self.passed.retain(|_, until| *until > now);
    }

    /// Whether `id`, one of the network's own, may have it.
    fn free_for(&self, id: u32) -> bool {
        self.own.is_none() && !self.passed.contains_key(&id)
    }

    fn lend(&mut self, id: u32, since: u64, until: u64) {
        if self.has(id) {
            return;
        }
        let lease = Lease { to: id, until, since };
        if !is_stranger(id) {
            self.own = Some(lease);
            return;
        }
        if self.strangers.len() >= KNOWN {
            self.strangers.remove(0);
        }
        self.strangers.push(lease);
    }

    /// What `by` sent is not the job's proof. One of the network's own is passed over until then; of a stranger that would say nothing, who has another key.
    fn passes(&mut self, by: u32, until: u64) {
        self.own = self.own.filter(|t| t.to != by);
        self.strangers.retain(|t| t.to != by);
        if !is_stranger(by) {
            self.passed.insert(by, until);
        }
    }
}

/// A batch that is locked and opened, on its way to L1.
struct Sequenced {
    a: Assembled,
    /// What the members sign of the state after it.
    after: After,
    /// L1's opening of the ledger before it.
    opening: Vec<u8>,
    /// The state before it, as the members name it.
    pre_state: [u8; 50],
    release: WireMsg,
    how: Arc<Sequencing>,
    var: u64,
    waiting: Vec<Waiting>,
    job: ProverJob,
    /// Another producer's batch, whose maker sees to it until then.
    until_ms: Option<u64>,
    settled: Option<Arc<String>>,
    /// How many proofs of it were refused, and why the last one was.
    refused: Option<(u64, String)>,
    /// The members' signatures of its header, and of the state after it.
    signatures: BTreeMap<u32, [[u8; 64]; 2]>,
    /// What it settles as on a custody vault, once a member has signed that, and their one-time signatures.
    settles: Option<Settlement>,
    words: BTreeMap<u32, Signature>,
    /// Since when a quorum has signed.
    reached_ms: Option<u64>,
    cert: Option<Certificate>,
    sent_ms: u64,
    /// The proof by which L1 settles it alone, where the vault takes proofs.
    l1_proof: Option<Vec<u64>>,
}

impl Sequenced {
    /// Whether enough of the committee `w` signed what this settles as.
    fn approved(&self, w: &Quorum) -> bool {
        self.settles.is_some_and(|s| w.approval(&self.words, s.nonce).is_some())
    }
}

fn resting_orders(
    actions: impl Iterator<Item = MempoolAction>,
    intents: impl Iterator<Item = [u8; 32]>,
    taken: &BTreeMap<[u8; 32], MempoolAction>,
    summed: &BTreeSet<[u8; 32]>,
) -> Vec<MempoolAction> {
    let mut first = BTreeMap::new();
    for action in actions {
        if let Some(id) = intent_of(&action) {
            first.entry(id).or_insert(action);
        }
    }
    intents.filter(|id| !summed.contains(id)).filter_map(|id| taken.get(&id).or_else(|| first.get(&id)).cloned()).collect()
}

fn retain_external<T>(claims: &mut Vec<T>, mut inside: impl Iterator<Item = bool>) {
    claims.retain(|_| !inside.next().unwrap_or(false));
}

/// Lamports for the provers of a batch, of the `fees` that it collected: its data is paid first, and each of the ledgers that settle `inside` it is work of [`PROOF_FEE`].
fn proving_part(prices: &Prices, seat_bps: u16, bytes: usize, acts: u64, inside: usize, fees: u64) -> u64 {
    let (usage, inside) = (Usage { bytes: bytes as u64, bits: trace_bits(acts, 0) }, inside as u64);
    let quoted = quote(prices, &usage, 0).map(|q| Quote { proving: q.proving.saturating_add(inside.saturating_mul(PROOF_FEE)), ..q });
    quoted.map_or(0, |q| split(seat_bps, &q, fees).prover)
}

impl Sequenced {
    /// The claims that the batch's proof takes in, by their places among the batch's, with what shows each.
    fn inside(&self) -> impl Iterator<Item = (usize, &Proof)> {
        super::taken_in(&self.a.proofs)
    }

    /// What the batch's proof says once it has taken in the proofs of those: that they are not among its claims.
    fn told(&self) -> Result<Told, String> {
        let mut t = self.a.tape.told().map_err(why)?;
        retain_external(&mut t.claims, self.a.proofs.iter().map(super::is_taken_in));
        Ok(t)
    }

    /// Who waits for it is told what it did for them.
    fn tell_all(&mut self) -> Effects {
        let results = &self.a.results;
        std::mem::take(&mut self.waiting).into_iter().filter_map(|w| tell(w.req_id, w.item.map_or(Ok(Value::Null), |i| results[i].clone()))).collect()
    }
}

/// A settlement that this node sent to L1.
#[derive(Clone, Copy)]
struct Sent {
    first: u64,
    last: u64,
    /// When it was sent first, and last: it is asked for again in case nobody works at it any more.
    since_ms: u64,
    at_ms: u64,
    /// How often L1 did not take it.
    refused: u32,
}

/// So often L1 does not take a root before the batches under it are settled one by one.
const MOST_REFUSED: u32 = 4;

pub(super) struct Sequencer {
    key: SigningKey,
    risk: Risk,
    prices: Prices,
    /// The seat's part of what fees have beyond the work, in basis points, where outside provers are paid theirs ([`RoleConfig::provers_share_fees`]).
    shares_fees: Option<u16>,
    /// `None` while the bond does not cover what was promised, and before L1 has said what the bond is: then nothing is promised.
    desk: Option<Desk>,
    /// Lamports promised and not settled.
    open: u128,
    head: DeskState,
    /// The batch before the next one, with its lock.
    last: Option<(BlindBatch, BlindCert)>,
    /// From the log: proposals to make again, and promises made.
    resume: BTreeMap<u64, Proposal>,
    recorded: BTreeMap<u64, RecordedPreconf>,
    draft: Option<Draft>,
    since: Option<u64>,
    waiting: Vec<Waiting>,
    /// The intents of the head's window that this node has, in its order, and the pool's reserves at which none of them is filled.
    window: Vec<MempoolAction>,
    tried: Option<[u64; 2]>,
    flow_limit: FlowLimit,
    thoughts: crate::agent::Thoughts,
    reservations: Vec<Reservation>,
    /// Who was given one and is not told yet, for the log has it first; and those that the log had when this started, until the batch that is to name them is the next.
    granted: Vec<(u64, Value)>,
    logged: Option<(u64, Vec<Reservation>)>,
    blind: BTreeMap<u32, SealedOrder>,
    queue: VecDeque<Waits>,
    /// Actions whose proofs are being checked beside this node, by the number of the checks.
    checking: BTreeMap<u64, Waits>,
    flight: Option<Flight>,
    behind: BTreeMap<u64, Sequenced>,
    /// Where the vault takes proofs: which batches settle together.
    roots: Option<Roots>,
    /// The jobs that provers have, and when each prover last asked.
    lent: BTreeMap<Task, Lent>,
    provers: BTreeMap<u32, u64>,
    /// What was to be proved when a prover asked last, the most urgent first.
    wanted: Vec<Task>,
    /// The first batch that L1 had not settled when the till was told last.
    paid_to: Option<u64>,
    sent: Option<Sent>,
    /// Something that was sent is not in the draft, for it has no more room: then it is closed.
    full: bool,
    keys: BTreeMap<(u64, u8, u32), BTreeMap<u32, PublishedTicketKey>>,
    /// Who waits for the members' keys of a ticket: the request, the ticket's batch, round and number, and when it was asked.
    key_asks: Vec<(u64, u64, u8, u32, u64)>,
    keys_ms: u64,
    strips: BTreeMap<u64, WireMsg>,
    /// The same on the disk, each from before L1 has it. The members need a batch to go on from, and if they all went down before it reached one of them nobody else would have it.
    published: Shelf,
    /// The last locked batches with what opened their orders under slot encryption, for light clients.
    opened: BTreeMap<u64, WireMsg>,
    /// Where there are many producers.
    turn: Option<Turn>,
    /// The batches that the log has a proposal of, until it is known whether what is on L1 of a settlement is one of theirs.
    begun: Option<BTreeSet<u64>>,
    /// What it settles for nothing. `None`: everything.
    purse: Option<Purse>,
    /// Since when the last batch of an epoch waits for members' keys of the next, and when L1 was last shown a hand-over.
    heirs_ms: Option<u64>,
    /// The same for the members' next one-time keys.
    steps_ms: Option<u64>,
    handed_ms: Option<u64>,
    stuck: Option<Stuck>,
    /// How many drafts could not be proved since the start, and what still keeps something out of the next one.
    unprovable: u64,
    held_back: Option<HeldBack>,
    /// A batch, and how many entries of L1's queue it takes: it has no room for one more.
    takes_in: Option<(u64, usize)>,
    /// What a test has spoil a batch.
    #[cfg(test)]
    spoils: Option<fn(&PublicPart) -> bool>,
    /// The batch that was made when it was proposed, by the digest of its public part.
    made: Option<(Digest, Assembled)>,
    /// When L1 last settled a batch, or there was last none to settle.
    moved_ms: u64,
    /// The number of a batch that came without its script.
    bare: Option<u64>,
    /// The next batch's inputs, while the members seal them and open what is to be opened of them.
    sealing: Option<Sealing>,
    /// What the members want in the next batches, and what of it was offered to the draft of which number.
    lists: Lists,
    offered: (u64, BTreeSet<[u8; 32]>),
    /// The number of a batch whose inputs nobody sealed in time: it is made without opening anything.
    unsealed: Option<u64>,
    /// How many batches' inputs a quorum sealed since the start, and how long the last took.
    seals: (u64, u64),
    /// How long a quorum has to seal inputs that open something, and since when the last ones that it did not seal in time had been out: a signature that comes later says how long it takes.
    seal_ms: u64,
    unanswered: BTreeMap<u64, u64>,
    /// The envelopes that wait for a member's key without which nothing opens them, by their tickets: since when, and when it was last asked for.
    lacks: BTreeMap<Ticket, (u64, u64)>,
    /// The orders of the flow curve that wait, with what pays them, as the log has them.
    taken: BTreeMap<[u8; 32], MempoolAction>,
    /// The orders whose sum was opened, by their escrow notes, and the tickets that were: none of them is opened again. The log has both.
    summed: BTreeSet<[u8; 32]>,
    opened_tickets: BTreeSet<Ticket>,
    /// The same as members say it that signed nothing because of it: who says so of which.
    spent: BTreeMap<Opens, BTreeSet<u32>>,
    /// The tickets that it gives, the members' keys of those asked for, and who asked when.
    stock: Stock,
    columns: BTreeMap<Ticket, BTreeMap<usize, SingleUseTicketColumn>>,
    /// Who asked for which ticket when, and the key that it asked under: the ticket is that key's, by the members' word ([`Self::leases`]).
    ticket_asks: Vec<(u64, Ticket, u64, [u8; 32])>,
    /// The members' signatures that a ticket which was asked for is its asker's, as they come. With as many as open an envelope the ticket is answered.
    leases: BTreeMap<Ticket, TicketLease>,
    /// Requests that may have run where this node does not see it, and why it does not. One that it takes into a draft has not, by the state that the draft is of.
    unsure: BTreeMap<u64, String>,
}

/// Something that is opened once.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Opens {
    Order([u8; 32]),
    Ticket(Ticket),
}

/// Scheduling only. Opening still verifies every column and release.
struct RequiredColumns {
    tickets: BTreeSet<Ticket>,
    missing: BTreeSet<Ticket>,
}

impl RequiredColumns {
    fn new(tickets: impl Iterator<Item = Ticket>, complete: impl Fn(&Ticket) -> bool) -> Self {
        let tickets: BTreeSet<_> = tickets.collect();
        let missing = tickets.iter().copied().filter(|at| !complete(at)).collect();
        Self { tickets, missing }
    }

    fn update(&mut self, at: Ticket, complete: bool) {
        if complete {
            self.missing.remove(&at);
        } else if self.tickets.contains(&at) {
            self.missing.insert(at);
        }
    }
}

/// Try all shares first, then omit one at a time in member order. Swapping
/// the omitted share with its successor keeps the remaining slice sorted.
fn opening_shares<'a, T: Clone + 'a>(shares: impl ExactSizeIterator<Item = &'a T>, degree: usize, mut good: impl FnMut(&[T]) -> bool) -> Option<Vec<T>> {
    if shares.len() <= degree {
        return None;
    }
    let mut all: Vec<T> = shares.cloned().collect();
    if good(&all) {
        return Some(all);
    }
    if all.len() == degree + 1 {
        return None;
    }
    let mut omitted = all.remove(0);
    for i in 0..=all.len() {
        if good(&all) {
            return Some(all);
        }
        if let Some(next) = all.get_mut(i) {
            std::mem::swap(&mut omitted, next);
        }
    }
    None
}

/// The inputs of the batch that is made next. The members sign them ([`crate::anchor`]), and once a quorum has, they give what opens the orders' sum and the envelopes ([`crate::inputs`]).
struct Sealing {
    public: PublicPart,
    of: Inputs,
    /// Where there are many producers: the slot that this one won for the batch, what shows that, and the proof of it, which the seats ask for, once it is made.
    won: Option<(Win, Making, Option<String>)>,
    votes: SealVotes,
    /// The seats whose signature of these inputs the watchtowers were told ([`Sequencer::tells`]).
    told: BTreeSet<u16>,
    required: RequiredColumns,
    inputs_hex: Arc<String>,
    seal: Option<SealWire>,
    /// What each member gave: its share, and its keys of the tickets in their order.
    shares: BTreeMap<u32, FlowBatchShare>,
    proofs: BTreeMap<u32, FlowShareProof>,
    given: BTreeMap<u32, Vec<Release>>,
    since_ms: u64,
    sent_ms: u64,
    /// How often it was sent, and when a quorum had sealed it.
    sent: u32,
    sealed_ms: u64,
}

impl Sealing {
    fn opens(&self) -> bool {
        self.of.sum.is_some() || !self.of.envelopes.is_empty()
    }

    /// What asks the seats for their signatures. `None` while the slot is being proved.
    fn asks(&self) -> Option<WireMsg> {
        let won_hex = match &self.won {
            None => None,
            Some((_, _, proof)) => Some(proof.clone()?),
        };
        Some(WireMsg::ProposeAnchor { seq: self.of.seal.log_seq, inputs_hex: self.inputs_hex.clone(), won_hex })
    }

    /// What asks them to open it. `None` before a quorum signed.
    fn sealed(&self) -> Option<WireMsg> {
        Some(WireMsg::AnchorSealed { seq: self.of.seal.log_seq, named_hex: hex::encode(self.of.seal.to_bytes()), seal: self.seal.clone()? })
    }
}

/// What the log has beside a settled state: the batch before with its lock, and the last certified header for wallets.
fn beside(last: &Option<(BlindBatch, BlindCert)>, view: Option<&View>) -> Result<Vec<u8>, String> {
    let mut w = BinWriter::new();
    let last = last.as_ref().map(|(b, l)| Ok::<_, String>((encode_blind_batch(b), encode_blind_cert(l)?))).transpose()?;
    w.opt(last.as_ref(), |w, (b, l)| {
        w.bytes(b);
        w.bytes(l);
    });
    w.opt(view, |w, v| {
        w.fixed(&v.header.to_bytes());
        wire::write_op_cert(w, &v.cert);
        w.bytes(&wire::encode_availability(&v.availability));
    });
    Ok(w.finish())
}

/// The batch before with its lock, and the header, certificate and opening for wallets.
type Beside = (Option<(BlindBatch, BlindCert)>, Option<(super::Header, Certificate, Availability)>);

fn read_beside(b: &[u8]) -> Option<Beside> {
    const MOST: usize = 64 << 20;
    let mut r = BinReader::new(b);
    let last = r.opt(|r| Some((wire::decode_blind_batch(r.slice(MOST)?)?, wire::decode_blind_cert(r.slice(MOST)?)?)))?;
    let light = r.opt(|r| {
        let h = super::Header::from_bytes(&r.fixed()?);
        Some((h, wire::read_op_cert(r)?, wire::decode_availability(r.slice(MOST)?)?))
    })?;
    r.is_empty().then_some((last, light))
}

/// The state that the log goes on from, and what is beside it.
fn restored(c: &mut Common, replay: &ReplayState) -> Result<(DeskState, Beside), String> {
    let (mut state, mut by) = (c.genesis.as_ref().clone(), None);
    if let Some((seq, whole, b)) = &replay.base {
        let states = c.states.as_mut().ok_or("no states")?;
        states.pinned = Some(*seq);
        let bytes = states.get(*seq, whole).ok_or_else(|| format!("the state before batch {seq}, which the log goes on from, is not on the disk as it was"))?;
        (state, by) = (DeskState::from_bytes(&c.env, &bytes)?, Some(b));
    }
    for (seq, s) in replay.steps.range(state.seq..) {
        if *seq != state.seq {
            return Err(format!("the log lacks batch {}", state.seq));
        }
        let script = Script::from_bytes(&s.script).ok_or("a script in the log that does not read")?;
        state = again(&mut c.env, &state, &script, &super::Header::from_bytes(&s.header))?;
        by = Some(&s.beside);
    }
    let by = by.map(|b| read_beside(b).ok_or("the log does not read")).transpose()?;
    Ok((state, by.unwrap_or_default()))
}

fn reply(req_id: u64, r: Result<Value, String>) -> NodeEffect {
    NodeEffect::RpcReply { req_id, resp: r.map_or_else(RpcResponse::Err, RpcResponse::Ok) }
}

fn tell(req_id: Option<u64>, r: Result<Value, String>) -> Option<NodeEffect> {
    req_id.map(|id| reply(id, r))
}

fn order_of(a: &MempoolAction) -> Option<SealedOrder> {
    let MempoolAction::SubmitBlindOrder { order_wire_hex, .. } = a else { return None };
    wire::read_sealed_order(&mut BinReader::new(&hex::decode(order_wire_hex).ok()?))
}

/// How long a batch's maker has to get it certified and settled before the other producers see to it.
fn standby_ms(c: &Common) -> u64 {
    12 * c.round_ms
}

/// Once a proof has been stored or the frontier advanced, its journal event
/// must survive a failure to prepare the next action. Report that failure
/// separately. The next tick tries the action again.
fn after_proofs(mut out: Effects, next: Result<Effects, String>) -> Result<Effects, String> {
    match next {
        Ok(more) => out.extend(more),
        Err(e) if out.iter().any(|x| matches!(x, NodeEffect::Proofs(_))) => out.push(alert("settlement", e)),
        Err(e) => return Err(e),
    }
    Ok(out)
}

impl Sequencer {
    pub(super) fn open(c: &mut Common, cfg: &RoleConfig, key: SigningKey, replay: ReplayState) -> Result<Self, String> {
        let me = key.verifying_key().to_bytes();
        let mut turn = None;
        match (&c.chain, cfg.producer_index) {
            (None, _) if me != c.operator()? => return Err("the key is not the operator's".into()),
            (None, _) => {}
            (Some(k), i) => {
                i.filter(|i| k.producer_keys().get(*i as usize) == Some(&me)).ok_or("the key is not the producer's in the manifest")?;
                let mut draws = Draws::new(&key);
                k.signed()?.into_iter().for_each(|slot| draws.after(slot));
                turn = Some(Turn { draws, making: None, asked: None, mine: None, tip: k.tip().root(), stirred_ms: 0, again: 0, leaves: None, trouble: None, asked_ms: 0, lacks_ms: 0 });
            }
        }
        // Which of the makers of batches this is, and of how many.
        let place = c.chain.as_ref().zip(cfg.producer_index).map_or((0, 1), |(k, i)| (i, k.producers.list.len() as u32));
        // The faucet's key is beside the operator's.
        if let (Some(p), Some(dir)) = (&c.env.pool, cfg.secret_key_file.as_ref().and_then(|f| f.parent())) {
            let faucet = load_ed25519_signing_key(dir.join("faucet.key")).ok();
            c.env.faucet = faucet.filter(|k| k.verifying_key().to_bytes() == p.faucet);
            let house = load_ed25519_signing_key(dir.join("house.key")).ok();
            c.env.house = house.filter(|k| c.env.markets.as_ref().is_some_and(|m| m.house == k.verifying_key().to_bytes()));
        }
        let (head, (last, light)) = restored(c, &replay)?;
        if let Some((header, cert, availability)) = light.filter(|l| l.0.post_state == head.ledger.commitment()) {
            c.show(View { header, cert, availability, state: head.clone() });
        }
        let mut resume = BTreeMap::new();
        for ((seq, _), (_, b)) in replay.sequencer_proposals.range((head.seq, 0)..) {
            // The last round of a number has the certificate of the ones before.
            resume.insert(*seq, Proposal::from_bytes(b).ok_or("a proposal in the log that does not read")?);
        }
        c.advance(&head)?;
        let mut taken = BTreeMap::new();
        for b in &replay.flow_taken {
            let a: MempoolAction = serde_json::from_slice(b).map_err(why)?;
            let of = intent_of(&a).ok_or("an order in the log that is none")?;
            // One that is past its last slot is nobody's any more.
            if !replay.flow_opened.contains(&of) && c.env.keep_cap(&mut a.clone(), head.ledger.slot + 1).is_ok() {
                taken.insert(of, a);
            }
        }
        let window = head.window.iter().filter_map(|r| taken.get(&r.intent).cloned()).collect();
        let begun = match &c.chain {
            None => resume.keys().copied().collect(),
            Some(k) => (head.seq..k.locked()).collect(),
        };
        // What is promised from the checkpoint on is made again and let go of when L1 is seen to have it, also where the log has the
        // settlement and lost the checkpoint after it. So it all counts now.
        let open = replay.sequencer_preconfs.range(head.seq..).filter(|p| p.1.promised).map(|p| u128::from(p.1.value_at_risk)).sum();
        Ok(Sequencer {
            key,
            risk: cfg.risk.into(),
            prices: cfg.prices.as_prices(),
            shares_fees: cfg.provers_share_fees.then_some(cfg.prices.seat_bps),
            desk: None,
            open,
            head,
            last,
            resume,
            recorded: replay.sequencer_preconfs,
            draft: None,
            since: None,
            waiting: vec![],
            window,
            tried: None,
            flow_limit: FlowLimit::FULL,
            thoughts: crate::agent::Thoughts::default(),
            reservations: vec![],
            granted: vec![],
            logged: replay.reserved.map(|(seq, by)| (seq, by.into_iter().map(|(payer, signature)| Reservation { payer, signature }).collect())),
            blind: BTreeMap::new(),
            queue: VecDeque::new(),
            checking: BTreeMap::new(),
            flight: None,
            behind: BTreeMap::new(),
            roots: matches!(c.manifest.execution, L1ExecutionKind::L1ZkProof { .. }).then(|| Roots::new(c.most_at_once(), lease_ms(&c))),
            lent: BTreeMap::new(),
            provers: BTreeMap::new(),
            wanted: vec![],
            paid_to: None,
            sent: None,
            full: false,
            keys: BTreeMap::new(),
            key_asks: vec![],
            keys_ms: 0,
            strips: BTreeMap::new(),
            published: Shelf::open(cfg.wal_dir.join("published"))?,
            opened: BTreeMap::new(),
            turn,
            begun: Some(begun),
            purse: cfg.purse.map(Purse::full).transpose()?,
            heirs_ms: None,
            steps_ms: None,
            handed_ms: None,
            stuck: None,
            unprovable: 0,
            held_back: None,
            takes_in: None,
            #[cfg(test)]
            spoils: None,
            made: None,
            moved_ms: 0,
            bare: None,
            sealing: None,
            lists: Lists::default(),
            offered: (0, BTreeSet::new()),
            unsealed: None,
            seals: (0, 0),
            seal_ms: c.round_ms,
            unanswered: BTreeMap::new(),
            lacks: BTreeMap::new(),
            taken,
            stock: Stock::after(c.tickets.as_deref(), place, &replay.ggm_used),
            opened_tickets: replay.ggm_ticket_releases.values().flat_map(|r| r.1.iter().copied()).collect(),
            summed: replay.flow_opened,
            spent: BTreeMap::new(),
            columns: BTreeMap::new(),
            unsure: BTreeMap::new(),
            ticket_asks: vec![],
            leases: BTreeMap::new(),
        })
    }

    pub(super) fn head(&self) -> &DeskState {
        &self.head
    }

    pub(super) fn covered(&self) -> (bool, u128) {
        (self.desk.is_none_or(|d| d.covered()), self.open)
    }

    /// The root of the batch before the next, and the pair of keys that the next one's orders under slot encryption are sealed to.
    fn before(&self, c: &Common) -> ([u8; 50], u32) {
        match &c.chain {
            Some(k) => k.before(self.head.seq).unwrap_or(([0; 50], 0)),
            None => self.last.as_ref().map_or(([0; 50], 0), |l| (l.0.root(), l.0.next_pair())),
        }
    }

    /// Whether this node's next batch may have what was sent: the one before is locked, and this node has opened it. Where there is one sequencer it is.
    fn level(&self, c: &Common) -> bool {
        c.chain.as_ref().is_none_or(|k| (k.next_seq(), k.floor()) == (self.head.seq, self.head.seq))
    }

    fn me(&self) -> [u8; 32] {
        self.key.verifying_key().to_bytes()
    }

    /// The round that the orders of the next batch are sealed to. Blocks for its number that nobody holds have used up as many.
    fn round(&self, c: &Common) -> u8 {
        c.chain.as_ref().map_or(0, |k| k.of_number(self.head.seq).min(usize::from(c.manifest.max_rounds) - 1) as u8)
    }

    /// Whether an order that is sealed now may still be in the batch that is being made: none is with the committee, as far as this node knows.
    fn open_round(&self, c: &Common) -> bool {
        self.flight.is_none() && self.sealing.is_none() && self.turn.as_ref().is_none_or(|t| t.making.is_none()) && self.level(c)
    }

    /// What such an order is sealed with, for the batch that is being made. While one is with the committee nobody knows what the next follows.
    pub(super) fn slot_columns(&self, c: &Common) -> Result<Value, String> {
        let s = c.slots.as_ref().ok_or("this network takes no orders under slot encryption")?;
        if !self.open_round(c) {
            return Err("a batch is with the committee: ask again when it is locked".into());
        }
        let (prev, pair) = self.before(c);
        let mut v = s.columns(&c.com.lane(self.head.seq, self.round(c)), &prev, pair)?;
        // What else its sender needs: the prices it pays by, and the batch's slot, which its payer's signatures name.
        v["prices"] = json!({ "byte": self.prices.byte, "bit": self.prices.bit, "margin": self.prices.margin });
        v["slot"] = json!(self.head.ledger.slot + 1);
        v["hall_bits"] = json!(c.env.markets.as_ref().map(crate::markets::most_sealed_bits));
        Ok(v)
    }

    /// The number of the batch that takes what is sent now.
    fn next_seq(&self) -> u64 {
        self.head.seq + u64::from(self.flight.is_some())
    }

    pub(super) fn status(&self, c: &Common) -> Value {
        let (next, (prev, pair)) = (self.next_seq(), self.before(c));
        json!({
            // Batches whose inputs the members sealed before anything of them was opened, and how long that took last.
            "inputs": json!({ "sealed": self.seals.0, "last_ms": self.seals.1, "most_ms": self.seal_ms, "opening": self.sealing.as_ref().is_some_and(|s| s.seal.is_some()) }),
            "next_seq": next, "next_slot": self.head.ledger.slot + 1 + (next - self.head.seq), "reservation_seq": next + 1,
            "tickets": self.last.as_ref().filter(|_| self.flight.is_none()).map(|l| l.0.next.iter().map(|r| hex::encode(r.payer)).collect::<Vec<_>>()),
            "settlements_signed": self.behind.iter().filter(|(_, q)| q.settles.is_some()).map(|(seq, q)| json!({ "seq": seq, "members": q.words.len(), "enough": self.approval(c, *seq).is_some() })).collect::<Vec<_>>(),
            "round": self.flight.as_ref().map(|f| f.p.round), "unsettled": self.behind.len(), "waiting": self.queue.len(), "standing": self.standing(c),
            "unprovable": json!({ "count": self.unprovable, "held_back": self.held_back.as_ref().map(|u| json!({ "seq": u.seq, "entry": u.entry, "for_ms": c.now_ms.saturating_sub(u.since_ms), "why": u.why })) }),
            "slot_orders": c.slots.as_ref().filter(|_| self.open_round(c)).map(|s| json!({
                "lane_hex": hex::encode(c.com.lane(self.head.seq, self.round(c)).bytes()), "anchor_hex": hex::encode(prev), "pair": pair,
                "pairs": s.com.rules().pairs, "key_set_bytes": s.key_set(), "sealed_across_rounds": s.seals_twins(),
            })),
            "prices": { "byte": self.prices.byte, "bit": self.prices.bit, "margin": self.prices.margin },
            "proving": self.lent.iter().filter(|l| l.1.is_lent()).map(|(t, l)| {
                let by: Vec<Lease> = l.own.iter().chain(&l.strangers).copied().collect();
                json!({ "what": t.name(), "first": t.first(), "last": t.last(), "provers": by.iter().map(|b| b.to).collect::<Vec<_>>(), "for_ms": by.iter().map(|b| c.now_ms.saturating_sub(b.since)).max() })
            }).collect::<Vec<_>>(),
            "to_prove": self.wanted.iter().map(|t| json!({ "what": t.name(), "first": t.first(), "last": t.last() })).collect::<Vec<_>>(),
            "together": self.roots.as_ref().map(|r| {
                let (joined, proved, proofs, root) = r.told();
                let [settles, fold, made] = r.pace.told();
                json!({ "joined": joined, "proved": proved, "proofs": proofs, "takes_ms": { "settlement": settles, "fold": fold, "root": made }, "root": root.map(|(first, last, made)| json!({ "first": first, "last": last, "made": made })) })
            }),
            "purse": self.purse.map(|p| p.left(c.now_ms)).map(|(ready, next_ms)| json!({ "batches": ready, "next_ms": next_ms })),
            "promised_lamports": self.open.to_string(), "load_bps": self.load(),
            "headroom_lamports": self.desk.map_or(0, |d| d.headroom()).to_string(), "sealed_round": c.slots.as_ref().map(|_| self.sealed_round(c)),
        })
    }

    /// The first batch that L1 has not settled, for how long none was, and what it waits for. Null when there is none.
    fn standing(&self, c: &Common) -> Value {
        let said = |seq: u64, why: String| json!({ "seq": seq, "for_ms": c.now_ms.saturating_sub(self.moved_ms), "stuck": self.stuck.is_some(), "why": why });
        if let Some((seq, q)) = self.behind.first_key_value() {
            let quorum = c.com.roster.quorum;
            return said(*seq, match (&q.settled, &q.cert, &q.refused) {
                (_, Some(_), _) => "L1 has not settled it".into(),
                (None, None, Some((n, why))) => format!("{n} proofs of it were refused, the last one because: {why}"),
                (None, None, None) => "no prover has proved it".into(),
                (Some(_), None, _) => format!("{} members have signed its header, of {quorum}", q.signatures.len()),
            });
        }
        let Some(f) = &self.flight else { return Value::Null };
        said(f.p.blind.lane.seq, match (&self.stuck, &f.p.lock) {
            (Some(s), _) => format!("nobody can prove it: {}", s.why),
            (None, None) => "the committee has not locked it".into(),
            (None, Some(_)) => "it is locked, and not open".into(),
        })
    }

    /// Where the sealed orders stand for the next batch that this node opens: the round that they are sealed to, whether it takes them now, how many it has that are in no batch, how
    /// many are in the batch that is proposed or locked, and whether that one is locked.
    fn sealed_round(&self, c: &Common) -> Value {
        let seq = self.head.seq;
        let made = self.turn.as_ref().and_then(|t| t.making.as_ref()?.body.as_ref()).filter(|b| b.blind.lane.seq == seq).map(|b| &b.blind);
        let held = || c.bodies.as_ref()?.get(&c.chain.as_ref()?.block(seq)?.batch).map(|b| &b.blind);
        let proposed = self.flight.as_ref().map(|f| &f.p.blind).or_else(held).or(made);
        json!({
            "seq": seq, "round": proposed.map_or(self.round(c), |b| b.lane.round), "takes": self.open_round(c),
            "waiting": self.blind.values().filter(|o| o.slotted()).count(), "proposed": proposed.map(|b| b.slotted().count()),
            "locked": self.flight.as_ref().is_some_and(|f| f.p.lock.is_some()),
        })
    }

    fn load(&self) -> u64 {
        self.desk.map_or(10_000, |d| d.load_bps())
    }

    fn promise(&mut self, v: u64) -> bool {
        let yes = self.desk.as_mut().is_some_and(|d| d.promise(v) == Answer::Promised);
        if yes {
            self.open += u128::from(v);
        }
        yes
    }

    // --- Taking requests ---

    pub(super) fn submit(&mut self, c: &mut Common, req_id: u64, mut a: MempoolAction) -> Result<Effects, String> {
        if self.queue.len() + self.checking.len() >= MOST_WAITING {
            return Ok(vec![reply(req_id, Err("the desk is full: try again".into()))]);
        }
        if let Some(s) = &self.stuck {
            return Ok(vec![reply(req_id, Err(format!("this network stands still at batch {}, which nobody can prove: nothing is taken", s.seq)))]);
        }
        c.know_draw(self.head.seq);
        if let Err(e) = self.thoughts.add(&c.env, &self.head, a.does_mut()) {
            return Ok(vec![reply(req_id, Err(e))]);
        }
        let mut out = vec![];
        // What the faucet and the house pay is made by whoever has their keys. All else goes to every producer.
        let paid = matches!(a, MempoolAction::ShieldedFaucet { .. } | MempoolAction::Market { act: MarketAct::Fund { .. } });
        let others = (self.turn.is_some() && !paid && !matches!(a, MempoolAction::ReserveBlindTicket { .. })).then(|| a.clone());
        self.queue.push_back(Waits::new((Some(req_id), a)));
        out.extend(self.take(c)?);
        // What is refused here at once goes to nobody: it would run with another, and its sender was told that it does not.
        let refused = out.iter().any(|e| matches!(e, NodeEffect::RpcReply { req_id: id, resp: RpcResponse::Err(_) } if *id == req_id));
        if let Some(action) = others.filter(|_| !refused) {
            if self.queue.iter().chain(self.checking.values()).any(|w| w.req_id == Some(req_id)) {
                self.unsure.insert(req_id, "the other producers have it as well".into());
            }
            out.push(to_all(BroadcastTarget::AllProducers, WireMsg::GossipAction { action }));
        }
        Ok(out)
    }

    /// The proofs of an action are checked: it is the first to be taken now. `None`: they were of something else.
    pub(super) fn on_checked(&mut self, c: &mut Common, id: u64) -> Option<Result<Effects, String>> {
        let w = self.checking.remove(&id)?;
        self.queue.push_front(Waits { rounds: w.rounds + 1, ..w });
        Some(self.take(c))
    }

    /// Take what waits into the draft. While a batch is with the committee nobody knows the state after it, and requests wait. An action whose proofs nobody has checked waits for that, and with it every
    /// later one that moves an account of its.
    fn take(&mut self, c: &mut Common) -> Result<Effects, String> {
        let mut out = vec![];
        if self.flight.is_some() || self.sealing.is_some() || self.turn.as_ref().is_some_and(|t| t.making.is_some()) || self.resume.contains_key(&self.head.seq) || !self.level(c) {
            return Ok(out);
        }
        // A sequencer that starts again keeps its word. The batch that names them may be made already.
        if let Some((_, l)) = self.logged.take_if(|r| r.0 <= self.head.seq).filter(|r| r.0 == self.head.seq && self.reservations.is_empty()) {
            self.reservations = l;
        }
        self.begin(c)?;
        self.full = false;
        let mut held = VecDeque::new();
        let mut moved: BTreeSet<Root> = self.checking.values().flat_map(|w| touches(&c.env, &w.action)).collect();
        while let Some(Waits { req_id, action: a, rounds }) = self.queue.pop_front() {
            let own = touches(&c.env, &a);
            // A missed seal leaves both kinds of private input in the queue for the next batch.
            if self.unsealed == Some(self.head.seq) && needs_seal(&a) {
                held.push_back(Waits { req_id, action: a, rounds });
                continue;
            }
            if let Some(wait) = self.lacks_keys(c, &a) {
                match wait {
                    Ok(asks) => {
                        out.extend(asks);
                        held.push_back(Waits { req_id, action: a, rounds });
                    }
                    Err(e) => out.extend(tell(req_id, Err(e))),
                }
                continue;
            }
            if own.iter().any(|k| moved.contains(k)) || self.checking.len() >= MOST_CHECKING {
                moved.extend(own);
                held.push_back(Waits { req_id, action: a, rounds });
                continue;
            }
            let r = match &a {
                MempoolAction::ReserveBlindTicket { payer_hex, signature_hex } => self.reserve(c, payer_hex, signature_hex).map(Some),
                MempoolAction::SubmitBlindOrder { .. } => self.sealed(c, req_id, a.clone()).map(|()| None),
                _ if c.beside => match judged(rounds, || self.act(c, req_id, a.clone())) {
                    // The draft took nothing (`Draft::offer`).
                    Err(jobs) => {
                        let id = c.next_check();
                        moved.extend(own);
                        self.checking.insert(id, Waits { req_id, action: a, rounds });
                        out.push(NodeEffect::Check { id, jobs: Checks::of(jobs) });
                        continue;
                    }
                    Ok(r) => r.map(|()| None),
                },
                _ => self.act(c, req_id, a.clone()).map(|()| None),
            };
            match r {
                Ok(None) => drop(req_id.map(|id| self.unsure.remove(&id))),
                Ok(Some(v)) => self.granted.extend(req_id.map(|id| (id, v))),
                // It is in the next batch, and this one is closed. What has no room in a batch of its own has none in any.
                Err(e) if e.starts_with(NO_ROOM) && self.draft.as_ref().is_some_and(|d| !d.is_empty()) => {
                    self.full = true;
                    moved.extend(own);
                    held.push_back(Waits { req_id, action: a, rounds });
                }
                Err(e) => {
                    // Whoever hears that it was refused signs another in its place.
                    let why = req_id.and_then(|id| self.unsure.remove(&id));
                    out.extend(tell(req_id, Err(why.map_or(e.clone(), |w| format!("{MAY_HAVE_RUN}: {w}. Look at the account before it is signed again. Here it is refused: {e}")))));
                }
            }
        }
        self.queue = held;
        Ok(out)
    }

    /// See to it that there is a draft, and that one with nothing in it has L1's latest deposits.
    fn begin(&mut self, c: &mut Common) -> Result<(), String> {
        let first = self.head.ledger.inbox;
        // An entry with which this batch cannot be made is tried again with the next.
        let bad = self.held_back.as_ref().filter(|u| u.seq == self.head.seq).and_then(|u| u.entry);
        let queue = c.l1.iter().flat_map(|l| &l.pending_deposits).filter(|d| d.index >= first && bad.is_none_or(|n| d.index < n)).take(MOST_DEPOSITS);
        let mut entries: Vec<Entry> = queue.enumerate().take_while(|(i, d)| d.index == first + *i as u64).map(|(_, d)| d.to_entry()).collect::<Result<_, _>>()?;
        if let Some((_, n)) = self.takes_in.filter(|t| t.0 == self.head.seq) {
            entries.truncate(n);
        }
        let idle = self.waiting.is_empty() && self.blind.is_empty();
        if self.draft.as_ref().is_some_and(|d| !idle || d.deposits() >= entries.len()) {
            return Ok(());
        }
        c.know_draw(self.head.seq);
        loop {
            match Draft::new(&mut c.env, &self.head, &entries) {
                Ok(d) => {
                    self.draft = Some(d);
                    let pool = self.head.pool.map(|p| [p.lamports, p.tokens]);
                    if self.window.is_empty() || self.tried == pool || self.unsealed == Some(self.head.seq) {
                        return Ok(());
                    }
                    // The price is another than when these intents were offered last. A batch is made for them alone if it reaches one.
                    self.put_window(c, |_| true)?;
                    if !self.draft.as_ref().is_some_and(|d| d.clears(&c.env)) {
                        self.waiting.retain(|w| w.req_id.is_some());
                        self.draft = Some(Draft::new(&mut c.env, &self.head, &entries)?);
                        self.tried = pool;
                    }
                    return Ok(());
                }
                Err(e) if entries.is_empty() => return Err(e),
                // Fewer fit a batch than wait, for as long as the queue is long. Each try runs the whole batch, and this is asked at every message: so how many fit is found by halves, once a batch. Whoever
                // makes the queue long has this node work no more for it than that.
                Err(e) => {
                    let (n, _) = first_bad(entries.len(), e, |n| Draft::new(&mut c.env, &self.head, &entries[..n]).map(drop))?;
                    entries.truncate(n);
                    // What waits for a proof to be checked may fit when it has been.
                    if !checked::pending() {
                        self.takes_in = Some((self.head.seq, n));
                    }
                }
            }
        }
    }

    /// Offer the intents that wait to the draft, those that `which`. Before anything that trades it is all of them: a clearing that does not name them
    /// says so.
    fn put_window(&mut self, c: &mut Common, which: impl Fn(&MempoolAction) -> bool) -> Result<(), String> {
        let draft = self.draft.as_mut().ok_or("no draft")?;
        if self.window.is_empty() {
            return checked::none_waits();
        }
        let mut seen: BTreeSet<_> = self.waiting.iter().map(|w| intent_of(&w.action)).collect();
        for action in self.window.iter().filter(|a| which(a)) {
            if self.unsealed == Some(self.head.seq) || !self.flow_limit.fits(draft, action) {
                break;
            }
            let of = intent_of(action);
            if seen.contains(&of) {
                continue;
            }
            let item = draft.items().len();
            match draft.offer(&mut c.env, action.clone().into()) {
                // The ones after it are asked all the same: their proofs are checked together.
                Err(_) if checked::pending() => continue,
                Err(e) if e.starts_with(NO_ROOM) && !draft.is_empty() => break,
                r => r?,
            }
            seen.insert(of);
            self.waiting.push(Waiting { req_id: None, action: action.clone(), item: Some(item), own: Some(Own::Window), at_risk: 0, promised: false, desk: true });
        }
        checked::none_waits()
    }

    fn reserve(&mut self, c: &Common, payer: &str, signature: &str) -> Result<Value, String> {
        if self.turn.is_some() {
            return Err("nobody knows who makes the batch of a ticket here: seal the order to the round (`slot_orders`)".into());
        }
        let r = Reservation { payer: decode_hex_exact("payer_hex", payer)?, signature: decode_hex_exact("signature_hex", signature)? };
        let seq = self.head.seq + 1;
        if !signed_by(&r.payer, &Reservation::message(&c.env.instance, seq, &r.payer), &r.signature) {
            return Err(format!("the payer's signature: tickets now given are of batch {seq}"));
        }
        // Who holds a ticket keeps it from everybody else, so it is of an account that could pay for an order, and one a batch.
        if self.reservations.iter().any(|x| x.payer == r.payer) {
            return Err("this key has a ticket of that batch".into());
        }
        let least = blind_fee(&self.prices, 0, 0, 0).ok_or("an amount")?;
        let ledger = self.draft.as_ref().ok_or("no draft")?.ledger();
        let has = ledger.get(&account_of(ledger, &r.payer)).and_then(Account::as_vk).map_or(0, |v| panzk_zkvm::solana_squared::net(&v.port, panzk_zkvm::solana_squared::NATIVE));
        if has < i128::from(least) {
            return Err(format!("a ticket is for an account with at least {least} lamports, which the shortest order costs"));
        }
        if self.reservations.len() >= 1 << c.com.bits {
            return Err("no tickets left".into());
        }
        self.reservations.push(r);
        Ok(json!({ "seq": seq, "ticket": self.reservations.len() - 1 }))
    }

    /// Tell those who were given tickets of the batch after the next, now that the log has who has which.
    pub(super) fn reserved(&mut self, wal: &mut Wal) -> Result<Effects, String> {
        if self.granted.is_empty() {
            return Ok(vec![]);
        }
        wal.append(&self.reserves()).map_err(|e| e.to_string())?;
        Ok(std::mem::take(&mut self.granted).into_iter().map(|(id, v)| reply(id, Ok(v))).collect())
    }

    fn reserves(&self) -> WalRecord {
        WalRecord::TicketsReserved { seq: self.head.seq, by: self.reservations.iter().map(|r| (r.payer, r.signature)).collect() }
    }

    fn sealed(&mut self, c: &mut Common, req_id: Option<u64>, action: MempoolAction) -> Result<(), String> {
        let MempoolAction::SubmitBlindOrder { lane_hex: lane, order_wire_hex: order } = &action else { return Err("not a sealed order".into()) };
        // The payer's signature is one of the claims, and a vault that L1 runs the batches of is shown none.
        if c.env.claimless && !c.env.proved {
            return Err("L1 runs this vault's batches itself, and nobody would show it a sealed order's fee".into());
        }
        let (want, (prev, pair)) = (c.com.lane(self.head.seq, self.round(c)), self.before(c));
        if lane_of_hex(lane)? != want {
            return Err(format!("not the lane of batch {}, round {}", want.seq, want.round));
        }
        let raw = unhex("an order", order)?;
        let mut r = BinReader::new(&raw);
        let o = wire::read_sealed_order(&mut r).filter(|_| r.is_empty()).ok_or("not a sealed order")?;
        if self.blind.contains_key(&o.ticket) {
            return Err("the ticket has its order".into());
        }
        if o.slotted() && self.blind.values().filter(|o| o.slotted()).count() >= MOST_SLOT_ORDERS {
            return Err("the batch has all the orders it can: seal it for the next".into());
        }
        if self.turn.is_some() && o.void.is_none() {
            return Err("tickets are not given here: seal the order to the round".into());
        }
        let holders: Vec<_> = self.last.iter().flat_map(|l| &l.0.next).map(|r| r.payer).collect();
        // The members' own check, on a batch of this order alone.
        let (alone, a) = BlindBatch::new(want, prev, pair, vec![o.clone()], vec![], [0; 50]).map_err(why)?;
        alone.check(&c.com, &prev, pair, &holders, &a).map_err(why)?;
        let fee = blind_fee(&self.prices, o.ciphertext.len(), o.bits, o.tip).ok_or("an amount")?;
        let most = match &o.void {
            Some(_) => slot_fees(&self.prices, c.env.key_set, o.ciphertext.len(), o.bits, o.tip).ok_or("an amount")?[1],
            None => fee,
        };
        let draft = self.draft.as_mut().ok_or("no draft")?;
        let key = account_of(draft.ledger(), &o.payer);
        let v = draft.ledger().get(&key).and_then(Account::as_vk).ok_or("the payer has no account")?;
        let com = narrow(&v.commitment).ok_or("a commitment")?;
        let of = |n| blind_fee_message(&c.env.inst, key, &o.payer, &com, v.nonce, draft.ledger().slot, &o.ciphertext, n);
        if let Some((m, _)) = o.void.as_ref().filter(|m| m.0 != of(most)) {
            return Err(format!("the fee for a void is not of {most} lamports ({} bytes)", m.len()));
        }
        if of(fee) != o.fee {
            return Err(format!("the fee is not of {fee} lamports, slot {} and nonce {}", draft.ledger().slot, v.nonce));
        }
        if panzk_zkvm::solana_squared::net(&v.port, panzk_zkvm::solana_squared::NATIVE) < i128::from(most) {
            return Err("more than the account has".into());
        }
        draft.hold(key)?;
        self.blind.insert(o.ticket, o);
        let promised = self.promise(fee);
        self.waiting.push(Waiting { req_id, action, item: None, own: None, at_risk: fee, promised, desk: false });
        self.house(c, None)
    }

    /// Have the house do what it does next in the batch that is being made, until there is nothing. What it cannot do now it does at the next batch. `asked`: the item it
    /// answers, and none where a sealed order waits, which nobody can read.
    fn house(&mut self, c: &mut Common, asked: Option<usize>) -> Result<(), String> {
        while let Some(action) = self.draft.as_ref().and_then(|d| d.house_next(&c.env, asked.is_none())) {
            let draft = self.draft.as_mut().ok_or("no draft")?;
            let item = draft.items().len();
            if draft.offer(&mut c.env, action.clone().into()).is_err() {
                break;
            }
            self.waiting.push(Waiting { req_id: None, action, item: Some(item), own: Some(Own::Answer(asked)), at_risk: 0, promised: false, desk: true });
        }
        Ok(())
    }

    fn act(&mut self, c: &mut Common, req_id: Option<u64>, action: MempoolAction) -> Result<(), String> {
        let desk = desks(&action);
        if let MempoolAction::FlowCurveOrder { keeper_cap_hex, flow_admit_hex, .. } = &action {
            if flow_admit_hex.is_none() {
                return Err("flow order requires a flow admission proof".into());
            }
            if keeper_cap_hex.is_none() && c.env.pool.as_ref().is_some_and(|p| p.shielded.out.is_some()) {
                return Err("a frozen vault cannot unwind a pending flow escrow".into());
            }
        }
        if intent_of(&action).is_some_and(|n| self.summed.contains(&n)) {
            return Err(SHUT.into());
        }
        if matches!(action, MempoolAction::SealedGgEnvelope { .. }) {
            let (t, e) = c.tickets.as_ref().zip(envelope_of(&action)).ok_or("not an envelope, or this network takes none under tickets that are used once")?;
            let (epoch, at) = (c.env.shares.epoch_of(self.head.seq), ticket_of(&e));
            if e.epoch < epoch && t.slab_of(e.slab_id).is_none_or(|s| s.epoch == e.epoch) {
                return Err(format!("ticket {} is of epoch {}, which is over: no batch opens it any more. If none did before, seal it to another ticket", e.ticket_j, e.epoch));
            }
            if !t.names(&e, epoch) || self.opened_tickets.contains(&at) || self.draft.as_ref().is_some_and(|d| d.has_offered_ticket(at)) {
                return Err("an envelope under a ticket that is not of this network, or that was used".into());
            }
            // The members' keys of a ticket open every envelope under it, so they are given for the one that the ticket's owner signed, and no member reads a batch that has another.
            if !t.owned(&e) {
                return Err(format!("the envelope under ticket {} is not signed by the key that the ticket was given to: ask for a ticket under a key of your own (GET /ggm/ticket?owner=<key>) and sign the envelope with it", e.ticket_j));
            }
        }
        match (&action, crate::book::spent_nullifiers(&action)) {
            (MempoolAction::FlowCurveOrder { .. } | MempoolAction::FissionOrder { .. }, _) => self.put_window(c, |_| true)?,
            // Its owner spends the note of an intent that waits. The batch names the intent, and so takes it out of the window.
            (_, nfs) if !nfs.is_empty() => self.put_window(c, |a| spends(a).is_some_and(|x| x.iter().any(|n| nfs.contains(n))))?,
            _ => {}
        }
        let draft = self.draft.as_mut().ok_or("no draft")?;
        if !self.flow_limit.fits(draft, &action) {
            return Err(format!("{NO_ROOM} in the flow seal: send it for the next"));
        }
        let item = draft.items().len();
        let seed_hex = match &action {
            MempoolAction::ShieldedFaucet { .. } => {
                let at = [self.head.seq, item as u64].map(u64::to_le_bytes);
                Some(hex::encode(c.env.seed(b"faucet", &[at.as_flattened(), &self.head.ledger.commitment()])))
            }
            _ => None,
        };
        let at_risk = draft.at_risk(&action);
        let made = draft.item(&c.env, action.clone(), seed_hex)?;
        draft.offer(&mut c.env, made)?;
        let promised = self.promise(at_risk);
        let hall = matches!(action, MempoolAction::Market { act: MarketAct::Basket { .. } });
        self.waiting.push(Waiting { req_id, action, item: Some(item), own: None, at_risk, promised, desk });
        // The house answers the order in the same batch.
        if hall { self.house(c, Some(item)) } else { Ok(()) }
    }

    // --- The members' ticket keys ---

    pub(super) fn ticket_keys(&mut self, c: &Common, req_id: u64, seq: u64, round: u8, ticket: u32) -> Effects {
        if ticket >> c.com.bits != 0 || !c.numbered(seq) || round >= c.manifest.max_rounds {
            return vec![reply(req_id, Err("no such ticket".into()))];
        }
        if self.key_asks.len() >= MOST_WAITING {
            return vec![reply(req_id, Err("too many ask for keys: try again".into()))];
        }
        self.key_asks.push((req_id, seq, round, ticket, c.now_ms));
        let mut out = self.answer_keys(c);
        if self.key_asks.iter().any(|a| a.0 == req_id) {
            out.extend(self.fetch(c, seq, round, ticket));
        }
        out
    }

    fn fetch(&self, c: &Common, seq: u64, round: u8, ticket: u32) -> Effects {
        let have = self.keys.get(&(seq, round, ticket));
        let missing = c.com.sealers().filter(|i| have.is_none_or(|h| !h.contains_key(i)));
        let lane_hex = hex::encode(c.com.lane(seq, round).bytes());
        missing.map(|i| send(PeerId::Committee(i), WireMsg::FetchTicketKey { lane_hex: lane_hex.clone(), ticket })).collect()
    }

    fn all_keys(&self, c: &Common, at: (u64, u8, u32)) -> Option<Vec<PublishedTicketKey>> {
        self.keys.get(&at).filter(|k| k.keys().copied().eq(c.com.sealers())).map(|k| k.values().cloned().collect())
    }

    fn answer_keys(&mut self, c: &Common) -> Effects {
        let mut out = vec![];
        for ask in std::mem::take(&mut self.key_asks) {
            let (req_id, seq, round, ticket, _) = ask;
            let Some(keys) = self.all_keys(c, (seq, round, ticket)) else {
                self.key_asks.push(ask);
                continue;
            };
            let keys = keys.iter().map(|k| encode_ticket_key(k).map(hex::encode)).collect::<Result<Vec<_>, _>>();
            let lane = hex::encode(c.com.lane(seq, round).bytes());
            out.push(reply(req_id, keys.map(|keys| json!({ "lane_hex": lane, "seq": seq, "round": round, "ticket": ticket, "keys": keys }))));
        }
        out
    }

    fn on_key(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, member: u32, key: &str) -> Result<Effects, String> {
        let k = decode_ticket_key(&unhex("a key", key)?).ok_or("not a key")?;
        if from != PeerId::Committee(member) || k.member != member {
            return Err("a key of another member".into());
        }
        // Which ticket it is of, only what was asked for can say; whether it is the member's, its root says.
        let asked: Vec<_> = self
            .key_asks
            .iter()
            .map(|a| (a.1, a.2, a.3))
            .chain(self.flight.iter().flat_map(|f| f.p.blind.ticketed().map(|o| (f.p.blind.lane.seq, f.p.blind.lane.round, o.ticket))))
            .collect();
        for (seq, round, ticket) in asked {
            if self.keys.get(&(seq, round, ticket)).is_none_or(|h| !h.contains_key(&member)) && c.com.key_ok(&c.com.lane(seq, round), ticket, member, &k) {
                self.keys.entry((seq, round, ticket)).or_default().insert(member, k.clone());
            }
        }
        let mut out = self.answer_keys(c);
        out.extend(self.try_open(c, wal)?);
        Ok(out)
    }

    // --- Time ---

    pub(super) fn tick(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        c.advance(&self.head)?;
        // An order that is in the window, and that a quorum sealed for a batch which did not open it, is in no other: whoever reads the state is told.
        if self.sealing.is_none() && self.flight.is_none() && self.resume.is_empty() {
            c.shut = self.head.window.iter().map(|r| r.intent).filter(|n| self.summed.contains(n)).collect();
        }
        if self.moved_ms == 0 || (self.behind.is_empty() && self.flight.is_none()) {
            self.moved_ms = c.now_ms;
        }
        let mut out = vec![];
        if c.now_ms.saturating_sub(self.keys_ms) >= c.retry_ms() {
            self.keys_ms = c.now_ms;
            // A member that does not answer is no reason to keep places for clients that have gone.
            let (late, asks) = std::mem::take(&mut self.key_asks).into_iter().partition(|a| c.now_ms.saturating_sub(a.4) >= MOST_ASKED_MS || a.1 < self.head.seq);
            self.key_asks = asks;
            // The tickets of a batch that is made are of no more use, so nobody is told to ask for them again.
            let why = |seq: u64| if seq < self.head.seq { format!("batch {seq} is made, and its tickets with it") } else { "a member did not send its key of this ticket: try again".into() };
            out.extend(late.into_iter().map(|a: (u64, u64, u8, u32, u64)| reply(a.0, Err(why(a.1)))));
            let tickets: BTreeSet<_> = self.key_asks.iter().map(|a| (a.1, a.2, a.3)).collect();
            for (seq, round, ticket) in tickets {
                out.extend(self.fetch(c, seq, round, ticket));
            }
            let (late, asks): (Vec<_>, Vec<_>) = std::mem::take(&mut self.ticket_asks).into_iter().partition(|a| c.now_ms.saturating_sub(a.2) >= MOST_ASKED_MS);
            self.ticket_asks = asks;
            late.iter().for_each(|a| drop(self.leases.remove(&a.1)));
            out.extend(late.into_iter().map(|a| reply(a.0, Err("too few members sent their key of this ticket, or their word that it is yours: try again".into()))));
            for (at, owner) in self.ticket_asks.iter().map(|a| (a.1, a.3)).collect::<Vec<_>>() {
                out.extend(self.ask_columns(c, at));
                out.extend(self.ask_lease(c, at, &owner));
                out.extend(self.answer_tickets(c, at));
            }
            // Those that it gives next, so that nobody waits for a member that is away.
            for at in self.ahead(c) {
                out.extend(self.ask_columns(c, at));
            }
        }
        if c.l1.as_ref().is_some_and(|l| l.frozen) {
            return Ok(out);
        }
        if self.turn.is_some() {
            out.extend(self.catch_up(c));
            // Whatever is wrong with a batch or a draft, the slots go on, and a block that is won is made: an empty one, if there is nothing else.
            let done = [self.press(c, wal), self.follow(c, wal), self.seal_on(c, wal), self.in_turn(c), self.push(c)];
            let mut wrong = None;
            for d in done {
                match d {
                    Ok(o) => out.extend(o),
                    Err(e) => wrong = wrong.or(Some(e)),
                }
            }
            let t = self.turn.as_mut().expect("a turn");
            if t.trouble != wrong {
                out.extend(wrong.iter().map(|e| alert("producer", e.clone())));
                t.trouble = wrong;
            }
            return Ok(out);
        }
        if self.flight.is_none() {
            if let Some(p) = self.resume.remove(&self.head.seq) {
                out.extend(self.launch(c, p, vec![])?);
            } else {
                out.extend(self.take(c)?);
                if self.sealing.is_none() && self.draft.is_some() {
                    out.extend(self.take_listed(c)?);
                }
                out.extend(self.reserved(wal)?);
                if self.sealing.is_some() {
                    out.extend(self.seal_on(c, wal)?);
                } else if self.due(c) {
                    out.extend(self.seal_begin(c, wal)?);
                }
            }
        } else {
            out.extend(self.press(c, wal)?);
        }
        out.extend(self.push(c)?);
        Ok(out)
    }

    // --- What the members seal and open before the batch is made ---

    /// The inputs of the next batch as the draft has them, with what of them is to be opened: the orders that make a sum, and the envelopes. In the slot that `by` won, where there are many producers.
    fn inputs(&self, c: &Common, by: Option<u64>) -> Result<PublicPart, String> {
        let d = self.draft.as_ref().ok_or("no draft")?;
        let mut public = self.public(c, by, d.items().len(), d.deposits())?;
        public.flow_items = d.flow_items(&c.env, &self.summed);
        if let Some(t) = &c.tickets {
            let epoch = c.env.shares.epoch_of(self.head.seq);
            let all: BTreeSet<u64> = public.envelopes()?.iter().filter(|e| t.names(e, epoch)).map(ticket_of).filter(|at| !self.opened_tickets.contains(at)).map(tickets::number).collect();
            public.open_tickets = all.into_iter().collect();
        }
        Ok(public)
    }

    /// The draft is what the next batch takes in. Have the members seal it, and open what it has to open.
    fn seal_begin(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        if self.unsealed == Some(self.head.seq) {
            return self.seal_end(c, wal, None);
        }
        let mut out = self.take_listed(c)?;
        if !self.checking.values().filter_map(|w| listed(&w.action).ok()).any(|e| self.offered.1.contains(&e.digest)) {
            let public = self.inputs(c, None)?;
            out.extend(self.seal(c, public, None)?);
        }
        Ok(out)
    }

    /// Have `public` sealed. `won`: the slot that this producer won for it. The seats are asked once that is proved.
    fn seal(&mut self, c: &Common, public: PublicPart, won: Option<Win>) -> Result<Effects, String> {
        let inputs = public.inputs();
        let of = Inputs::read(&c.env, c.tickets.as_deref(), self.head.seq, &inputs)?;
        let mut out: Effects = of.envelopes.iter().flat_map(|e| self.ask_opening(c, ticket_of(e))).collect();
        let won = won.map(|win| {
            let making = c.chain.as_ref().ok_or("no chain")?.make(win.clone(), (won_for(&inputs), [0; 50], 0), &self.me())?;
            out.push(NodeEffect::ProveSlot(Box::new(making.clone())));
            Ok::<_, String>((win, making, None))
        });
        let required = RequiredColumns::new(of.envelopes.iter().map(ticket_of), |at| self.has_keys_of(c, *at));
        let s = Sealing { public, of, required, inputs_hex: Arc::new(hex::encode(inputs)), won: won.transpose()?, votes: SealVotes::default(), told: BTreeSet::new(), seal: None, shares: BTreeMap::new(), proofs: BTreeMap::new(), given: BTreeMap::new(), since_ms: c.now_ms, sent_ms: c.now_ms, sent: 0, sealed_ms: 0 };
        out.extend(s.asks().map(|m| to_all(BroadcastTarget::AllCommittee, m)));
        self.sealing = Some(s);
        Ok(out)
    }

    /// The slot for which this producer has its inputs sealed is proved: ask the seats. Its time begins now.
    fn seal_won(&mut self, c: &mut Common, proof: Result<SlotProof, String>) -> Result<Effects, String> {
        let me = self.me();
        let Some((s, making)) = self.sealing.as_mut().and_then(|s| { let m = s.won.as_ref()?.1.clone(); Some((s, m)) }) else { return Ok(vec![]) };
        match proof {
            Ok(p) => {
                s.won.as_mut().expect("a slot").2 = Some(hex::encode(making.won(&me, p).to_bytes()));
                (s.since_ms, s.sent_ms) = (c.now_ms, c.now_ms);
                Ok(s.asks().map(|m| to_all(BroadcastTarget::AllCommittee, m)).into_iter().collect())
            }
            Err(e) => {
                let mut out = vec![alert("producer", e)];
                out.extend(self.seal_fails(c)?);
                Ok(out)
            }
        }
    }

    /// Nobody seals the next batch's inputs, or not in time: it is made without opening anything, and what was to be opened waits for the one after. Of many producers the one that won the slot makes that block.
    fn seal_fails(&mut self, c: &mut Common) -> Result<Effects, String> {
        let Some(s) = self.sealing.take() else { return Ok(vec![]) };
        let mut out = vec![];
        if s.seal.is_none() {
            self.flow_limit.missed(s.of.orders.len());
        }
        self.unsealed = Some(self.head.seq);
        for (req_id, action) in self.unmade(&mut out) {
            // Its keys are given, so nothing opens it again.
            if s.seal.is_some() && let Some(e) = envelope_of(&action) && s.required.tickets.contains(&ticket_of(&e)) {
                out.extend(tell(req_id, Err(lost_ticket(ticket_of(&e)))));
                continue;
            }
            self.queue.push_back(Waits::new((req_id, action)));
        }
        if let Some((win, ..)) = s.won {
            out.extend(self.block_of(c, win)?);
        }
        Ok(out)
    }

    /// Offer the draft all that the members listed for its number and that it has not, once.
    fn take_listed(&mut self, c: &mut Common) -> Result<Effects, String> {
        let seq = self.head.seq;
        if self.offered.0 != seq {
            self.offered = (seq, BTreeSet::new());
        }
        let missing = self.lists.missing(seq, self.draft.as_ref().ok_or("no draft")?.items());
        let new: Vec<_> = missing.into_iter().filter(|m| self.offered.1.insert(m.0)).collect();
        if new.is_empty() {
            return Ok(vec![]);
        }
        self.queue.extend(new.into_iter().map(|m| Waits::new((None, m.1))));
        self.take(c)
    }

    /// A member's list. What is in it waits as if it had been sent here.
    fn hear_list(&mut self, c: &mut Common, list: &str, actions: Vec<MempoolAction>) -> Result<Effects, String> {
        let list = FocilInclusionList::from_bytes(&unhex("a list", list)?).ok_or("not a list")?;
        let seq = self.head.seq;
        Ok(match self.lists.hear(c.env.instance, &c.roster, (seq, seq), list, actions)? {
            Heard::New(actions) if self.queue.len() + self.checking.len() < MOST_WAITING => {
                self.queue.extend(actions.into_iter().map(|a| Waits::new((None, a))));
                self.take(c)?
            }
            Heard::Twice(two) => two.iter().map(|l| to_all(BroadcastTarget::AllCommittee, super::list_msg(l, vec![]))).collect(),
            _ => vec![],
        })
    }

    /// The time for what opens a seal.
    fn opens_ms(c: &Common) -> u64 {
        (OPENS_ROUNDS * c.round_ms).max(OPENS_MS)
    }

    /// Send again what was not answered, to those who have not. A batch with nothing to open does not wait long for its seal. One that opens something waits for it as long as a quorum takes ([`Self::seal_ms`]),
    /// and then for those who open it. The slot that one of many producers won goes stale, so there both take a round at most; and no batch waits so long that L1's queue is over its window.
    fn seal_on(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let Some(s) = &self.sealing else { return Ok(vec![]) };
        // The slot is still being proved.
        if matches!(&s.won, Some((_, _, None))) {
            return Ok(vec![]);
        }
        let seq = self.head.seq;
        let opens = s.opens();
        let (since, most) = match (&s.won, &s.seal) {
            _ if !opens => (s.since_ms, MICRO_BATCH_VIEW_TIMEOUT_MS),
            (Some(_), _) => (s.since_ms, c.round_ms),
            (None, None) => (s.since_ms, self.seal_ms),
            (None, Some(_)) => (s.sealed_ms, Self::opens_ms(c)),
        };
        // What came to L1's queue since is in no batch before the next.
        let after = s.public.inbox + s.public.deposits.len() as u64;
        let pressed = c.l1.as_ref().is_some_and(|l| l.waited(after, c.l1_slot).is_some_and(|w| w >= (l.window / 2) as i64));
        let took = c.now_ms.saturating_sub(since);
        if took >= most || pressed && took >= c.round_ms {
            let (mut out, won) = (vec![], s.won.is_some());
            if opens {
                let (orders, envelopes) = (s.of.orders.len(), s.of.envelopes.len());
                out.push(match &s.seal {
                    None => alert("inputs_not_sealed", format!("no quorum sealed the inputs of batch {seq} in {took} ms: its {orders} private orders and {envelopes} envelopes wait for the next")),
                    Some(_) => alert("inputs_not_opened", format!("a quorum sealed the inputs of batch {seq}, and too few members opened them in {took} ms: of its {orders} private orders and {envelopes} envelopes those that did not open are in no batch, and their owners send them anew")),
                });
                if s.seal.is_none() && s.won.is_none() {
                    keep(&mut self.unanswered, seq, s.since_ms);
                }
            }
            // Only a sealed sum can go unanswered. The opening deadline above
            // begins at sealed_ms for the sequencer, not when the draft began.
            let opened = if s.seal.is_some() { self.opens_sum(c, s)? } else { None };
            if s.seal.is_some() && opened.is_none()
                && let (Some(sum), Some(a)) = (&s.of.sum, &mut c.audits)
            {
                let shares = s.shares.iter().filter_map(|(m, x)| Some((x.clone(), s.proofs.get(m)?.clone()))).collect();
                a.sum_shut(seq, c.l1_slot, s.of.orders.clone(), (**sum).clone(), shares);
            }
            if s.seal.is_some() && !won && let Some(made) = self.seal_part(c, wal, opened)? {
                out.extend(made);
            } else if opens || won {
                // The draft is made again without the envelopes.
                out.extend(self.seal_fails(c)?);
            } else {
                (self.unsealed, self.sealing) = (Some(seq), None);
                out.extend(self.seal_end(c, wal, None)?);
            }
            return Ok(out);
        }
        // Each time it waits longer: whoever is slow has the more to do the more often it is asked.
        if c.now_ms.saturating_sub(s.sent_ms) < (c.retry_ms() << s.sent.min(8)).min((4 * c.round_ms).max(c.retry_ms())) {
            return Ok(vec![]);
        }
        let mut out: Effects = s.of.envelopes.iter().flat_map(|e| self.ask_opening(c, ticket_of(e))).collect();
        // A member that has started again since has the inputs no more, and signs them again.
        let asks = s.asks().expect("the slot is proved");
        let (sealed, orders, envelopes) = (s.sealed(), s.of.sum.is_some(), !s.of.envelopes.is_empty());
        for i in 0..c.roster.len() as u32 {
            let answered = if sealed.is_some() { (!orders || s.shares.contains_key(&i)) && (!envelopes || s.given.contains_key(&i)) } else { s.votes.contains(i) };
            if !answered {
                out.extend([Some(asks.clone()), sealed.clone()].into_iter().flatten().map(|m| send(PeerId::Committee(i), m)));
            }
        }
        let s = self.sealing.as_mut().expect("a sealing");
        (s.sent_ms, s.sent) = (c.now_ms, s.sent + 1);
        Ok(out)
    }

    /// What the watchtowers are told of a member's signature of the inputs that are being sealed: its seat, what it signed, and the message. Where the stake is in a program of its own, that program
    /// takes the bond of a voter for two seals of one batch, and a watchtower finds the two only if it hears of each. So each signature is told when it comes, before a quorum has signed and whether or
    /// not this batch is ever made: a member that signs one thing for this producer and another for the next is found by what both of them tell.
    fn tells(&self, c: &Common, from: PeerId, seq: u64, vote: &[u8]) -> Option<(u16, AnchorSeal, NodeEffect)> {
        c.manifest.proof_programs()?;
        let s = self.sealing.as_ref().filter(|_| seq == self.head.seq)?;
        let vote = AnchorVote::from_bytes(vote)?;
        // The program reads Ed25519 signatures. A roster of more seats than those can be of signs with keys that it does not read.
        let AnchorVote::Ed25519 { seat, voter_pk, sig } = &vote else { return None };
        if from != PeerId::Committee(u32::from(*seat)) || s.told.contains(seat) {
            return None;
        }
        c.sealers(c.header_before(seq)).ok()?.is_vote(&s.of.seal, &vote).ok()?;
        Some((*seat, s.of.seal, to_all(BroadcastTarget::AllWatchtowers, WireMsg::anchor_signed(&s.of.seal, &[(*voter_pk, *sig)]))))
    }

    /// A member's signature of the inputs. With more than two thirds of them, or of the stake, what is to be opened is asked for.
    fn on_sealed(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, seq: u64, vote: &[u8]) -> Result<Effects, String> {
        if let (PeerId::Committee(_), Some(since)) = (from, self.unanswered.get(&seq)) {
            // It was given too little time. Twice what it took is enough for the next, if a quorum is no slower.
            self.seal_ms = self.seal_ms.max((2 * c.now_ms.saturating_sub(*since)).min(Self::opens_ms(c)));
        }
        let Some(s) = self.sealing.as_mut().filter(|_| seq == self.head.seq) else { return Ok(vec![]) };
        if s.seal.is_some() {
            // It signed after the quorum, and may have heard of the seal before it knew the inputs.
            let late = matches!(from, PeerId::Committee(m) if s.opens() && !s.shares.contains_key(&m) && !s.given.contains_key(&m));
            return Ok(if late { s.sealed().map(|m| send(from, m)).into_iter().collect() } else { vec![] });
        }
        let (vote, by) = (AnchorVote::from_bytes(vote).ok_or("not a seal")?, c.sealers(c.header_before(seq))?);
        if from != PeerId::Committee(u32::from(vote.seat())) {
            return Err("a seal of another member".into());
        }
        let Some(seal) = s.votes.take(&by, &s.of.seal, vote)? else { return Ok(vec![]) };
        self.flow_limit.sealed(s.of.orders.len());
        s.sealed_ms = c.now_ms;
        self.seals = (self.seals.0 + 1, c.now_ms.saturating_sub(s.since_ms));
        self.seal_ms = self.seal_ms.min(4 * self.seals.1).max(c.round_ms);
        // From here on any member may open them. They are in no other sum, and under no other seal, also after a restart.
        let (orders, tickets) = (s.of.orders.clone(), s.of.envelopes.iter().map(ticket_of).collect());
        s.seal = Some(seal);
        let opens = s.opens();
        let sealed = opens.then(|| s.sealed()).flatten();
        self.are_spent(wal, seq, orders, tickets)?;
        if !opens {
            return self.seal_try(c, wal);
        }
        // The producers hear it as well, and leave the number to this one.
        let whom = [BroadcastTarget::AllCommittee, BroadcastTarget::AllProducers].into_iter().take(if self.turn.is_some() { 2 } else { 1 });
        Ok(sealed.map(|m| whom.map(|t| to_all(t, m.clone())).collect()).unwrap_or_default())
    }

    /// Another producer has a quorum's seal for the next batch. The seats open what it is for, and what they open is lost if another block takes the number: this producer makes none for it, for a round.
    fn leave(&mut self, c: &Common, seq: u64, named: &str, seal: &SealWire) -> Result<Effects, String> {
        // Its own seal comes back from nobody.
        if seq != self.head.seq || self.sealing.as_ref().is_some_and(|s| s.seal.is_some()) || self.turn.as_ref().is_none_or(|t| t.leaves.is_some_and(|l| l.0 == seq)) {
            return Ok(vec![]);
        }
        let of = AnchorSeal::from_bytes(&unhex("a seal", named)?).ok_or("not a seal")?;
        // It is of this number of this network: the same as for a batch without inputs.
        if (of.vault, of.log_seq) != (batch_seal(&c.env.instance, seq, &[])?.vault, seq) {
            return Err("a seal of something else than the next batch".into());
        }
        c.sealers(c.header_before(seq))?.check(seal, &of)?;
        self.turn.as_mut().ok_or("no turn")?.leaves = Some((seq, c.now_ms + c.round_ms));
        // No quorum is left for what this one asks the seats to sign of that number, also when the other one makes no block.
        self.unsealed = Some(seq);
        let mut out = vec![];
        if self.sealing.is_some() {
            let again = self.unmade(&mut out);
            self.queue.extend(again.into_iter().map(Waits::new));
        }
        Ok(out)
    }

    /// These are opened, or may be: nothing opens them again. The log has it first.
    fn are_spent(&mut self, wal: &mut Wal, seq: u64, mut orders: Vec<[u8; 32]>, mut tickets: BTreeSet<Ticket>) -> Result<(), String> {
        orders.retain(|o| !self.summed.contains(o));
        tickets.retain(|j| !self.opened_tickets.contains(j));
        if !orders.is_empty() {
            wal.append(&WalRecord::FlowOrdersOpened { orders: orders.clone() }).map_err(|e| e.to_string())?;
            self.window.retain(|a| intent_of(a).is_none_or(|i| !orders.contains(&i)));
            self.summed.extend(orders);
        }
        if !tickets.is_empty() {
            wal.append(&Self::opened_record(seq, &tickets)).map_err(|e| e.to_string())?;
            self.opened_tickets.extend(tickets);
        }
        Ok(())
    }

    /// A member signs no inputs with these: it opened them before, for a block that this node may never have seen. When so many say it that the others are no quorum, no inputs with them are ever sealed.
    fn on_spent(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, seq: u64, member: u32, orders: &[String], tickets: &[u64]) -> Result<Effects, String> {
        let Some(s) = self.sealing.as_ref().filter(|s| seq == self.head.seq && s.seal.is_none()) else { return Ok(vec![]) };
        if from != PeerId::Committee(member) {
            return Err("what another member opened".into());
        }
        let orders = orders.iter().map(|o| decode_hex_exact("an order", o)).collect::<Result<Vec<[u8; 32]>, _>>()?;
        // Of what this one asked for alone.
        let of = |x: &Opens| match x {
            Opens::Order(o) => s.of.orders.contains(o),
            Opens::Ticket(at) => s.required.tickets.contains(at),
        };
        let all: Vec<Opens> = orders.into_iter().map(Opens::Order).chain(tickets.iter().map(|n| Opens::Ticket(tickets::place(*n)))).filter(of).collect();
        let by = c.sealers(c.header_before(seq))?;
        let (mut gone, mut used) = (vec![], BTreeSet::new());
        for x in all {
            let who = self.spent.entry(x).or_default();
            who.insert(member);
            if !by.reached((0..c.roster.len() as u32).filter(|m| !who.contains(m))) {
                self.spent.remove(&x);
                match x {
                    Opens::Order(o) => gone.push(o),
                    Opens::Ticket(j) => drop(used.insert(j)),
                }
            }
        }
        if gone.is_empty() && used.is_empty() {
            return Ok(vec![]);
        }
        self.are_spent(wal, seq, gone, used)?;
        // Some members may have signed these inputs, and sign no others of this number.
        self.seal_fails(c)
    }

    fn opened_record(seq: u64, tickets: &BTreeSet<Ticket>) -> WalRecord {
        WalRecord::GgmTicketRelease { log_seq: seq, batch_digest: [0; 32], tickets: tickets.iter().copied().collect(), tickets_wire: vec![] }
    }

    /// What a member opened. Whoever sends something else than its own counts for nothing.
    #[allow(clippy::too_many_arguments)]
    fn on_opened(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, seq: u64, member: u32, share: Option<&str>, proof: Option<&str>, given: Option<&str>) -> Result<Effects, String> {
        let Some(s) = self.sealing.as_mut().filter(|s| seq == self.head.seq && s.seal.is_some()) else { return Ok(vec![]) };
        if from != PeerId::Committee(member) {
            return Err("what another member opened".into());
        }
        if let (Some(h), Some(_)) = (share, &s.of.sum) {
            let x = FlowBatchShare::from_bytes(&unhex("a share", h)?).map_err(|e| format!("a share: {e:?}"))?;
            let key = c.env.pool.as_ref().and_then(|p| p.flow_key.as_ref()).and_then(|k| k.seat_pubkeys.get(usize::from(x.seat))).ok_or("a share of nobody's")?;
            if u32::from(x.seat) != member || x.log_seq != seq || !signed_by(key, &flow_share_signing_message(&x.venue_id, x.log_seq, x.seat, &x.d_share), &x.signature) {
                return Err("a share of another member, or of another batch".into());
            }
            // Inside the committed window only a proved share counts. A bad retry cannot
            // displace a good share, and ticket releases in this message are independent.
            if let Some(keys) = c.env.pool.as_ref().and_then(|p| p.flow_checks.as_ref()).filter(|k| k.covers(seq)) {
                if let Some(p) = proof.and_then(|h| hex::decode(h).ok()).and_then(|b| FlowShareProof::from_bytes(&b).ok())
                    && s.of.sum.as_ref().is_some_and(|sum| verify_flow_share(keys, sum, &x, &p))
                {
                    s.proofs.insert(member, p);
                    s.shares.insert(member, x);
                }
            } else {
                s.shares.insert(member, x);
            }
        }
        if let Some(h) = given.filter(|_| !s.of.envelopes.is_empty()) {
            let all = tickets::decode_releases(&unhex("tickets' keys", h)?).ok_or("not tickets' keys")?;
            if all.len() != s.of.envelopes.len() || all.iter().any(|r| r.member != member as usize) {
                return Err("not this member's keys of the tickets".into());
            }
            s.given.insert(member, all);
        }
        self.seal_try(c, wal)
    }

    /// Make the batch, if all that is to be opened can be.
    fn seal_try(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let Some(s) = self.sealing.as_ref().filter(|s| s.seal.is_some()) else { return Ok(vec![]) };
        if !s.required.missing.is_empty() {
            return Ok(vec![]);
        }
        let sum = self.opens_sum(c, s)?;
        if s.of.sum.is_some() && sum.is_none() {
            return Ok(vec![]);
        }
        let envelopes = self.opens_envelopes(c, s);
        if !s.of.envelopes.is_empty() && envelopes.is_none() {
            return Ok(vec![]);
        }
        let with = self.opened_with(sum, envelopes);
        self.seal_end(c, wal, Some(with))
    }

    /// The time is over. Orders whose sum opens are in the batch though an envelope beside them does not, and the other way round. `None`: neither does. Whoever sent what stays shut is told.
    fn seal_part(&mut self, c: &mut Common, wal: &mut Wal, sum: Option<Vec<String>>) -> Result<Option<Effects>, String> {
        let Some(s) = self.sealing.as_ref().filter(|s| s.seal.is_some()) else { return Ok(None) };
        let envelopes = self.opens_envelopes(c, s);
        if sum.is_none() && envelopes.is_none() {
            return Ok(None);
        }
        let s = self.sealing.as_mut().expect("a sealing");
        let orders: BTreeSet<_> = s.of.orders.iter().copied().collect();
        let tickets = std::mem::take(&mut s.required.tickets);
        let (no_sum, no_envelopes) = (sum.is_none(), envelopes.is_none());
        let with = self.opened_with(sum, envelopes);
        let mut out = vec![];
        for w in std::mem::take(&mut self.waiting) {
            let shut = match (intent_of(&w.action), envelope_of(&w.action)) {
                (Some(n), _) if no_sum && orders.contains(&n) => Some(SHUT.to_string()),
                (_, Some(e)) if no_envelopes && tickets.contains(&ticket_of(&e)) => Some(lost_ticket(ticket_of(&e))),
                _ => None,
            };
            match shut {
                Some(why) => {
                    self.unpromise(&w);
                    out.extend(tell(w.req_id, Err(why)));
                }
                None => self.waiting.push(w),
            }
        }
        out.extend(self.seal_end(c, wal, Some(with))?);
        Ok(Some(out))
    }

    fn opened_with(&mut self, sum: Option<Vec<String>>, envelopes: Option<Vec<(String, String)>>) -> (PublicPart, Shows, Option<Win>) {
        let Sealing { mut public, seal, won, .. } = self.sealing.take().expect("a sealing");
        let (opened, tickets_hex) = envelopes.unwrap_or_default().into_iter().unzip();
        public.flow_shares_hex = sum.unwrap_or_default();
        public.opened_ggm_hex = opened;
        (public, Shows { seal, tickets_hex }, won.map(|w| w.0))
    }

    /// The members' shares that open the sum of the orders, if enough are here.
    fn opens_sum(&self, c: &Common, s: &Sealing) -> Result<Option<Vec<String>>, String> {
        let Some(sum) = &s.of.sum else { return Ok(None) };
        let key = c.env.pool.as_ref().and_then(|p| p.flow_key.as_ref()).ok_or("no flow key")?;
        // One member may have signed a share that is none. The others' open the sum without it.
        let shares = opening_shares(s.shares.values(), key.sharing_degree(), |l| reconstruct_excess_demand(key, sum, self.head.seq, l).is_ok());
        Ok(shares.map(|l| l.iter().map(|x| hex::encode(x.to_bytes())).collect()))
    }

    /// What each envelope holds, and what shows that, if all of them open.
    fn opens_envelopes(&self, c: &Common, s: &Sealing) -> Option<Vec<(String, String)>> {
        let t = c.tickets.as_ref().filter(|_| !s.of.envelopes.is_empty() && s.required.missing.is_empty())?;
        let one = |(i, e): (usize, &SingleUseTicketEnvelope)| {
            let columns = self.columns.get(&ticket_of(e)).filter(|k| k.len() == t.width(e.slab_id))?;
            let by = tickets::Opening { columns: columns.values().cloned().collect(), releases: s.given.values().map(|r| r[i].clone()).collect() };
            let holds = t.open(e, &by).ok()?;
            Some((hex::encode(holds.unwrap_or_default()), hex::encode(by.to_bytes())))
        };
        s.of.envelopes.iter().enumerate().map(one).collect()
    }

    /// Propose the draft, with what was opened of it.
    fn seal_end(&mut self, c: &mut Common, wal: &mut Wal, sealed: Option<(PublicPart, Shows, Option<Win>)>) -> Result<Effects, String> {
        let (mut out, was_sealed) = (vec![], sealed.is_some());
        let (sealed, won) = sealed.map_or((None, None), |(p, shows, won)| (Some((p, shows)), won));
        let p = self.close(c, won.as_ref().map(|w| w.slot), sealed, &mut out)?;
        if p.is_none() && was_sealed {
            // The members sealed inputs of this number that no batch can be made of, and they seal no others.
            self.unsealed = Some(self.head.seq);
        }
        match (p, won) {
            (p @ Some(_), Some(win)) => out.extend(self.forge(c, win, p)?),
            (None, Some(win)) => out.extend(self.block_of(c, win)?),
            (Some(p), None) => {
                let waiting = std::mem::take(&mut self.waiting);
                // The batch does not say what pays an order. Whoever starts again pays it by the log.
                for a in waiting.iter().map(|w| &w.action).filter(|a| matches!(a, MempoolAction::FlowCurveOrder { keeper_cap_hex: Some(_), .. })) {
                    let of = intent_of(a).ok_or("not an order")?;
                    if !self.summed.contains(&of) && !self.taken.contains_key(&of) {
                        wal.append(&WalRecord::FlowOrderTaken { order: serde_json::to_vec(a).map_err(why)? }).map_err(|e| e.to_string())?;
                        self.taken.insert(of, a.clone());
                    }
                }
                self.log(c, wal, &p)?;
                out.extend(self.launch(c, p, waiting)?);
            }
            (None, None) => {}
        }
        Ok(out)
    }

    // --- Tickets that are used once ---

    /// Give whoever asks under the key `owner` a ticket. It is answered when the key of it of every member that has one is here, and the word of as many members as open an envelope
    /// that the ticket is that key's ([`Self::answer_tickets`]): without it nobody seals, since whoever gives tickets could give one to two and read the first envelope by the second.
    pub(super) fn give_ticket(&mut self, c: &Common, wal: &mut Wal, req_id: u64, owner: &str) -> Result<Effects, String> {
        let r = (|| {
            let t = c.tickets.as_ref().ok_or("this network takes no envelopes under tickets that are used once")?;
            let owner: [u8; 32] = decode_hex_exact("owner", owner).map_err(|_| "a ticket is given to a key: ask with the key that will sign the envelope, 32 bytes in hex, made for this ticket alone")?;
            if self.ticket_asks.len() >= MOST_WAITING {
                return Err("too many ask for tickets: try again".to_string());
            }
            // It is of the batch that takes what comes now.
            let (seq, epoch) = (self.next_seq(), c.env.shares.epoch_of(self.next_seq()));
            // The log has them as given before anybody gets one.
            if let Some(run) = self.stock.wants(t, epoch)? {
                // Before a quorum has signed the state that has the slab, the members may not know it, and would seal nothing under it.
                if !c.newest().seats.is_made(run.0) {
                    return Err("the members have just registered their keys of the next tickets: try again".into());
                }
                wal.append(&WalRecord::GgmTicketsUsed { runs: vec![run] }).map_err(|e| e.to_string())?;
                self.stock.has(run);
            }
            Ok((self.stock.take(t, epoch, seq)?.ok_or_else(|| "no ticket".to_string())?, owner))
        })();
        Ok(match r {
            Ok((at, owner)) => {
                self.ticket_asks.push((req_id, at, c.now_ms, owner));
                let mut out = self.ask_columns(c, at);
                out.extend(self.ask_lease(c, at, &owner));
                out.extend(self.answer_tickets(c, at));
                out
            }
            Err(e) => vec![reply(req_id, Err(e))],
        })
    }

    /// The tickets that it gives next.
    fn ahead(&self, c: &Common) -> Vec<Ticket> {
        c.tickets.as_ref().map_or(vec![], |t| self.stock.ahead(t, c.env.shares.epoch_of(self.head.seq), AHEAD))
    }

    /// Whether a batch would bring the epoch more tickets: a member's keys of its next slab, a batch more for a slab that a quorum has registered and that is made without the others some
    /// batches later, or, where few are left, the word that the next are to be made. A slab that a member begins because the newest was made without it is no less urgent than one that follows
    /// a slab that is used up: every member of the newest may be needed to open an envelope, and one of them may be away.
    fn restocks(&self, c: &Common) -> bool {
        let (Some(t), epoch) = (&c.tickets, c.env.shares.epoch_of(self.head.seq)) else { return false };
        let is_due = |n| tickets::is_due(n, t.slab.tickets);
        c.slabs_for(&self.head).any(|k| k.epoch == epoch) || self.head.seats.waits(&c.env, epoch)
            || (self.stock.is_low(t, epoch) && self.stock.given(t, epoch).is_some_and(|g| is_due(g.1) && !is_due(self.head.seats.given_of(g.0))))
    }

    /// Whether a key of `at` is here of every member that has one.
    fn has_keys_of(&self, c: &Common, at: Ticket) -> bool {
        c.tickets.as_ref().is_some_and(|t| self.columns.get(&at).is_some_and(|k| k.len() == t.width(at.0)))
    }

    /// Ask the members for their keys of `at` that are not here.
    fn ask_columns(&self, c: &Common, at: Ticket) -> Effects {
        let (have, t) = (self.columns.get(&at), c.tickets.as_ref());
        let seats = t.into_iter().flat_map(|t| t.seats(at.0));
        seats.filter(|m| have.is_none_or(|h| !h.contains_key(m))).map(|m| send(PeerId::Committee(m as u32), WireMsg::FetchTicketColumn { slab: at.0, ticket: at.1 })).collect()
    }

    /// Ask the members that the tickets of the slab are sealed to for their word that `at` is the key `owner`'s, those that have not given it.
    fn ask_lease(&self, c: &Common, at: Ticket, owner: &[u8; 32]) -> Effects {
        let have = self.leases.get(&at).filter(|l| l.owner == *owner);
        let seats = c.tickets.iter().flat_map(|t| t.seats(at.0));
        let lacks = seats.filter(|m| have.is_none_or(|l| !l.signatures.iter().any(|s| s.0 as usize == *m)));
        lacks.map(|m| send(PeerId::Committee(m as u32), WireMsg::LeaseTicket { slab: at.0, ticket: at.1, owner_hex: hex::encode(owner) })).collect()
    }

    /// A member's word that the ticket `at` is the key's that asked for it here.
    fn on_leased(&mut self, c: &Common, from: PeerId, at: Ticket, member: u32, owner: &str, signature: &str) -> Result<Effects, String> {
        let t = c.tickets.as_ref().ok_or("no tickets here")?;
        let (owner, signature): ([u8; 32], [u8; 64]) = (decode_hex_exact("a ticket's owner", owner)?, decode_hex_exact("a member's word of a ticket", signature)?);
        if from != PeerId::Committee(member) {
            return Err("a member's word of a ticket from somebody else".into());
        }
        // One that nobody waits for any more, or of another key than was asked for here.
        if !self.ticket_asks.iter().any(|a| (a.1, a.3) == (at, owner)) {
            return Ok(vec![]);
        }
        if !t.is_gift(at, &owner, member, &signature) {
            return Err("not the member's word that the ticket is the key's that asked for it".into());
        }
        let lease = self.leases.entry(at).or_insert_with(|| TicketLease { owner, signatures: vec![] });
        if let Err(place) = lease.signatures.binary_search_by_key(&member, |s| s.0) {
            lease.signatures.insert(place, (member, signature));
        }
        Ok(self.answer_tickets(c, at))
    }

    /// The same for an envelope that is to be opened. Another producer may have given its ticket, and have what a member that is away cannot send.
    fn ask_opening(&self, c: &Common, at: Ticket) -> Effects {
        let mut out = self.ask_columns(c, at);
        if self.turn.is_some() && !out.is_empty() {
            out.push(to_all(BroadcastTarget::AllProducers, WireMsg::FetchTicketColumn { slab: at.0, ticket: at.1 }));
        }
        out
    }

    /// Whether `a` is an envelope that nothing opens yet, since a member's key of its ticket is not here. It is in no batch before: one that the members seal without that key is lost, and holds up the
    /// others. What asks for the key, or what its sender is told when it does not come.
    fn lacks_keys(&mut self, c: &Common, a: &MempoolAction) -> Option<Result<Effects, String>> {
        let (t, e) = c.tickets.as_ref().zip(envelope_of(a))?;
        let of = ticket_of(&e);
        if !t.names(&e, c.env.shares.epoch_of(self.head.seq)) || self.opened_tickets.contains(&of) || self.has_keys_of(c, of) {
            self.lacks.remove(&of);
            return None;
        }
        let at = self.lacks.entry(of).or_insert((c.now_ms, 0));
        if c.now_ms.saturating_sub(at.0) >= MOST_ASKED_MS {
            self.lacks.remove(&of);
            return Some(Err(format!("a member did not send its key of ticket {}, without which nothing opens it. It is in no batch: send it again", of.1)));
        }
        if at.1 != 0 && c.now_ms.saturating_sub(at.1) < c.retry_ms() {
            return Some(Ok(vec![]));
        }
        at.1 = c.now_ms.max(1);
        Some(Ok(self.ask_opening(c, of)))
    }

    fn on_column(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, at: Ticket, column: &[u8]) -> Result<Effects, String> {
        let (t, mut r) = (c.tickets.as_ref().ok_or("no tickets here")?.clone(), BinReader::new(column));
        let k = tickets::read_column(&mut r).filter(|_| r.is_empty()).ok_or("not a ticket's key")?;
        let asked_for = matches!(from, PeerId::Producer(_)) || self.lacks.contains_key(&at)
            || self.sealing.as_ref().is_some_and(|s| s.required.tickets.contains(&at))
            || self.ahead(c).contains(&at) || self.ticket_asks.iter().any(|a| a.1 == at);
        if !asked_for {
            return Ok(vec![]);
        }
        if !t.is_key(at, &k) {
            return Err("not a member's key of the ticket".into());
        }
        while self.columns.len() >= MOST_COLUMNS && !self.columns.contains_key(&at) {
            if let Some((old, _)) = self.columns.pop_first() && let Some(s) = &mut self.sealing {
                s.required.update(old, false);
            }
        }
        let columns = self.columns.entry(at).or_default();
        columns.insert(k.member, k);
        if let Some(s) = &mut self.sealing {
            s.required.update(at, columns.len() == t.width(at.0));
        }
        let mut out = self.answer_tickets(c, at);
        out.extend(self.seal_try(c, wal)?);
        Ok(out)
    }

    /// Tell whoever asked for `at`, when the key of it of every member that has one is here.
    fn answer_tickets(&mut self, c: &Common, at: Ticket) -> Effects {
        let Some(t) = &c.tickets else { return vec![] };
        let mut out = vec![];
        // Until L1 has the entry of a slab's committee nobody could see whose the slab is, and no batch of that epoch is made.
        let Some(epoch) = t.slab_of(at.0).map(|s| s.epoch).filter(|e| c.leads_to(*e)) else { return vec![] };
        if let Some(all) = self.columns.get(&at).filter(|k| k.len() == t.width(at.0)) {
            if !self.ticket_asks.iter().any(|a| a.1 == at) {
                return out;
            }
            // As many members as open an envelope say that the ticket is its asker's: before that it is told to nobody, since nobody would seal under it.
            let Some(lease) = self.leases.get(&at).filter(|l| t.leased(at, l)).cloned() else { return out };
            self.leases.remove(&at);
            let all: Vec<_> = all.values().cloned().collect();
            let (now, wait): (Vec<_>, Vec<_>) = std::mem::take(&mut self.ticket_asks).into_iter().partition(|a| a.1 == at);
            self.ticket_asks = wait;
            if self.turn.is_some() && !now.is_empty() {
                // Any of the others may be the one that opens what is sealed with it.
                out.extend(all.iter().map(|k| to_all(BroadcastTarget::AllProducers, tickets::column_msg(k))));
            }
            out.extend(now.into_iter().map(|a| reply(a.0, t.told_to(at, &all, c.walk(epoch), &lease))));
        }
        out
    }

    /// Whether to close the draft now: a while after the first request, and when the holders of tickets have used them or had a round's
    /// time to; and one with nothing to do settles an empty batch
    /// when L1 has waited for half of the time after which the vault may be wound out. A batch is the block of a slot, so there is one a slot.
    fn due(&mut self, c: &Common) -> bool {
        let Some(d) = &self.draft else { return false };
        let held = self.unsealed == Some(self.head.seq) && (self.queue.iter().any(|w| needs_seal(&w.action)) || self.window.len() >= crate::inputs::LEAST_ORDERS);
        let some = held || !d.is_empty() || !self.reservations.is_empty() || !self.blind.is_empty() || c.gifts_for(&self.head).next().is_some() || self.restocks(c);
        let quiet = c.l1.as_ref().is_some_and(|l| {
            let half = l.lease_slots.saturating_add(l.wind_slots) / 2;
            l.wind_slots != 0 && self.behind.is_empty() && l.seq == self.head.seq && c.l1_slot >= l.last_settled_slot.saturating_add(half)
        });
        let holders = self.last.as_ref().map_or(0, |l| l.0.next.len());
        let paid = self.purse.as_ref().is_some_and(|p| p.pays(d.items()));
        // The vault takes no batch that leaves an entry behind which is over its window, so a queue that is too long for one batch by then would stop it for good. The purse has half of the window to
        // give, and the other half is for the batches that this takes and for whatever keeps this node away (Lean `Boundary.the_other_half_is_time`).
        let pressed = c.l1.as_ref().is_some_and(|l| l.waited(self.head.ledger.inbox, c.l1_slot).is_some_and(|w| w >= (l.window / 2) as i64));
        let late = self.behind.len() >= MOST_UNSETTLED || !c.numbered(self.head.seq) || self.lacks_heirs(c);
        if late || !(some || quiet) || Self::slot(c).is_none_or(|now| now <= self.head.tip.slot) {
            return false;
        }
        let age = c.now_ms - *self.since.get_or_insert(c.now_ms);
        // While L1 is behind, a batch more only waits there: the more that do, the longer this one takes in what comes.
        let gather = c.gather_ms.saturating_mul(1 + self.behind.len() as u64).min(MOST_GATHERED_MS.max(c.gather_ms));
        if !self.full && age < if holders > self.blind.len() { c.round_ms.max(gather) } else { gather } {
            return false;
        }
        // One that keeps the vault from being wound out is this operator's own.
        quiet || self.purse.as_mut().is_none_or(|p| p.batch(c.now_ms, paid || pressed))
    }

    /// Whether this would be the last batch of its epoch, and members whose keys of the next one are not here may still send them. For a quorum it waits, for nobody could go on; for the others for a
    /// while: who is not among them has no part in the next epoch's first tickets, which are made of the others ([`crate::book::Seats::take_slabs`]).
    fn lacks_heirs(&mut self, c: &Common) -> bool {
        // The last batch of an epoch hands the vault to the keys that the state has before it, so those are in the one before.
        if let Some(s) = c.env.seated.as_ref().filter(|s| s.closes(self.head.seq + 1) || s.closes(self.head.seq)) {
            let next = s.shares.epoch_of(self.head.seq) + 1;
            let told = |i: u32| s.closes(self.head.seq + 1) && c.told_steps.contains_key(&(next, i));
            let (there, all) = (self.head.seats.stands(&c.env, next, told), s.first.members.iter().map(|m| m.1).sum::<u64>());
            let since = *self.steps_ms.get_or_insert(c.now_ms);
            if there < s.first.threshold || s.closes(self.head.seq + 1) && there < all && c.now_ms < since + HEIRS_ROUNDS * c.round_ms {
                return true;
            }
        } else {
            self.steps_ms = None;
        }
        let next = c.com.roster.epoch + 1;
        if c.terms.is_none() || self.head.seq + 1 != c.env.shares.start(next) {
            self.heirs_ms = None;
            return false;
        }
        let since = *self.heirs_ms.get_or_insert(c.now_ms);
        let there = (0..c.roster.len() as u32).filter(|i| self.head.seats.has(next, *i) || c.told.contains_key(&(next, *i))).count();
        // The first tickets of that epoch are theirs too, and whoever is not here by then has no keys of them.
        let slabs = c.tickets.is_none() || (0..c.roster.len() as u32).all(|i| self.head.seats.has_slab_of(next, i) || c.told_slabs.values().any(|k| (k.epoch, k.member) == (next, i)));
        there < c.com.roster.quorum as usize || ((there < c.roster.len() || !slabs) && c.now_ms < since + HEIRS_ROUNDS * c.round_ms)
    }

    /// The ledger's slot, by L1's clock.
    fn slot(c: &Common) -> Option<u64> {
        c.l1.as_ref()?.slot_at(c.l1_slot)
    }

    /// Make the batch of `public` with nothing sealed in it, and see that it can be proved.
    fn rehearse(&self, c: &mut Common, public: &PublicPart) -> Result<Assembled, String> {
        #[cfg(test)]
        if self.spoils.is_some_and(|spoils| spoils(public)) {
            return Err("it is spoiled".into());
        }
        c.know_draw(self.head.seq);
        let a = assemble(&mut c.env, &self.head, public, &[], true)?;
        a.provable(&mut c.env, public)?;
        Ok(a)
    }

    /// The draft as the public part of the next batch, in the slot that `by` won where there are many producers, with its first `items` actions and its first `entries` of L1's queue.
    fn public(&self, c: &Common, by: Option<u64>, items: usize, entries: usize) -> Result<PublicPart, String> {
        let items = self.draft.as_ref().ok_or("no draft")?.items()[..items].to_vec();
        let deposits = c.l1.iter().flat_map(|l| &l.pending_deposits).filter(|x| x.index >= self.head.ledger.inbox).take(entries);
        Ok(PublicPart {
            slot: by.or_else(|| Self::slot(c)).ok_or("the ledger has not begun")?,
            inbox: self.head.ledger.inbox,
            deposits: deposits.map(|x| Ok(hex::encode(x.to_entry()?.to_bytes()))).collect::<Result<_, String>>()?,
            tables: c.env.tables_in(&items),
            items,
            prices: [self.prices.byte, self.prices.bit, self.prices.margin],
            keys: c.told.iter().filter(|(k, _)| !self.head.seats.has(k.0, k.1)).map(|(_, r)| hex::encode(wire::encode_registration(r))).collect(),
            seats: c.gifts_for(&self.head).map(|g| hex::encode(g.to_bytes())).collect(),
            step_keys: c.told_steps.values().filter(|k| self.head.seats.takes_step(&c.env, self.head.seq, k)).map(|k| hex::encode(k.to_bytes())).collect(),
            rotation: self.head.seats.rotation(&c.env, self.head.seq)?,
            slabs: c.slabs_for(&self.head).map(|k| hex::encode(k.to_bytes())).collect(),
            tickets_given: c.tickets.as_ref().and_then(|t| self.stock.given(t, c.env.shares.epoch_of(self.head.seq))).filter(|g| g.1 > self.head.seats.given_of(g.0)),
            ..PublicPart::default()
        })
    }

    /// Make the draft the next batch, in the slot that `by` won where there are many producers. Who waits for it stays in `waiting`. A locked batch is one that everybody goes on from,
    /// so one that could not be proved is not proposed: `None`, and what spoils it is left out of the next draft ([`Self::take_apart`]).
    ///
    /// `sealed`: the public part whose inputs a quorum sealed, with what was opened of them, and what shows both.
    fn close(&mut self, c: &mut Common, by: Option<u64>, sealed: Option<(PublicPart, Shows)>, out: &mut Effects) -> Result<Option<Proposal>, String> {
        let d = self.draft.as_ref().ok_or("no draft")?;
        let (items, entries) = (d.items().len(), d.deposits());
        let (mut public, shows) = match sealed {
            Some((p, s)) => (p, s),
            None => (self.public(c, by, items, entries)?, Shows::default()),
        };
        let mut made = self.rehearse(c, &public);
        // How the orders of the flow curve are paid is of the batch, and everybody checks it there.
        if let Ok(Some(paid)) = made.as_mut().map(|a| a.flow_paid.take()) {
            public.flow_paid_hex = Some(hex::encode(paid));
            made = self.rehearse(c, &public);
        }
        let public = public.to_bytes();
        let digest = match made {
            Ok(a) => {
                let digest = PublicPart::digest(&public);
                self.made = Some((digest, a));
                self.held_back.take_if(|u| u.seq != self.head.seq || u.entry.is_none());
                digest
            }
            Err(e) => {
                self.unprovable += 1;
                out.push(alert("batch_unprovable", format!("batch {} is not proposed: {e}", self.head.seq)));
                self.take_apart(c, by, (items, entries), e, out)?;
                return Ok(None);
            }
        };
        let (round, (prev, pair)) = (self.round(c), self.before(c));
        let named = by.map_or(digest, |slot| made_by(&digest, &self.me(), slot));
        let lane = c.com.lane(self.head.seq, round);
        let (blind, availability) =
            BlindBatch::new(lane, prev, pair, self.blind.values().cloned().collect(), self.reservations.clone(), named).map_err(why)?;
        let p = Proposal { round, blind, availability, public, shows, polka: None, lock: None };
        (self.draft, self.since) = (None, None);
        self.blind.clear();
        self.reservations.clear();
        Ok(Some(p))
    }

    /// The draft cannot be proved, because of `why`. Find the one action with which it cannot, tell whoever sent it, and have the others wait for the next draft; or the one entry of L1's queue,
    /// and take in none from there on for now. When not even a batch with nothing in it can be made, everybody is told.
    fn take_apart(&mut self, c: &mut Common, by: Option<u64>, (items, entries): (usize, usize), why: String, out: &mut Effects) -> Result<(), String> {
        let mut good = |items: usize, entries: usize| self.public(c, by, items, entries).and_then(|p| self.rehearse(c, &p).map(drop));
        let first = self.head.ledger.inbox;
        let (entry, why) = match first_bad(items, why, |n| good(n, entries)) {
            Ok((at, e)) => {
                self.refuse(at, &e, out);
                return Ok(());
            }
            Err(e) if entries == 0 => (None, e),
            Err(e) => match first_bad(entries, e, |n| good(0, n)) {
                Ok((at, e)) => (Some(first + at as u64), e),
                Err(e) => (None, e),
            },
        };
        let since_ms = self.held_back.as_ref().filter(|u| u.entry == entry).map_or(c.now_ms, |u| u.since_ms);
        for (req_id, action) in self.unmade(out) {
            match entry {
                Some(_) => self.queue.push_back(Waits::new((req_id, action))),
                None => out.extend(tell(req_id, Err(format!("no batch can be made now: {why}")))),
            }
        }
        if let Some(n) = entry {
            out.push(alert("queue_entry_unprovable", format!("no batch can take in entry {n} of L1's queue, and none after it is taken in: {why}")));
        }
        self.held_back = Some(HeldBack { seq: self.head.seq, since_ms, entry, why });
        Ok(())
    }

    /// Leave the action that is item `at` out, and have the others wait for the next draft. The house's answer goes with what it answers, which it would answer so again.
    fn refuse(&mut self, at: usize, why: &str, out: &mut Effects) {
        let at = self.waiting.iter().find(|w| w.item == Some(at)).and_then(|w| if let Some(Own::Answer(n)) = w.own { n } else { None }).unwrap_or(at);
        let (bad, rest): (Vec<_>, Vec<_>) = std::mem::take(&mut self.waiting).into_iter().partition(|w| w.item == Some(at));
        self.waiting = rest.into_iter().filter(|w| !matches!(w.own, Some(Own::Answer(_)))).collect();
        for w in bad {
            self.unpromise(&w);
            if let Some(i) = intent_of(&w.action) {
                self.window.retain(|a| intent_of(a) != Some(i));
            }
            out.extend(tell(w.req_id, Err(format!("a batch with it could not be proved: {why}"))));
        }
        let again = self.unmade(out);
        self.queue.extend(again.into_iter().map(Waits::new));
    }

    fn unpromise(&mut self, w: &Waiting) {
        if w.promised {
            self.open = self.open.saturating_sub(u128::from(w.at_risk));
            self.desk.iter_mut().for_each(|d| d.settled(w.at_risk));
        }
    }

    fn log(&self, c: &Common, wal: &mut Wal, p: &Proposal) -> Result<(), String> {
        wal.append(&Self::record(c, p)?).map_err(|e| e.to_string())?;
        Ok(())
    }

    /// Send a proposal that is in the log.
    fn launch(&mut self, c: &Common, p: Proposal, waiting: Vec<Waiting>) -> Result<Effects, String> {
        let first = if p.lock.is_some() { p.locked()? } else { p.msg(&c.com.lane(p.blind.lane.seq, p.round))? };
        // A member that was away needs the lock before, or it cannot check this batch.
        let before = self.last.as_ref().filter(|_| p.lock.is_none()).map(|(b, l)| Self::release_msg(b, l)).transpose()?;
        let mut out: Effects = before.into_iter().chain([first]).map(|m| to_all(BroadcastTarget::AllCommittee, m)).collect();
        for o in p.blind.ticketed() {
            out.extend(self.fetch(c, p.blind.lane.seq, p.blind.lane.round, o.ticket));
        }
        self.flight = Some(Self::flight(c, p, None, waiting));
        Ok(out)
    }

    fn flight(c: &Common, p: Proposal, block: Option<Block>, waiting: Vec<Waiting>) -> Flight {
        let polkas = p.polka.iter().map(|q| (q.ballot.lane.round, q.clone())).collect();
        Flight { root: p.blind.root(), p, round_ms: c.now_ms, sent_ms: c.now_ms, tally: Tally { polkas, ..Tally::default() }, block, releases: BTreeMap::new(), slot_keys: BTreeMap::new(), waiting }
    }

    fn release_msg(b: &BlindBatch, lock: &BlindCert) -> Result<WireMsg, String> {
        Ok(WireMsg::RequestTicketRelease { batch_wire_hex: hex::encode(encode_blind_batch(b)), lock_cert_hex: hex::encode(encode_blind_cert(lock)?), public_hex: None })
    }

    /// Send again what was not answered, and begin another round when this one had its time.
    ///
    /// The next round has the same batch, with the certificate of its prevotes. A batch that no quorum prevoted stays in its round:
    /// this sequencer proposed nothing else there, so the votes it lacks are still to come, and its orders are sealed to this round.
    fn press(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let mut out = self.try_open(c, wal)?;
        let Some(f) = &self.flight else { return Ok(out) };
        if c.now_ms.saturating_sub(f.sent_ms) < c.retry_ms() {
            return Ok(out);
        }
        let over = f.p.lock.is_none() && c.now_ms >= f.round_ms + c.round_ms && f.p.round + 1 < c.manifest.max_rounds;
        // A batch that no quorum prevoted is still to be voted on in the round it has.
        if let (true, Some(polka)) = (over, f.tally.polkas.last_key_value()) {
            let p = Proposal { round: f.p.round + 1, polka: Some(polka.1.clone()), ..f.p.clone() };
            self.log(c, wal, &p)?;
            let f = self.flight.as_mut().expect("a flight");
            (f.p, f.round_ms) = (p, c.now_ms);
        }
        let f = self.flight.as_mut().expect("a flight");
        f.sent_ms = c.now_ms;
        let all = |m| to_all(BroadcastTarget::AllCommittee, m);
        if f.p.lock.is_some() {
            out.push(all(f.p.locked()?));
            let l = f.p.blind.lane;
            for t in f.p.blind.tickets() {
                out.extend(self.fetch(c, l.seq, l.round, t));
            }
            return Ok(out);
        }
        // A member that was away needs the lock before, or it cannot check this batch.
        if let Some((b, l)) = &self.last {
            out.push(all(Self::release_msg(b, l)?));
        }
        out.push(all(f.p.msg(&c.com.lane(f.p.blind.lane.seq, f.p.round))?));
        for p in f.tally.polkas.values() {
            out.push(all(WireMsg::PolkaReached { polka_cert_hex: hex::encode(encode_blind_cert(p)?) }));
        }
        Ok(out)
    }

    // --- Many producers ---

    /// Draw in the slot that has begun, and make a block if it is won: on the tip this node holds, locked or not.
    fn in_turn(&mut self, c: &mut Common) -> Result<Effects, String> {
        let (Some(t), Some(k)) = (&mut self.turn, &c.chain) else { return Ok(vec![]) };
        if t.making.is_some() || self.sealing.is_some() || !c.numbered(k.next_seq()) || c.l1.is_none() || k.first() > self.head.seq {
            return Ok(vec![]);
        }
        if t.leaves.is_some_and(|(seq, until)| seq == k.next_seq() && c.now_ms < until) {
            return Ok(vec![]);
        }
        match k.draw(&mut t.draws, c.l1_slot) {
            Some(win) => self.block_of(c, win),
            None => Ok(vec![]),
        }
    }

    /// Make the block of a slot that was won: at once, or when the seats have opened what it has to open.
    fn block_of(&mut self, c: &mut Common, win: Win) -> Result<Effects, String> {
        // More blocks for this number than rounds: its orders would have the keys of another's.
        let rounds = c.chain.as_ref().is_some_and(|k| k.of_number(self.head.seq) < usize::from(c.manifest.max_rounds));
        let (mut out, mut p) = (vec![], None);
        if self.level(c) && rounds && self.flight.is_none() && self.behind.len() < MOST_UNSETTLED {
            // Nothing is opened in this batch any more, so the private inputs that the draft took before are of the next one.
            if self.unsealed == Some(self.head.seq) && self.waiting.iter().any(|w| needs_seal(&w.action)) {
                let again = self.unmade(&mut out);
                self.queue.extend(again.into_iter().map(Waits::new));
            }
            // [`Self::follow`] has said what is wrong with a draft that cannot be made.
            out.extend(self.take(c).unwrap_or_default());
            if self.has_some(c) && self.unsealed != Some(self.head.seq) {
                let public = self.inputs(c, Some(win.slot));
                let opens = public.as_ref().is_ok_and(|p| p.flow_items.is_empty() && p.open_tickets.is_empty());
                match public.and_then(|p| if opens { Ok(None) } else { self.seal(c, p, Some(win.clone())).map(Some) }) {
                    Ok(None) => {}
                    Ok(Some(o)) => {
                        out.extend(o);
                        return Ok(out);
                    }
                    // The slot is made use of all the same.
                    Err(e) => {
                        out.push(alert("producer", format!("nothing of batch {} can be sealed: {e}", self.head.seq)));
                        self.unsealed = Some(self.head.seq);
                        let again = self.unmade(&mut out);
                        self.queue.extend(again.into_iter().map(Waits::new));
                        out.extend(self.take(c).unwrap_or_default());
                    }
                }
            }
            if self.has_some(c) {
                p = self.close(c, Some(win.slot), None, &mut out)?;
            }
        }
        out.extend(self.forge(c, win, p)?);
        Ok(out)
    }

    /// Whether a block that is made now would have something in it.
    fn has_some(&self, c: &Common) -> bool {
        self.restocks(c) || self.draft.as_ref().is_some_and(|d| !d.is_empty() || d.deposits() > 0) || !self.blind.is_empty()
    }

    /// Begin the block of the slot `win`, with the batch `p` or with nothing in it.
    fn forge(&mut self, c: &mut Common, win: Win, p: Option<Proposal>) -> Result<Effects, String> {
        let (k, me) = (c.chain.as_ref().ok_or("no chain")?, self.me());
        let body = p.map(|p| Body { blind: p.blind, availability: p.availability, public: p.public, shows: p.shows });
        let what = match &body {
            Some(b) => (b.blind.root(), PublicPart::digest(&b.public), b.blind.next_pair()),
            None => {
                let (blind, public) = k.next_empty(&me, win.slot).ok_or("a block that this node does not know the one before of")?;
                (blind.root(), PublicPart::digest(&public), blind.pair)
            }
        };
        let making = match k.make(win, what, &me) {
            Ok(m) => m,
            Err(e) => {
                // Who waits for this batch waits for the next.
                let mut out = vec![alert("producer", e)];
                let again = self.unmade(&mut out);
                self.queue.extend(again.into_iter().map(Waits::new));
                return Ok(out);
            }
        };
        let waiting = if body.is_some() { std::mem::take(&mut self.waiting) } else { vec![] };
        let proves = NodeEffect::ProveSlot(Box::new(making.clone()));
        self.turn.as_mut().ok_or("no turn")?.making = Some(Made { making, body, waiting });
        Ok(vec![proves])
    }

    /// The block of a slot this node won has its proof: keep it and send it.
    pub(super) fn on_slot_proved(&mut self, c: &mut Common, wal: &mut Wal, seq: u64, slot: u64, proof: Result<SlotProof, String>) -> Result<Effects, String> {
        if self.sealing.as_ref().and_then(|s| s.won.as_ref()).is_some_and(|w| w.2.is_none() && (w.1.seq, w.1.slot()) == (seq, slot)) {
            return self.seal_won(c, proof);
        }
        let Some(t) = &mut self.turn else { return Ok(vec![]) };
        let Some(m) = t.making.take_if(|m| (m.making.seq, m.making.slot()) == (seq, slot)) else { return Ok(vec![]) };
        let proof = match proof {
            Ok(p) => p,
            Err(e) => {
                for w in m.waiting {
                    self.unpromise(&w);
                    self.queue.push_back(Waits::new((w.req_id, w.action)));
                }
                return Err(e);
            }
        };
        let k = c.chain.as_mut().ok_or("no chain")?;
        k.signs(slot)?;
        let block = m.making.block(&c.env.instance, &self.key, proof);
        let (root, taken) = (block.header.root(), k.consider(&block, c.l1_slot));
        if !k.has(&root) {
            // The chain went on from another block that was locked meanwhile. What waits for this one goes into the next. An empty one has nobody, and those who wait for the block before it, which may be
            // locked and not open yet, wait on.
            if let Some(b) = m.body {
                self.turn.as_mut().expect("a turn").mine = Some((seq, b.blind.root(), m.waiting));
            }
            let late = c.chain.as_ref().is_some_and(|k| seq < k.floor());
            let mut out = self.follow(c, wal)?;
            out.extend(taken.err().filter(|_| !late).map(|e| alert("producer", format!("its own block is not taken: {e}"))));
            return Ok(out);
        }
        if let Some(b) = m.body {
            self.turn.as_mut().expect("a turn").mine = Some((seq, b.blind.root(), m.waiting));
            c.keep_body(b)?;
            // Its own batch it need not check.
            let k = c.chain.as_mut().expect("a chain");
            k.vouch(&root);
            k.choose(c.l1_slot)?;
        }
        c.weigh();
        let blocks = WireMsg::ChainBlocks { blocks_hex: vec![hex::encode(block.to_bytes())], locks_hex: vec![], begins: false };
        let mut out: Effects = [BroadcastTarget::AllLightClients, BroadcastTarget::AllWatchtowers, BroadcastTarget::AllProvers].map(|t| to_all(t, blocks.clone())).into();
        let k = c.chain.as_ref().expect("a chain");
        // The members vote for what goes on from a quorum's prevotes when those came to a lock.
        let ask = k.tip().root() == root && k.polka().is_none();
        match k.voting().filter(|_| ask) {
            Some(number) => {
                let a = Asked { number, round: slot, block: root, batch: block.batch, tally: Tally::default(), since_ms: c.now_ms, sent_ms: c.now_ms, sent: 0 };
                out.extend(self.ask(c, a)?);
            }
            None => {
                let m = Self::call_msg(c, k.voting().unwrap_or(seq), slot, &root, None)?;
                out.extend([BroadcastTarget::AllProducers, BroadcastTarget::AllCommittee].map(|t| to_all(t, m.clone())));
            }
        }
        out.extend(self.follow(c, wal)?);
        Ok(out)
    }

    fn call_msg(c: &Common, number: u64, round: u64, block: &Root, polka: Option<&BlindCert>) -> Result<WireMsg, String> {
        let b = c.chain.as_ref().and_then(|k| k.whole(block)).ok_or("a block that is not here")?;
        let body = c.bodies.as_ref().and_then(|x| x.get(&b.batch)).map(Body::to_wire);
        Ok(WireMsg::ProposeBlock { number, round, block_hex: hex::encode(b.to_bytes()), body, polka_hex: polka.map(encode_blind_cert).transpose()?.map(hex::encode) })
    }

    /// Ask the members to vote.
    fn ask(&mut self, c: &Common, a: Asked) -> Result<Effects, String> {
        let polka = a.tally.polkas.last_key_value().map(|p| p.1).filter(|p| p.ballot.lane.round < a.round);
        let m = Self::call_msg(c, a.number, a.round, &a.block, polka)?;
        // The producers have to know the block too, and the first time is when it is new.
        let mut out: Effects = [BroadcastTarget::AllCommittee, BroadcastTarget::AllProducers].into_iter().filter(|t| a.sent == 0 || *t == BroadcastTarget::AllCommittee).map(|t| to_all(t, m.clone())).collect();
        for p in a.tally.polkas.values().filter(|p| p.ballot.lane.round >= a.round) {
            out.push(to_all(BroadcastTarget::AllCommittee, WireMsg::PolkaReached { polka_cert_hex: hex::encode(encode_blind_cert(p)?) }));
        }
        if let Some(t) = &mut self.turn {
            t.asked = Some(a);
        }
        Ok(out)
    }

    /// See to it that somebody asks for votes. While its maker does, that is for the last block. When nothing came on for a while it may be gone, and then every other producer asks: for
    /// the block that a quorum prevoted last, in the round of this slot, since somebody may be locked on it; and where there is none for the tip in the round it has, since the
    /// members that vote now may be a quorum with those that did before. So the quorum that comes back after days locks the last block, and all before it.
    fn call(&mut self, c: &Common) -> Result<Effects, String> {
        let (Some(k), Some(t)) = (&c.chain, &mut self.turn) else { return Ok(vec![]) };
        let Some(number) = k.voting().filter(|n| *n < k.next_seq()) else {
            t.asked = None;
            return Ok(vec![]);
        };
        let quiet = c.now_ms >= t.stirred_ms + (4 * c.round_ms << t.again.min(5));
        let (polka, tip) = (k.polka(), k.blocks().last().ok_or("a tip")?);
        let (b, round, first) = match polka {
            Some((p, b)) => (b, p.ballot.lane.round, Some(p)),
            None => (tip, tip.slot(), None),
        };
        let block = b.header.root();
        let now = t.asked.as_ref().filter(|a| (a.number, a.block) == (number, block));
        if let Some(a) = now {
            let wait = (c.retry_ms() << a.sent.min(8)).min((4 * c.round_ms).max(c.retry_ms()));
            if !(quiet && first.is_some()) {
                if c.now_ms < a.sent_ms + wait {
                    return Ok(vec![]);
                }
                let a = t.asked.take().expect("a vote");
                return self.ask(c, Asked { sent_ms: c.now_ms, sent: a.sent + 1, ..a });
            }
        } else if !quiet && (b.producer != self.key.verifying_key().to_bytes() || t.asked.as_ref().is_some_and(|a| a.number == number && c.now_ms < a.since_ms + c.round_ms)) {
            // Its maker sees to it. And a vote that has just begun may still come to an end.
            return Ok(vec![]);
        }
        let Some(slot) = k.slot(c.l1_slot) else { return Ok(vec![]) };
        // Another round for the one that was prevoted, if the last came to nothing.
        let next = match first {
            Some(_) if quiet => slot.max(round + 1),
            _ => round,
        };
        if quiet {
            (t.stirred_ms, t.again) = (c.now_ms, t.again + 1);
        }
        if next > slot + 1 {
            return Ok(vec![]);
        }
        let polkas = first.map(|p| (round, p.clone())).into_iter().collect();
        self.ask(c, Asked { number, round: next, block, batch: b.batch, tally: Tally { polkas, ..Tally::default() }, since_ms: c.now_ms, sent_ms: c.now_ms, sent: 0 })
    }

    /// The chain this node holds may be another than before: open what is locked, take back what is in a block that is left behind, and ask for votes.
    pub(super) fn follow(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        if self.turn.is_none() {
            return Ok(vec![]);
        }
        let mut out = self.advance(c, wal)?;
        let k = c.chain.as_ref().ok_or("no chain")?;
        let (tip, t) = (k.tip().root(), self.turn.as_mut().expect("a turn"));
        if t.tip != tip {
            (t.tip, t.stirred_ms, t.again) = (tip, c.now_ms, 0);
        }
        if t.mine.as_ref().is_some_and(|m| !k.holds(m.0, &m.1)) || !self.level(c) && self.draft.is_some() {
            let waiting = self.unmade(&mut out);
            self.queue.extend(waiting.into_iter().map(Waits::new));
        }
        out.extend(self.take(c)?);
        out.extend(self.call(c)?);
        Ok(out)
    }

    /// Open the locked blocks one after another, as far as this node can.
    fn advance(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let mut out = vec![];
        while self.flight.is_none() && self.behind.len() < MOST_UNSETTLED {
            let (seq, k) = (self.head.seq, c.chain.as_ref().ok_or("no chain")?);
            // The ones between are gone for it, or it began at one that is certified in place of those.
            if k.first() > seq {
                let t = self.turn.as_mut().expect("a turn");
                if c.now_ms >= t.lacks_ms + c.retry_ms() {
                    t.lacks_ms = c.now_ms;
                    out.extend(self.ask_state(c));
                }
                break;
            }
            if seq >= k.locked() {
                break;
            }
            let block = k.block(seq).cloned().ok_or("a locked block")?;
            let body = c.body_at(seq);
            let missing = body.is_none();
            let Some((lock, body)) = k.lock_of(seq).map(|l| l.0).zip(body) else {
                let t = self.turn.as_mut().expect("a turn");
                if c.now_ms >= t.lacks_ms + c.retry_ms() {
                    t.lacks_ms = c.now_ms;
                    if missing {
                        out.push(to_all(BroadcastTarget::AllProducers, WireMsg::FetchBody { batch_root_hex: hex::encode(block.batch) }));
                    }
                    // Whoever was away for so long that the others do not have it any more goes on from a later state.
                    out.extend(self.ask_state(c));
                }
                break;
            };
            let empty = matches!(body, std::borrow::Cow::Owned(_));
            let Body { blind, availability, public, shows } = body.into_owned();
            let waiting = self.answered(c, wal, &mut out, &blind, &public)?;
            let p = Proposal { round: blind.lane.round, blind, availability, public, shows, polka: None, lock: Some(lock) };
            if !empty {
                out.push(to_all(BroadcastTarget::AllCommittee, p.locked()?));
            }
            self.flight = Some(Self::flight(c, p, Some(block), waiting));
            out.extend(self.try_open(c, wal)?);
        }
        Ok(out)
    }

    /// Ask the members for the next batch as it was published, or for a whole state, where this node cannot open that batch and L1 has settled it.
    fn ask_state(&mut self, c: &mut Common) -> Effects {
        let seq = self.head.seq;
        let Some(settled) = c.last_settled().filter(|s| *s >= seq) else { return vec![] };
        if c.is_taking() || self.bare.take_if(|b| *b == seq).is_some() || settled - seq > 2 * c.manifest.whole_every.get() {
            return c.take_whole(seq, None);
        }
        vec![to_all(BroadcastTarget::AllCommittee, WireMsg::SampleDa { seq, include_full_data: true })]
    }

    /// Whether this node cannot open the next batch, though it is locked: it is not on its chain, or its body or its lock is not here.
    fn lost(&self, c: &Common) -> bool {
        self.flight.is_none() && c.chain.as_ref().is_some_and(|k| k.first() > self.head.seq || k.locked() > self.head.seq && (c.body_at(self.head.seq).is_none() || k.lock_of(self.head.seq).is_none()))
    }

    /// Who waits here for something in the batch that is locked next: it is answered by that. The rest goes into a later one.
    fn answered(&mut self, c: &mut Common, wal: &mut Wal, out: &mut Effects, blind: &BlindBatch, public: &[u8]) -> Result<Vec<Waiting>, String> {
        let (seq, root, public) = (blind.lane.seq, blind.root(), PublicPart::from_bytes(public)?);
        // What this batch opened, whoever made it, no other opens.
        let orders = if public.flow_shares_hex.is_empty() { vec![] } else { public.flow_items.iter().filter_map(|i| intent_of(&public.items.get(*i as usize)?.action)).collect() };
        let tickets = public.open_tickets.iter().map(|n| tickets::place(*n)).take(public.opened_ggm_hex.len()).collect();
        self.are_spent(wal, seq, orders, tickets)?;
        if let Some((_, _, w)) = self.turn.as_mut().and_then(|t| t.mine.take_if(|m| (m.0, m.1) == (seq, root))) {
            return Ok(w);
        }
        let items = public.items;
        // What pays an order is in no batch.
        let of = |a: &MempoolAction| {
            let mut a = a.clone();
            if let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut a {
                *keeper_cap_hex = None;
            }
            serde_json::to_vec(&a).unwrap_or_default()
        };
        let taken: BTreeMap<Vec<u8>, usize> = items.iter().enumerate().map(|(i, x)| (of(&x.action), i)).collect();
        let mut waiting = vec![];
        let mut all = self.unmade(out);
        all.extend(std::mem::take(&mut self.queue).into_iter().map(|w| (w.req_id, w.action)));
        for (req_id, mut action) in all {
            let found = taken.get(&of(&action));
            if found.is_some() {
                // The order may wait after this batch, and this node pay it in one of its own.
                c.env.keep_cap(&mut action, self.head.ledger.slot + 1).unwrap_or_default();
            }
            let desk = desks(&action);
            let w = |item| Waiting { req_id, action: action.clone(), item, own: None, at_risk: 0, promised: false, desk };
            match (found, order_of(&action)) {
                (Some(i), _) => waiting.push(w(Some(*i))),
                (None, Some(o)) if blind.orders.contains(&o) => waiting.push(w(None)),
                (None, Some(_)) => out.extend(tell(req_id, Err("the batch of its round is locked without it: seal it for the next".into()))),
                (None, None) => self.queue.push_back(Waits::new((req_id, action))),
            }
        }
        Ok(waiting)
    }

    /// Take back what waits in the draft and in a block of this node that is not locked, for the next. What an order was sealed to is over when another block has its number, but it may still be in that one.
    fn unmade(&mut self, out: &mut Effects) -> Vec<(Option<u64>, MempoolAction)> {
        let mut all = std::mem::take(&mut self.waiting);
        all.extend(self.turn.as_mut().and_then(|t| t.mine.take()).into_iter().flat_map(|m| m.2));
        self.blind.clear();
        (self.draft, self.since, self.sealing) = (None, None, None);
        let mut again = vec![];
        for w in all {
            self.unpromise(&w);
            // Single-use GGM `SealedGgEnvelope`s carry slab-scoped single-use tickets and carry over cleanly across
            // `< 150 ms` micro-batches; legacy lane-bound `SubmitBlindOrder`s excluded from a finalized `seq` stay
            // permanently sealed (`S2`: excluded tickets are never released and never auto-resealed).
            let excluded_legacy = matches!(
                &w.action,
                MempoolAction::SubmitBlindOrder { lane_hex, .. } if lane_of_hex(lane_hex).map_or(true, |l| l.seq < self.head.seq)
            );
            if excluded_legacy {
                out.extend(tell(
                    w.req_id,
                    Err("excluded from finalized unified-log batch: single-use ticket keys are released strictly for finalized log entries and excluded ciphertexts stay closed forever".into()),
                ));
            } else if w.req_id.is_some() || intent_of(&w.action).is_none_or(|i| self.window.iter().all(|a| intent_of(a) != Some(i))) {
                again.push((w.req_id, w.action));
            }
        }
        again
    }

    /// Another producer asks for votes. The node has taken its block in.
    pub(super) fn hear(&mut self, c: &mut Common, from: PeerId, number: u64, polka: Option<&BlindCert>) -> Result<Effects, String> {
        let voting = c.chain.as_ref().and_then(|k| k.voting());
        if voting.is_none_or(|n| number > n) {
            // That one has a lock which this one lacks.
            return Ok(c.ask_chain(None).map(|m| send(from, m)).into_iter().collect());
        }
        polka.map_or(Ok(vec![]), |p| self.hear_polka(c, from, p))
    }

    /// The prevotes of a quorum: somebody may be locked on that block.
    fn hear_polka(&mut self, c: &mut Common, from: PeerId, p: &BlindCert) -> Result<Effects, String> {
        let (Some(t), Some(k)) = (&mut self.turn, &mut c.chain) else { return Ok(vec![]) };
        if k.voting() != Some(p.ballot.lane.seq) || k.polka().is_some_and(|q| q.0.ballot.lane.round >= p.ballot.lane.round) {
            return Ok(vec![]);
        }
        if p.ballot.phase != Phase::Prevote {
            return Err("not prevotes".into());
        }
        c.com.certified(p).map_err(why)?;
        if !k.prefer(p)? {
            return Ok(c.ask_chain(None).map(|m| send(from, m)).into_iter().collect());
        }
        (t.stirred_ms, t.again) = (c.now_ms, 0);
        Ok(vec![])
    }

    /// Go on from `state`, which the committee certified: the batches before are gone for this node. `by`: the batch and the script that made it from the state that this node had.
    pub(super) fn jump(&mut self, c: &mut Common, wal: &mut Wal, state: DeskState, by: Option<&Strip>) -> Result<Effects, String> {
        let mut out = vec![];
        if state.seq <= self.head.seq {
            return Ok(out);
        }
        // What this node made and promised before is settled, or the batches after it would not be there. What it had begun to open is among what it has not seen.
        for (n, mut q) in std::mem::take(&mut self.behind) {
            out.extend(Self::let_go(c, n, &mut q)?);
        }
        let opening = self.flight.take().into_iter().flat_map(|f| f.waiting).map(|w| (w.req_id, w.action));
        let mut waiting: Vec<_> = opening.filter(|w| w.0.is_some()).collect();
        waiting.extend(self.unmade(&mut out));
        self.queue.extend(waiting.into_iter().map(Waits::new));
        let seq = state.seq;
        let why = format!("this node went on from the state before batch {seq}, and has not seen what is in the batches from {} on", self.head.seq);
        let ids = self.queue.iter().chain(self.checking.values()).filter_map(|w| w.req_id);
        ids.for_each(|id| drop(self.unsure.insert(id, why.clone())));
        match by.and_then(|s| Some((s, s.script.clone()?))) {
            Some((s, script)) => {
                if let Some(n) = &mut c.notes {
                    n.put(s.header.seq, &s.records)?;
                }
                let step = WalRecord::LedgerStep { seq: s.header.seq, header_bytes: s.header.to_bytes(), script, beside: beside(&None, None)? };
                wal.append(&step).map_err(|e| e.to_string())?;
                self.recorded = self.recorded.split_off(&seq);
            }
            None => self.cut(c, wal, &state, beside(&None, None)?)?,
        }
        (self.head, self.open) = (state, 0);
        out.extend(self.follow(c, wal)?);
        Ok(out)
    }

    /// Ask the others for what this node lacks of the chain, soon when L1 is further, and now and then in any case.
    fn catch_up(&mut self, c: &Common) -> Effects {
        let Some(t) = &mut self.turn else { return vec![] };
        let lacks = c.chain.as_ref().is_some_and(|k| k.lacks_from() < k.locked());
        let behind = lacks || c.l1.as_ref().zip(c.chain.as_ref()).is_some_and(|(l, k)| l.seq > k.locked());
        if c.now_ms.saturating_sub(t.asked_ms) < if behind { c.retry_ms() } else { 4 * c.round_ms } {
            return vec![];
        }
        t.asked_ms = c.now_ms;
        // A quorum of the members has each lock, or there would be none after it.
        let whom = [BroadcastTarget::AllProducers, BroadcastTarget::AllCommittee].into_iter().take(if lacks { 2 } else { 1 });
        c.ask_chain(None).map(|m| whom.map(|t| to_all(t, m.clone())).collect()).unwrap_or_default()
    }

    /// A vote for the block that this node asks for: with a quorum's precommits it is locked, and all before it.
    fn on_block_vote(&mut self, c: &mut Common, wal: &mut Wal, v: Vote) -> Result<Effects, String> {
        let Some(t) = &mut self.turn else { return Ok(vec![]) };
        let Some(a) = t.asked.as_mut().filter(|a| a.number == v.ballot.lane.seq) else { return Ok(vec![]) };
        let (cert, fault) = a.tally.take(c, v, &a.batch);
        let mut out: Effects = fault.into_iter().collect();
        let (Some(cert), block) = (cert, a.block) else { return Ok(out) };
        (t.stirred_ms, t.again) = (c.now_ms, 0);
        let k = c.chain.as_mut().ok_or("no chain")?;
        let cert_hex = hex::encode(encode_blind_cert(&cert)?);
        if cert.ballot.phase == Phase::Prevote {
            k.prefer(&cert)?;
            let msg = WireMsg::PolkaReached { polka_cert_hex: cert_hex };
            out.extend([BroadcastTarget::AllCommittee, BroadcastTarget::AllProducers].map(|t| to_all(t, msg.clone())));
            return Ok(out);
        }
        let (number, b) = (cert.ballot.lane.seq, k.whole(&block).ok_or("a block that is not here")?);
        k.lock_by(&cert, &c.com, &c.roster)?;
        c.weigh();
        t.asked = None;
        // Only the first of the span has a body.
        let body = c.chain.as_ref().and_then(|k| k.block(number)).and_then(|f| c.bodies.as_ref()?.get(&f.batch)).filter(|_| b.seq == number).map(Body::to_wire);
        let msg = WireMsg::LockedBlock { lock_cert_hex: cert_hex, block_hex: hex::encode(b.to_bytes()), body };
        out.extend([BroadcastTarget::AllProducers, BroadcastTarget::AllCommittee, BroadcastTarget::AllLightClients, BroadcastTarget::AllWatchtowers, BroadcastTarget::AllProvers].map(|t| to_all(t, msg.clone())));
        out.push(NodeEffect::WsBroadcast(WsEvent::BlindBatchLocked { seq: b.seq, round: 0, blind_root_hex: hex::encode(b.batch), tickets: vec![] }));
        out.extend(self.follow(c, wal)?);
        Ok(out)
    }

    // --- The lock ---

    fn on_vote(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, vote: &str) -> Result<Effects, String> {
        let v = decode_vote(&unhex("a vote", vote)?).ok_or("not a vote")?;
        let (b, member) = (v.ballot, v.signed.member);
        if from != PeerId::Committee(member) {
            return Err("a vote of another member".into());
        }
        if self.turn.is_some() {
            return self.on_block_vote(c, wal, v);
        }
        let Some(f) = self.flight.as_mut().filter(|f| f.p.blind.lane.seq == b.lane.seq && f.p.lock.is_none()) else { return Ok(vec![]) };
        let root = f.root;
        let (cert, fault) = f.tally.take(c, v, &root);
        let mut out: Effects = fault.into_iter().collect();
        let Some(cert) = cert else { return Ok(out) };
        if b.phase == Phase::Prevote {
            out.push(to_all(BroadcastTarget::AllCommittee, WireMsg::PolkaReached { polka_cert_hex: hex::encode(encode_blind_cert(&cert)?) }));
            return Ok(out);
        }
        let p = Proposal { lock: Some(cert), ..f.p.clone() };
        let msg = p.locked()?;
        wal.append(&Self::record(c, &p)?).map_err(|e| e.to_string())?;
        f.p = p;
        let locked = WsEvent::BlindBatchLocked {
            seq: b.lane.seq,
            round: f.p.round,
            blind_root_hex: hex::encode(root),
            tickets: f.p.blind.orders.iter().map(|o| o.ticket).collect(),
        };
        out.extend([to_all(BroadcastTarget::AllCommittee, msg), NodeEffect::WsBroadcast(locked)]);
        out.extend(self.try_open(c, wal)?);
        Ok(out)
    }

    /// A member's answer to a lock. Every one is judged, whatever its member's place in the roster: of the batch that is with the committee,
    /// however many answers it still needs, and of a batch that is open already. What a member signed and the lock did not ask of it is shown
    /// to whoever watches (`slots::convicts_release`).
    fn on_release(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, seq: u64, given: slots::Given) -> Result<Effects, String> {
        if from != PeerId::Committee(given.member) {
            return Err("the answer of another member".into());
        }
        let flying = self.flight.as_ref().filter(|f| f.p.blind.lane.seq == seq && f.p.lock.is_some()).map(|f| &f.p.blind);
        let opened = self.last.as_ref().filter(|l| l.0.lane.seq == seq).map(|l| &l.0);
        let (mut older, needed) = (None, flying.is_some());
        let b = match (flying, opened, self.behind.get(&seq)) {
            (Some(b), ..) | (None, Some(b), _) => b,
            (None, None, Some(q)) => older.insert(wire::decode_blind_batch(&unhex("a batch", &q.how.batch_wire_hex)?).ok_or("not a batch")?),
            (None, None, None) => return Ok(vec![]),
        };
        if !given.signed(&c.roster, b) {
            return Err("not the member's signature of what it gives".into());
        }
        let (release, keys) = match given.judge(&c.com, c.slots.as_deref(), b) {
            Ok(of) => of,
            Err(why) => {
                let detail = format!("member {} signed for batch {seq} what its lock does not ask of it ({why}): {}", given.member, hex::encode(given.to_bytes()));
                return Ok(vec![alert("committee_bad_release", detail)]);
            }
        };
        let Some(f) = self.flight.as_mut().filter(|_| needed) else { return Ok(vec![]) };
        f.releases.extend(release.map(|r| (r.member, r)));
        f.slot_keys.extend(keys.into_iter().map(|k| (k.1.member as u32, k.1)));
        self.try_open(c, wal)
    }

    /// Open the locked batch when enough members have released it, and sequence it.
    fn try_open(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let Some(f) = &self.flight else { return Ok(vec![]) };
        let lane = f.p.blind.lane;
        if self.stuck.is_some() || f.p.lock.is_none() || (f.p.blind.ticketed().next().is_some() && f.releases.len() < c.com.threshold) {
            return Ok(vec![]);
        }
        let mut keys = BTreeMap::new();
        for o in f.p.blind.ticketed() {
            let Some(k) = self.all_keys(c, (lane.seq, lane.round, o.ticket)) else { return Ok(vec![]) };
            keys.insert(o.ticket, k);
        }
        let releases: Vec<TicketRelease> = f.releases.values().cloned().collect();
        let Ok(opened) = c.com.open(&f.p.blind, &|t| Ok(keys[&t].clone()), &releases) else { return Ok(vec![]) };
        let (mut part, mut slotted) = (None, vec![]);
        if let Some(s) = c.slots.as_ref().filter(|_| f.p.blind.slotted().next().is_some()) {
            let keys: Vec<Release> = f.slot_keys.values().cloned().collect();
            let Some(p) = s.part(&f.p.blind, &keys)? else { return Ok(vec![]) };
            slotted = s.read(&f.p.blind, &p)?;
            part = Some(hex::encode(slots::encode_part(&p)));
        }
        let blind = slots::unsealed(&f.p.blind, opened, slotted);
        c.keep_course(lane.seq, super::standing::Course::of(&f.root, &blind));
        let (public, digest) = (PublicPart::from_bytes(&f.p.public)?, PublicPart::digest(&f.p.public));
        // With nothing sealed in it, it is what was made when it was proposed.
        let a = match self.made.take().filter(|m| blind.is_empty() && m.0 == digest && m.1.header.seq == lane.seq) {
            Some((_, a)) => a,
            None => {
                c.know_draw(self.head.seq);
                // How its orders are paid its maker has said, or they are not paid: another node's way would be another batch.
                let caps = std::mem::take(&mut c.env.flow_caps);
                let a = assemble(&mut c.env, &self.head, &public, &blind, true);
                c.env.flow_caps = caps;
                let a = a?;
                if let Err(why) = a.provable(&mut c.env, &public) {
                    let mut out = vec![alert("batch_unprovable", format!("batch {} is locked, and nobody can prove it: {why}", lane.seq))];
                    for w in self.flight.iter_mut().flat_map(|f| std::mem::take(&mut f.waiting)) {
                        out.extend(tell(w.req_id, Err(format!("batch {}, which has it, cannot be proved: {why}", lane.seq))));
                    }
                    self.stuck = Some(Stuck { seq: lane.seq, why });
                    return Ok(out);
                }
                a
            }
        };
        self.sequence(c, wal, a, public, Opened { keys, releases, slot_part_hex: part })
    }

    // --- The promise ---

    /// The one promise of this number: the log's, or one that is in the log when this returns.
    fn preconf(&mut self, wal: &mut Wal, p: Preconf, value_at_risk: u64, promised: bool) -> Result<[u8; 64], String> {
        if let Some(r) = self.recorded.get(&p.seq) {
            return if r.preconf == p { Ok(r.signature) } else { Err(format!("another batch was promised at {}", p.seq)) };
        }
        let signature = self.key.sign(&p.to_bytes()).to_bytes();
        let r = WalRecord::SequencerPreconf { instance: p.instance, slot: p.slot, seq: p.seq, digest: p.digest, signature, value_at_risk, promised };
        wal.append(&r).map_err(|e| e.to_string())?;
        self.recorded.insert(p.seq, RecordedPreconf { preconf: p, signature, value_at_risk, promised });
        Ok(signature)
    }

    fn sequence(&mut self, c: &mut Common, wal: &mut Wal, a: Assembled, public: PublicPart, by: Opened) -> Result<Effects, String> {
        let (seq, digest) = (a.header.seq, digest_of(&a.header));
        let f = self.flight.as_ref().ok_or("no flight")?;
        let var = f.waiting.iter().filter(|w| w.promised).map(|w| w.at_risk).sum();
        let promised = f.waiting.iter().any(|w| w.promised);
        let p = Preconf { instance: c.env.instance, slot: a.header.tip.slot, seq, digest };
        let mine = f.block.as_ref().is_none_or(|b| b.producer == self.me());
        // A batch is its maker's to promise.
        let signature = if mine { self.preconf(wal, p, var, promised)? } else { [0; 64] };
        // It is promised. From here nothing fails but by a defect.
        let r = if mine { self.recorded[&seq].clone() } else { RecordedPreconf { preconf: p, signature, value_at_risk: 0, promised: false } };
        let f = self.flight.take().expect("a flight");
        // What waits after this batch, of what waited before and what came in it.
        self.window = resting_orders(
            std::mem::take(&mut self.window).into_iter().chain(public.items.into_iter().map(|i| i.action)),
            a.after.window.iter().map(|r| r.intent), &self.taken, &self.summed,
        );
        // Two that wait make a sum, so this batch had them and nobody sealed it: the next offers them again, whatever the price is.
        if self.window.len() >= crate::inputs::LEAST_ORDERS {
            self.tried = None;
        }
        // Those of the batches that are made again are not in the window yet.
        if self.resume.is_empty() {
            let window: BTreeSet<_> = self.window.iter().filter_map(intent_of).collect();
            self.taken.retain(|n, _| window.contains(n));
        }
        let block = f.block;
        let lock = f.p.lock.expect("a lock");
        let mut out = vec![];
        if r.promised {
            let gossip = WireMsg::PreconfGossip {
                instance_hex: hex::encode(p.instance),
                slot: p.slot,
                seq,
                digest_hex: hex::encode(digest),
                signature_hex: hex::encode(signature),
            };
            out.push(to_all(BroadcastTarget::AllWatchtowers, gossip));
        }
        let mut waiting = vec![];
        for w in f.waiting {
            let refused = w.item.and_then(|i| a.results[i].as_ref().err().cloned());
            if let Some(e) = refused {
                out.extend(tell(w.req_id, Err(e)));
            } else if w.desk {
                waiting.push(w);
            } else {
                let receipt = PreconfReceipt {
                    seq,
                    promised: w.promised,
                    value_at_risk: w.at_risk,
                    desk_load_bps: self.load(),
                    preconf_digest_hex: hex::encode(digest),
                    operator_signature_hex: w.promised.then(|| hex::encode(signature)),
                };
                out.extend(tell(w.req_id, to_value(&receipt).map_err(why)));
                if w.req_id.is_some() {
                    out.push(NodeEffect::WsBroadcast(WsEvent::PreconfIssued(receipt)));
                }
            }
        }
        let (after, whole) = After::of(&a.after, c.manifest.whole_every);
        // The log goes on from this state once the batch is settled.
        if let (Some(b), Some(states)) = (whole, &mut c.states) {
            states.put(a.after.seq, &b)?;
        }
        let how = Sequencing {
            batch_wire_hex: hex::encode(encode_blind_batch(&f.p.blind)),
            lock_cert_hex: hex::encode(encode_blind_cert(&lock)?),
            public_hex: hex::encode(&f.p.public),
            ticket_keys: by.keys
                .iter()
                .map(|(t, l)| Ok((*t, l.iter().map(|k| encode_ticket_key(k).map(hex::encode)).collect::<Result<_, _>>()?)))
                .collect::<Result<_, String>>()?,
            slot_part_hex: by.slot_part_hex,
            seal: f.p.shows.seal,
            tickets_hex: f.p.shows.tickets_hex,
            releases: by.releases.iter().map(|r| encode_ticket_release(r).map(hex::encode)).collect::<Result<_, _>>()?,
            after_hex: hex::encode(after.to_bytes()),
        };
        let mut proofs = vec![];
        for p in &a.proofs {
            let mut w = BinWriter::new();
            wire::write_claim_proof(&mut w, p)?;
            proofs.push(hex::encode(w.finish()));
        }
        let id = |what: &[u8]| {
            let d = digest50_framed(b"solana-squared.prover-job/v1", &[what, &digest]);
            // The high bit is of the jobs a prover gives itself.
            u64::from_le_bytes(d[..8].try_into().expect("8 bytes")) >> 1
        };
        let job = ProverJob::OffchainStepBatch {
            job_id: id(b"batch"),
            seq,
            at_instance_hex: hex::encode(a.place.instance),
            at_epoch: a.place.epoch,
            at_inbox_chain_hex: hex::encode(a.place.inbox_chain),
            at_tip_hex: hex::encode(a.place.tip.to_bytes()),
            at_trail_hex: hex::encode(a.place.trail),
            inbox: a.inbox,
            pre_state_hex: hex::encode(self.head.ledger.commitment()),
            tape_wire_hex: hex::encode(wire::encode_proving_tape(&a.tape)),
            claim_proofs_wire_hex: proofs,
            deposits_wire: a.deposits.iter().map(|d| (hex::encode(d.to_bytes()), d.amount)).collect(),
            exits_wire: a.exits.iter().map(|e| (hex::encode(e.crossing().to_bytes()), e.amount)).collect(),
        };
        let release = Self::release_msg(&f.p.blind, &lock)?;
        let (opening, pre_state) = (self.head.ledger.l1_opening(), self.head.ledger.commitment());
        // On the disk before anybody proves it. A batch that is made again after a restart says the same, and is heard once.
        if let Some(seat_bps) = self.shares_fees.filter(|_| mine) {
            let inside = a.proofs.iter().filter(|p| matches!(p, Proof::Child(_))).count();
            let fees = a.after.ledger.fees.saturating_sub(self.head.ledger.fees);
            let lamports = proving_part(&self.prices, seat_bps, a.data.len(), a.tape.acts, inside, fees);
            out.extend((lamports > 0).then_some(NodeEffect::Proofs(prover_market::Event::Collected { seq, lamports })));
        }
        self.head = a.after.clone();
        // Where there are many producers the chain has it.
        self.last = Some((f.p.blind, lock)).filter(|_| self.turn.is_none());
        self.keys.retain(|k, _| k.0 > seq);
        if c.slots.is_some() {
            let m = WireMsg::OpenedBatch { batch_wire_hex: how.batch_wire_hex.clone(), lock_cert_hex: how.lock_cert_hex.clone(), slot_part_hex: how.slot_part_hex.clone() };
            out.extend(mine.then(|| to_all(BroadcastTarget::AllLightClients, m.clone())));
            keep(&mut self.opened, seq, m);
        }
        if let Some(b) = block {
            // This node has the lock and has made the header, so it says so with its stake.
            out.extend(c.opened(&b, &a.header));
        }
        self.behind.insert(seq, Sequenced {
            a,
            after,
            opening,
            pre_state,
            release,
            how: Arc::new(how),
            var: r.value_at_risk * u64::from(r.promised),
            waiting,
            job,
            until_ms: (!mine).then(|| c.now_ms + standby_ms(c)),
            settled: None,
            refused: None,
            signatures: BTreeMap::new(),
            settles: None,
            words: BTreeMap::new(),
            reached_ms: None,
            cert: None,
            sent_ms: c.now_ms,
            l1_proof: None,
        });
        // L1 may have it already, when this is a batch from before a restart.
        out.extend(self.settled(c, wal)?);
        out.extend(self.take(c)?);
        Ok(out)
    }

    // --- Proofs ---

    /// Where L1 is, past the settlement that is on its way.
    fn at_l1(&self, c: &Common) -> roots::L1 {
        let next = c.l1.as_ref().map_or(0, |l| l.seq);
        let settles = self.roots.as_ref().map_or(0, |r| r.pace.settles);
        match self.sent.filter(|s| s.first == next) {
            Some(s) => roots::L1 { next: s.last + 1, busy_ms: settles.saturating_sub(c.now_ms.saturating_sub(s.since_ms)) },
            None => roots::L1 { next, busy_ms: 0 },
        }
    }

    /// What is to be proved, the first of it first: the committee signs nothing before its proof, so those come before what is for L1.
    fn tasks(&mut self, c: &Common) -> Result<Vec<Task>, String> {
        let (now, at) = (c.now_ms, self.at_l1(c));
        let mine = |q: &Sequenced| q.until_ms.is_none_or(|t| t <= now);
        let mut all: Vec<Task> = self.behind.iter().filter(|(_, q)| q.settled.is_none() && q.cert.is_none() && mine(q)).map(|b| Task::Committee(*b.0)).collect();
        let Some(r) = &mut self.roots else { return Ok(all) };
        for (seq, q) in self.behind.iter().filter(|(_, q)| mine(q)) {
            if !r.has(*seq) {
                r.add(*seq, q.a.header.epoch, q.told()?, q.inside().next().is_some());
            }
        }
        // A stranger counts while it has a job: anybody can ask under any number of keys.
        let strangers = self.lent.values().filter(|l| !l.strangers.is_empty()).count();
        let provers = (self.provers.values().filter(|t| now.saturating_sub(**t) < 2 * lease_ms(c)).count() + strangers) as u64;
        let ahead: u64 = self.lent.iter().filter(|l| l.1.is_lent()).map(|l| l.0).chain(all.iter().filter(|t| !self.lent.contains_key(t))).map(|t| r.pace.of(t)).sum();
        let busy: Vec<Task> = self.lent.iter().filter(|l| l.1.is_lent()).map(|l| *l.0).collect();
        let proved = |seq: u64| self.behind.get(&seq).is_none_or(|q| q.l1_proof.is_some());
        let takes = |ms: u64| {
            let asked = c.l1.as_ref().map_or(0, |l| l.asks(c.l1_slot + ms / LEAST_L1_SLOT_MS));
            self.behind.range(at.next..).find(|(_, q)| q.a.header.inbox >= asked).map_or_else(|| self.behind.last_key_value().map_or(at.next, |b| b.0 + 1), |b| *b.0)
        };
        all.extend(r.plan(now, at, provers, ahead, &busy, proved, takes));
        Ok(all)
    }

    /// The job that `t` is for a prover.
    fn job_of(&self, c: &Common, t: &Task) -> Option<ProverJob> {
        let (L1ExecutionKind::L1ZkProof { room, root, .. }, q) = (&c.manifest.execution, self.behind.get(&t.first())?) else { return Some(self.behind.get(&t.first())?.job.clone()) };
        let ProverJob::OffchainStepBatch { job_id, tape_wire_hex, .. } = &q.job else { return None };
        let seq = t.first();
        // Of a batch no two jobs have one number, and a fold is of its first batch and of how far it goes.
        let id = |n: u64| (job_id ^ n.wrapping_mul(0x9E37_79B9_7F4A_7C15)) >> 1;
        Some(match *t {
            Task::Committee(_) => q.job.clone(),
            Task::Alone(_) => ProverJob::L1TransparentSpan { job_id: job_id ^ 1, first_seq: seq, last_seq: seq, room_name: room.clone(), tape_wire_hex: tape_wire_hex.clone() },
            Task::Child(_) => {
                let inside = q.inside().map(|(at, p)| Some((at as u32, hex::encode(wire::encode_claim_proof(p).ok()?)))).collect::<Option<_>>()?;
                ProverJob::Child { job_id: id(1), seq, room_name: super::SPAN_ROOM.into(), tape_wire_hex: tape_wire_hex.clone(), inside }
            }
            Task::Fold { first, mid, last } => {
                let Halves(of) = self.roots.as_ref()?.halves(t)?;
                let halves = of.map(|(told, child)| (wire::encode_told(told), child.to_bytes()));
                ProverJob::Fold { job_id: id(2 * (last + 1) * (1 << 20) + 2 * mid), first_seq: first, mid_seq: mid, last_seq: last, halves }
            }
            Task::Root { first, last } => {
                let (told, child) = self.roots.as_ref()?.whole(t)?;
                let (told_hex, span_hex) = (hex::encode(wire::encode_told(told)), hex::encode(child.to_bytes()));
                ProverJob::Root { job_id: id(2 * (last + 1) * (1 << 20) + 1), first_seq: first, last_seq: last, root_key: root.clone()?, told_hex, span_hex }
            }
        })
    }

    /// What the prover `id` does next: what it has a lease on, or another of the jobs that are to be done. With `within`, the first and the last batch, one of those between them, and that of just them if there is one.
    fn assign(&mut self, c: &Common, from: PeerId, id: u32, within: Option<(u64, u64)>) -> Result<Effects, String> {
        let now = c.now_ms;
        if !is_stranger(id) {
            self.provers.insert(id, now);
        }
        let tasks = self.tasks(c)?;
        let lease = self.leases(c);
        if !self.lent.is_empty() {
            // Mark through the existing index once, without scanning the task list for each lease.
            for task in &tasks {
                if let Some(l) = self.lent.get_mut(task) {
                    l.wanted = true;
                }
            }
            self.lent.retain(|t, l| {
                if !std::mem::take(&mut l.wanted) {
                    return false;
                }
                l.expire(now, lease(t));
                true
            });
        }
        let t = {
            let (none, wanted) = (Lent::default(), |t: &&Task| within.is_none_or(|(a, b)| a <= t.first() && t.last() <= b));
            let lent = |t: &Task| self.lent.get(t).unwrap_or(&none);
            let may: Vec<Task> = tasks.iter().filter(wanted).copied().collect();
            let had = may.iter().find(|t| lent(t).has(id));
            let next = || {
                let open: Vec<Task> = may.iter().filter(|t| is_stranger(id) || lent(t).free_for(id)).copied().collect();
                let just = open.iter().find(|t| within == Some((t.first(), t.last())));
                if just.is_some() || !is_stranger(id) {
                    return just.or(open.first()).copied();
                }
                // What none of the network's own is at comes first, and with nothing left of that it helps with the rest.
                let left: Vec<Task> = open.iter().filter(|t| lent(t).own.is_none()).copied().collect();
                let of = if left.is_empty() { open } else { left };
                let seed = digest50_framed(b"solana-squared.prover-draw/v1", &[&id.to_le_bytes(), &now.to_le_bytes()]);
                prover_market::draw(of.len(), u64::from_le_bytes(seed[..8].try_into().expect("8 bytes"))).map(|i| of[i])
            };
            had.copied().or_else(next)
        };
        self.wanted = tasks;
        let mut out: Effects = self.roots.as_mut().and_then(|r| r.missed.take()).map(|m| alert("root_not_made", format!("nobody made the one proof of the batches {} to {} in {} s: they settle one by one", m.first, m.last, m.lost_ms / 1_000))).into_iter().collect();
        let Some(t) = t else {
            out.push(send(from, WireMsg::ProverJobAssigned { job: None }));
            return Ok(out);
        };
        self.lent.entry(t).or_default().lend(id, now, now + lease(&t));
        out.push(send(from, WireMsg::ProverJobAssigned { job: self.job_of(c, &t) }));
        Ok(out)
    }

    /// For how long a job is given to a prover that says nothing more ([`roots::Pace::lease`]). Whoever has one that is over may still bring it.
    fn leases(&self, c: &Common) -> impl Fn(&Task) -> u64 + use<> {
        let (least, pace) = (lease_ms(c), self.roots.as_ref().map(|r| r.pace));
        move |t| pace.map_or(least, |p| p.lease(t, least))
    }

    /// The prover `id` is still at what it has a lease on, so the lease goes on.
    fn still_at(&mut self, c: &Common, id: u32) {
        let lease = self.leases(c);
        self.provers.insert(id, c.now_ms);
        for (t, l) in &mut self.lent {
            if let Some(o) = l.own.as_mut().filter(|o| o.to == id) {
                o.until = o.until.max(c.now_ms + lease(t));
            }
        }
    }

    /// The proof of `t` is here and good. What it took one of the network's own counts for the next; a stranger may have kept it for as long as it liked.
    fn proved(&mut self, c: &Common, t: &Task, by: u32) -> NodeEffect {
        let since = self.lent.remove(t).and_then(|l| l.of(by)).filter(|_| !is_stranger(by)).map(|l| l.since);
        if let (Some(r), Some(since)) = (&mut self.roots, since) {
            r.pace.proved(t, c.now_ms.saturating_sub(since));
        }
        NodeEffect::Proofs(prover_market::Event::Proved { by, task: *t })
    }

    /// `by` sent something else than the proof of `t`.
    fn not_proved(&mut self, c: &Common, t: &Task, by: u32, e: &str) -> String {
        self.lent.entry(*t).or_default().passes(by, c.now_ms + lease_ms(c));
        let what = if t.first() == t.last() { format!("batch {}", t.first()) } else { format!("the batches {} to {}", t.first(), t.last()) };
        format!("prover {by}'s proof of {what}{}: {e}", match t {
            Task::Committee(_) => " for the committee",
            Task::Child(_) | Task::Fold { .. } => " that is folded",
            Task::Alone(_) | Task::Root { .. } => " for L1",
        })
    }

    /// Whether L1 would settle the batches `first` to `last`, which did what the tuple says, by the proof `words` under `key`.
    fn takes(&self, c: &Common, [key, book]: &[Vec<u64>; 2], words: &[u64], first: u64, last: u64, [deposits, exits]: [&[Crossing]; 2]) -> Result<(), String> {
        let (Some(from), Some(to)) = (self.behind.get(&first), self.behind.get(&last)) else { return Err("batches that are not here".into()) };
        let shown = self.shown(c, first, last)?;
        let of = Claimed { header: &to.a.header, place: &from.a.place, pre: &from.a.header.prev_state, inbox: from.a.inbox, deposits, exits, shown: shown.as_ref() };
        l1_proof::check(&Takes::of(&c.manifest)?, Words { key, book, proof: words }, &of)
    }

    /// What shows L1 the claims of the batches `first` to `last`.
    fn shown(&self, c: &Common, first: u64, last: u64) -> Result<Option<Shown>, String> {
        let (mut claims, mut proofs) = (vec![], vec![]);
        for q in self.behind.range(first..=last).map(|b| b.1) {
            claims.extend(q.a.tape.claims.iter().cloned());
            proofs.extend(q.a.proofs.iter().cloned());
        }
        c.shown(&claims, &proofs)
    }

    pub(super) fn on_output(&mut self, c: &mut Common, by: u32, o: ProverOutput) -> Result<Effects, String> {
        match o {
            ProverOutput::OffchainStepBatch { seq, settled_wire_hex, .. } => {
                let t = Task::Committee(seq);
                if self.behind.get(&seq).is_none_or(|q| q.settled.is_some()) {
                    return Ok(vec![]);
                }
                let Some(q) = self.behind.get_mut(&seq) else { return Ok(vec![]) };
                // A prover is not trusted: what it sends is checked here as the members check it.
                let s = unhex("a batch", &settled_wire_hex).and_then(|b| decode_settled_step_batch(&b).ok_or_else(|| "not a proved batch".into()));
                let ok = s.and_then(|s| {
                    if s.header != q.a.header {
                        return Err("a proof of another batch".into());
                    }
                    c.env.prepare(s.batch.claims.iter().zip(&s.claims.proofs))?;
                    let public = PublicPart::from_bytes(&unhex("a public part", &q.how.public_hex)?)?;
                    c.env.with_tables(&public, |env| s.verify(&env.world, &env.of, &q.a.place, q.a.inbox, &q.pre_state))?;
                    checked::none_waits()?;
                    c.env.keep_admissions(&s.claims.proofs)
                });
                checked::none_waits()?;
                if let Err(e) = ok {
                    q.refused = Some((q.refused.as_ref().map_or(1, |r| r.0 + 1), e.clone()));
                    return Err(self.not_proved(c, &t, by, &e));
                }
                q.settled = Some(Arc::new(settled_wire_hex));
                let out = vec![self.proved(c, &t, by)];
                after_proofs(out, self.certify(seq, c))
            }
            ProverOutput::L1TransparentSpan { first_seq: first, last_seq: last, key_hex, proof_words, .. } => {
                // A batch may settle by a root of its own, and which of the two a proof is its key says.
                let of_roots = super::root_key().is_ok_and(|k| key_hex == hex::encode(crate::l1::sealed_key_digest(&k[0])));
                let root = self.roots.as_ref().filter(|_| of_roots).and_then(|r| r.wants_root(first, last));
                let t = if let Some(t) = root { t } else if first == last && !of_roots { Task::Alone(first) } else { return Ok(vec![]) };
                if matches!(t, Task::Alone(_)) && self.behind.get(&first).is_none_or(|q| q.l1_proof.is_some()) {
                    return Ok(vec![]);
                }
                let keys = if matches!(t, Task::Root { .. }) { super::root_key()? } else { super::vault_key(&c.manifest)? };
                let ours = hex::encode(crate::l1::sealed_key_digest(&keys[0]));
                let told = self.roots.as_ref().and_then(|r| r.says(&t));
                let good = if key_hex != ours {
                    Err(format!("it is under the key {key_hex}, and the vault's is {ours}"))
                } else if let Some(told) = &told {
                    self.takes(c, &keys, &proof_words, first, last, [&told.deposits, &told.exits])
                } else {
                    let tape = &self.behind[&first].a.tape;
                    self.takes(c, &keys, &proof_words, first, last, [&tape.deposits, &tape.exits])
                };
                checked::none_waits()?;
                if let Err(e) = good {
                    return Err(self.not_proved(c, &t, by, &e));
                }
                let out = vec![self.proved(c, &t, by)];
                match (&t, &mut self.roots) {
                    (Task::Root { .. }, Some(r)) => r.take_root(&t, proof_words),
                    _ => self.behind.get_mut(&first).ok_or("a batch")?.l1_proof = Some(proof_words),
                }
                after_proofs(out, self.push(c))
            }
            ProverOutput::Folded { first_seq: first, mid_seq: mid, last_seq: last, child, .. } => {
                let t = if first == last { Task::Child(first) } else { Task::Fold { first, mid, last } };
                // A proof that came too late is no fault.
                let Some(told) = self.roots.as_ref().and_then(|r| r.says(&t)) else { return Ok(vec![]) };
                let read = super::tree_keys().and_then(|keys| Child::read(&child, &keys, &told).ok_or_else(|| "not a proof that is folded".into()));
                let good = read.and_then(|c| c.holds().map(|()| c));
                checked::none_waits()?;
                match good {
                    Err(e) => Err(self.not_proved(c, &t, by, &e)),
                    Ok(child) => {
                        let out = vec![self.proved(c, &t, by)];
                        if let Some(r) = &mut self.roots {
                            r.take(&t, child);
                        }
                        Ok(out)
                    }
                }
            }
            ProverOutput::PermissionlessSettledOnL1 { .. } => Ok(vec![]),
        }
    }

    // --- The certificate ---

    /// Ask the members that have not signed for their signatures, when the batch is proved and the one before is certified.
    fn certify(&mut self, seq: u64, c: &Common) -> Result<Effects, String> {
        let ready = seq.checked_sub(1).and_then(|s| self.behind.get(&s)).is_none_or(|b| b.cert.is_some());
        let words = c.quorum_at(seq).ok().flatten();
        let lacks_words = |q: &Sequenced| words.as_ref().is_some_and(|w| !q.approved(w));
        let Some(q) = self.behind.get_mut(&seq).filter(|q| ready && (q.cert.is_none() || lacks_words(q))) else { return Ok(vec![]) };
        let Some(settled) = q.settled.as_ref().filter(|_| q.until_ms.is_none_or(|t| t <= c.now_ms)) else { return Ok(vec![]) };
        q.sent_ms = c.now_ms;
        let msg = WireMsg::CertifySettledBatch {
            at_instance_hex: hex::encode(q.a.place.instance),
            at_epoch: q.a.place.epoch,
            at_seq: seq,
            at_inbox_chain_hex: hex::encode(q.a.place.inbox_chain),
            inbox: q.a.inbox,
            pre_state_hex: hex::encode(q.pre_state),
            settled_wire_hex: settled.clone(),
            sequencing: q.how.clone(),
        };
        let words = lacks_words(q);
        let missing = (0..c.roster.len() as u32).filter(|i| q.cert.is_none() && !q.signatures.contains_key(i) || words && !q.words.contains_key(i));
        Ok(missing.map(|i| send(PeerId::Committee(i), msg.clone())).collect())
    }

    /// The settlement of batch `seq` on a custody vault, and the committee's word for it, once enough of its members' places have signed: what a proof of the batch is made with.
    pub(super) fn approval(&self, c: &Common, seq: u64) -> Option<(Settlement, Approval)> {
        let q = self.behind.get(&seq)?;
        let s = q.settles?;
        Some((s, c.quorum_at(seq).ok()??.approval(&q.words, s.nonce)?))
    }

    /// A member's one-time signature of what batch `seq` settles as. It may come after the header is certified, and the settlement waits for it.
    fn on_word(&mut self, c: &Common, member: u32, seq: u64, signature: &str) -> Result<(), String> {
        let (Some(q), Some(quorum)) = (self.behind.get_mut(&seq), c.quorum_at(seq)?) else { return Ok(()) };
        if q.words.contains_key(&member) {
            return Ok(());
        }
        if q.settles.is_none() {
            q.settles = quorum_seat::settlement(&quorum, &c.manifest.vault_shares(), &c.env.inst, &q.a, c.l1.as_ref().ok_or("this node has not seen L1 yet")?)?;
        }
        let Some(s) = q.settles else { return Ok(()) };
        let by = Signature::from_bytes(&unhex("a signature", signature)?).ok_or("not a one-time signature")?;
        let (key, _) = quorum.members.get(member as usize).ok_or("no such member")?;
        if !sig_ok(key, s.nonce, &s.word, &by) {
            return Err(format!("not member {member}'s signature of what batch {seq} settles as here"));
        }
        q.words.insert(member, by);
        Ok(())
    }

    fn on_signature(&mut self, c: &mut Common, from: PeerId, member: u32, seq: u64, signatures: [&str; 2]) -> Result<Effects, String> {
        let Some(q) = self.behind.get_mut(&seq).filter(|q| q.cert.is_none()) else { return Ok(vec![]) };
        let [s, after] = [decode_hex_exact("a signature", signatures[0])?, decode_hex_exact("a signature", signatures[1])?];
        let key = c.roster.get(member as usize).ok_or("no such member")?;
        if from != PeerId::Committee(member) || !signed_by(key, &cert_message(&digest_of(&q.a.header)), &s) || !signed_by(key, &q.after.message(&q.a.header), &after) {
            return Err("not the member's signatures of this header and the state after it".into());
        }
        q.signatures.insert(member, [s, after]);
        self.signed(c, seq)
    }

    /// Publish batch `seq` when a quorum has signed its header. Where the members vote for stake, wallets still count them by the roster, so the signatures of that many are
    /// waited for a while.
    fn signed(&mut self, c: &mut Common, seq: u64) -> Result<Effects, String> {
        let Some(q) = self.behind.get_mut(&seq).filter(|q| q.cert.is_none()) else { return Ok(vec![]) };
        let quorum = c.com.roster.quorum as usize;
        if !c.com.reached(seq, &q.signatures.keys().copied().collect()) {
            return Ok(vec![]);
        }
        let since = *q.reached_ms.get_or_insert(c.now_ms);
        if q.signatures.len() < quorum && c.now_ms < since + 2 * c.round_ms {
            return Ok(vec![]);
        }
        let most = if c.com.weights.is_some() { usize::MAX } else { quorum };
        let [cert, after_cert] = [0, 1].map(|n| Certificate { members: c.roster.clone(), signatures: q.signatures.iter().take(most).map(|(i, s)| (*i, s[n])).collect() });
        // Publish it.
        let operator_sig = self.key.sign(&strip_message(&q.a.header, &q.a.data, &q.a.availability)).to_bytes();
        let strip = Strip {
            header: q.a.header,
            cert: cert.clone(),
            data: q.a.data.clone(),
            availability: q.a.availability.clone(),
            operator_sig,
            after: q.after,
            after_cert,
            records: q.a.after.records.clone(),
            script: Some(q.a.script.to_bytes()),
            shown: c.shown(&q.a.tape.claims, &q.a.proofs)?,
        };
        self.published.put(&strip, true)?;
        let msg = strip.to_msg();
        let mut out: Effects = [BroadcastTarget::AllProducers, BroadcastTarget::AllCommittee, BroadcastTarget::AllLightClients, BroadcastTarget::AllWatchtowers, BroadcastTarget::AllProvers]
            .into_iter()
            .filter(|t| *t != BroadcastTarget::AllProducers || self.turn.is_some())
            .map(|t| to_all(t, msg.clone()))
            .collect();
        out.extend(self.on_cert(c, seq, cert, msg)?);
        Ok(out)
    }

    /// A batch of this node's is certified, by its own gathering or another producer's.
    fn on_cert(&mut self, c: &mut Common, seq: u64, cert: Certificate, msg: WireMsg) -> Result<Effects, String> {
        let Some(q) = self.behind.get_mut(&seq).filter(|q| q.cert.is_none()) else { return Ok(vec![]) };
        if let Some(n) = &mut c.notes {
            n.put(seq, &q.a.after.records)?;
        }
        q.cert = Some(cert.clone());
        c.show(View { header: q.a.header, cert, availability: q.a.availability.clone(), state: q.a.after.clone() });
        let mut out = q.tell_all();
        out.push(NodeEffect::WsBroadcast(WsEvent::BatchCertified {
            seq,
            post_state_hex: hex::encode(q.a.header.post_state),
            zoda_hex: hex::encode(q.a.header.zoda),
        }));
        keep(&mut self.strips, seq, msg);
        out.extend(self.certify(seq + 1, c)?);
        out.extend(self.push(c)?);
        Ok(out)
    }

    /// Batch `seq` as this node published it, also before it last started.
    fn strip(&self, seq: u64) -> Option<WireMsg> {
        self.strips.get(&seq).cloned().or_else(|| Some(self.published.get(seq)?.to_msg()))
    }

    /// Ask again for signatures that did not come, and submit the batch that L1 waits for.
    fn push(&mut self, c: &mut Common) -> Result<Effects, String> {
        let mut out = vec![];
        let late = self.behind.iter().find(|(_, q)| q.cert.is_none()).filter(|(_, q)| q.settled.is_some() && c.now_ms.saturating_sub(q.sent_ms) >= c.retry_ms());
        if let Some((seq, q)) = late.map(|(s, q)| (*s, q.release.clone())) {
            // What a member that was away lacks: the batch before, and this one's lock. It asks for those before by itself.
            let before = seq.checked_sub(1).and_then(|s| self.strip(s));
            let missing: Vec<u32> = (0..c.roster.len() as u32).filter(|i| !self.behind[&seq].signatures.contains_key(i)).collect();
            for i in missing {
                out.extend(before.iter().cloned().chain([q.clone()]).map(|m| send(PeerId::Committee(i), m)));
            }
            out.extend(self.certify(seq, c)?);
        }
        // The settlement that L1 waits for lacks a member's word, though its header is certified.
        let next = c.l1.as_ref().map(|l| l.seq).filter(|s| self.behind.get(s).is_some_and(|q| q.cert.is_some() && c.now_ms.saturating_sub(q.sent_ms) >= 4 * c.round_ms));
        if let Some(seq) = next.filter(|s| c.quorum_at(*s).is_ok_and(|w| w.is_some())) {
            out.extend(self.certify(seq, c)?);
        }
        if let Some(seq) = self.behind.iter().find(|(_, q)| q.cert.is_none()).filter(|(_, q)| q.reached_ms.is_some()).map(|q| *q.0) {
            out.extend(self.signed(c, seq)?);
        }
        out.extend(c.show_l1(self.me(), standby_ms(c))?);
        let Some(l1) = c.l1.as_ref().filter(|l| !l.frozen) else { return Ok(out) };
        // L1 takes the first batch of an epoch when it has the epoch's entry.
        if let Some(s) = c.terms.as_ref().and_then(|t| t.step(l1.roster.to_handoff().ok()?.epoch + 1)).filter(|s| s.closing == l1.trail) {
            if self.handed_ms.is_none_or(|t| c.now_ms.saturating_sub(t) >= 4 * c.round_ms) {
                self.handed_ms = Some(c.now_ms);
                out.push(NodeEffect::SubmitL1(L1Action::HandoffCommittee { next: s.next, cert: s.cert.clone() }));
            }
            return Ok(out);
        }
        self.handed_ms = None;
        // It has what was sent, or it will soon.
        let first = l1.seq;
        let again = self.sent.filter(|s| s.first == first);
        if again.is_some_and(|s| c.now_ms.saturating_sub(s.at_ms) < 4 * c.round_ms) {
            return Ok(out);
        }
        if let (Some(s), Some(r)) = (again.filter(|s| s.last > first && s.refused >= MOST_REFUSED), &mut self.roots) {
            r.give_up(first);
            self.sent = None;
            out.push(NodeEffect::Proofs(prover_market::Event::GivenUp { first, last: s.last }));
            out.push(alert("root_refused", format!("L1 did not take the batches {first} to {} by one proof: they settle one by one", s.last)));
            return Ok(out);
        }
        let Some((action, last, proof)) = self.next_settlement(c, first)? else { return Ok(out) };
        let now = c.now_ms;
        self.sent = Some(again.filter(|s| s.last == last).map_or(Sent { first, last, since_ms: now, at_ms: now, refused: 0 }, |s| Sent { at_ms: now, ..s }));
        if let Some(task) = proof {
            out.push(NodeEffect::Proofs(prover_market::Event::Selected { task }));
        }
        out.push(NodeEffect::SubmitL1(action));
        Ok(out)
    }

    /// The action, last batch and exact prover task chosen for this settlement. `None` while something is still to be made. Anybody may settle a batch: its maker does, and the other
    /// producers when that takes too long.
    fn next_settlement(&self, c: &Common, first: u64) -> Result<Option<(L1Action, u64, Option<Task>)>, String> {
        let Some(q) = self.behind.get(&first).filter(|q| q.until_ms.is_none_or(|t| t <= c.now_ms)) else { return Ok(None) };
        let warrant = |seq: u64| self.behind.get(&seq).and_then(|q| c.warrant(seq, q.cert.as_ref()?));
        if let Some(r) = self.roots.as_ref().and_then(|r| r.ready(first)) {
            // The last batch's certificate is of those before it.
            let (Some(last), Some(cert)) = (self.behind.get(&r.last), warrant(r.last)) else { return Ok(None) };
            let [vk_words, book_words] = super::root_key()?;
            let action = L1Action::SettleTrustlessProof {
                header: last.a.header,
                cert,
                between: self.behind.range(first..r.last).map(|b| digest_of(&b.1.a.header)).collect(),
                vk_words,
                book_words,
                proof_words: r.words.to_vec(),
                deposits: r.told.deposits.clone(),
                exits: r.told.exits.clone(),
                shown: self.shown(c, first, r.last)?,
                keep: true,
            };
            return Ok(Some((action, r.last, Some(Task::Root { first, last: r.last }))));
        }
        // L1 would not take this one by itself, or it has no such proof.
        if self.roots.as_ref().is_some_and(|r| !r.is_alone(first)) {
            return Ok(None);
        }
        let (header, Some(cert)) = (q.a.header, warrant(first)) else { return Ok(None) };
        let action = match &c.manifest.execution {
            L1ExecutionKind::CommitteeFastPath => L1Action::SettleBatch { header, cert },
            L1ExecutionKind::StepLedgerRun => {
                let items = q.a.batch.l1_items(RUN_SHOWN).ok_or("a batch with a claim that L1 has nobody to check")?;
                L1Action::SettleLedgerRun { header, cert, opening: q.opening.clone(), items }
            }
            L1ExecutionKind::L1ZkProof { .. } => {
                let Some(proof_words) = q.l1_proof.clone() else { return Ok(None) };
                let [vk_words, book_words] = super::vault_key(&c.manifest)?;
                let (deposits, exits) = (q.a.tape.deposits.clone(), q.a.tape.exits.clone());
                L1Action::SettleTrustlessProof { header, cert, between: vec![], vk_words, book_words, proof_words, deposits, exits, shown: self.shown(c, first, first)?, keep: true }
            }
        };
        let proof = matches!(action, L1Action::SettleTrustlessProof { .. }).then_some(Task::Alone(first));
        Ok(Some((action, first, proof)))
    }

    // --- L1 ---

    /// L1 did not take the settlement of the batches `first` to `last`.
    pub(super) fn on_refused(&mut self, first: u64, last: u64) {
        if let Some(s) = self.sent.as_mut().filter(|s| (s.first, s.last) == (first, last)) {
            s.refused += 1;
        }
    }

    pub(super) fn on_l1(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let l1 = c.l1.as_ref().ok_or("no observation")?;
        // What L1 says of a stake is of the client's own: a producer promises against no other's.
        let bond = if l1.frozen || l1.convicted || l1.staker != self.me() { Bond { bonded: 0, unbonding: 0 } } else { Bond { bonded: l1.bonded, unbonding: l1.unbonding } };
        self.desk = Desk::restore(self.risk, bond, self.open, 0);
        // A batch from before a restart that L1 still waits for goes on in the account of its work. With none, whatever is there is of a settlement
        // that ended without its last steps. The batch may have been proposed again since the start, before L1 answered.
        let left = self.begun.take().is_some_and(|b| !b.contains(&l1.seq));
        let next = l1.seq;
        let mut out = self.settled(c, wal)?;
        if self.paid_to != Some(next) {
            self.paid_to = Some(next);
            self.lent.retain(|t, _| t.first() >= next);
            self.wanted.retain(|t| t.first() >= next);
            out.push(NodeEffect::Proofs(prover_market::Event::Settled { next }));
        }
        out.extend(left.then_some(NodeEffect::SubmitL1(L1Action::Tidy)));
        after_proofs(out, self.push(c))
    }

    /// The settled batch `seq` is not behind any more. L1 may show it before its certificate comes here ([`Self::on_cert`]): then who waits for it hears of it now, and its notes are kept now.
    fn let_go(c: &mut Common, seq: u64, q: &mut Sequenced) -> Result<Effects, String> {
        if let Some(n) = c.notes.as_mut().filter(|_| q.cert.is_none()) {
            n.put(seq, &q.a.after.records)?;
        }
        Ok(q.tell_all())
    }

    /// Let go of the batches L1 has settled: their promises are kept, and the log need not go behind them.
    fn settled(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let Some((next, trail)) = c.l1.as_ref().map(|l| (l.seq, l.trail)) else { return Ok(vec![]) };
        if let Some(r) = &mut self.roots {
            if let Some(s) = self.sent.take_if(|s| s.first < next).filter(|s| s.last + 1 == next) {
                r.pace.settled(c.now_ms.saturating_sub(s.since_ms));
            }
            r.settled(next);
        }
        let mut out = vec![];
        while let Some((&seq, q)) = self.behind.first_key_value().filter(|b| *b.0 < next) {
            if seq + 1 == next && trail != q.a.header.leaves(&HostKeccak256) {
                return Err(format!("L1 settled another batch at {seq}"));
            }
            let light = c.views.get(&seq);
            // The batch after the settled one names this one, so its lock is kept with the state. Where there are many producers the chain has it.
            let last = if self.turn.is_some() { None } else { Some(q.how.locked()?) };
            let (by, var) = (beside(&last, light)?, q.var);
            wal.append(&WalRecord::SequencerSettled { seq, post_state: q.a.header.post_state, released_var: var }).map_err(|e| e.to_string())?;
            let step = WalRecord::LedgerStep { seq, header_bytes: q.a.header.to_bytes(), script: q.a.script.to_bytes(), beside: by };
            wal.append(&step).map_err(|e| e.to_string())?;
            let WalRecord::LedgerStep { beside: by, .. } = step else { unreachable!() };
            let (_, mut q) = self.behind.pop_first().expect("the first");
            out.extend(Self::let_go(c, seq, &mut q)?);
            let whole = q.after.whole.map(|_| q.a.after);
            self.published.drop_batches((seq + 1).saturating_sub(KEPT as u64));
            self.moved_ms = c.now_ms;
            self.open = self.open.saturating_sub(u128::from(var));
            if let Some(d) = &mut self.desk {
                d.settled(var);
            }
            if let Some(after) = whole {
                self.cut(c, wal, &after, by)?;
            }
        }
        Ok(out)
    }

    /// Begin the log at the settled `state`, with `beside` it, and all that was proposed and promised from there on. This sequencer never goes behind it, so it signs nothing at an earlier number again.
    fn cut(&mut self, c: &mut Common, wal: &mut Wal, state: &DeskState, beside: Vec<u8>) -> Result<(), String> {
        let (from, bytes) = (state.seq, state.to_bytes());
        let states = c.states.as_mut().ok_or("no states")?;
        states.put(from, &bytes)?;
        // Until the log has begun again it goes on from the one before, which stays as long.
        let whole = Parts::of(&bytes).whole();
        let mut kept = vec![WalRecord::LedgerBase { seq: from, whole, beside }];
        // What is of an epoch that no batch after `state` is of nobody asks for again.
        if let Some(first) = c.tickets.as_ref().and_then(|t| t.first_from(c.env.shares.epoch_of(from))) {
            self.stock.forget(first);
            self.opened_tickets.retain(|at| at.0 >= first);
        }
        kept.extend(c.tickets.as_ref().map(|t| self.stock.taken(t)).filter(|r| !r.is_empty()).map(|runs| WalRecord::GgmTicketsUsed { runs }));
        kept.extend((!self.opened_tickets.is_empty()).then(|| Self::opened_record(0, &self.opened_tickets)));
        kept.extend((!self.summed.is_empty()).then(|| WalRecord::FlowOrdersOpened { orders: self.summed.iter().copied().collect() }));
        if !self.reservations.is_empty() {
            kept.push(self.reserves());
        } else if let Some((seq, l)) = &self.logged {
            kept.push(WalRecord::TicketsReserved { seq: *seq, by: l.iter().map(|r| (r.payer, r.signature)).collect() });
        }
        for a in self.taken.values() {
            kept.push(WalRecord::FlowOrderTaken { order: serde_json::to_vec(a).map_err(why)? });
        }
        for (seq, r) in self.recorded.range(from..) {
            kept.push(WalRecord::SequencerPreconf {
                instance: r.preconf.instance,
                slot: r.preconf.slot,
                seq: *seq,
                digest: r.preconf.digest,
                signature: r.signature,
                value_at_risk: r.value_at_risk,
                promised: r.promised,
            });
        }
        // Every proposal since is one of the batches behind, the one in flight, or still to be made again. Where there are many producers they are in the chain.
        if self.turn.is_some() {
            wal.compact(&kept).map_err(|e| e.to_string())?;
            states.pinned = Some(from);
            self.recorded = self.recorded.split_off(&from);
            return Ok(());
        }
        for q in self.behind.range(from..).map(|b| b.1) {
            let ((blind, lock), public) = (q.how.locked()?, unhex("a public part", &q.how.public_hex)?);
            let availability = opening_of(&blind)?;
            let shows = Shows { seal: q.how.seal.clone(), tickets_hex: q.how.tickets_hex.clone() };
            let p = Proposal { round: lock.ballot.lane.round as u8, blind, availability, public, shows, polka: None, lock: Some(lock) };
            kept.push(Self::record(c, &p)?);
        }
        for p in self.flight.iter().map(|f| &f.p).chain(self.resume.values()) {
            kept.push(Self::record(c, p)?);
        }
        wal.compact(&kept).map_err(|e| e.to_string())?;
        if let Some(states) = &mut c.states {
            states.pinned = Some(from);
        }
        self.recorded = self.recorded.split_off(&from);
        Ok(())
    }

    fn record(c: &Common, p: &Proposal) -> Result<WalRecord, String> {
        let lane_bytes = c.com.lane(p.blind.lane.seq, p.round).bytes();
        Ok(WalRecord::SequencerProposal { lane_bytes, blind_root: p.blind.root(), batch_wire: p.to_bytes()? })
    }

    pub(super) fn on_msg(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, msg: WireMsg) -> Result<Effects, String> {
        match msg {
            WireMsg::CastVote { vote_wire_hex } => self.on_vote(c, wal, from, &vote_wire_hex),
            WireMsg::TicketReleaseReply { member, seq, release_wire_hex, slot_key_hex, signature_hex, flow_share_hex, tickets_hex, .. } => {
                let bytes = |what, x: Option<String>| x.map(|x| unhex(what, &x)).transpose();
                let signature = decode_hex_exact("a signature", &signature_hex.ok_or("an answer to a lock without its member's signature")?)?;
                let opens = slots::encode_opens(bytes("a share", flow_share_hex)?.as_deref(), bytes("tickets' keys", tickets_hex)?.as_deref());
                self.on_release(c, wal, from, seq, slots::Given { member, release: bytes("a release", release_wire_hex)?, slot_keys: bytes("keys", slot_key_hex)?, opens, signature })
            }
            WireMsg::TicketKeyReply { member, key_wire_hex } => self.on_key(c, wal, from, member, &key_wire_hex),
            WireMsg::HeaderSignatureReply { member, seq, signature_hex, after_signature_hex, settlement_signature_hex, .. } => {
                let word = settlement_signature_hex.filter(|_| from == PeerId::Committee(member)).map_or(Ok(()), |s| self.on_word(c, member, seq, &s));
                let mut out = self.on_signature(c, from, member, seq, [&signature_hex, &after_signature_hex])?;
                out.extend(word.err().map(|e| alert("settlement_signature", e)));
                Ok(out)
            }
            WireMsg::PollProverJob { prover_id, within } if from == PeerId::Prover(prover_id) => self.assign(c, from, prover_id, within),
            WireMsg::AtProverJob { prover_id } if from == PeerId::Prover(prover_id) => {
                self.still_at(c, prover_id);
                Ok(vec![])
            }
            WireMsg::SubmitProverOutput { output } => match from {
                PeerId::Prover(by) => self.on_output(c, by, output),
                _ => Err("proofs come from provers".into()),
            },
            WireMsg::SampleDa { seq, .. } => Ok(self.strip(seq).map(|m| send(from, m)).into_iter().collect()),
            WireMsg::FetchAdmission { floor_hex, circuit_hex } => c.admission(from, &floor_hex, &circuit_hex),
            WireMsg::PolkaReached { polka_cert_hex } if self.turn.is_some() => {
                let mut out = self.hear_polka(c, from, &wire::decode_blind_cert(&unhex("a certificate", &polka_cert_hex)?).ok_or("not a certificate")?)?;
                out.extend(self.follow(c, wal)?);
                Ok(out)
            }
            WireMsg::GossipAction { action } if matches!(from, PeerId::Producer(_)) && self.turn.is_some() => {
                if self.queue.len() < MOST_WAITING {
                    self.queue.push_back(Waits::new((None, action)));
                }
                self.take(c)
            }
            WireMsg::FetchOpened { seq } => Ok(self.opened.get(&seq).map(|m| send(from, m.clone())).into_iter().collect()),
            WireMsg::InclusionList { list_hex, actions } if self.turn.is_none() => self.hear_list(c, &list_hex, actions),
            WireMsg::CastAnchorVote { seq, vote_wire_hex } => {
                let vote = unhex("a seal", &vote_wire_hex)?;
                let tells = self.tells(c, from, seq, &vote);
                let mut out = self.on_sealed(c, wal, from, seq, &vote)?;
                if let Some((seat, seal, msg)) = tells {
                    // Inputs that are made again for the number are another seal, and its signatures are told as well. One that came to nothing above is told when it comes again.
                    self.sealing.iter_mut().filter(|s| s.of.seal == seal).for_each(|s| drop(s.told.insert(seat)));
                    out.push(msg);
                }
                Ok(out)
            }
            WireMsg::AnchorSealed { seq, named_hex, seal } if matches!(from, PeerId::Producer(_)) => self.leave(c, seq, &named_hex, &seal),
            WireMsg::AnchorSpent { seq, member, orders_hex, tickets } => self.on_spent(c, wal, from, seq, member, &orders_hex, &tickets),
            WireMsg::FetchTicketColumn { slab, ticket } => Ok(self.columns.get(&(slab, ticket)).into_iter().flat_map(|k| k.values()).map(|k| send(from, tickets::column_msg(k))).collect()),
            WireMsg::AnchorOpened { seq, member, flow_share_hex, flow_proof_hex, tickets_hex } => self.on_opened(c, wal, from, seq, member, flow_share_hex.as_deref(), flow_proof_hex.as_deref(), tickets_hex.as_deref()),
            WireMsg::TicketColumn { slab, ticket, column_hex } => self.on_column(c, wal, from, (slab, ticket), &unhex("a ticket's key", &column_hex)?),
            WireMsg::TicketLeased { slab, ticket, member, owner_hex, signature_hex } => self.on_leased(c, from, (slab, ticket), member, &owner_hex, &signature_hex),
            WireMsg::PublishDaStrip { .. } if self.turn.is_some() => {
                let s = Strip::read(&msg)?;
                let seq = s.header.seq;
                // What this node asked for, when it could not open the next batch.
                if seq >= self.head.seq && self.behind.is_empty() && self.lost(c) && c.chain.as_ref().is_some_and(|k| seq < k.locked()) {
                    c.check_strip(&s)?;
                    let mut out = c.begin_taking(&s, None)?;
                    if seq == self.head.seq && !c.is_taking() {
                        if s.script.is_some() {
                            let state = c.made_again(&self.head, &s)?;
                            out.extend(self.jump(c, wal, state, Some(&s))?);
                        } else {
                            self.bare = Some(seq);
                        }
                        // One after another: the next is asked for when this one came.
                        if self.lost(c) {
                            out.extend(self.ask_state(c));
                        }
                    }
                    return Ok(out);
                }
                if self.behind.get(&seq).is_none_or(|q| q.cert.is_some() || q.a.header != s.header) {
                    return Ok(vec![]);
                }
                c.check_strip(&s)?;
                self.on_cert(c, seq, s.cert, msg)
            }
            WireMsg::PublishDaStrip { .. } | WireMsg::DaSampleReply { .. } => Ok(vec![]),
            _ => Err("not a message for the sequencer".into()),
        }
    }
}

#[cfg(test)]
mod apart {
    use super::super::{ROUNDS, checked, judged};
    use super::first_bad;

    #[test]
    fn flow_limit_tracks_attempted_orders_and_ignores_unrelated_seals() {
        let mut limit = super::FlowLimit::FULL;
        for (attempt, expected) in [(8, 4), (4, 2), (2, 2), (0, 2)] {
            limit.missed(attempt);
            assert_eq!(limit.0, expected);
            limit.sealed(0);
            assert_eq!(limit.0, expected);
        }
        limit.sealed(2);
        assert_eq!(limit.0, 4);
        limit.sealed(4);
        assert_eq!(limit.0, 8);
    }

    #[test]
    fn certification_fanout_shares_wire_payloads() {
        use super::{Arc, Sequencing, WireMsg};
        let msg = WireMsg::CertifySettledBatch {
            at_instance_hex: "01".into(), at_epoch: 2, at_seq: 3, at_inbox_chain_hex: "04".into(), inbox: 5,
            pre_state_hex: "06".into(), settled_wire_hex: Arc::new("07".into()),
            sequencing: Arc::new(Sequencing {
                batch_wire_hex: "08".into(), lock_cert_hex: "09".into(), public_hex: "ab".repeat(4096),
                ticket_keys: vec![], releases: vec![], slot_part_hex: None, seal: None, tickets_hex: vec![], after_hex: "0a".into(),
            }),
        };
        let old = r#"{"type":"certify_settled_batch","at_instance_hex":"01","at_epoch":2,"at_seq":3,"at_inbox_chain_hex":"04","inbox":5,"pre_state_hex":"06","settled_wire_hex":"07","sequencing":{"batch_wire_hex":"08","lock_cert_hex":"09","public_hex":"PUBLIC","ticket_keys":[],"releases":[],"slot_part_hex":null,"after_hex":"0a"}}"#.replace("PUBLIC", &"ab".repeat(4096));
        let decoded: WireMsg = serde_json::from_str(&old).unwrap();
        assert_eq!(serde_json::to_string(&decoded).unwrap(), old);
        assert_eq!(serde_json::to_string(&msg).unwrap(), old);
        let WireMsg::CertifySettledBatch { sequencing, settled_wire_hex, .. } = &msg else { unreachable!() };
        let mut copies = vec![msg.clone(); 64];
        for other in &copies {
            let WireMsg::CertifySettledBatch { sequencing: s, settled_wire_hex: x, .. } = other else { unreachable!() };
            assert!(Arc::ptr_eq(sequencing, s) && Arc::ptr_eq(settled_wire_hex, x));
        }
        let WireMsg::CertifySettledBatch { sequencing: s, .. } = &mut copies[0] else { unreachable!() };
        Arc::make_mut(s).slot_part_hex = Some("12".into());
        assert!(sequencing.slot_part_hex.is_none());
        let proposal = WireMsg::ProposeAnchor { seq: 3, inputs_hex: Arc::new("ff".into()), won_hex: None };
        assert_eq!(serde_json::to_string(&proposal).unwrap(), r#"{"type":"propose_anchor","seq":3,"inputs_hex":"ff"}"#);
    }

    #[test]
    fn window_index_preserves_first_match_and_ledger_order() {
        use crate::wire::{MempoolAction, ShieldedRecordWire};
        use super::{BTreeMap, BTreeSet, intent_of};
        let cm = |i: u32| { let mut k = [0; 32]; k[..4].copy_from_slice(&i.to_le_bytes()); k };
        let order = |i, until| MempoolAction::FlowCurveOrder {
            venue_id_hex: String::new(), until, spend_wire_hex: "00".repeat(96) + &hex::encode(cm(i)),
            flow_ciphertext_wire_hex: String::new(), flow_admit_hex: None,
            payout: ShieldedRecordWire { commitment_hex: String::new(), leaf_index: 0, ciphertext_hex: String::new(), body_hex: String::new(), sealed_hex: None },
            change: None, keeper_cap_hex: None, admission_hex: None,
        };
        let pending: Vec<_> = (0..100).map(|i| order(i, 1)).chain((0..1000).map(|i| order(i, 2))).collect();
        let taken = BTreeMap::from([(cm(75), order(75, 3))]);
        let summed: BTreeSet<_> = (0..50).map(cm).collect();
        let ids = (0..=1000).rev().chain([75, 80]).map(cm);
        let legacy: Vec<_> = ids.clone().filter(|id| !summed.contains(id)).filter_map(|id| {
            taken.get(&id).or_else(|| pending.iter().find(|a| intent_of(a) == Some(id))).cloned()
        }).collect();
        assert_eq!(super::resting_orders(pending.into_iter(), ids, &taken, &summed), legacy);
    }

    #[test]
    fn told_filters_original_claim_positions_linearly() {
        for n in [0, 1, 7, 1000] {
            for m in [0, 1, 7, 1000] {
                for stride in [1, 2, 5, 17] {
                    let inside: Vec<_> = (0..m).filter(|i| i % stride == 0).collect();
                    let mut claims: Vec<_> = (0..n).collect();
                    let expected: Vec<_> = (0..n).filter(|i| !inside.contains(i)).collect();
                    super::retain_external(&mut claims, (0..m).map(|i| i % stride == 0));
                    assert_eq!(claims, expected);
                }
            }
        }
    }

    #[test]
    fn unopened_inputs_match_the_original_serialization() {
        for mask in 0..8 {
            let mut p = super::PublicPart { slot: 17, deposits: vec!["ab".repeat(64)], ..Default::default() };
            let expected = p.to_bytes();
            if mask & 1 != 0 { p.flow_shares_hex.push("aa".into()); }
            if mask & 2 != 0 { p.flow_paid_hex = Some("bb".into()); }
            if mask & 4 != 0 { p.opened_ggm_hex.push("cc".into()); }
            assert_eq!(p.inputs(), expected);
        }
    }

    #[test]
    fn opening_waits_for_the_minimum_share_count() {
        struct Counted<'a>(&'a std::cell::Cell<usize>);
        impl Clone for Counted<'_> {
            fn clone(&self) -> Self {
                self.0.set(self.0.get() + 1);
                Counted(self.0)
            }
        }
        let copies = std::cell::Cell::new(0);
        let counted = [(); 7].map(|_| Counted(&copies));
        for n in 0..=7 {
            copies.set(0);
            assert!(super::opening_shares(counted[..n].iter(), 4, |_| false).is_none());
            assert_eq!(copies.get(), if n < 5 { 0 } else { n });
        }
        let shares = [0, 1, 2, 3, 4, 5, 6];
        for n in 0..=7 {
            let mut calls = vec![];
            let answer = super::opening_shares(shares[..n].iter(), 4, |xs| {
                calls.push(xs.to_vec());
                false
            });
            assert!(answer.is_none());
            let mut expected = vec![];
            if n >= 5 {
                expected.push(shares[..n].to_vec());
            }
            if n >= 6 {
                for i in 0..n {
                    let mut except = shares[..n].to_vec();
                    except.remove(i);
                    expected.push(except);
                }
            }
            assert_eq!(calls, expected);
        }
        assert_eq!(super::opening_shares(shares[..5].iter(), 4, |_| true).unwrap(), shares[..5]);
        assert_eq!(super::opening_shares(shares.iter(), 4, |xs| !xs.contains(&3)).unwrap(), [0, 1, 2, 4, 5, 6]);
    }

    #[test]
    fn columns_complete_before_opening_the_batch() {
        for reverse in [false, true] {
            let mut needed = super::RequiredColumns::new((0..8).map(|i| (1, i)), |_| false);
            for i in 0..32 {
                let at = (1, if reverse { 7 - i / 4 } else { i / 4 });
                needed.update(at, i % 4 == 3);
                needed.update(at, i % 4 == 3);
                assert_eq!(needed.missing.is_empty(), i == 31);
            }
            needed.update((2, 7), false);
            assert!(needed.missing.is_empty());
            needed.update((1, 7), false);
            assert_eq!(needed.missing, [(1, 7)].into());
            let cached = super::RequiredColumns::new(needed.tickets.iter().copied(), |at| at.1 < 4);
            assert_eq!(cached.missing.len(), 4);
        }
    }

    /// Something that asks for the check of another proof each time that it is judged still comes to an end, and to the answer that its proof has.
    #[test]
    fn what_asks_for_another_check_each_time_gets_an_answer() {
        for good in [true, false] {
            let r = if good { Ok(()) } else { Err("no good".to_string()) };
            let mut made = 0u32;
            let mut pass = |rounds| {
                judged(rounds, || {
                    made += 1;
                    let (now, later) = (r.clone(), r.clone());
                    checked::once(checked::key("another each time", &[&[u8::from(good)], &made.to_le_bytes()]), || now, || Box::new(|| later))?;
                    checked::none_waits()
                })
            };
            let mut rounds = 0;
            let answer = loop {
                match pass(rounds) {
                    Ok(r) => break r,
                    Err(jobs) => jobs.into_iter().for_each(checked::Job::run),
                }
                rounds += 1;
            };
            assert_eq!((answer, rounds, made), (r, ROUNDS, ROUNDS + 1));
        }
    }

    /// However many there are and whichever spoils the batch, it is that one and no other, and it takes few batches to find.
    #[test]
    fn the_one_that_spoils_a_batch_is_found() {
        for n in 1..40 {
            for bad in 0..n {
                let mut made = 0;
                let good = |k: usize| {
                    made += 1;
                    if k <= bad { Ok(()) } else { Err(format!("claim of {bad}")) }
                };
                assert_eq!(first_bad(n, format!("claim of {bad}"), good), Ok((bad, format!("claim of {bad}"))));
                assert!(made <= 7, "{made} batches for one of {n}");
            }
        }
        // Of two the first, and then the other.
        assert_eq!(first_bad(9, "8".into(), |k| if k <= 3 { Ok(()) } else { Err("3".into()) }).unwrap().0, 3);
        // What is wrong without any of them is none's.
        assert_eq!(first_bad(5, "5".into(), |_| Err("the pool".into())), Err("the pool".into()));
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use super::super::{NodeIn, Role};
    use super::*;

    #[test]
    fn settlement_preparation_failure_keeps_proof_and_frontier_events() {
        use prover_market::Event;
        let failed = || Err("cannot prepare settlement".to_string());
        for event in [Event::Proved { by: 7, task: Task::Alone(0) }, Event::Settled { next: 1 }] {
            let out = after_proofs(vec![NodeEffect::Proofs(event)], failed()).unwrap();
            assert!(matches!(out.as_slice(), [
                NodeEffect::Proofs(kept), NodeEffect::WsBroadcast(WsEvent::WatchtowerAlert { kind, .. })
            ] if *kept == event && kind == "settlement"));
        }
        assert!(after_proofs(vec![], failed()).is_err());
    }

    /// Any number of strangers, whatever they do, leave the network's own provers what they would have without them, and those leave each job to one of them.
    #[test]
    fn strangers_are_in_nobodys_way() {
        use crate::prove::{OUTSIDE, STRANGE};
        let (own, named) = (0, OUTSIDE);
        for strangers in [0, 1, 3, 2 * KNOWN as u32] {
            for spoil in [false, true] {
                let mut l = Lent::default();
                // One person with so many keys: each is given the job and lets the lease run out, or sends what is no proof, over and over.
                for s in 0..strangers {
                    l.lend(STRANGE + s, 0, 100);
                    if spoil {
                        l.passes(STRANGE + s, 100);
                    }
                }
                let honest = STRANGE + strangers;
                assert!(l.strangers.len() <= KNOWN && l.passed.is_empty());
                l.lend(honest, 5, 105);
                l.lend(honest, 50, 505);
                assert!(l.of(honest).is_some_and(|t| t.until == 105), "asking again makes no lease longer");
                assert!(l.free_for(own) && l.free_for(named));
                l.lend(own, 0, 100);
                assert!(l.has(own) && !l.free_for(named), "one of the network's own has it, and no other of those starts beside it");
                // One of the network's own that lets its lease run out is passed over for a while.
                l.expire(100, 100);
                assert!(!l.free_for(own) && l.free_for(named));
                l.expire(200, 100);
                assert!(l.free_for(own) && !l.is_lent());
            }
        }
    }

    use crate::cli::{KeygenOptions, bootstrap_l1, generate_cluster_configs};
    use crate::core::NodeCore;
    use crate::l1::L1Adapter as _;
    use crate::wire::RpcRequest;
    use panzk_zkvm::solana_squared::solana_key;
    use panzk_zkvm::solana_squared::step::Keys;

    /// A stranger that brings each good proof just before its lease is over makes no lease longer, nor what a root that nobody makes is waited for.
    #[test]
    fn a_stranger_sets_no_pace() {
        use crate::prove::{OUTSIDE, STRANGE};
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 2, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.sequencer).unwrap() };
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        let (c, Role::Sequencer(s)) = (&mut node.common, &mut node.of) else { unreachable!() };
        s.roots = Some(Roots::new(64, lease_ms(c)));
        let pace = |s: &Sequencer| s.roots.as_ref().unwrap().pace;
        let (t, was) = (Task::Root { first: 0, last: 1 }, pace(s));
        let keeps = |s: &mut Sequencer, c: &mut Common, by: u32| {
            let lease = s.leases(c)(&t);
            s.lent.entry(t).or_default().lend(by, c.now_ms, c.now_ms + lease);
            c.now_ms += lease - 1;
            s.proved(c, &t, by);
        };
        (0..20).for_each(|_| keeps(s, c, STRANGE));
        assert_eq!(pace(s), was);
        keeps(s, c, OUTSIDE);
        assert_ne!(pace(s), was, "what one of the network's own takes is measured");
    }

    #[test]
    fn the_fee_of_a_ledger_inside_is_for_the_prover_that_takes_its_proof() {
        let prices = Prices { byte: 1, bit: 1_000_000, margin: 1_000 };
        let of = |inside, fees| proving_part(&prices, 5_000, 3_000, 2, inside, fees);
        let (trace, all) = (trace_bits(2, 0), 10_000_000);
        assert_eq!([0, 1, 3].map(|n| of(n, all)), [0, 1, 3].map(|n| trace + n * PROOF_FEE));
        // The data first, and never more than there is.
        assert_eq!([0, 3_000, 3_001, 3_000 + trace + PROOF_FEE + 1].map(|f| of(1, f)), [0, 0, 1, trace + PROOF_FEE]);
    }

    #[test]
    fn retries_share_input_bytes_and_opening_moves_the_draft() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 2, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.sequencer).unwrap() };
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        let Role::Sequencer(s) = &mut node.of else { unreachable!() };
        let p = PublicPart { slot: 1, deposits: vec!["ab".repeat(4096)], ..Default::default() };
        let ptr = p.deposits[0].as_ptr();
        let bytes = p.inputs();
        s.seal(&node.common, p, None).unwrap();
        let sealing = s.sealing.as_mut().unwrap();
        for _ in 0..4 {
            let Some(WireMsg::ProposeAnchor { inputs_hex, .. }) = sealing.asks() else { unreachable!() };
            assert!(Arc::ptr_eq(&inputs_hex, &sealing.inputs_hex));
            assert_eq!(hex::decode(inputs_hex.as_str()).unwrap(), bytes);
        }
        let signers = vec![(0, "11".repeat(32), "22".repeat(64))];
        let signers_ptr = signers.as_ptr();
        sealing.seal = Some(SealWire::Ed25519 { signers });
        sealing.required = RequiredColumns::new([(1, 1)].into_iter(), |_| false);
        assert!(s.seal_try(&mut node.common, &mut node.wal).unwrap().is_empty());
        assert_eq!(s.sealing.as_ref().unwrap().public.deposits[0].as_ptr(), ptr);
        let (p, shows, _) = s.opened_with(None, None);
        assert_eq!(p.deposits[0].as_ptr(), ptr);
        let Some(SealWire::Ed25519 { signers }) = shows.seal else { unreachable!() };
        assert_eq!(signers.as_ptr(), signers_ptr);
        assert!(s.sealing.is_none());
    }

    /// Where the stake is in a program of its own, the watchtowers hear of a member's signature of the inputs when it comes, long before a quorum, and once; and of nothing that is no member's
    /// signature of these inputs.
    #[test]
    fn a_producer_tells_the_watchtowers_what_each_member_sealed() {
        use ed25519_dalek::Signer as _;
        let dir = tempfile::tempdir().unwrap();
        let o = KeygenOptions {
            max_seqs: 2, max_rounds: 1, ticket_bits: 0, execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([0x77; 32]))),
            ..KeygenOptions::new(dir.path().join("net"))
        };
        let made = generate_cluster_configs(&o).unwrap();
        let told = |manifest: &crate::config::NetworkManifest, wal: &str| {
            let cfg = RoleConfig { wal_dir: dir.path().join(wal), ..RoleConfig::load(&made.sequencer).unwrap() };
            let mut node = NodeCore::open(&cfg, manifest).unwrap();
            let Role::Sequencer(s) = &mut node.of else { unreachable!() };
            s.seal(&node.common, PublicPart { slot: 1, deposits: vec!["ab".repeat(64)], ..Default::default() }, None).unwrap();
            let (seq, seal) = (s.head.seq, s.sealing.as_ref().unwrap().of.seal);
            assert_eq!(seal.vault, crate::anchor::batch_domain(&node.common.env.instance));
            let key = load_ed25519_signing_key(made.keys_dir.join("committee-1.ed25519.key")).unwrap();
            let vote = |of: &AnchorSeal| AnchorVote::Ed25519 { seat: 1, voter_pk: key.verifying_key().to_bytes(), sig: key.sign(&of.to_bytes()).to_bytes() };
            let mut cast = |from: u32, v: &AnchorVote| s.on_msg(&mut node.common, &mut node.wal, PeerId::Committee(from), WireMsg::CastAnchorVote { seq, vote_wire_hex: hex::encode(v.to_bytes()) });
            let heard = |out: Effects| -> Vec<WireMsg> {
                out.into_iter().filter_map(|e| if let NodeEffect::Broadcast { target: BroadcastTarget::AllWatchtowers, msg } = e { Some(msg) } else { None }).collect()
            };
            // Of other inputs, and in another member's name.
            assert!(cast(1, &vote(&AnchorSeal { inputs_root: [9; 32], ..seal })).is_err());
            assert!(cast(2, &vote(&seal)).is_err());
            let first = heard(cast(1, &vote(&seal)).unwrap());
            assert!(heard(cast(1, &vote(&seal)).unwrap()).is_empty(), "each signature once");
            (first, WireMsg::anchor_signed(&seal, &[(key.verifying_key().to_bytes(), key.sign(&seal.to_bytes()).to_bytes())]))
        };
        let (first, signed) = told(&made.manifest, "wal");
        assert_eq!(serde_json::to_value(&first).unwrap(), serde_json::to_value([&signed]).unwrap());
        // A vault that holds its stakes itself takes none for a batch's seals, and nobody is told of them.
        let own = crate::config::NetworkManifest { custody: None, ..made.manifest.clone() };
        assert!(told(&own, "own").0.is_empty());
    }

    /// A sequencer that went down after it logged a settlement and before the checkpoint makes that batch again, and lets go of its
    /// promise again. Until then the promise is at risk, or the bond would be promised twice.
    #[test]
    fn a_settlement_without_its_checkpoint_is_not_let_go_twice() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 2, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.sequencer).unwrap() };
        let promise = |seq, promised| WalRecord::SequencerPreconf { instance: [1; 32], slot: seq + 1, seq, digest: [seq as u8; 32], signature: [0; 64], value_at_risk: 700, promised };
        let (mut wal, _) = Wal::open(&cfg.wal_dir).unwrap();
        for r in [promise(0, true), promise(1, true), promise(2, false), WalRecord::SequencerSettled { seq: 0, post_state: [0; 50], released_var: 700 }] {
            wal.append(&r).unwrap();
        }
        drop(wal);
        let node = NodeCore::open(&cfg, &made.manifest).unwrap();
        assert_eq!(node.covered().unwrap().1, 1_400);
    }

    /// A draft with an action and an entry of L1's queue that pass by themselves and spoil the batch: whoever sent the action is told, the entry and what is behind it wait, and everything
    /// else is in the batch that is proposed.
    #[test]
    fn what_spoils_a_batch_is_left_out_and_nothing_else() {
        let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so");
        let so = std::fs::read(std::env::var_os("SOLANA_SQUARED_SBF_SO").unwrap_or_else(|| built.into())).expect("solana_squared_sbf.so");
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let l1 = bootstrap_l1(&made.manifest, &so, &made.keys_dir).unwrap();
        for n in 1..=4u8 {
            l1.deposit(u64::from(n) * 1_000_000, &solana_key(&[n; 32]), None).unwrap();
        }
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.sequencer).unwrap() };
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        let Role::Sequencer(s) = &mut node.of else { panic!("a sequencer") };
        s.spoils = Some(|p| p.deposits.len() > 2 || p.items.iter().any(|i| matches!(i.action, MempoolAction::CreateAccount { number: 7, .. })));
        let seen = l1.observe_vault().unwrap();
        let (first, at) = (seen.inbox, seen.genesis + 10 * seen.slot_len);
        assert!(seen.pending_deposits.len() >= 4);
        node.handle(NodeIn::L1Observed(seen)).unwrap();
        let mut told = vec![];
        let mut hear = |out: Vec<NodeEffect>| {
            let mut proposed = false;
            for e in out {
                match e {
                    NodeEffect::RpcReply { req_id, resp } => told.push((req_id, resp)),
                    NodeEffect::Broadcast { msg: WireMsg::ProposeBlind { .. }, .. } => proposed = true,
                    _ => {}
                }
            }
            proposed
        };
        for (req_id, number) in [(1, 0), (2, 7), (3, 0)] {
            let action = MempoolAction::CreateAccount { vk: Keys::new([req_id as u8; 32]).vk(), commitment: [7, 0, 0, 0], number, signer_pubkey_hex: None };
            hear(node.handle(NodeIn::ClientRpc { req_id, req: RpcRequest::SubmitAction { action } }).unwrap());
        }
        let proposed = (1..20).any(|n| hear(node.handle(NodeIn::Tick { now_ms: n * 60_000, l1_slot: at }).unwrap()));
        assert!(proposed, "{:#?}", node.status());
        let [(2, RpcResponse::Err(why))] = &told[..] else { panic!("who was told what: {told:?}") };
        assert!(why.contains("could not be proved: it is spoiled"), "{why}");
        let status = node.status();
        assert_eq!((&status["unprovable"]["count"], &status["unprovable"]["held_back"]["entry"]), (&json!(2), &json!(first + 2)));
        let Role::Sequencer(s) = &node.of else { panic!("a sequencer") };
        let public = PublicPart::from_bytes(&s.flight.as_ref().unwrap().p.public).unwrap();
        assert_eq!((public.deposits.len(), public.items.len()), (2, 2));
    }

    /// Somebody makes L1's queue five times as long as a batch takes. The draft has as many of its entries as there is room for, and that is found out once, however many messages come while it is open.
    #[test]
    fn a_long_queue_is_measured_once_a_batch() {
        use crate::book::BEGUN;
        let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so");
        let so = std::fs::read(std::env::var_os("SOLANA_SQUARED_SBF_SO").unwrap_or_else(|| built.into())).expect("solana_squared_sbf.so");
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let l1 = bootstrap_l1(&made.manifest, &so, &made.keys_dir).unwrap();
        for n in 1..=40u8 {
            l1.deposit(1_000 + u64::from(n), &solana_key(&[9; 32]), None).unwrap();
        }
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.sequencer).unwrap() };
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        // The room that a vault of proofs has.
        node.common.env.room = Some(super::super::room("open").unwrap());
        let seen = l1.observe_vault().unwrap();
        let at = seen.genesis + 10 * seen.slot_len;
        assert!(seen.pending_deposits.len() >= 40);
        let before = BEGUN.get();
        node.handle(NodeIn::L1Observed(seen)).unwrap();
        for n in 0..50 {
            node.handle(NodeIn::Tick { now_ms: n, l1_slot: at }).unwrap();
        }
        let Role::Sequencer(s) = &node.of else { panic!("a sequencer") };
        let (has, runs) = (s.draft.as_ref().expect("a draft").deposits(), BEGUN.get() - before);
        println!("{has} of 40 entries are in the draft, after {runs} runs");
        assert_eq!(Some(has), s.takes_in.map(|t| t.1));
        assert!((4..40).contains(&has) && runs <= 10, "{runs} runs for {has} entries");
    }
}
