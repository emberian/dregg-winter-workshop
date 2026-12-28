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
//! **Many producers** ([`Turn`], [`super::producers`]). Then each node of this role takes actions and passes them on to the others, and proposes on demand or draws for the next lottery block, on the
//! tip it holds. It does not wait for a lock. Its block has what was sent if the one before is locked and this node has opened it ([`Sequencer::level`]), and otherwise nothing. The maker of the
//! last block asks for the votes, and the others when nothing comes of that ([`Sequencer::call`]). A lock is of all the blocks up to the one voted on, and every producer opens them one after another
//! and has the same state after them ([`Sequencer::follow`]). The maker of each promises it, has it proved, certified and settled. Another producer does that when the maker does not in time: they all have
//! what it takes.
//!
//! **Private orders and envelopes** are opened by the lock of the batch they are in, and by nothing before it ([`Sealed`], [`crate::inputs`]; Lean `LockOpens`). A batch is proposed with them shut. When it is
//! locked, whoever holds the lock asks every member for its share of the orders' sum and its keys of the envelopes' tickets, beside its keys of the blind orders, and opens the batch when enough have
//! answered ([`Sequencer::try_open`]). The next batch stands on the opened one. So a member that is slow delays a batch as it delays every lock, and nothing that was sent is opened and then in no batch.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;

use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::ledger_run::Crossing;
use dsig_solana_wire::samasika::Preconf;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::checked;
use panzk_zkvm::solana_squared::batch::Availability;
use panzk_zkvm::solana_squared::blind_seq::{Ballot, Lane, MOST_SLOT_ORDERS, Phase, Reservation, SealedOrder, Vote, VoteCount};
use panzk_zkvm::solana_squared::economics::{Answer, Desk, Prices, Risk, Usage, quote};
use panzk_zkvm::solana_squared::operator::Bond;
use panzk_zkvm::solana_squared::focil::FocilInclusionList;
use panzk_zkvm::solana_squared::flow_curve::{FlowBatchShare, FlowError, reconstruct_excess_demand};
use panzk_zkvm::solana_squared::flow_zero_leak::{CoordStep, ZeroLeakClearingCert, ZeroLeakCoordinator, ZeroLeakSeatReply, ZeroLeakSeatStock};
use dsig_solana_wire::finality::AnchorSeal;
use panzk_zkvm::solana_squared::samasika::Win;
use panzk_zkvm::solana_squared::slot_encrypt::{Release, SingleUseTicketColumn, SingleUseTicketEnvelope, TicketLease};
use pqtr_sched::{PublishedTicketKey, TicketRelease};
use serde_json::to_value;

use super::observer::LONGEST_PROOF_MS;
use super::producers::{Draws, Making, proposed_by};
use super::shelf::Shelf;
use super::roots::{self, Halves, Roots, Task};

#[path = "flow_evidence.rs"]
mod flow_evidence;
#[path = "flow_recovery.rs"]
mod flow_recovery;
use flow_recovery::Replies;
#[path = "maker_credits.rs"]
mod maker_credits;
#[path = "idle.rs"]
mod idle;
#[path = "settlers.rs"]
mod settlers;
use super::{
    Body, Digest, opening_of,     BlindBatch, BlindCert, Block, BroadcastTarget, Certificate, Common, DeskState, Effects, KEPT, L1Action, NodeEffect, PeerId, ProverJob, ProverOutput, ReplayState,
    RoleConfig, RpcResponse, SlotProof, Strip, Value, View, Wal, WalRecord, WireMsg, WsEvent, alert, cert_message, decode_hex_exact, digest_of, digest50_framed, json, keep,
    judged, lane_of_hex, send, signed_by, strip_message, to_all, unhex, why,
};
use crate::again::{After, Parts, Script};
use crate::markets::MarketAct;
use super::Checks;
use crate::book::{NO_ROOM, PublicItem, envelope_of, again_metered, touches, Assembled, Draft, Entry, PublicPart, account_of, assemble, blind_fee, blind_fee_message, intent_of, spends};
use crate::config::{L1ExecutionKind, load_ed25519_signing_key};
use crate::l1_shown::Shown;
use crate::slots::{self, slot_fees};
use crate::tibe::{self, SignedEcho, SignedOmega, SignedZeta, TibeKeys};
use crate::anchor::{AnchorVote, SealVotes, SealWire, batch_seal};
use crate::inclusion::{Heard, Lists, listed};
use crate::inputs::{Inputs, MOST_ORDERS, Shows};
use crate::l1_proof::{self, Claimed, Takes, Words};
use crate::tickets::{self, Stock, Ticket, ticket_of};
use crate::wal::RecordedPreconf;
use crate::wire::SignedPay;
use crate::below::PROOF_FEE;
use crate::prove::is_stranger;
use crate::prover_market;
use crate::quorum_seat::{self, Quorum, Settlement};
use panzk_zkvm::solana_squared::step::approval::Approval;
use panzk_zkvm::solana_squared::step::{Signature, sig_ok};
use crate::purse::Purse;
use crate::wire::{
    self, BinReader, BinWriter, MempoolAction, PreconfReceipt, Sequencing, decode_settled_step_batch, decode_ticket_key,
    encode_blind_batch, encode_blind_cert, encode_ticket_key, encode_ticket_release,
};
use panzk_zkvm::solana_squared::evidence::Proof;
use panzk_zkvm::solana_squared::step::fold::{Child, Told};
use panzk_zkvm::solana_squared::step::{Root, narrow};
use panzk_zkvm::solana_squared::Account;

/// Keep proof traffic below half a public part. Always allow a private crowd
/// (`LEAST_PRIVATE_ORDERS`) to try the draft's hard byte bound. After a
/// block of this node with orders lost its number to another (the members read
/// every proof before they vote), halve the number that it had. Recover only
/// when one with orders is locked.
#[derive(Clone, Copy)]
struct FlowLimit(usize);

impl FlowLimit {
    const FULL: Self = Self(MOST_WAITING);
    const BYTES: usize = crate::book::MOST_ITEMS / 2;

    fn missed(&mut self, n: usize) {
        if n >= crate::inputs::LEAST_ORDERS {
            self.0 = self.0.min((n / 2).max(crate::inputs::LEAST_PRIVATE_ORDERS));
        }
    }

    fn locked(&mut self, n: usize) {
        if n >= crate::inputs::LEAST_ORDERS {
            self.0 = (self.0 * 2).min(Self::FULL.0);
        }
    }

    fn fits(self, draft: &Draft, action: &MempoolAction) -> bool {
        fn bulk(a: &MempoolAction) -> Option<usize> {
            let MempoolAction::FlowCurveOrder { spend_wire_hex, flow_ciphertext_wire_hex, flow_admit_hex, .. } = a else { return None };
            Some(spend_wire_hex.len() + flow_ciphertext_wire_hex.len() + flow_admit_hex.as_ref().map_or(0, String::len))
        }
        let Some(next) = bulk(action) else { return true };
        let (n, bytes) = draft.items().iter().filter_map(|i| bulk(&i.action)).fold((0, next), |(n, sum), size| (n + 1, sum + size));
        n < crate::inputs::LEAST_PRIVATE_ORDERS || n < self.0 && bytes <= Self::BYTES
    }
}

/// Actions whose proofs are being checked, at most. The others wait in the queue.
const MOST_CHECKING: usize = 64;
/// Batches sequenced and not settled, at most.
const MOST_UNSETTLED: usize = 2 * KEPT;
/// The last certified batches that are in memory as the messages they were published in.
const STRIPS: usize = 2;
/// Milliseconds that a slot of L1 takes, at the least: what waits there is not thought younger than it is.
const LEAST_L1_SLOT_MS: u64 = 200;
/// The longest that batches waiting for L1 keep the next one open.
const MOST_GATHERED_MS: u64 = 30_000;
/// Requests that wait for the next draft, at most.
const MOST_WAITING: usize = 4_096;
/// What the answer to a request begins with that this node cannot say came to nothing.
pub const MAY_HAVE_RUN: &str = "it may have run";
/// What the owner of an order is told that was in the sum of a locked batch, when it is offered again.
const SHUT: &str = "this order was in a sum that was opened, and no order is in two, nor is its note: if that is not spent, take it back (POST /renew) and offer the note that comes of it";

/// How long somebody waits for the members' keys of a ticket, which they send at once when they are up.
const MOST_ASKED_MS: u64 = 60_000;
/// Rounds that the last batch of an epoch waits for the members of whom a quorum need not wait.
const HEIRS_ROUNDS: u64 = 20;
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
            | MempoolAction::BridgeMint { .. }
            | MempoolAction::ShieldedTokensOut { .. }
            | MempoolAction::ShieldedRenew { .. } | MempoolAction::PayWordOpen { .. } | MempoolAction::PayWordSettle { .. }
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
    /// Of what the faucet or the house pays: the signature it is in the draft with.
    signed: Option<SignedPay>,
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

/// What a certified header still needs at the front of the vault.
/// Stake certificates name the state *after* batch seq. A custody
/// receipt needs no separate stake statement. Queue indices are counts.
fn certified_wait(
    (first, last): (u64, u64),
    stake: Option<(bool, Option<u64>)>,
    inbox: u64,
    required: u64,
    jobs: impl Iterator<Item = Task>,
) -> String {
    if let Some((present, recorded)) = stake {
        if !present {
            return format!("waiting for the stake certificate after batch {last}");
        }
        if recorded.is_none_or(|n| n <= last) {
            return format!("waiting to see the stake certificate after batch {last} on Solana");
        }
    }
    if required > inbox {
        return format!("the batch covers {inbox} queue entries and Solana requires {required}");
    }
    for task in jobs {
        if !matches!(task, Task::Committee(_)) && (task.first()..=task.last()).contains(&first) {
            let kind = if matches!(task, Task::Alone(_)) { "settlement" } else { task.name() };
            return if task.first() == task.last() {
                format!("a prover holds the {kind} job for batch {first}")
            } else {
                format!("a prover holds the {kind} job for batches {} through {}", task.first(), task.last())
            };
        }
    }
    "L1 has not settled it".into()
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
    /// Its public part, as the batch names it, with what it has sealed shut. A log that was written anew after the batch was opened has it with what the lock opened ([`PublicPart::locked`] is the
    /// same of both). Whoever opens it once more may do so with other members' shares: the state after it is the same ([`crate::again::Script::follows`]).
    pub public: wire::PayloadBytes,
    /// The members' keys of the tickets of its envelopes, and once it is opened what shows who gave and what opens each.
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
        for part in [encode_blind_batch(&self.blind).as_slice(), wire::encode_availability(&self.availability).as_slice()] {
            // What is in the log has to read when the sequencer starts again.
            if part.len() > Self::MOST {
                return Err(format!("a proposal with a part of {} bytes", part.len()));
            }
            w.bytes(part);
        }
        if self.public.len() > Self::MOST {
            return Err(format!("a proposal with a part of {} bytes", self.public.len()));
        }
        wire::packed::write(&mut w.0, &self.public);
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
            public: wire::packed::read(&mut r, MOST)?.into(),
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
            public_hex: Some(self.public.clone()),
        })
    }

    /// What asks the members for their keys, and for what opens the batch's orders and envelopes where it has any that are not open. `lock` is of this batch.
    fn locked(&self, shut: bool) -> Result<WireMsg, String> {
        Sequencer::release_msg(&self.blind, self.lock.as_ref().ok_or("no lock")?, shut.then(|| self.public.clone()))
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
    /// Of what the faucet or the house pays: what their key signed last.
    signed: Option<SignedPay>,
    /// How many items the draft had that did not take it as it is signed. A payment signed for a place after others waits for those.
    tried: Option<usize>,
    /// A sealed order returned by a draft. On a producer its peers have already been sent the order.
    was_sealed: bool,
}

impl Waits {
    fn new((req_id, action): (Option<u64>, MempoolAction)) -> Self {
        Waits { req_id, action, rounds: 0, signed: None, tried: None, was_sealed: false }
    }

    /// It was in a draft or in a block that came to nothing.
    fn again(w: Waiting) -> Self {
        let was_sealed = matches!(w.action, MempoolAction::SubmitBlindOrder { .. });
        Waits { signed: w.signed, was_sealed, ..Waits::new((w.req_id, w.action)) }
    }
}

/// Whether the key of the faucet or of the house pays this, which one node has.
fn is_paid(a: &MempoolAction) -> bool {
    matches!(a, MempoolAction::ShieldedFaucet { .. } | MempoolAction::Market { act: MarketAct::Fund { .. } })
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
    clock: super::wish::Clock,
    proof: Option<wire::ViewProof>,
    draws: Draws,
    /// Height, slot and local time at the start of demand. Neither
    /// retries nor a new proposer move the outage deadline.
    demand: Option<(u64, u64, u64)>,
    /// What waits is paid for by nobody, and the purse had no batch for it: it waits for the lottery.
    given_out: bool,
    proposed: Option<(u64, u32)>,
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
    /// What it could not do in the last tick.
    trouble: Option<String>,
    /// When this one last asked the others for what it lacks: of the chain, and the body or the state for the next batch it opens.
    asked_ms: u64,
    /// Its own place among the producers, and whose turn it is to be asked for the chain.
    me: u32,
    turn_of: u64,
    lacks_ms: u64,
    /// The batch that it lacks, and how often it asked for that.
    lacks: (u64, u32),
}

impl Turn {
    /// Whether it asks now for the batch `seq`, which it lacks: a batch may be megabytes, and is on its way for as long as it takes, so each time it waits longer.
    fn asks_for(&mut self, seq: u64, c: &Common) -> bool {
        let n = if self.lacks.0 == seq { self.lacks.1 } else { 0 };
        let wait = (c.retry_ms() << n.saturating_sub(1).min(8)).min((4 * c.round_ms).max(c.retry_ms()));
        let asks = n == 0 || c.now_ms >= self.lacks_ms + wait;
        if asks {
            (self.lacks_ms, self.lacks) = (c.now_ms, (seq, n + 1));
        }
        asks
    }
}

/// Per-batch lattice TIBE extraction state (`Prep -> Lock -> ω -> WCert -> Echo -> ζ -> Comb`).
struct TibeFlight {
    pool: u64,
    preps: BTreeMap<u32, panzk_zkvm::solana_squared::lattice_tibe::DealerPoolPackage>,
    prep_bundle: Option<Vec<u8>>,
    omegas: BTreeMap<u32, SignedOmega>,
    w_cert: Option<(Vec<u8>, panzk_zkvm::solana_squared::lattice_tibe::CertifiedOmega)>,
    echoes: BTreeMap<u32, SignedEcho>,
    echo_cert: Option<Vec<u8>>,
    zetas: BTreeMap<u32, SignedZeta>,
    combined: Option<panzk_zkvm::solana_squared::lattice_tibe::CombinedKey>,
}

impl TibeFlight {
    fn new(pool: u64) -> Self {
        Self {
            pool,
            preps: BTreeMap::new(),
            prep_bundle: None,
            omegas: BTreeMap::new(),
            w_cert: None,
            echoes: BTreeMap::new(),
            echo_cert: None,
            zetas: BTreeMap::new(),
            combined: None,
        }
    }
}

/// The batch that is with the committee.
struct Flight {
    p: Proposal,
    /// Decode once, then fill the openings here. The proposal's bytes stay
    /// unchanged for the log and for members still answering the lock.
    public: PublicPart,
    root: Digest,
    round_ms: u64,
    sent_ms: u64,
    tally: Tally,
    /// Its block, where there are many producers. Then the batch is locked, and it is with the members for their keys alone.
    block: Option<Block>,
    /// Stake that signed a producer's plain batch, frozen when its checked
    /// lock enters the flight. The committee-only path has no stake table.
    lock_stakes: Option<Vec<u64>>,
    /// The accounts at those indices before an epoch handover.
    payees: Vec<[u8; 32]>,
    releases: BTreeMap<u32, TicketRelease>,
    slot_keys: BTreeMap<u32, Release>,
    /// Post-lock lattice TIBE extraction state when `c.tibe` is active and the batch has slotted orders.
    tibe: Option<TibeFlight>,
    /// What it has sealed that its lock opens, and what the members gave for that.
    sealed: Option<Sealed>,
    /// How the orders of its sum are paid, as another producer has said it, where this one was not given what pays them; and when it asked for that last.
    paid: Option<wire::HexBytes>,
    paid_ms: Option<u64>,
    waiting: Vec<Waiting>,
}

/// The orders of a flow curve that a batch sums and the envelopes that it opens, and what the members gave of them once the batch was locked. Nothing of it is asked for before.
struct Sealed {
    of: Inputs,
    /// What a member signs when it gives ([`batch_seal`]): the batch's inputs. Their signatures, what a quorum of them makes, and the seats whose signature the watchtowers were told.
    signed: AnchorSeal,
    votes: SealVotes,
    // Keep the exact weights with the first assembled certificate. On
    // recovery an unfinished flight gathers both again from checked votes.
    seal: Option<(SealWire, Vec<u64>)>,
    told: BTreeSet<u16>,
    /// Indexed by physical member. Each entry is its entire verified
    /// range, so a seat number can never mark another member as answered.
    shares: BTreeMap<u32, flow_evidence::Contribution>,
    given: BTreeMap<u32, Vec<Release>>,
    opening: TicketOpenings,
    /// Zero-depth-leak clamped price-only clearing state (when `PoolEnv::zero_leak_clearing == true`).
    zero_leak_mode: bool,
    sealed_voters: BTreeSet<u16>,
    zero_leak: Option<ZeroLeakCoordinator>,
    zero_leak_last_msg: Option<(Vec<u16>, WireMsg)>,
    zero_leak_cert: Option<ZeroLeakClearingCert>,
    zero_leak_faulted: BTreeSet<u16>,
    zero_leak_retries: u8,
}

type Columns = BTreeMap<Ticket, BTreeMap<usize, SingleUseTicketColumn>>;

/// One flight, one ordered list of envelopes. Do no opening work until
/// every ticket has its columns. A partial slab can need a later member's
/// release than its neighbours. Keep completed places across retries and
/// recheck just the places whose keys or existing releases changed.
#[derive(Default)]
struct TicketOpenings {
    positions: BTreeMap<Ticket, usize>,
    missing: BTreeMap<Ticket, BTreeSet<usize>>,
    slabs: Option<Arc<tickets::Tickets>>,
    pending: BTreeSet<usize>,
    waiting: Option<usize>,
}

impl TicketOpenings {
    fn new(tickets: impl Iterator<Item = Ticket>) -> Self {
        // Inputs removes each ticket as it is taken, so every position is unique.
        let positions: BTreeMap<_, _> = tickets.enumerate().map(|(i, at)| (at, i)).collect();
        Self { pending: (0..positions.len()).collect(), positions, ..Self::default() }
    }

    /// Check the cache once at the start and whenever the slab membership
    /// changes. The same flight may outlive a change in who has keys.
    fn ready(&mut self, t: &Arc<tickets::Tickets>, columns: &Columns, envelopes: &[SingleUseTicketEnvelope]) -> bool {
        if self.slabs.as_ref().is_none_or(|old| !Arc::ptr_eq(old, t)) {
            self.slabs = Some(t.clone());
            self.missing.clear();
            self.pending = (0..envelopes.len()).collect();
            self.waiting = None;
            for e in envelopes {
                let at = ticket_of(e);
                self.watch(at, t.sealed_to(e).unwrap_or_default(), columns.get(&at));
            }
        }
        self.missing.is_empty() && self.waiting.is_none()
    }

    /// An older envelope can name a seat since dropped from this slab.
    /// Track the actual members in the header, not the current slab width.
    /// Even a void envelope needs the cached entry that supplies its witness.
    fn watch(&mut self, at: Ticket, seats: Vec<usize>, have: Option<&BTreeMap<usize, SingleUseTicketColumn>>) {
        let absent: BTreeSet<_> = seats.into_iter().filter(|i| have.is_none_or(|l| !l.contains_key(i))).collect();
        if have.is_none() || !absent.is_empty() {
            self.missing.insert(at, absent);
        }
    }

    fn evicted(&mut self, at: Ticket, envelopes: &[SingleUseTicketEnvelope]) {
        let Some(&i) = self.positions.get(&at) else { return };
        if let Some(t) = &self.slabs {
            self.watch(at, t.sealed_to(&envelopes[i]).unwrap_or_default(), None);
            self.invalidate(i);
        }
    }

    /// Only the last missing column can make a waiting batch ready.
    fn received(&mut self, at: Ticket, member: usize, replaced: bool) -> bool {
        let Some(&i) = self.positions.get(&at) else { return false };
        if replaced {
            self.invalidate(i);
        }
        if let Some(seats) = self.missing.get_mut(&at) {
            seats.remove(&member);
            if seats.is_empty() {
                self.missing.remove(&at);
            }
        } else if !replaced {
            return false;
        }
        self.missing.is_empty() && self.waiting.is_none()
    }

    fn invalidate(&mut self, i: usize) {
        self.pending.insert(i);
        if self.waiting == Some(i) {
            self.waiting = None;
        }
    }

    fn released(&mut self, previous: Option<&[Release]>, next: &[Release]) {
        // Additional valid members open the same plaintext. A replacement
        // can withdraw a release, so recheck the affected envelopes.
        if let Some(old) = previous {
            for (i, (a, b)) in old.iter().zip(next).enumerate() {
                if a != b {
                    self.invalidate(i);
                }
            }
        } else {
            self.waiting = None;
        }
    }

    fn open<T>(&mut self, holds: &mut Vec<T>, mut one: impl FnMut(usize) -> Option<T>) -> bool {
        if !self.missing.is_empty() || self.waiting.is_some() {
            return false;
        }
        while let Some(&i) = self.pending.first() {
            let Some(hold) = one(i) else {
                self.waiting = Some(i);
                return false;
            };
            if let Some(previous) = holds.get_mut(i) {
                *previous = hold;
            } else {
                debug_assert_eq!(i, holds.len());
                holds.push(hold);
            }
            self.pending.pop_first();
        }
        true
    }
}

impl Sealed {
    /// What the batch `seq` with the public part `public` has sealed and not opened, if anything. A batch from the log that was opened before has its openings with it.
    fn of(c: &Common, seq: u64, public: &[u8], p: &PublicPart) -> Result<Option<Self>, String> {
        if !p.sealed() || p.opens() || p.flow_paid_hex.is_some() {
            return Ok(None);
        }
        let of = Inputs::from_parsed(&c.env, c.tickets.as_deref(), seq, p, public)?;
        let signed = batch_seal(&c.env.instance, seq, public)?;
        let opening = TicketOpenings::new(of.envelopes.iter().map(ticket_of));
        let zero_leak_mode = c.env.pool.as_ref().is_some_and(|p| p.zero_leak_clearing);
        Ok(Some(Sealed {
            opening, of, signed, votes: SealVotes::default(), seal: None, told: BTreeSet::new(),
            shares: BTreeMap::new(), given: BTreeMap::new(),
            zero_leak_mode, sealed_voters: BTreeSet::new(), zero_leak: None, zero_leak_last_msg: None,
            zero_leak_cert: None, zero_leak_faulted: BTreeSet::new(),
            zero_leak_retries: 0,
        }))
    }

    fn share_count(&self) -> usize {
        self.shares.values().map(|x| x.rows.len()).sum()
    }

    /// Whether member `i` has answered with all that it has to give.
    fn has(&self, i: u32) -> bool {
        self.votes.contains(i)
            && (self.of.sum.is_none() || self.zero_leak_mode || self.shares.contains_key(&i))
            && (self.of.envelopes.is_empty() || self.given.contains_key(&i))
    }

    /// Select the next eligible threshold `roster` and fresh `slot_idx` from `sealed_voters`
    /// excluding any faulted/unresponsive seats, advancing `roster_slots` monotonically across batches.
    fn next_zero_leak_attempt(
        &self,
        roster_slots: &mut BTreeMap<Vec<u16>, u32>,
        num_seats: u16,
        need: usize,
    ) -> Option<(Vec<u16>, u32)> {
        let stocked = ZeroLeakSeatStock::all_rosters(num_seats, need);
        let eligible: Vec<Vec<u16>> = stocked
            .into_iter()
            .filter(|r| {
                r.len() == need
                    && r.iter().all(|s| self.sealed_voters.contains(s) && !self.zero_leak_faulted.contains(s))
            })
            .collect();
        let chosen = eligible
            .into_iter()
            .min_by_key(|r| roster_slots.get(r).copied().unwrap_or(0))?;
        let slot_idx = roster_slots.get(&chosen).copied().unwrap_or(0);
        roster_slots.insert(chosen.clone(), slot_idx.saturating_add(1));
        Some((chosen, slot_idx))
    }
}

/// What a member gave of what a locked batch has sealed, as it came: its share of the orders' sum and the proof of it, its keys of the envelopes' tickets, and its signature of the batch's inputs.
#[derive(Default)]
struct Gave {
    share: Option<Vec<u8>>,
    proof: Option<Vec<u8>>,
    tickets: Option<Vec<u8>>,
    seal: Option<Vec<u8>>,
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
///
/// **One of the network's own that keeps a job** and does not bring its proof has it to itself for so long and no longer ([`roots::Pace::alone`]), whatever it says. From then on others are given it too, and what it is given
/// next, until it has made good for the time it took ([`Owes`]).
///
/// **Slow is not gone.** One whose time is over may be at it all the same, and is remembered ([`Lent::late`]). If it brings the proof, that says how long such a proof takes here, so the next has the job to itself for as long
/// as that and nobody begins the same; and it owes nothing for the time. If it brings none, nothing is learned of what it said.
#[derive(Default)]
struct Lent {
    /// Set and cleared within one assignment, preserving the planner's task order.
    wanted: bool,
    own: Option<Lease>,
    /// Those that are at it and keep nobody from it, the last [`KNOWN`] of them: strangers, and the network's own that owe.
    beside: Vec<Lease>,
    /// Those of the network's own whose time with it is over, since when they had it, and until when the last holds that they said of it. They keep nobody from it, and no plan reckons with them.
    late: BTreeMap<u32, Lease>,
    /// What each of the network's own owes for keeping this job.
    owed: BTreeMap<u32, u64>,
    passed: BTreeMap<u32, u64>,
}

/// The number of the job for `t`, where the batch that it begins with has the job `of`, and `closes` when a child is asked for that L1 takes at once. **Two jobs have two numbers**: a prover keeps what it made and answers a number
/// with it ([`super::observer`]), so one that is asked for another proof under the same number sends the first for ever, and nothing settles.
pub(super) fn job_number(of: u64, t: &Task, closes: bool) -> u64 {
    let far = |last: u64| 2 * (last + 1) * (1 << 20);
    let n = match *t {
        Task::Committee(_) => return of,
        Task::Alone(_) => return of ^ 1,
        Task::Child(_) => if closes { 2 } else { 1 },
        // A fold is of its first batch and of how far it goes.
        Task::Fold { mid, last, .. } => far(last) + 2 * mid,
        Task::Root { last, .. } => far(last) + 1,
        Task::Span { last, .. } => far(last) + 3,
    };
    (of ^ n.wrapping_mul(0x9E37_79B9_7F4A_7C15)) >> 1
}

/// Whether the prover `id` says every while that it is still at what it was given. One outside asks for a job and brings the proof, and says nothing between.
fn speaks(id: u32) -> bool {
    id < crate::prove::OUTSIDE
}

/// Those beside at one job who are remembered. Whoever is not may bring its proof all the same.
const KNOWN: usize = 64;
/// For how many leases at the least one of the network's own has a job to itself, though it says that it is still at it. A machine that is busy may take longer than a lease; a second one that makes the same proof after so
/// many costs less than a batch that nobody settles.
const LEASES_ALONE: u64 = 4;
/// A prover that kept a job from the others brings one proof in time for each so many milliseconds before it has a job to itself again.
const OWES_ONE_FOR: u64 = 2_000;

/// How many proofs each of the network's own provers owes for the time that it kept jobs. Without it, one that says "still at it" and proves nothing holds back batch after batch, each for as long as the first.
#[derive(Default)]
struct Owes(BTreeMap<u32, u64>);

impl Owes {
    /// What it owes for that.
    fn kept(&mut self, id: u32, ms: u64) -> u64 {
        let more = ms.div_ceil(OWES_ONE_FOR).max(1);
        let n = self.0.entry(id).or_default();
        *n = n.saturating_add(more);
        more
    }

    fn brought(&mut self, id: u32, proofs: u64) {
        if let Some(n) = self.0.get_mut(&id) {
            *n = n.saturating_sub(proofs);
            if *n == 0 {
                self.0.remove(&id);
            }
        }
    }

    fn owes(&self, id: u32) -> bool {
        self.0.contains_key(&id)
    }
}

impl Lent {
    /// The lease of `id`. One that lost what it had asks again, and its lease goes on as it was.
    fn of(&self, id: u32) -> Option<Lease> {
        self.own.iter().chain(&self.beside).find(|t| t.to == id).copied()
    }

    fn has(&self, id: u32) -> bool {
        self.of(id).is_some()
    }

    // Expiry in the scheduler runs on the next poll. A read of status
    // cannot rely on another worker showing up to clear an old lease.
    fn active(&self, now: u64) -> impl Iterator<Item = Lease> + '_ {
        self.own.iter().chain(&self.beside).chain(self.late.values()).filter(move |l| l.until > now).copied()
    }

    /// Since when `id` has it or had it.
    fn since(&self, id: u32) -> Option<u64> {
        self.of(id).or_else(|| self.late.get(&id).copied()).map(|t| t.since)
    }

    /// Whether somebody works at it whose time is not over.
    fn is_lent(&self) -> bool {
        self.own.is_some() || !self.beside.is_empty()
    }

    /// Take it from whoever let the lease run out. That one of the network's own did, and for how long it had it.
    fn expire(&mut self, now: u64, lease: u64) -> Option<(u32, u64)> {
        let out = self.own.take_if(|t| t.until <= now);
        if let Some(t) = &out {
            self.passed.insert(t.to, t.until + lease);
        }
        let own = self.beside.extract_if(.., |t| t.until <= now).filter(|t| !is_stranger(t.to));
        self.late.extend(own.chain(out).map(|t| (t.to, t)));
        self.passed.retain(|_, until| *until > now);
        out.map(|t| (t.to, now.saturating_sub(t.since)))
    }

    /// Let the others at it, when one of the network's own has had it to itself for `alone`. That one may go on, and is late.
    fn frees(&mut self, now: u64, alone: u64) -> Option<(u32, u64)> {
        let t = self.own.take_if(|t| now.saturating_sub(t.since) >= alone)?;
        self.late.insert(t.to, t);
        Some((t.to, now.saturating_sub(t.since)))
    }

    /// `id` says that it is still at it. Of one that is late that is only told.
    fn renews(&mut self, id: u32, until: u64) {
        if let Some(l) = self.own.as_mut().filter(|l| l.to == id).or_else(|| self.late.get_mut(&id)) {
            l.until = l.until.max(until);
        }
    }

    fn joins(&mut self, t: Lease) {
        if self.beside.len() >= KNOWN {
            self.beside.remove(0);
        }
        self.beside.push(t);
    }

    /// Whether `id`, one of the network's own, may have it.
    fn free_for(&self, id: u32) -> bool {
        self.own.is_none() && !self.passed.contains_key(&id)
    }

    /// Give it to `id`: to itself, or `beside` whoever else is at it.
    fn lend(&mut self, id: u32, since: u64, until: u64, beside: bool) {
        if self.has(id) {
            return;
        }
        // One that asks again for what it is late with may have lost it, or its proof may be here and not checked yet.
        let since = self.late.remove(&id).map_or(since, |l| l.since);
        let lease = Lease { to: id, until, since };
        if beside {
            self.joins(lease);
        } else {
            self.own = Some(lease);
        }
    }

    /// What `by` sent is not the job's proof. One of the network's own is passed over until then; of a stranger that would say nothing, who has another key.
    fn passes(&mut self, by: u32, until: u64) {
        self.own = self.own.filter(|t| t.to != by);
        self.beside.retain(|t| t.to != by);
        self.late.remove(&by);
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
    /// The state before it, as the members name it.
    pre_state: [u8; 50],
    release: WireMsg,
    how: Arc<Sequencing>,
    /// Escrows of the original sum, even when the replay script has only receipts for its orders.
    summed: Vec<[u8; 32]>,
    replies: Replies,
    updates: Replies,
    retries: Vec<(u64, usize)>,
    var: u64,
    waiting: Vec<Waiting>,
    job: ProverJob,
    /// Another producer's batch, whose maker sees to it until then.
    until_ms: Option<u64>,
    settled: Option<wire::PayloadBytes>,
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
    /// Whether that is the batch's closing, under the vault's key of those.
    closed: bool,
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

impl Sequenced {
    /// The claims that the batch's proof takes in, by their places among the batch's, with what shows each.
    fn inside(&self) -> impl Iterator<Item = (usize, &Proof)> {
        super::taken_in(&self.a.proofs)
    }

    /// What the batch's proof says once it has taken in the proofs of those: that they are not among its claims.
    fn told(&self) -> Result<Told, String> {
        let mut t = self.a.tape.told().map_err(why)?;
        retain_external(&mut t.claims, self.a.proofs.iter().map(|p| super::is_taken_in(p) || matches!(p, Proof::Mosaic(_))));
        Ok(t)
    }

    /// Who waits for it is told what it did for them.
    fn tell_all(&mut self) -> Effects {
        let results = &self.a.results;
        self.waiting.drain(..).filter_map(|w| tell(w.req_id, w.item.map_or(Ok(Value::Null), |i| results[i].clone())))
            .chain(self.retries.drain(..).map(|(id, i)| reply(id, results[i].clone()))).collect()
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
    /// For the batch of this number, and so many sealed entries that can be opened, how many of them it has room for.
    opens_most: Option<(u64, usize, usize)>,
    /// The sealed entries that the draft opens, with what opens them.
    windows: Vec<crate::forced_windows::WindowOpening>,
    since: Option<u64>,
    waiting: Vec<Waiting>,
    /// The intents of the head's window that this node has, in its order, and the pool's reserves at which none of them is filled.
    window: Vec<MempoolAction>,
    tried: Option<[u64; 2]>,
    flow_limit: FlowLimit,
    /// When it last asked for the certificate of the batch before its head ([`Self::unseen`]).
    unseen_ms: u64,
    thoughts: crate::agent::Thoughts,
    reservations: Vec<Reservation>,
    /// Who was given one and is not told yet, for the log has it first; and those that the log had when this started, until the batch that is to name them is the next.
    granted: Vec<(u64, Value)>,
    logged: Option<(u64, Vec<Reservation>)>,
    blind: BTreeMap<u32, SealedOrder>,
    /// The encryption lane round (`self.round(c)`) that every order currently
    /// held in `self.blind` was checked against. If `self.round(c)` advances
    /// before `close()`, stale lane-bound orders are drained and rejected rather
    /// than packed into a later round's `BlindBatch`.
    blind_round: Option<u8>,
    queue: VecDeque<Waits>,
    /// Actions whose proofs are being checked beside this node, by the number of the checks.
    checking: BTreeMap<u64, Waits>,
    flight: Option<Flight>,
    behind: BTreeMap<u64, Sequenced>,
    /// Where the vault takes proofs: which batches settle together.
    roots: Option<Roots>,
    /// The chain of the vault inbox through the last settled prefix. This differs from the ledger's deposit chain.
    custody_prefix: (u64, [u8; 32]),
    joint: Option<super::joint::Joint>,
    /// Logical frontier and the largest prefix still worth trying after a refusal.
    span_limit: Option<(u64, usize)>,
    idle: idle::Idle,
    settlers: settlers::Settlers,
    /// The jobs that provers have, and when each prover last asked.
    lent: BTreeMap<Task, Lent>,
    provers: BTreeMap<u32, u64>,
    /// Those of the network's own that asked last for what they can make beside a long proof. They are at one, also when their lease on it is over.
    at_long: BTreeSet<u32>,
    owes: Owes,
    /// What was to be proved when a prover asked last, the most urgent first.
    wanted: Vec<Task>,
    /// Maker fees awaiting acknowledgement from the separate payment journal.
    pending: maker_credits::Pending,
    sent: Option<Sent>,
    /// What L1 checks for this producer while others settle what is before it.
    ahead: crate::l1::Ahead,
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
    /// What the precommits for the batch in flight carried.
    layers: super::rounds::Layers,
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
    /// When it last asked for the certificates of circuits that treasuries pay under, where it took a state and not the batches that brought them.
    lacked_ms: Option<u64>,
    /// How many drafts could not be proved since the start, and what still keeps something out of the next one.
    unprovable: u64,
    held_back: Option<HeldBack>,
    /// A batch, and how many entries of L1's queue it takes: it has no room for one more.
    takes_in: Option<(u64, usize)>,
    /// What a test has spoil a batch.
    #[cfg(test)]
    spoils: Option<fn(&PublicPart) -> bool>,
    #[cfg(debug_assertions)]
    pub(super) bends: Option<fn(&mut PublicPart)>,
    /// What a test has spoil only member replay after `assemble(..., true)` and `provable` pass.
    #[cfg(test)]
    spoils_replay: Option<fn(&PublicPart) -> bool>,
    /// The batch that was made when it was proposed, by the digest of its public part.
    made: Option<(Digest, Assembled)>,
    /// When L1 last settled a batch, or there was last none to settle.
    moved_ms: u64,
    /// The number of a batch that came without its script.
    bare: Option<u64>,
    /// What the members want in the next batches, and what of it was offered to the draft of which number.
    lists: Lists,
    offered: (u64, BTreeSet<[u8; 32]>),
    /// Only a fresh replacement changes the lane. A polka keeps the ciphertext lane.
    replacement: Option<(u64, u8)>,
    /// How many batches had their orders' sum or their envelopes opened since the start, and how long the last one took from its lock.
    opens: (u64, u64),
    /// Monotonic single-use dealer-stock slot cursor per threshold roster across batches of this epoch.
    zero_leak_roster_slots: BTreeMap<Vec<u16>, u32>,
    /// The envelopes that wait for a member's key without which nothing opens them, by their tickets: since when, and when it was last asked for.
    lacks: BTreeMap<Ticket, (u64, u64)>,
    /// When each member last said anything here.
    heard: BTreeMap<u32, u64>,
    /// The orders of the flow curve that wait, with what pays them, as the log has them.
    taken: BTreeMap<[u8; 32], MempoolAction>,
    /// The orders that were in the sum of a locked batch, by their escrow notes, and the tickets of such a batch's envelopes: none of them is opened again. The log has both.
    summed: BTreeSet<[u8; 32]>,
    /// Earlier RPC replies from the most recent sum in our settled log.
    previous_sum: Replies,
    swap_receipts: crate::net::swap::Desk,
    flow_evidence: Option<flow_evidence::Journal>,
    opened_tickets: BTreeSet<Ticket>,
    /// The tickets that it gives, the members' keys of those asked for, and who asked when.
    stock: Stock,
    columns: Columns,
    /// Who asked for which ticket when, and the key that it asked under: the ticket is that key's, by the members' word ([`Self::leases`]).
    ticket_asks: Vec<(u64, Ticket, u64, [u8; 32])>,
    /// The members' signatures that a ticket which was asked for is its asker's, as they come. With as many as open an envelope the ticket is answered.
    leases: BTreeMap<Ticket, TicketLease>,
    active: BTreeMap<Ticket, ([u8; 32], BTreeMap<u32, [u8; 64]>)>,
    /// A seat that has not sent its key of a ticket that somebody waits for, and since when the members are asked for it too ([`Self::finds_silent`]).
    silent: Option<(Ticket, u32)>,
    /// By the ticket and the seat, the members that the seat did not answer, each with its signature of that ([`tickets::silent_word`]), and when the last of those came: a member sends its word again for as
    /// long as it is not answered.
    silent_words: BTreeMap<(Ticket, u32), (u64, BTreeMap<u32, [u8; 64]>)>,
    /// Requests that may have run where this node does not see it, and why it does not. One that it takes into a draft has not, by the state that the draft is of.
    unsure: BTreeMap<u64, String>,
    /// What the faucet's key and the house's signed here since the other producers were told last.
    signs: Vec<(MempoolAction, SignedPay)>,
}

/// How often what opens is looked for among the members' answers: enough for all of four wrong ones of thirteen.
const MOST_TRIES: usize = 1_200;

/// The shares that open: all of them, or all but the fewest that keep the others from it, in member order. Only a member's own signature says that a share is the member's where nobody proved it, so as many
/// may be wrong as more came than it takes. Of a large committee not every choice is tried: there it takes the proofs.
fn opening_shares<'a, T: Clone + 'a>(shares: impl ExactSizeIterator<Item = &'a T>, degree: usize, mut good: impl FnMut(&[T]) -> bool) -> Option<Vec<T>> {
    if shares.len() <= degree {
        return None;
    }
    let all: Vec<T> = shares.cloned().collect();
    if good(&all) {
        return Some(all);
    }
    let mut tries = 1;
    for out in 1..all.len() - degree {
        // The places of those that are left out, ascending, from the first choice to the last.
        let mut at: Vec<usize> = (0..out).collect();
        loop {
            let rest: Vec<T> = all.iter().enumerate().filter(|(i, _)| !at.contains(i)).map(|(_, x)| x.clone()).collect();
            if good(&rest) {
                return Some(rest);
            }
            tries += 1;
            if tries == MOST_TRIES {
                return None;
            }
            let Some(i) = (0..out).rev().find(|i| at[*i] < all.len() - out + i) else { break };
            at[i] += 1;
            (i + 1..out).for_each(|k| at[k] = at[k - 1] + 1);
        }
    }
    None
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

fn read_beside(b: &[u8]) -> Option<(Beside, Replies)> {
    const MOST: usize = 64 << 20;
    let mut r = BinReader::new(b);
    let last = r.opt(|r| Some((wire::decode_blind_batch(r.slice(MOST)?)?, wire::decode_blind_cert(r.slice(MOST)?)?)))?;
    let light = r.opt(|r| {
        let h = super::Header::from_bytes(&r.fixed()?);
        Some((h, wire::read_op_cert(r)?, wire::decode_availability(r.slice(MOST)?)?))
    })?;
    Some(((last, light), Replies::read(&mut r)?))
}

/// The state that the log goes on from, and what is beside it.
fn restored(c: &mut Common, replay: &ReplayState, pending: &mut maker_credits::Pending) -> Result<(DeskState, Beside, Replies), String> {
    let mut state = c.genesis.as_ref().clone();
    let (mut by, mut previous_sum) = (Beside::default(), Replies::default());
    if let Some((seq, whole, b)) = &replay.base {
        let states = c.states.as_mut().ok_or("no states")?;
        states.pinned = Some(*seq);
        let bytes = states.get(*seq, whole).ok_or_else(|| format!("the state before batch {seq}, which the log goes on from, is not on the disk as it was"))?;
        state = DeskState::from_bytes(&c.env, &bytes)?;
        (by, previous_sum) = read_beside(b).ok_or("the base of the log does not read")?;
    }
    for (seq, s) in replay.steps.range(state.seq..) {
        if *seq != state.seq {
            return Err(format!("the log lacks batch {}", state.seq));
        }
        let script = Script::from_bytes(&s.script).ok_or("a script in the log that does not read")?;
        let header = super::Header::from_bytes(&s.header);
        let (after, meter, _) = again_metered(&mut c.env, &state, &script, &header)?;
        pending.restored(c, &header, replay.sequencer_preconfs.get(seq), &meter)?;
        state = after;
        let (beside, replies) = read_beside(&s.beside).ok_or("the log does not read")?;
        by = beside;
        if replies.any() {
            previous_sum = replies;
        }
    }
    Ok((state, by, previous_sum))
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
                let (signed, proposed) = k.signed_position()?;
                signed.into_iter().for_each(|slot| draws.after(slot));
                turn = Some(Turn { clock: Default::default(), proof: None, draws, demand: None, given_out: false, proposed, making: None, asked: None, mine: None, tip: k.tip().root(), stirred_ms: 0, again: 0, trouble: None, asked_ms: 0, me: i.unwrap_or(0) as u32, turn_of: i.unwrap_or(0) as u64 + 1, lacks_ms: 0, lacks: (0, 0) });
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
        let mut pending = maker_credits::Pending::open(&cfg.wal_dir.join("maker-credits"), c.env.instance, me)?;
        // A retained lock without its own record predates the captured
        // policy. Never apply the new configuration to such an opening.
        pending.locked_on_open = c.chain.as_ref().map_or(0, |k| k.locked());
        let (head, (last, light), previous_sum) = restored(c, &replay, &mut pending)?;
        pending.discard_uncommitted(head.seq)?;
        if let Some((header, cert, availability)) = light.filter(|l| l.0.post_state == head.ledger.commitment()) {
            c.show(View { header, cert, availability, state: Arc::new(head.clone()) });
        }
        let mut resume = BTreeMap::new();
        for ((seq, _), (_, b)) in replay.sequencer_proposals.range((head.seq, 0)..) {
            // The last round of a number has the certificate of the ones before.
            resume.insert(*seq, Proposal::from_bytes(b).ok_or("a proposal in the log that does not read")?);
        }
        c.advance(&head)?;
        // The orders that a batch sums which this node makes again, by its log or by its chain. The log has them as opened from the batch's lock on, and the batch may be opened only after this start:
        // what pays them is kept until then.
        let mut resumed = BTreeSet::new();
        for p in resume.values() {
            resumed.extend(PublicPart::from_bytes(p.public.as_slice())?.summed());
        }
        for seq in c.chain.as_ref().map_or(0..0, |k| head.seq..k.next_seq()) {
            if let Some(b) = c.body_at(seq) {
                resumed.extend(PublicPart::from_bytes(&b.public)?.summed());
            }
        }
        let mut taken = BTreeMap::new();
        for b in &replay.flow_taken {
            let a: MempoolAction = serde_json::from_slice(b).map_err(why)?;
            let of = intent_of(&a).ok_or("an order in the log that is none")?;
            // One that is past its last slot is nobody's any more.
            let good = matches!(&a, MempoolAction::FlowCurveOrder { until, .. } if *until > head.ledger.slot);
            if good && (resumed.contains(&of) || !replay.flow_opened.contains(&of)) && c.env.keep_cap(&mut a.clone(), head.ledger.slot + 1).is_ok() {
                taken.insert(of, a);
            }
        }
        let window = head.window.iter().filter(|r| !replay.flow_opened.contains(&r.intent)).filter_map(|r| taken.get(&r.intent).cloned()).collect();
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
            flow_evidence: flow_evidence::Journal::for_owner(&c.env, &cfg.wal_dir, head.seq)?,
            head,
            last,
            resume,
            recorded: replay.sequencer_preconfs,
            draft: None,
            opens_most: None,
            windows: vec![],
            since: None,
            waiting: vec![],
            window,
            tried: None,
            flow_limit: FlowLimit::FULL,
            unseen_ms: 0,
            thoughts: crate::agent::Thoughts::default(),
            reservations: vec![],
            granted: vec![],
            logged: replay.reserved.map(|(seq, by)| (seq, by.into_iter().map(|(payer, signature)| Reservation { payer, signature }).collect())),
            blind: BTreeMap::new(),
            blind_round: None,
            queue: VecDeque::new(),
            checking: BTreeMap::new(),
            flight: None,
            behind: BTreeMap::new(),
            idle: idle::Idle::new(place),
            settlers: settlers::Settlers::new(place),
            custody_prefix: (0, [0; 32]),
            joint: None,
            span_limit: None,
            roots: (c.env.proved && !c.manifest.execution.custody_room()).then(|| Roots::new(c.most_at_once(), lease_ms(&c))),
            lent: BTreeMap::new(),
            provers: BTreeMap::new(),
            at_long: BTreeSet::new(),
            owes: Owes::default(),
            wanted: vec![],
            pending,
            sent: None,
            ahead: Default::default(),
            full: false,
            keys: BTreeMap::new(),
            key_asks: vec![],
            keys_ms: 0,
            strips: BTreeMap::new(),
            published: Shelf::open(cfg.wal_dir.join("published"))?,
            opened: BTreeMap::new(),
            turn,
            layers: Default::default(),
            begun: Some(begun),
            purse: cfg.purse.map(Purse::full).transpose()?,
            heirs_ms: None,
            steps_ms: None,
            handed_ms: None,
            stuck: None,
            lacked_ms: None,
            unprovable: 0,
            held_back: None,
            takes_in: None,
            #[cfg(test)]
            spoils: None,
            #[cfg(debug_assertions)]
            bends: None,
            #[cfg(test)]
            spoils_replay: None,
            made: None,
            moved_ms: 0,
            bare: None,
            lists: Lists::default(),
            offered: (0, BTreeSet::new()),
            replacement: None,
            opens: (0, 0),
            zero_leak_roster_slots: BTreeMap::new(),
            lacks: BTreeMap::new(),
            heard: BTreeMap::new(),
            taken,
            stock: Stock::after(c.tickets.as_deref(), place, &replay.ggm_used),
            opened_tickets: replay.ggm_ticket_releases.values().flat_map(|r| r.1.iter().copied()).collect(),
            summed: replay.flow_opened,
            previous_sum,
            swap_receipts: Default::default(),
            columns: BTreeMap::new(),
            unsure: BTreeMap::new(),
            signs: vec![],
            ticket_asks: vec![],
            leases: BTreeMap::new(), active: BTreeMap::new(),
            silent: None,
            silent_words: BTreeMap::new(),
        })
    }

    #[cfg(all(test, feature = "litesvm-backend"))]
    pub(super) fn follow_test_lock(&mut self, batch: BlindBatch, cert: BlindCert) {
        self.head.seq = batch.lane.seq + 1;
        self.last = Some((batch, cert));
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
        c.chain.as_ref().map_or_else(|| self.replacement.filter(|r| r.0 == self.head.seq).map_or(0, |r| r.1), |k| k.of_number(self.head.seq).min(usize::from(c.manifest.max_rounds) - 1) as u8)
    }

    /// Whether an order that is sealed now may still be in the batch that is being made: none is with the committee, as far as this node knows.
    fn open_round(&self, c: &Common) -> bool {
        self.flight.is_none() && self.turn.as_ref().is_none_or(|t| t.making.is_none()) && self.level(c)
            && c.chain.as_ref().is_none_or(|k| k.pending_fast().is_none())
    }

    /// What such an order is sealed with, for the batch that is being made. While one is with the committee nobody knows what the next follows.
    pub(super) fn slot_columns(&self, c: &Common) -> Result<Value, String> {
        let rules = c.com.slots.ok_or("this network takes no orders under slot encryption")?;
        if !self.open_round(c) {
            return Err("a batch is with the committee: ask again when it is locked".into());
        }
        let (prev, pair) = self.before(c);
        let lane = c.com.lane(self.head.seq, self.round(c));
        let (mut v, hall_bytes) = if let Some(t) = &c.tibe {
            (t.metadata_json(&lane, &prev, pair), c.env.markets.as_ref().map(|e| t.hall_bytes(e.goods.len())))
        } else {
            let s = c.slot_keys(pair).filter(|_| pair < rules.pairs).ok_or("waiting for slot registrations")?;
            let mut v = s.columns(&lane, &prev, pair)?;
            if s.id != 0 {
                let proof = c.windows.active[&s.id].proof.as_ref().ok_or("waiting for slot window signatures")?;
                v["sealers"]["certificate"] = json!(proof);
            }
            (v, c.env.markets.as_ref().map(|e| s.hall_bytes(e.goods.len())))
        };
        // What else its sender needs: the prices it pays by, and the batch's slot, which its payer's signatures name.
        v["prices"] = json!({ "byte": self.prices.byte, "bit": self.prices.bit, "margin": self.prices.margin });
        v["slot"] = json!(self.head.ledger.slot + 1);
        v["hall_bytes"] = json!(hall_bytes);
        v["hall_bits"] = json!(c.env.markets.as_ref().map(crate::markets::most_sealed_bits));
        Ok(v)
    }

    /// The number of the batch that takes what is sent now.
    fn next_seq(&self) -> u64 {
        self.head.seq + u64::from(self.flight.is_some())
    }

    pub(super) fn fee_quote(&self, c: &Common, bytes: u64, bits: u64, tip: u64, risk: Option<u64>, sealed: bool) -> Result<Value, String> {
        let bytes = bytes.checked_add(if sealed { 256 } else { 0 }).ok_or("fee size overflow")?;
        let q = quote(&self.prices, &Usage { bytes, bits }, tip).ok_or("fee overflow")?;
        let fee = q.total().ok_or("fee overflow")?;
        let reserve = if sealed { self.prices.byte.checked_mul(c.env.key_set).ok_or("key set cost overflow")? } else { 0 };
        let max = fee.checked_add(reserve).filter(|n| *n < panzk_zkvm::solana_squared::step::LIMIT).ok_or("fee outside the ledger range")?;
        let value = risk.unwrap_or(max).max(max);
        // A quote consumes no bond capacity. Admission repeats the check against the live book.
        let answer = self.desk.map_or(Answer::Sequenced, |mut d| d.promise(value));
        let rates = self.lists.rates(self.head.seq);
        let percentile = |p: usize| rates.get((rates.len() * p).div_ceil(100).saturating_sub(1)).map(u64::to_string);
        Ok(json!({
            "batch": self.head.seq.to_string(), "bytes": bytes.to_string(), "trace_bits": bits.to_string(),
            "prices": { "byte": self.prices.byte, "bit": self.prices.bit, "margin": self.prices.margin },
            "data": q.data.to_string(), "proving": q.proving.to_string(), "margin": q.margin.to_string(), "tip": q.tip.to_string(),
            "fee": fee.to_string(), "void_reserve": reserve.to_string(), "max_fee": max.to_string(),
            "focil": { "samples": rates.len(), "p25": percentile(25), "p50": percentile(50), "p90": percentile(90),
                       "rate_unit": "millionths of a lamport per byte plus one byte per million trace bits" },
            "desk": { "risk": value.to_string(), "answer": format!("{answer:?}"), "headroom": self.desk.map_or(0, |d| d.headroom()).to_string() },
        }))
    }

    pub(super) fn status(&self, c: &Common) -> Value {
        let (next, (prev, pair)) = (self.next_seq(), self.before(c));
        json!({
            // Batches whose inputs the members sealed before anything of them was opened, and how long that took last.
            "inputs": json!({
                "opened": self.opens.0, "last_ms": self.opens.1,
                "opening": self.flight.as_ref().filter(|f| f.p.lock.is_some()).and_then(|f| f.sealed.as_ref()).map(|s| json!({ "orders": s.of.orders.len(), "envelopes": s.of.envelopes.len(), "shares": s.share_count(), "keys": s.given.len(), "lacks": self.shut(c) })),
            }),
            "flow_window": c.flow_window(next),
            "next_seq": next, "next_slot": self.head.ledger.slot + 1 + (next - self.head.seq), "reservation_seq": next + 1,
            "tickets": self.last.as_ref().filter(|_| self.flight.is_none()).map(|l| l.0.next.iter().map(|r| hex::encode(r.payer)).collect::<Vec<_>>()),
            "settlements_signed": self.behind.iter().filter(|(_, q)| q.settles.is_some()).map(|(seq, q)| json!({ "seq": seq, "members": q.words.len(), "enough": self.approval(c, *seq).is_some() })).collect::<Vec<_>>(),
            // Single-use tickets that this node can still give in the epoch that runs, of the slabs that the members have registered.
            // Envelopes that are in no batch yet, since a member's key of the ticket is not here or too few of the members that would open it answer.
            "envelopes_held_back": self.lacks.len(),
            // How many wait for a ticket here, for how long the first has, and the members whose keys of it are not here: a ticket is given when each of them is up.
            "tickets_wait": self.ticket_asks.iter().min_by_key(|a| a.2).map(|a| json!({ "asked": self.ticket_asks.len(), "for_ms": c.now_ms.saturating_sub(a.2), "most_ms": MOST_ASKED_MS, "members": self.lacks_of(c, a.1) })),
            "tickets_left": c.tickets.as_ref().map(|t| self.stock.left(t, c.env.shares.epoch_of(next))),
            "round": self.flight.as_ref().map(|f| f.p.round), "unsettled": self.behind.len(), "waiting": self.queue.len(), "standing": self.standing(c),
            "unprovable": json!({ "count": self.unprovable, "held_back": self.held_back.as_ref().map(|u| json!({ "seq": u.seq, "entry": u.entry, "for_ms": c.now_ms.saturating_sub(u.since_ms), "why": u.why })) }),
            "slot_orders": if let Some(t) = c.tibe.as_ref().filter(|_| self.open_round(c)) {
                Some(json!({
                    "mode": "lattice_tibe", "profile": t.config.profile, "unbounded": true,
                    "mpk_digest_hex": t.config.mpk_digest_hex,
                    "lane_hex": hex::encode(c.com.lane(self.head.seq, self.round(c)).bytes()), "anchor_hex": hex::encode(prev), "pair": pair,
                    "pairs": t.rules().pairs, "key_set_bytes": t.key_set(),
                }))
            } else {
                c.slot_keys(pair).filter(|s| self.open_round(c) && c.com.slots.is_some_and(|r| pair < r.pairs)
                    && (s.id == 0 || c.windows.active[&s.id].proof.is_some())).map(|s| json!({
                    "lane_hex": hex::encode(c.com.lane(self.head.seq, self.round(c)).bytes()), "anchor_hex": hex::encode(prev), "pair": pair,
                    "window": s.id, "roots": s.com.roots().iter().map(hex::encode).collect::<Vec<_>>(),
                    "pairs": (s.id + 1).saturating_mul(slots::windows::WIDTH), "key_set_bytes": s.key_set(), "sealed_across_rounds": s.seals_twins(),
                }))
            },
            "prices": { "byte": self.prices.byte, "bit": self.prices.bit, "margin": self.prices.margin },
            "proving": self.lent.iter().filter_map(|(t, l)| {
                let by: Vec<_> = l.active(c.now_ms).collect();
                let since = by.iter().map(|b| b.since).min()?;
                Some(json!({ "what": t.name(), "first": t.first(), "last": t.last(), "provers": by.iter().map(|b| b.to).collect::<Vec<_>>(), "for_ms": c.now_ms.saturating_sub(since) }))
            }).collect::<Vec<_>>(),
            "maker_credits": self.pending.status(),
            "to_prove": self.wanted.iter().map(|t| json!({ "what": t.name(), "first": t.first(), "last": t.last() })).collect::<Vec<_>>(),
            "together": self.roots.as_ref().map(|r| {
                let (joined, proved, proofs, root) = r.told();
                let [settles, fold, made] = r.pace.told();
                json!({ "joined": joined, "proved": proved, "proofs": proofs, "takes_ms": { "settlement": settles, "fold": fold, "root": made }, "root": root.map(|(first, last, made)| json!({ "first": first, "last": last, "made": made })) })
            }),
            "purse": self.purse.map(|p| p.left(c.now_ms)).map(|(ready, next_ms)| json!({ "batches": ready, "next_ms": next_ms })),
            "promised_lamports": self.open.to_string(), "load_bps": self.load(),
            "headroom_lamports": self.desk.map_or(0, |d| d.headroom()).to_string(), "sealed_round": (c.slots.is_some() || c.tibe.is_some()).then(|| self.sealed_round(c)),
        })
    }

    /// The displayed sequence is the first outstanding batch. A grouped
    /// proof uses the *last* header for the inbox and the stake warrant.
    fn after_certificate(&self, c: &Common, first: u64, q: &Sequenced) -> String {
        let vault = c.l1.as_ref();
        if vault.is_some_and(|v| v.frozen) {
            return "the vault is frozen".into();
        }
        let jobs = self.lent.iter().filter(|(_, l)| l.active(c.now_ms).next().is_some()).map(|(&task, _)| task);
        if c.manifest.execution.custody_room() {
            let Some(quorum) = c.quorum_at(first).ok().flatten() else {
                return "the settlement committee is unknown".into();
            };
            let joint = self.joint.as_ref().filter(|j| j.first == first);
            let approved = joint.map_or_else(|| q.approved(&quorum), |j| j.approval(&quorum).is_some());
            if !approved {
                return "waiting for committee approval of the custody settlement".into();
            }
            return certified_wait((first, first), None, 0, 0, jobs);
        }

        let required = vault.filter(|v| v.seq == first).map_or(0, |v| v.asks(c.l1_slot));
        let last = self.sent.filter(|s| s.first == first).map(|s| s.last)
            .or_else(|| self.direct_span(c, first, required).map(|(s, _)| s.last))
            .or_else(|| self.roots.as_ref()?.ready(first).map(|r| r.last))
            .unwrap_or(first);
        let Some(end) = self.behind.get(&last) else {
            return "L1 has not settled it".into();
        };
        if end.cert.is_none() {
            return format!("waiting for committee signatures on batch {last}");
        }
        let stake = c.finals.as_ref().filter(|_| c.manifest.custody.is_none()).map(|f| {
            (last.checked_add(1).and_then(|n| f.certified(n)).is_some(), c.final_on_l1().map(|tip| tip.number))
        });
        certified_wait((first, last), stake, end.a.header.inbox, required, jobs)
    }

    /// The first batch that L1 has not settled, for how long none was, and what it waits for. Null when there is none.
    fn standing(&self, c: &Common) -> Value {
        let said = |seq: u64, why: String| json!({ "seq": seq, "for_ms": c.now_ms.saturating_sub(self.moved_ms), "stuck": self.stuck.is_some(), "why": why });
        if let Some((seq, q)) = self.behind.first_key_value() {
            let quorum = c.com.roster.quorum;
            return said(*seq, match (&q.settled, &q.cert, &q.refused) {
                (_, Some(_), _) => self.after_certificate(c, *seq, q),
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
        let held = || {
            let k = c.chain.as_ref()?;
            let b = k.block(seq).or_else(|| k.pending_fast().filter(|b| b.seq == seq))?;
            c.bodies.as_ref()?.get(&b.batch)
        };
        let held = self.flight.is_none().then(held).flatten();
        let proposed = self.flight.as_ref().map(|f| &f.p.blind).or(held.as_deref().map(|b| &b.blind)).or(made);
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
        if let Some(out) = self.retry_flow(&c.env.instance, req_id, &a) {
            return Ok(out);
        }
        if self.queue.len() + self.checking.len() >= MOST_WAITING {
            return Ok(vec![reply(req_id, Err("the desk is full: try again".into()))]);
        }
        if let Some(s) = &self.stuck {
            return Ok(vec![reply(req_id, Err(format!("this network stands still at batch {}, which nobody can prove: nothing is taken", s.seq)))]);
        }
        // What opens an order is dropped here, before it is held, logged or passed to the other producers: an order clears by its ciphertext, and nobody needs to read it.
        c.env.drop_cap(&mut a);
        if let Err(e) = self.thoughts.add(&c.env, &self.head, &c.beacon, a.does_mut()) {
            return Ok(vec![reply(req_id, Err(e))]);
        }
        let mut out = vec![];
        // What the faucet and the house pay goes to the others when whoever has their keys has signed it ([`Self::act`]). All else goes to every producer at once.
        let others = (self.turn.is_some() && !is_paid(&a) && !matches!(a, MempoolAction::ReserveBlindTicket { .. })).then(|| a.clone());
        self.queue.push_back(Waits::new((Some(req_id), a)));
        out.extend(self.take(c)?);
        // What is refused here at once goes to nobody: it would run with another, and its sender was told that it does not.
        let refused = out.iter().any(|e| matches!(e, NodeEffect::RpcReply { req_id: id, resp: RpcResponse::Err(_) } if *id == req_id));
        if let Some(action) = others.filter(|_| !refused) {
            if self.queue.iter().chain(self.checking.values()).any(|w| w.req_id == Some(req_id)) {
                self.unsure.insert(req_id, "the other producers have it as well".into());
            }
            out.push(to_all(BroadcastTarget::AllProducers, WireMsg::GossipAction { action, signed: None }));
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
        if self.flight.is_some() || self.turn.as_ref().is_some_and(|t| t.making.is_some() || t.mine.is_some()) || self.resume.contains_key(&self.head.seq) || !self.level(c) {
            return Ok(out);
        }
        // A sequencer that starts again keeps its word. The batch that names them may be made already.
        if let Some((_, l)) = self.logged.take_if(|r| r.0 <= self.head.seq).filter(|r| r.0 == self.head.seq && self.reservations.is_empty()) {
            self.reservations = l;
        }
        self.begin(c)?;
        self.full = false;
        if self.is_bare() {
            return Ok(out);
        }
        let mut held = VecDeque::new();
        let mut moved: BTreeSet<Root> = self.checking.values().flat_map(|w| touches(&c.env, &w.action)).collect();
        while let Some(Waits { req_id, action: a, rounds, signed, tried, was_sealed }) = self.queue.pop_front() {
            if let Some(id) = req_id && let Some(done) = self.retry_flow(&c.env.instance, id, &a) {
                self.unsure.remove(&id);
                out.extend(done);
                continue;
            }
            if let Some(p) = &signed {
                // It is signed for one batch. Another producer signs again for the next, and this node may hear of that before it has opened the one between.
                if req_id.is_none() && !(self.head.seq..=self.head.seq + MOST_UNSETTLED as u64).contains(&p.seq) {
                    continue;
                }
                if p.seq > self.head.seq || p.seq == self.head.seq && tried.is_some() && tried == self.draft.as_ref().map(|d| d.items().len()) {
                    held.push_back(Waits { req_id, action: a, rounds, signed, tried, was_sealed });
                    continue;
                }
            }
            let own = touches(&c.env, &a);
            if let Some(wait) = self.lacks_keys(c, &a) {
                match wait {
                    Ok(asks) => {
                        out.extend(asks);
                        held.push_back(Waits { req_id, action: a, rounds, signed, tried, was_sealed });
                    }
                    Err(e) => out.extend(tell(req_id, Err(e))),
                }
                continue;
            }
            if own.iter().any(|k| moved.contains(k)) || self.checking.len() >= MOST_CHECKING {
                moved.extend(own);
                held.push_back(Waits { req_id, action: a, rounds, signed, tried, was_sealed });
                continue;
            }
            let r = match &a {
                MempoolAction::ReserveBlindTicket { payer_hex, signature_hex } => self.reserve(c, payer_hex, signature_hex).map(Some),
                MempoolAction::SubmitBlindOrder { .. } => self.sealed(c, req_id, a.clone()).map(|()| None),
                _ if c.beside => match judged(rounds, || self.act(c, req_id, a.clone(), signed.as_ref())) {
                    // The draft took nothing (`Draft::offer`).
                    Err(jobs) => {
                        let id = c.next_check();
                        moved.extend(own);
                        self.checking.insert(id, Waits { req_id, action: a, rounds, signed, tried, was_sealed });
                        out.push(NodeEffect::Check { id, jobs: Checks::of(jobs) });
                        continue;
                    }
                    Ok(r) => r.map(|()| None),
                },
                _ => self.act(c, req_id, a.clone(), signed.as_ref()).map(|()| None),
            };
            match r {
                Ok(None) => drop(req_id.map(|id| self.unsure.remove(&id))),
                Ok(Some(v)) => self.granted.extend(req_id.map(|id| (id, v))),
                // It is in the next batch, and this one is closed. What has no room in a batch of its own has none in any.
                Err(e) if e.starts_with(NO_ROOM) && self.draft.as_ref().is_some_and(|d| !d.is_empty()) => {
                    self.full = true;
                    moved.extend(own);
                    held.push_back(Waits { req_id, action: a, rounds, signed, tried, was_sealed });
                }
                // What it is to come after may not be here yet. Signed for another place in this batch it could be paid twice, so it waits for the next.
                Err(_) if signed.as_ref().is_some_and(|p| p.seq == self.head.seq) => {
                    let tried = self.draft.as_ref().map(|d| d.items().len());
                    held.push_back(Waits { req_id, action: a, rounds, signed, tried, was_sealed });
                }
                Err(e) => {
                    // Whoever hears that it was refused signs another in its place.
                    // Another producer's block can still lock the old round after this draft moved on.
                    let why = req_id.and_then(|id| self.unsure.remove(&id).or_else(|| {
                        (was_sealed && self.turn.is_some()).then(|| "the other producers have it as well".into())
                    }));
                    out.extend(tell(req_id, Err(why.map_or(e.clone(), |w| format!("{MAY_HAVE_RUN}: {w}. Look at the account before it is signed again. Here it is refused: {e}")))));
                }
            }
        }
        self.queue = held;
        // A trial spend or swap first puts resting orders into the
        // draft. If the new action is still being checked (or failed),
        // the old order alone is not demand. Rebuild from the unchanged
        // window so a deposit can still arrive during verification.
        if c.manifest.two_gear.is_some() && !self.full && !self.waiting.is_empty()
            && self.waiting.iter().all(|w| matches!(w.own, Some(Own::Window)))
            && self.draft.as_ref().is_some_and(|d| !d.clears(&c.env))
        {
            self.waiting.clear();
            self.draft = None;
            self.begin(c)?;
        }
        out.extend(std::mem::take(&mut self.signs).into_iter().map(|(action, p)| to_all(BroadcastTarget::AllProducers, WireMsg::GossipAction { action, signed: Some(p) })));
        Ok(out)
    }

    /// See to it that there is a draft, and that one with nothing in it has L1's latest deposits.
    fn begin(&mut self, c: &mut Common) -> Result<(), String> {
        let first = self.head.ledger.inbox;
        // An entry with which this batch cannot be made is tried again with the next.
        let bad = self.held_back.as_ref().filter(|u| u.seq == self.head.seq).and_then(|u| u.entry);
        // What earlier batches took in sealed, and the members have opened since, runs before all else.
        c.env.knows_windows(&self.head.seats, self.head.seq);
        let (ready, opens) = c.opens_now(&self.head);
        let known = |most: &Option<(u64, usize, usize)>| most.filter(|t| (t.0, t.1) == (self.head.seq, ready)).map_or(opens, |t| t.2.min(opens));
        let mut most = known(&self.opens_most);
        // What waits in the draft is offered again after what is opened now.
        if self.draft.as_ref().is_some_and(|d| d.opens() < most) && self.blind.is_empty() && self.waiting.iter().all(|w| w.item.is_some()) {
            for w in std::mem::take(&mut self.waiting) {
                self.unpromise(&w);
                if w.own.is_none() {
                    self.queue.push_back(Waits::again(w));
                }
            }
            self.offered.1.clear();
            self.draft = None;
        }
        let queue = c.l1.iter().flat_map(|l| &l.pending_deposits).filter(|d| d.index >= first && bad.is_none_or(|n| d.index < n)).take(MOST_DEPOSITS);
        let mut entries: Vec<Entry> = queue.enumerate().take_while(|(i, d)| d.index == first + *i as u64).map(|(_, d)| d.to_entry()).collect::<Result<_, _>>()?;
        if let Some((_, n)) = self.takes_in.filter(|t| t.0 == self.head.seq) {
            entries.truncate(n);
        }
        let idle = self.waiting.is_empty() && self.blind.is_empty();
        if self.draft.as_ref().is_some_and(|d| !idle || d.deposits() >= entries.len() && d.opens() >= most) {
            return Ok(());
        }
        if most > 0 {
            let head = &self.head;
            let tries = |c: &mut Common, entries: &[Entry], n: usize| {
                let o = c.env.opened_by(&head.sealed, &c.openings(head, n))?;
                Draft::begin(&mut c.env, head, entries, &o).map(drop)
            };
            // Opened entries have the room before L1's queue, until that has waited for a quarter of its lease. No more are opened than there is room for: how many that is, is found by halves, and kept while
            // no other can be opened.
            let pressed = c.l1.as_ref().is_some_and(|l| l.waited(first, c.l1_slot).is_some_and(|w| w >= (c.env.lease() / 4) as i64));
            if pressed && let Err(e) = tries(c, &entries, 0) {
                let (n, _) = first_bad(entries.len(), e, |n| tries(c, &entries[..n], 0))?;
                entries.truncate(n);
            }
            let beside = if pressed { &entries[..] } else { &[] };
            if let Err(e) = tries(c, beside, most) {
                if !e.starts_with(NO_ROOM) {
                    return Err(e);
                }
                most = first_bad(most, e, |n| tries(c, beside, n))?.0;
                if !checked::pending() {
                    self.opens_most = Some((self.head.seq, ready, most));
                }
            }
        }
        let windows = c.openings(&self.head, most);
        let opened = c.env.opened_by(&self.head.sealed, &windows)?;
        loop {
            match Draft::begin(&mut c.env, &self.head, &entries, &opened) {
                Ok(d) => {
                    self.draft = Some(d);
                    self.windows = windows;
                    let pool = self.head.pool.map(|p| [p.lamports, p.tokens]);
                    if self.window.is_empty() || self.tried == pool || self.is_bare() {
                        return Ok(());
                    }
                    // The price is another than when these intents were offered last. A batch is made for them alone if it reaches one.
                    self.put_window(c, |_| true)?;
                    if !self.draft.as_ref().is_some_and(|d| d.clears(&c.env)) {
                        self.waiting.retain(|w| w.req_id.is_some());
                        self.draft = Some(Draft::begin(&mut c.env, &self.head, &entries, &opened)?);
                        self.tried = pool;
                    }
                    return Ok(());
                }
                Err(e) if entries.is_empty() => return Err(e),
                // Fewer fit a batch than wait, for as long as the queue is long. Each try runs the whole batch, and this is asked at every message: so how many fit is found by halves, once a batch. Whoever
                // makes the queue long has this node work no more for it than that.
                Err(e) => {
                    let (n, why) = first_bad(entries.len(), e, |n| Draft::begin(&mut c.env, &self.head, &entries[..n], &opened).map(drop))?;
                    entries.truncate(n);
                    // What waits for a proof to be checked may fit when it has been.
                    if !checked::pending() {
                        self.takes_in = Some((self.head.seq, n));
                        // Not even alone: the queue waits behind it, and `/status` says why.
                        if n == 0 {
                            let entry = Some(first);
                            let since_ms = self.held_back.as_ref().filter(|u| u.entry == entry).map_or(c.now_ms, |u| u.since_ms);
                            self.held_back = Some(HeldBack { seq: self.head.seq, since_ms, entry, why });
                        }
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
            if !self.flow_limit.fits(draft, action) {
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
                // A newer replacement order for the same note (e.g. owner-signed `trade_now`) is already in the draft.
                Err(e) if e.contains("one that replaces it is good for longer") => continue,
                r => r?,
            }
            seen.insert(of);
            self.waiting.push(Waiting { req_id: None, action: action.clone(), item: Some(item), own: Some(Own::Window), at_risk: 0, promised: false, desk: true, signed: None });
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
        if c.manifest.execution.custody_room() {
            return Err(crate::book::CUSTODY_CLAIM.into());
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
        if o.slotted() && c.tibe.is_none() && c.slot_keys(pair).is_none() {
            return Err("waiting for slot registrations".into());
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
        if o.bits == 0 {
            return Err("a blind order must reserve trace bits".into());
        }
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
        self.blind_round = Some(want.round);
        let promised = self.promise(most);
        self.waiting.push(Waiting { req_id, action, item: None, own: None, at_risk: most, promised, desk: false, signed: None });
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
            self.waiting.push(Waiting { req_id: None, action, item: Some(item), own: Some(Own::Answer(asked)), at_risk: 0, promised: false, desk: true, signed: None });
        }
        Ok(())
    }

    /// Take `action` into the draft. `signed`: what the faucet's key or the house's signed of it last. A signature names its batch, so in another one it is signed again, by whoever has the key; in the same
    /// one it is not, since both could be paid.
    fn act(&mut self, c: &mut Common, req_id: Option<u64>, mut action: MempoolAction, signed: Option<&SignedPay>) -> Result<(), String> {
        let desk = desks(&action);
        // Another producer may have sent it.
        c.env.drop_cap(&mut action);
        if let MempoolAction::FlowCurveOrder { keeper_cap_hex, flow_admit_hex, .. } = &action {
            if flow_admit_hex.is_none() {
                return Err("flow order requires a flow admission proof".into());
            }
            if keeper_cap_hex.is_none() && c.env.keeps_caps() {
                return Err(crate::book::ASKS_A_KEEPER.into());
            }
        }
        // Exact client retries have already joined the original batch.
        if intent_of(&action).is_some_and(|n| self.summed.contains(&n)) {
            return Err(SHUT.into());
        }
        if matches!(action, MempoolAction::FlowCurveOrder { .. }) {
            c.flow_at(self.head.seq, false)?;
        }
        if matches!(action, MempoolAction::SealedGgEnvelope { .. }) {
            let (t, e) = c.tickets.as_ref().zip(envelope_of(&action)).ok_or("not an envelope, or this network takes none under tickets that are used once")?;
            let (epoch, at) = (c.env.shares.epoch_of(self.head.seq), ticket_of(&e));
            if e.epoch < epoch && t.slab_of(e.slab_id).is_none_or(|s| s.epoch == e.epoch) {
                return Err(format!("ticket {} is of epoch {}, which is over: no batch opens it any more. If none did before, seal it to another ticket", e.ticket_j, e.epoch));
            }
            if !t.names(&e, epoch) || self.is_used(at) || self.draft.as_ref().is_some_and(|d| d.has_offered_ticket(at)) {
                return Err("an envelope under a ticket that is not of this network, or that was used".into());
            }
            // The members' keys of a ticket open every envelope under it, so they are given for the one that the ticket's owner signed, and no member reads a batch that has another.
            if !t.owned(&e) {
                return Err(format!("the envelope under ticket {} is not signed by the key that the ticket was given to: ask for a ticket under a key of your own (GET /ggm/ticket?owner=<key>) and sign the envelope with it", e.ticket_j));
            }
            let (plan, _) = t.opening(&e).ok_or("the envelope is not sealed to a valid opening plan of its slab")?;
            c.check_ticket_plan(self.head.seq, &plan, false)?;
        }
        match (&action, crate::book::spent_nullifiers(&action)) {
            (MempoolAction::FlowCurveOrder { .. } | MempoolAction::FissionOrder { .. }, _) => self.put_window(c, |_| true)?,
            // Its owner spends the note of an intent that waits. The batch names the intent, and so takes it out of the window.
            (_, nfs) if !nfs.is_empty() => self.put_window(c, |a| spends(a).is_some_and(|x| x.iter().any(|n| nfs.contains(n))))?,
            _ => {}
        }
        let seq = self.head.seq;
        let now = signed.filter(|p| p.seq == seq);
        if signed.is_some() && now.is_none() && req_id.is_some_and(|id| self.unsure.contains_key(&id)) {
            return Err("it was signed for a batch that this node has not seen".into());
        }
        let draft = self.draft.as_mut().ok_or("no draft")?;
        if !self.flow_limit.fits(draft, &action) {
            return Err(format!("{NO_ROOM} for its proofs: send it for the next"));
        }
        let item = draft.items().len();
        let seed_hex = match &action {
            MempoolAction::ShieldedFaucet { payment_address_hex: to } => {
                let at = [seq, item as u64].map(u64::to_le_bytes);
                Some(hex::encode(c.env.seed(b"faucet", &[at.as_flattened(), &self.head.ledger.commitment(), to.as_bytes()])))
            }
            _ => None,
        };
        let at_risk = draft.at_risk(&action);
        let made = match now {
            Some(p) => PublicItem { action: action.clone(), seed_hex: p.seed_hex.clone(), paid_hex: Some(p.paid_hex.clone()) },
            None => draft.item(&c.env, action.clone(), seed_hex)?,
        };
        draft.offer(&mut c.env, made.clone())?;
        let signed = made.paid_hex.map(|paid_hex| SignedPay { seq, seed_hex: made.seed_hex, paid_hex });
        // Nobody knows who makes the next batch, and only this node can sign: whoever makes it pays with this.
        if now.is_none() && self.turn.is_some() {
            self.signs.extend(signed.clone().map(|p| (action.clone(), p)));
        }
        let promised = self.promise(at_risk);
        let hall = matches!(action, MempoolAction::Market { act: MarketAct::Basket { .. } });
        self.waiting.push(Waiting { req_id, action, item: Some(item), own: None, at_risk, promised, desk, signed });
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
        // An order that is in the window, and that was in the sum of a locked batch which did not pay it, is in no other: whoever reads the state is told.
        // Not before this node has opened all that is locked: right after a restart its log has the order in a sum, and the batch that pays it is still to come.
        let level = c.chain.as_ref().is_none_or(|k| k.locked() <= self.head.seq);
        if level && self.flight.is_none() && self.resume.is_empty() {
            c.shut = self.head.window.iter().map(|r| r.intent).filter(|n| self.summed.contains(n)).collect();
        }
        if self.moved_ms == 0 || (self.behind.is_empty() && self.flight.is_none()) {
            self.moved_ms = c.now_ms;
        }
        let mut out = vec![];
        if c.now_ms.saturating_sub(self.keys_ms) >= c.retry_ms() {
            self.keys_ms = c.now_ms;
            self.pending.refresh()?;
            if let Some(seq) = self.pending.next_request(self.head.seq) {
                if let Some(s) = self.published.get(seq).filter(|s| s.script.is_some())
                    && let Ok(events) = self.recover_fees(c, &s)
                {
                    out.extend(events.into_iter().map(NodeEffect::Proofs));
                    out.push(NodeEffect::LookAtL1);
                } else {
                    // The committee may already have retired this script.
                    out.extend([BroadcastTarget::AllCommittee, BroadcastTarget::AllProducers]
                        .map(|to| to_all(to, WireMsg::SampleDa { seq, include_full_data: true })));
                }
            }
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
            late.iter().for_each(|a| { self.leases.remove(&a.1); self.active.remove(&a.1); });
            for a in late {
                let lacks = self.lacks_of(c, a.1);
                out.push(reply(a.0, Err(if lacks.is_empty() {
                    "too few members sent their word that this ticket is yours: try again".into()
                } else {
                    format!("members {lacks:?} have not sent their keys of this ticket for {} s. One that is being started does when it is up: try again", MOST_ASKED_MS / 1_000)
                })));
            }
            for (at, owner) in self.ticket_asks.iter().map(|a| (a.1, a.3)).collect::<Vec<_>>() {
                out.extend(self.ask_columns(c, at));
                out.extend(self.ask_lease(c, at, &owner));
                out.extend(self.answer_tickets(c, at));
            }
            out.extend(self.finds_silent(c));
            // Those that it gives next, so that nobody waits for a member that is away.
            for at in self.ahead(c) {
                out.extend(self.ask_columns(c, at));
            }
        }
        if let Some(seq) = self.unseen(c).filter(|_| c.now_ms >= self.unseen_ms + c.retry_ms()) {
            self.unseen_ms = c.now_ms;
            out.push(to_all(BroadcastTarget::AllCommittee, WireMsg::SampleDa { seq, include_full_data: true }));
        }
        if c.l1.as_ref().is_some_and(|l| l.frozen) {
            return Ok(out);
        }
        if self.turn.is_some() {
            out.extend(self.catch_up(c));
            // Opening, catch-up and settlement continue even when the proposal clock sleeps.
            let done = [self.press(c, wal), self.follow(c, wal), self.in_turn(c, wal), self.push(c)];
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
                out.extend(self.launch(c, wal, p, vec![])?);
            } else {
                out.extend(self.take(c)?);
                if self.draft.is_some() {
                    out.extend(self.take_listed(c)?);
                }
                out.extend(self.reserved(wal)?);
                if self.due(c) {
                    out.extend(self.propose(c, wal)?);
                }
            }
        } else {
            out.extend(self.press(c, wal)?);
        }
        out.extend(self.push(c)?);
        Ok(out)
    }

    // --- What a batch has sealed, and its lock opens ---

    /// The public part of the next batch as the draft has it, with what of it the batch's lock is to open: the orders that make a sum, and the envelopes. In the slot that `by` won, where there are
    /// many producers.
    fn inputs(&self, c: &Common, by: Option<u64>) -> Result<PublicPart, String> {
        let d = self.draft.as_ref().ok_or("no draft")?;
        let mut public = self.public(c, by, d.items().len(), d.deposits())?;
        // Those that wait when the last pad is used run out.
        public.flow_items = if c.flow_at(self.head.seq, false).is_ok() { d.flow_items(&c.env, &self.summed) } else { vec![] };
        // No member votes for more ([`crate::inputs::sealed_of`]). The others wait for the next batch.
        public.flow_items.truncate(MOST_ORDERS);
        if let Some(t) = &c.tickets {
            let epoch = c.env.shares.epoch_of(self.head.seq);
            // An envelope is opened in a batch that has every member's key of its ticket with it ([`Self::keys_with`]). One of which a key is not here yet is in no draft ([`Self::lacks_keys`]).
            let all: BTreeSet<u64> = public.envelopes()?.iter().filter(|e| t.names(e, epoch) && !self.is_used(ticket_of(e)) && self.has_keys_for(c, e)).map(|e| tickets::number(ticket_of(e))).collect();
            public.open_tickets = all.into_iter().collect();
        }
        crate::inputs::shut_if_too_large(&mut public);
        Ok(public)
    }

    /// The draft is what the next batch takes in: propose it. What it has sealed stays shut until it is locked ([`Self::try_open`]).
    fn propose(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let mut out = self.take_listed(c)?;
        // What a member listed and is still being checked is in this batch or in none that the members vote for.
        if self.checking.values().filter_map(|w| listed(&w.action).ok()).any(|e| self.offered.1.contains(&e.digest)) {
            return Ok(out);
        }
        let public = self.inputs(c, None)?;
        let Some(p) = self.close(c, None, None, public, &mut out)? else { return Ok(out) };
        let waiting = std::mem::take(&mut self.waiting);
        self.keep_orders(wal, &waiting)?;
        self.log(c, wal, &p)?;
        out.extend(self.launch(c, wal, p, waiting)?);
        Ok(out)
    }

    /// For each envelope that `public` opens, the key of its ticket of every member that it is sealed to, as they go with the batch ([`crate::inputs::check_columns`]). Whoever has the batch and
    /// its lock then opens the envelopes with what a quorum gives: also this node after it started again, and also while a member is away.
    fn keys_with(&self, c: &Common, public: &PublicPart) -> Result<Shows, String> {
        if public.open_tickets.is_empty() {
            return Ok(Shows::default());
        }
        let mut envelopes = BTreeMap::new();
        for e in public.envelopes()? {
            envelopes.entry(tickets::number(ticket_of(&e))).or_insert(e);
        }
        let one = |n: &u64| {
            let (e, t) = envelopes.get(n).zip(c.tickets.as_ref()).ok_or("a ticket that no envelope of the batch is under")?;
            let columns = self.columns.get(&tickets::place(*n)).ok_or("an envelope whose ticket's keys are not here")?;
            let seats = t.sealed_to(e);
            let columns: Vec<_> = columns.values().filter(|k| seats.as_ref().is_none_or(|s| s.contains(&k.member))).collect();
            Ok::<_, String>(hex::encode(tickets::Opening::encode(columns.into_iter(), std::iter::empty())))
        };
        Ok(Shows { seal: None, tickets_hex: public.open_tickets.iter().map(one).collect::<Result<_, _>>()? })
    }

    /// Have the members' keys of tickets that came with a batch, where they are the members' by the roots of their slabs.
    fn keep_keys(&mut self, c: &Common, with: &Shows) {
        let Some(t) = &c.tickets else { return };
        let all = with.tickets_hex.iter().filter_map(|h| tickets::Opening::from_bytes(&hex::decode(h).ok()?)).flat_map(|o| o.columns);
        for k in all.filter(|k| t.is_key((k.slab_id, k.ticket_j), k)) {
            self.keep_column((k.slab_id, k.ticket_j), k);
        }
    }

    /// Have the log keep the orders of a flow curve among `waiting`: the state after a batch names those that wait and does not have them, so whoever starts again has them from here, with what pays
    /// them where a keeper does.
    fn keep_orders(&mut self, wal: &mut Wal, waiting: &[Waiting]) -> Result<(), String> {
        for a in waiting.iter().map(|w| &w.action).filter(|a| matches!(a, MempoolAction::FlowCurveOrder { .. })) {
            if !self.summed.contains(&intent_of(a).ok_or("not an order")?) {
                self.keep_order(wal, a)?;
            }
        }
        Ok(())
    }

    /// Have the log keep the order `a`, with what pays it where a keeper does.
    fn keep_order(&mut self, wal: &mut Wal, a: &MempoolAction) -> Result<(), String> {
        let of = intent_of(a).ok_or("not an order")?;
        if !self.taken.contains_key(&of) {
            wal.append(&WalRecord::FlowOrderTaken { order: serde_json::to_vec(a).map_err(why)? }).map_err(|e| e.to_string())?;
            self.taken.insert(of, a.clone());
        }
        Ok(())
    }

    /// Whether the next batch has L1's entries alone, taken in and opened. One with anything else in it got no votes twice while entries of L1's queue wait to be opened: so some member can open one that this
    /// node cannot, and somebody may see to it that this is so each time. A batch of L1's entries alone is one that the members take all the same.
    fn is_bare(&self) -> bool {
        self.replacement.is_some_and(|r| r.0 == self.head.seq && u64::from(r.1) >= super::forced::BARE_FROM) && !self.head.sealed.is_empty()
    }

    /// Offer the draft all that the members listed for its number and that it has not, once.
    fn take_listed(&mut self, c: &mut Common) -> Result<Effects, String> {
        let seq = self.head.seq;
        if self.offered.0 != seq {
            self.offered = (seq, BTreeSet::new());
        }
        if self.is_bare() {
            return Ok(vec![]);
        }
        let missing = self.lists.missing(seq, self.draft.as_ref().ok_or("no draft")?.items());
        let mut new: Vec<_> = missing.into_iter().filter(|m| self.offered.1.insert(m.0)).collect();
        if new.is_empty() {
            return Ok(vec![]);
        }
        // A list can arrive after a conflicting local action already took
        // the nonce. Rebuild only if the proposed prefix would be refused.
        let mut out = vec![];
        let public = self.inputs(c, None)?;
        if self.lists.check(&mut c.env, Some(&self.head), seq, &public).is_err() {
            let again = self.unmade(&mut out);
            self.queue.extend(again);
            // Earlier lists can also be displaced by the rebuild. Reapply
            // the complete union in rank order before the local queue.
            new = self.lists.missing(seq, &[]);
        }
        for (_, action) in new.into_iter().rev() {
            self.queue.push_front(Waits::new((None, action)));
        }
        out.extend(self.take(c)?);
        Ok(out)
    }

    /// A member's list. What is in it waits as if it had been sent here.
    fn hear_list(&mut self, c: &mut Common, list: &str, actions: Vec<MempoolAction>) -> Result<Effects, String> {
        let list = FocilInclusionList::from_bytes(&unhex("a list", list)?).ok_or("not a list")?;
        let seq = self.head.seq;
        Ok(match self.lists.hear(c.env.instance, &c.roster, (seq, seq), list, actions)? {
            // Neither the order of arrival nor another batch's lists can
            // take the place of a higher ranked demand for this number.
            Heard::New(_) if self.draft.is_some() && self.flight.is_none() => self.take_listed(c)?,
            Heard::Twice(two) => two.iter().map(|l| to_all(BroadcastTarget::AllCommittee, super::list_msg(l, vec![]))).collect(),
            _ => vec![],
        })
    }

    /// These are in a locked batch, whose lock opens them: nothing opens them again. The log has it first.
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

    /// Whether the ticket `at` was opened in a batch: by this node's log, which has it from the batch's lock on, or by the state, which has it also of the batches that this node went past.
    fn is_used(&self, at: Ticket) -> bool {
        self.opened_tickets.contains(&at) || self.head.seats.is_used(at)
    }

    fn opened_record(seq: u64, tickets: &BTreeSet<Ticket>) -> WalRecord {
        WalRecord::GgmTicketRelease { log_seq: seq, batch_digest: [0; 32], tickets: tickets.iter().copied().collect(), tickets_wire: vec![] }
    }

    /// Check the member's signature on the locked batch's inputs. Forward
    /// each Ed25519 signature to the watchtowers, even on a network whose
    /// vault cannot take the bond for a conflicting batch seal.
    fn counts(c: &Common, s: &mut Sealed, seq: u64, member: u32, g: Gave) -> Result<Effects, String> {
        let vote = g.seal.as_deref().and_then(AnchorVote::from_bytes).ok_or("what opens a batch, without its member's signature of the batch's inputs")?;
        if u32::from(vote.seat()) != member {
            return Err("the signature of another member".into());
        }
        let by = c.sealers(c.header_before(seq))?;
        by.is_vote(&s.signed, &vote)?;
        // Check the whole answer before recording any Flow seat or input
        // vote. A good prefix does not survive a bad last proof.
        let rows = match (&s.of.sum, s.zero_leak_mode, g.share.as_deref(), g.proof.as_deref()) {
            (Some(sum), false, Some(raw), proof) => Some(c.flow_at(seq, true)?.verify(member, seq, sum, raw, proof)?),
            // A member can return just its seal and ticket keys. A missing
            // contribution counts for no Flow seats and does not discard
            // those independent answers. A proof by itself is invalid.
            (_, _, None, None) => None,
            _ => return Err("unexpected Flow contribution".into()),
        };
        let mut out = vec![];
        // The program reads Ed25519 signatures. A roster of more seats than those can be of signs with keys that it does not read.
        if let AnchorVote::Ed25519 { seat, voter_pk, sig } = &vote
            && s.told.insert(*seat)
        {
            out.push(to_all(BroadcastTarget::AllWatchtowers, WireMsg::anchor_signed(&s.signed, &[(*voter_pk, *sig)])));
        }
        // The first quorum's signatures are the batch's. Who signs after them has given as well.
        let vote_seat = vote.seat();
        let quorum = s.votes.take(&by, &s.signed, vote)?;
        s.sealed_voters.insert(vote_seat);
        if s.seal.is_none() {
            s.seal = quorum;
        }
        if let Some(rows) = rows {
            // A duplicate must never replace just the proofs of a retained response.
            s.shares.entry(member).or_insert_with(|| flow_evidence::Contribution::new(&c.env, rows, g.proof));
        }
        if let Some(raw) = g.tickets.as_deref().filter(|_| !s.of.envelopes.is_empty()) {
            let all = tickets::decode_releases(raw).ok_or("not tickets' keys")?;
            if all.len() != s.of.envelopes.len() || all.iter().any(|r| r.member != member as usize) {
                return Err("not this member's keys of the tickets".into());
            }
            s.opening.released(s.given.get(&member).map(Vec::as_slice), &all);
            s.given.insert(member, all);
        }
        Ok(out)
    }

    /// The members' shares that open the sum of the orders of batch `seq`, if enough are here.
    fn opens_sum(c: &Common, s: &Sealed, seq: u64, prior: Option<&[u32]>) -> Result<Option<Vec<wire::HexBytes>>, String> {
        let Some(sum) = &s.of.sum else { return Ok(None) };
        let deal = c.flow_at(seq, true)?;
        let degree = deal.key.sharing_degree();
        if s.share_count() <= degree {
            return Ok(None);
        }
        // A seal alone says nothing about which members gave usable rows.
        // Reweigh those owners exactly once, even if the table has moved.
        let by = c.sealers(c.header_before(seq))?;
        // An interrupted owner proof already selected whole replies. Wait for
        // those exact members again, even if a different quorum replies first.
        let members: Vec<_> = match prior {
            Some(ids) if ids.iter().any(|i| !s.shares.contains_key(i)) => return Ok(None),
            Some(ids) => ids.to_vec(),
            None => s.shares.keys().copied().collect(),
        };
        if !by.reached(members.iter().copied()) {
            return Ok(None);
        }
        let rows: Vec<_> = members.iter().flat_map(|i| &s.shares[i].rows).cloned().collect();
        let opens = |l: &[FlowBatchShare]| reconstruct_excess_demand(deal.key, sum, seq, l).is_ok();
        let shares = if deal.proofs(seq)?.is_some() {
            // Use every checked row, including rows past the threshold.
            // Never search subsets of a physical member's contribution.
            opens(&rows).then_some(rows)
        } else {
            // Only legacy one-seat deals can lack proof keys. A signed
            // but bad share there cannot block the other members.
            opening_shares(rows.iter(), degree, |l| by.reached(l.iter().map(|x| u32::from(x.seat))) && opens(l))
        };
        Ok(shares.map(|l| l.iter().map(|x| x.to_bytes().into()).collect()))
    }

    /// Process one committee member's signed masked reply for a zero-depth-leak clearing MPC round.
    /// Ignores stale/duplicate/invalid-signature messages without aborting an active honest session;
    /// on genuine SPDZ MAC or protocol failure, clears the session and rotates to a fresh quorum/slot.
    #[allow(clippy::too_many_arguments)]
    fn on_zero_leak_reply(
        &mut self,
        c: &mut Common,
        wal: &mut Wal,
        from: PeerId,
        seq: u64,
        batch_root_hex: &str,
        roster: &[u16],
        slot_idx: u32,
        member: u32,
        round: u16,
        payload_hex: &str,
        signature_hex: &str,
    ) -> Result<Effects, String> {
        if from != PeerId::Committee(member) {
            return Err("zero-leak reply from another peer".into());
        }
        let Some(f) = self.flight.as_mut().filter(|f| f.p.blind.lane.seq == seq && hex::encode(f.root) == batch_root_hex.to_ascii_lowercase()) else {
            return Ok(vec![]);
        };
        let Some(s) = f.sealed.as_mut() else {
            return Ok(vec![]);
        };
        let Some(coord) = s.zero_leak.as_mut() else {
            return Ok(vec![]);
        };
        let Ok(seat) = u16::try_from(member) else {
            return Ok(vec![]);
        };
        // Ignore stale rounds, wrong attempt/roster, or duplicate replies without disturbing the active session.
        if coord.roster() != roster || coord.slot_idx() != slot_idx || round != coord.round() || !coord.roster().contains(&seat) || coord.has_reply(seat) {
            return Ok(vec![]);
        }
        let payload = unhex("zero_leak payload", payload_hex)?;
        let signature: [u8; 64] = decode_hex_exact("zero_leak signature", signature_hex)?;
        let reply = ZeroLeakSeatReply { seat, round, payload, signature };
        let step = match coord.push_reply(reply) {
            Ok(step) => step,
            Err(FlowError::InvalidShareSignature(_)) => {
                // Ignore bad signature without aborting an active honest quorum (timeout/rotation handles a silent seat).
                return Ok(vec![alert("zero_leak_bad_reply_sig", format!("ignored invalid zero-leak reply signature from member {member} round {round}"))]);
            }
            Err(e) => {
                // Active SPDZ MAC or protocol error: clear session & last_msg, then rotate to a fresh quorum/slot.
                s.zero_leak = None;
                s.zero_leak_last_msg = None;
                s.zero_leak_retries = 0;
                let mut out = vec![alert("zero_leak_clearing_aborted", format!("batch {seq} zero-leak clearing aborted on member {member} round {round} slot {slot_idx}: {e:?}; rotating quorum"))];
                out.extend(self.try_open(c, wal)?);
                return Ok(out);
            }
        };
        match step {
            None => Ok(vec![]),
            Some(CoordStep::Broadcast { next_round, next_incoming }) => {
                let active_roster = coord.roster().to_vec();
                let active_slot = coord.slot_idx();
                let incoming_hex = hex::encode(next_incoming);
                let msg = WireMsg::ZeroLeakClearingRound {
                    seq,
                    batch_root_hex: batch_root_hex.to_string(),
                    roster: active_roster.clone(),
                    slot_idx: active_slot,
                    round: next_round,
                    incoming_hex,
                    public_hex: None,
                    batch_wire_hex: None,
                    lock_cert_hex: None,
                };
                s.zero_leak_retries = 0;
                s.zero_leak_last_msg = Some((active_roster.clone(), msg.clone()));
                Ok(active_roster.iter().map(|&seat| send(PeerId::Committee(u32::from(seat)), msg.clone())).collect())
            }
            Some(CoordStep::Finished { cert, .. }) => {
                s.zero_leak = None;
                s.zero_leak_last_msg = None;
                s.zero_leak_retries = 0;
                s.zero_leak_cert = Some(cert);
                self.try_open(c, wal)
            }
        }
    }

    /// Encode the witnesses only once the batch goes ahead. Even if one
    /// envelope opened earlier, include all members now present, in the
    /// same order as a fresh opening of the entire batch.
    fn witnesses(&self, s: Sealed) -> Shows {
        let tickets_hex = s.of.envelopes.iter().enumerate().map(|(i, e)| {
            let columns = &self.columns[&ticket_of(e)];
            hex::encode(tickets::Opening::encode(columns.values(), s.given.values().map(|r| &r[i])))
        }).collect();
        Shows { seal: s.seal.map(|(wire, _)| wire), tickets_hex }
    }

    /// What the locked batch in flight lacks to be opened, for whoever looks at a network that stands still: that so many members have answered does not say that what they gave opens it.
    fn shut(&self, c: &Common) -> Vec<String> {
        let Some(s) = self.flight.as_ref().filter(|f| f.p.lock.is_some()).and_then(|f| f.sealed.as_ref()) else { return vec![] };
        let mut out = vec![];
        if s.seal.is_none() {
            out.push(format!("no quorum has signed what it holds: members {:?} have", s.votes.seats()));
        }
        if s.of.sum.is_some() {
            let need = c.env.pool.as_ref().and_then(|p| p.flow_key.as_ref()).map_or(0, |k| k.sharing_degree() + 1);
            if !s.zero_leak_mode && s.share_count() < need {
                out.push(format!("{need} Flow seats open its private orders: {} from members {:?} are here", s.share_count(), s.shares.keys().collect::<Vec<_>>()));
            }
        }
        for (i, e) in s.of.envelopes.iter().enumerate() {
            let columns = self.columns.get(&ticket_of(e)).into_iter().flat_map(|k| k.values());
            out.extend(c.tickets.as_ref().and_then(|t| t.shut(e, columns, s.given.values().map(|r| &r[i]))));
        }
        out
    }

    /// Ask the other producers how the orders of the batch in flight are paid, once in a while; and for the batch as it was published, where L1 has settled it.
    fn ask_paid(&mut self, c: &mut Common) -> Effects {
        let Some(f) = self.flight.as_mut().filter(|f| f.paid_ms.is_none_or(|at| c.now_ms >= at + c.retry_ms())) else { return vec![] };
        f.paid_ms = Some(c.now_ms);
        let ask = WireMsg::FetchFlowPaid { seq: f.p.blind.lane.seq, batch_root_hex: hex::encode(f.root) };
        let mut out = if self.turn.is_some() { vec![to_all(BroadcastTarget::AllProducers, ask)] } else { vec![] };
        out.extend(self.ask_state(c));
        out
    }

    /// How this node's batch `seq` with the root `root` pays the orders of its sum, for a producer that asks.
    fn say_paid(&self, from: PeerId, seq: u64, root: &str) -> Result<Effects, String> {
        let Some(q) = self.behind.get(&seq) else { return Ok(vec![]) };
        if hex::encode(q.how.locked()?.0.root()) != root.to_ascii_lowercase() {
            return Ok(vec![]);
        }
        // A compact replay script can omit orders. Answer from the batch as sent to the members.
        let paid = PublicPart::from_bytes(q.how.public_hex.as_slice())?.flow_paid_hex;
        Ok(paid.map(|paid_hex| send(from, WireMsg::FlowPaidIs { seq, batch_root_hex: root.into(), paid_hex })).into_iter().collect())
    }

    /// Another producer's word of how the batch in flight pays its orders: this node opens the batch with it, and checks it as every node does.
    fn hear_paid(&mut self, c: &mut Common, wal: &mut Wal, seq: u64, root: &str, paid: wire::HexBytes) -> Result<Effects, String> {
        let asked = |f: &&mut Flight| f.p.blind.lane.seq == seq && f.paid_ms.is_some() && f.paid.is_none() && hex::encode(f.root) == root.to_ascii_lowercase();
        let Some(f) = self.flight.as_mut().filter(asked) else { return Ok(vec![]) };
        if let Err(why) = crate::inputs::one_payment(&paid) {
            // Another may say it as the members take it.
            return Ok(vec![alert("flow_not_paid", format!("another producer said how the orders of batch {seq} are paid: {why}"))]);
        }
        f.paid = Some(paid);
        self.try_open(c, wal)
    }

    /// Whether this node can say what becomes of the orders of the sum that `s` has. Whoever opened the sum can, for the clearing is a function of it and each owner settles its own; where a keeper pays them
    /// in the batch ([`crate::book::Env::keeps_caps`]) it has to have what pays each. All who can say the same, so each makes the same batch.
    fn pays(c: &Common, s: &Sealed) -> bool {
        s.of.sum.is_none() || !c.env.keeps_caps() || s.of.orders.iter().all(|o| c.env.flow_caps.contains_key(o))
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
            // The log has them as given before anybody gets one. Stop issuing
            // from any slab whose opening rule no longer holds under the current
            // stake weights (e.g. after an L1 conviction).
            if let Some(run) = self.stock.wants_if(t, epoch, |slab| c.slab_openable(seq, slab).is_ok())? {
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
    /// batches later, the word that a seat sends no key, or, where few are left, the word that the next are to be made. A slab that a member begins because the newest was made without it
    /// is no less urgent than one that follows a slab that is used up: every member of the newest may be needed to open an envelope, and one of them may be away.
    fn restocks(&self, c: &Common) -> bool {
        let (Some(t), epoch) = (&c.tickets, c.env.shares.epoch_of(self.head.seq)) else { return false };
        let is_due = |n| tickets::is_due(n, t.slab.tickets);
        c.slabs_for(&self.head).any(|k| k.epoch == epoch) || self.head.seats.waits(&c.env, epoch) || self.says_silent(c).is_some()
            || (self.stock.is_low(t, epoch) && self.stock.given(t, epoch).is_some_and(|g| is_due(g.1) && !is_due(self.head.seats.given_of(g.0))))
    }

    /// The seats that a ticket of the slab of `at` is sealed to now, and whose key of `at` is not here.
    fn lacks_of(&self, c: &Common, at: Ticket) -> Vec<usize> {
        let have = self.columns.get(&at);
        c.tickets.as_ref().into_iter().flat_map(|t| t.seats(at.0)).filter(|m| have.is_none_or(|h| !h.contains_key(m))).collect()
    }

    /// Whether the key of the ticket of `e` is here of every member that `e` is sealed to. One for other seats than its slab has holds nothing, and waits for no key.
    fn has_keys_for(&self, c: &Common, e: &SingleUseTicketEnvelope) -> bool {
        let have = self.columns.get(&ticket_of(e));
        c.tickets.as_ref().is_some_and(|t| t.sealed_to(e).is_none_or(|seats| have.is_some_and(|h| seats.iter().all(|i| h.contains_key(i)))))
    }

    /// Ask the members for their keys of `at` that are not here.
    fn ask_columns(&self, c: &Common, at: Ticket) -> Effects {
        self.lacks_of(c, at).into_iter().map(|m| send(PeerId::Committee(m as u32), WireMsg::FetchTicketColumn { slab: at.0, ticket: at.1, of: None })).collect()
    }

    /// A seat does not send its key of a ticket that somebody has waited for two retries long, though every other seat of the slab did. The members are asked for that key: who has it
    /// gives it, and the others ask the seat themselves ([`WireMsg::FetchTicketColumn`]). So this node has the key by them where the seat answers them and not it, and they have asked
    /// before it says in a batch that the seat is silent ([`Self::says_silent`]).
    fn finds_silent(&mut self, c: &Common) -> Effects {
        let waits = |a: &&(u64, Ticket, u64, [u8; 32])| c.now_ms.saturating_sub(a.2) >= 2 * c.retry_ms();
        let found = self.ticket_asks.iter().filter(waits).map(|a| (a.1, self.lacks_of(c, a.1))).find(|l| !l.1.is_empty()).map(|l| (l.0, l.1[0] as u32));
        match (found, self.silent) {
            (Some((at, seat)), Some(s)) if (s.0, s.1) == (at, seat) => vec![],
            (Some((at, seat)), _) => {
                self.silent = Some((at, seat));
                vec![to_all(BroadcastTarget::AllCommittee, WireMsg::FetchTicketColumn { slab: at.0, ticket: at.1, of: Some(seat) })]
            }
            (None, _) => {
                self.silent = None;
                vec![]
            }
        }
    }

    /// What the next batch says of a seat that sends no key ([`PublicPart::tickets_without`]), and the words that show it: as many members were asked for the key, and asked that seat in vain for
    /// [`tickets::SILENT_MS`], as the state takes. The slab's further tickets are then sealed to the other seats, and whoever waits is given one.
    fn says_silent(&self, c: &Common) -> Option<((u32, u32, u32), Vec<(u32, wire::HexBytes)>)> {
        let s = &self.head.seats;
        self.silent_words.iter().find_map(|(((slab, ticket), seat), (last, by))| {
            let word = (*slab, *ticket, *seat);
            let good = c.now_ms < last + 4 * c.round_ms && s.are_enough(&c.env, *slab, by.keys().copied()) && s.can_drop(&c.env, self.head.seq, word);
            good.then(|| (word, by.iter().map(|(i, s)| (*i, s.as_slice().into())).collect()))
        })
    }

    /// A member's word that a seat has not sent it the key of a ticket that somebody waits for, here or at another producer.
    fn on_silent(&mut self, c: &Common, from: PeerId, at: Ticket, seat: u32, member: u32, signature: &str) -> Result<Effects, String> {
        const MOST: usize = 64;
        if from != PeerId::Committee(member) {
            return Err("a member's word of a silent seat from somebody else".into());
        }
        // A seat that no batch can drop any more, or that the others would not bear to lose: there is nothing to say.
        if !self.head.seats.can_drop(&c.env, self.head.seq, (at.0, at.1, seat)) {
            return Ok(vec![]);
        }
        let signature: [u8; 64] = decode_hex_exact("a member's word of a silent seat", signature)?;
        if !self.head.seats.is_silent_word(&c.env, (at.0, at.1, seat), member, &signature) {
            return Err("not the member's word that the seat is silent".into());
        }
        self.silent_words.retain(|_, w| c.now_ms < w.0 + 4 * c.round_ms);
        if self.silent_words.len() < MOST || self.silent_words.contains_key(&(at, seat)) {
            let w = self.silent_words.entry((at, seat)).or_default();
            w.0 = c.now_ms;
            w.1.insert(member, signature);
        }
        Ok(vec![])
    }

    /// Ask the members that the tickets of the slab are sealed to for their word that `at` is the key `owner`'s, those that have not given it.
    fn ask_lease(&self, c: &Common, at: Ticket, owner: &[u8; 32]) -> Effects {
        let have = self.leases.get(&at).filter(|l| l.owner == *owner);
        let seats = c.tickets.iter().flat_map(|t| t.seats(at.0));
        let word = c.tickets.as_ref().and_then(|t| t.active_word(at, owner));
        let lacks = seats.filter(|m| have.is_none_or(|l| !l.signatures.iter().any(|s| s.0 as usize == *m))
            || word.is_some_and(|w| self.active.get(&at).is_none_or(|(tag, by)| *tag != w || !by.contains_key(&(*m as u32)))));
        lacks.map(|m| send(PeerId::Committee(m as u32), WireMsg::LeaseTicket { slab: at.0, ticket: at.1, owner_hex: hex::encode(owner) })).collect()
    }

    /// A member's word that the ticket `at` is the key's that asked for it here.
    fn on_leased(&mut self, c: &Common, from: PeerId, at: Ticket, member: u32, owner: &str, signature: &str, active: Option<&str>) -> Result<Effects, String> {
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
        if let Some(word) = t.active_word(at, &owner) {
            let Some(sig) = active.and_then(|s| decode_hex_exact("active seats", s).ok()) else { return Ok(vec![]) };
            if !t.members_of(at.0).and_then(|m| m.get(member as usize)).is_some_and(|key| signed_by(key, &word, &sig)) { return Ok(vec![]); }
            let (tag, by) = self.active.entry(at).or_default();
            if *tag != word { *tag = word; by.clear(); }
            by.insert(member, sig);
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
            out.push(to_all(BroadcastTarget::AllProducers, WireMsg::FetchTicketColumn { slab: at.0, ticket: at.1, of: None }));
        }
        out
    }

    /// The seats that `e` is sealed to and that have said nothing here for a while, where those that are left are too few to open it. None where it is sealed to every member: then whoever locks a
    /// batch opens it ([`tickets::opens`]). An envelope of a slab that is without a seat may be locked with that seat's vote, and by others than those that open it.
    fn silent_openers(&self, c: &Common, e: &SingleUseTicketEnvelope) -> Vec<u32> {
        let Some((s, (plan, _))) = c.tickets.as_ref().and_then(|t| t.slab_of(e.slab_id).zip(t.opening(e))) else { return vec![] };
        let seats = plan.columns;
        let all = seats.len();
        let answers = |i: &u32| self.heard.get(i).is_some_and(|at| c.now_ms <= at + 2 * c.retry_ms() + c.round_ms);
        let silent: Vec<u32> = seats.into_iter().map(|i| i as u32).filter(|i| !answers(i)).collect();
        if all == s.roots.len() || all - silent.len() >= plan.threshold { vec![] } else { silent }
    }

    /// Whether `a` is an envelope that nothing opens yet, since a member's key of its ticket is not here, or since too few of those that it is sealed to answer. It is in no batch before: one that is
    /// locked and that nobody opens holds up every batch after it. What asks for the key, or what its sender is told when it does not come.
    fn lacks_keys(&mut self, c: &Common, a: &MempoolAction) -> Option<Result<Effects, String>> {
        let (t, e) = c.tickets.as_ref().zip(envelope_of(a))?;
        let of = ticket_of(&e);
        let silent = self.silent_openers(c, &e);
        if !t.names(&e, c.env.shares.epoch_of(self.head.seq)) || self.is_used(of) || self.has_keys_for(c, &e) && silent.is_empty() {
            self.lacks.remove(&of);
            return None;
        }
        let at = self.lacks.entry(of).or_insert((c.now_ms, 0));
        if c.now_ms.saturating_sub(at.0) >= MOST_ASKED_MS {
            self.lacks.remove(&of);
            if !silent.is_empty() {
                return Some(Err(format!("the envelope under ticket {} is sealed to members of whom too few answer, {silent:?} among them, and nobody could open it. It is in no batch: send it again when they are back", of.1)));
            }
            return Some(Err(format!("a member did not send its key of ticket {}, without which nothing opens it. It is in no batch: send it again", of.1)));
        }
        if at.1 != 0 && c.now_ms.saturating_sub(at.1) < c.retry_ms() {
            return Some(Ok(vec![]));
        }
        at.1 = c.now_ms.max(1);
        let mut asks = self.ask_opening(c, of);
        // Whoever answers this is there.
        asks.extend(silent.iter().map(|m| send(PeerId::Committee(*m), WireMsg::FetchTicketColumn { slab: of.0, ticket: of.1, of: None })));
        Some(Ok(asks))
    }

    fn keep_column(&mut self, at: Ticket, k: SingleUseTicketColumn) -> bool {
        let mut sealed = self.flight.as_mut().and_then(|f| f.sealed.as_mut());
        while self.columns.len() >= MOST_COLUMNS && !self.columns.contains_key(&at) {
            if let Some((old, _)) = self.columns.pop_first() && let Some(s) = sealed.as_deref_mut() {
                s.opening.evicted(old, &s.of.envelopes);
            }
        }
        let columns = self.columns.entry(at).or_default();
        if columns.get(&k.member) == Some(&k) {
            return false;
        }
        let member = k.member;
        let replaced = columns.insert(member, k).is_some();
        sealed.is_some_and(|s| s.opening.received(at, member, replaced))
    }

    fn on_column(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, at: Ticket, column: &[u8]) -> Result<Effects, String> {
        let (t, mut r) = (c.tickets.as_ref().ok_or("no tickets here")?.clone(), BinReader::new(column));
        let k = tickets::read_column(&mut r).filter(|_| r.is_empty()).ok_or("not a ticket's key")?;
        let asked_for = matches!(from, PeerId::Producer(_)) || self.lacks.contains_key(&at)
            || self.flight.as_ref().and_then(|f| f.sealed.as_ref()).is_some_and(|s| s.opening.positions.contains_key(&at))
            || self.ahead(c).contains(&at) || self.ticket_asks.iter().any(|a| a.1 == at);
        if !asked_for {
            return Ok(vec![]);
        }
        if !t.is_key(at, &k) {
            return Err("not a member's key of the ticket".into());
        }
        let ready = self.keep_column(at, k);
        let mut out = self.answer_tickets(c, at);
        if ready {
            out.extend(self.try_open(c, wal)?);
        }
        Ok(out)
    }

    /// Tell whoever asked for `at`, when the key of it is here of every member that the slab's tickets are sealed to now. Those keys are told, and no others: an envelope for more seats would
    /// wait for a seat that a batch dropped.
    fn answer_tickets(&mut self, c: &Common, at: Ticket) -> Effects {
        let Some(t) = &c.tickets else { return vec![] };
        let mut out = vec![];
        // Until L1 has the entry of a slab's committee nobody could see whose the slab is, and no batch of that epoch is made.
        let Some(epoch) = t.slab_of(at.0).map(|s| s.epoch).filter(|e| c.leads_to(*e)) else { return vec![] };
        if let Some(all) = self.columns.get(&at).filter(|k| t.seats(at.0).all(|i| k.contains_key(&i))) {
            if !self.ticket_asks.iter().any(|a| a.1 == at) {
                return out;
            }
            // As many members as open an envelope say that the ticket is its asker's: before that it is told to nobody, since nobody would seal under it.
            let Some(lease) = self.leases.get(&at).filter(|l| t.leased(at, l)).cloned() else { return out };
            let mut proof = None;
            if let Some(word) = t.active_word(at, &lease.owner) {
                let Some((_, by)) = self.active.get(&at).filter(|(tag, _)| *tag == word) else { return out };
                if !self.head.seats.are_enough(&c.env, at.0, by.keys().copied()) { return out; }
                proof = Some(by.iter().map(|(member, sig)| json!({ "member": member, "signature": hex::encode(sig) })).collect::<Vec<_>>());
            }
            self.leases.remove(&at);
            self.active.remove(&at);
            let all: Vec<_> = t.seats(at.0).filter_map(|i| all.get(&i).cloned()).collect();
            let (now, wait): (Vec<_>, Vec<_>) = std::mem::take(&mut self.ticket_asks).into_iter().partition(|a| a.1 == at);
            self.ticket_asks = wait;
            if self.turn.is_some() && !now.is_empty() {
                // Any of the others may be the one that opens what is sealed with it.
                out.extend(all.iter().map(|k| to_all(BroadcastTarget::AllProducers, tickets::column_msg(k))));
            }
            out.extend(now.into_iter().map(|a| reply(a.0, t.told_to(at, &all, c.walk(epoch), &lease).map(|mut v| {
                if let Some(p) = &proof { v["lease"]["active"] = json!(p); }
                v
            }))));
        }
        out
    }

    fn slot_plan(&self, c: &Common) -> Option<slots::windows::Plan> {
        let next = self.head.seats.slot_windows.last().map_or(1, |w| w.id.saturating_add(1));
        c.windows.proposal(c.slots.as_ref()?, self.before(c).1, next)
    }

    /// Whether to close the draft now: a while after the first request, and when the holders of tickets have used them or had a round's
    /// time to; and one with nothing to do settles an empty batch
    /// when L1 has waited for half of the time after which the vault may be wound out. A batch is the block of a slot, so there is one a slot.
    fn due(&mut self, c: &mut Common) -> bool {
        let Some(d) = &self.draft else { return false };
        let waits_draw = self.head.agents.values().any(|a| a.agent.awaits().is_some_and(|w| w > self.head.ledger.slot));
        let some = self.is_bare() || !d.is_empty() || !self.reservations.is_empty() || !self.blind.is_empty() || c.gifts_for(&self.head).next().is_some() || self.restocks(c) || self.slot_plan(c).is_some() || waits_draw;
        let quiet = c.l1.as_ref().is_some_and(|l| {
            let half = l.freezes_after().map(|at| l.last_settled_slot + (at - l.last_settled_slot) / 2);
            half.is_some_and(|at| c.l1_slot >= at) && self.behind.is_empty() && l.seq == self.head.seq
        });
        let holders = self.last.as_ref().map_or(0, |l| l.0.next.len());
        let pays = self.pays_its_way(c);
        let late = self.behind.len() >= MOST_UNSETTLED || !c.numbered(self.head.seq) || self.lacks_heirs(c);
        if late || !(some || quiet) || c.waits_for_keys(&self.head) || Self::slot(c).is_none_or(|now| now <= self.head.tip.slot) {
            return false;
        }
        let age = c.now_ms - *self.since.get_or_insert(c.now_ms);
        // While L1 is behind, a batch more only waits there: the more that do, the longer this one takes in what comes.
        let gather = c.gather_ms.saturating_mul(1 + self.behind.len() as u64).min(MOST_GATHERED_MS.max(c.gather_ms));
        if !self.full && age < if holders > self.blind.len() { c.round_ms.max(gather) } else { gather } {
            return false;
        }
        // One that keeps the vault from being wound out is this operator's own.
        quiet || self.purse.as_mut().is_none_or(|p| p.batch(c.now_ms, pays))
    }

    /// Whether the batch of this draft takes nothing out of the purse: somebody pays for its settling, or the vault asks for it.
    fn pays_its_way(&self, c: &Common) -> bool {
        let paid = self.purse.as_ref().zip(self.draft.as_ref()).is_some_and(|(p, d)| p.pays(d.items(), c.env.draws(&self.head.ledger)));
        // The vault takes no batch that leaves an entry behind which is over its window, so a queue that is too long for one batch by then would stop it for good. The purse has half of the window to
        // give, and the other half is for the batches that this takes and for whatever keeps this node away (Lean `Boundary.the_other_half_is_time`).
        paid || c.l1.as_ref().is_some_and(|l| l.waited(self.head.ledger.inbox, c.l1_slot).is_some_and(|w| w >= (l.window / 2) as i64))
    }

    /// Whether this would be the last batch of its epoch, and members whose keys of the next one are not here may still send them. For a quorum it waits, for nobody could go on; for the others for a
    /// while: who is not among them has no part in the next epoch's first tickets, which are made of the others ([`crate::book::Seats::take_slabs`]).
    fn lacks_heirs(&mut self, c: &Common) -> bool {
        // The last batch of an epoch hands the vault to the keys that the state has before it, so those are in the one before.
        if let Some(s) = c.env.seated.as_ref().filter(|s| s.closes(self.head.seq + 1) || s.closes(self.head.seq)) {
            let next = s.shares.epoch_of(self.head.seq) + 1;
            let told = |i: u32| s.closes(self.head.seq + 1) && c.told_steps.contains_key(&(next, i));
            let (ready_ok, there, all) = self.head.seats.key_ready_ok(&c.env, next, told);
            let since = *self.steps_ms.get_or_insert(c.now_ms);
            if !ready_ok || s.closes(self.head.seq + 1) && there < all && c.now_ms < since + HEIRS_ROUNDS * c.round_ms {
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
        let next_roster = self.head.seats.roster(&c.env, next);
        let next_n = next_roster.committee_size as usize;
        let there = (0..next_roster.committee_size).filter(|i| self.head.seats.has(next, *i) || c.told.contains_key(&(next, *i))).count();
        let (next_stakes, next_passive) = self.head.seats.stakes_of(&c.env, next);
        let stake_ok = if next_stakes.is_empty() && next_passive == 0 {
            there >= next_roster.quorum as usize
        } else {
            let ready_stake: u64 = (0..next_roster.committee_size)
                .filter(|i| self.head.seats.has(next, *i) || c.told.contains_key(&(next, *i)))
                .map(|i| if next_stakes.is_empty() { 1 } else { next_stakes[i as usize] })
                .fold(0u64, |acc, w| acc.saturating_add(w));
            let active_total: u64 = if next_stakes.is_empty() { next_n as u64 } else { next_stakes.iter().fold(0u64, |acc, &w| acc.saturating_add(w)) };
            active_total.checked_add(next_passive).is_some_and(|total| dsig_solana_wire::finality::quorum(ready_stake, total))
        };
        // The first tickets of that epoch are theirs too, and whoever is not here by then has no keys of them.
        let slabs = c.tickets.is_none() || (0..next_roster.committee_size).all(|i| self.head.seats.has_slab_of(next, i) || c.told_slabs.values().any(|k| (k.epoch, k.member) == (next, i)));
        !stake_ok || ((there < next_n || !slabs) && c.now_ms < since + HEIRS_ROUNDS * c.round_ms)
    }

    /// The ledger's slot, by L1's clock.
    fn slot(c: &Common) -> Option<u64> {
        c.l1.as_ref()?.slot_at(c.l1_slot)
    }

    /// Make the batch of `public` with nothing sealed in it, and see that it can be proved, and that the members make the same one.
    fn rehearse(&self, c: &mut Common, public: &PublicPart) -> Result<Assembled, String> {
        #[cfg(test)]
        if self.spoils.is_some_and(|spoils| spoils(public)) {
            return Err("it is spoiled".into());
        }
        #[cfg_attr(not(test), allow(unused_mut))]
        let mut a = assemble(&mut c.env, &self.head, public, &[], true)?;
        a.provable(&mut c.env, public)?;
        #[cfg(test)]
        if self.spoils_replay.is_some_and(|spoils| spoils(public))
            && let Some(b) = a.data.first_mut()
        {
            *b ^= 1;
        }
        a.replays(&mut c.env, &self.head, public, &[], c.manifest.whole_every)?;
        Ok(a)
    }

    /// The draft as the public part of the next batch, in the slot that `by` won where there are many producers, with its first `items` actions and its first `entries` of L1's queue.
    fn public(&self, c: &Common, by: Option<u64>, items: usize, entries: usize) -> Result<PublicPart, String> {
        let items = self.draft.as_ref().ok_or("no draft")?.items()[..items].to_vec();
        let deposits: Vec<_> = c.l1.iter().flat_map(|l| &l.pending_deposits).filter(|x| x.index >= self.head.ledger.inbox).take(entries).map(|d| Ok((d.since, d.to_entry()?))).collect::<Result<_, String>>()?;
        let (tickets_without, silent_words) = self.says_silent(c).unzip();
        Ok(PublicPart {
            slot: by.or_else(|| Self::slot(c)).ok_or("the ledger has not begun")?,
            inbox: self.head.ledger.inbox,
            sealed_slots: deposits.iter().filter(|d| d.1.is_sealed()).map(|d| d.0).collect(),
            windows: self.windows.clone(),
            deposits: deposits.iter().map(|d| d.1.to_bytes().into()).collect(),
            tables: c.env.tables_in(&items),
            items,
            prices: [self.prices.byte, self.prices.bit, self.prices.margin],
            keys: c.told.iter().filter(|(k, _)| !self.head.seats.has(k.0, k.1)).map(|(_, r)| wire::encode_registration(r).into()).collect(),
            seats: c.gifts_for(&self.head).map(|g| g.to_bytes().into()).collect(),
            window_roots: c.told_windows.values().filter(|k| self.head.seats.takes_window(&c.env, self.head.seq, k)).map(|k| k.to_bytes().into()).collect(),
            step_keys: c.told_steps.values().filter(|k| self.head.seats.takes_step(&c.env, self.head.seq, k)).map(|k| k.to_bytes().into()).collect(),
            rotation: self.head.seats.rotation(&c.env, self.head.seq)?,
            slot_window: self.slot_plan(c),
            slabs: c.slabs_for(&self.head).map(|k| k.to_bytes().into()).collect(),
            tickets_given: c.tickets.as_ref().and_then(|t| self.stock.given(t, c.env.shares.epoch_of(self.head.seq))).filter(|g| g.1 > self.head.seats.given_of(g.0)),
            tickets_without,
            silent_words: silent_words.unwrap_or_default(),
            ..PublicPart::default()
        })
    }

    /// Make the draft the next batch, with the public part `public` ([`Self::inputs`]), in the slot that `by` won where there are many producers. Who waits for it stays in `waiting`. A locked batch
    /// is one that everybody goes on from, so one that could not be proved is not proposed: `None`, and what spoils it is left out of the next draft ([`Self::take_apart`]).
    ///
    /// It is made here with everything that it has sealed still shut, which is the batch as the members vote on it. What its lock opens is run when it is opened.
    fn close(&mut self, c: &mut Common, by: Option<u64>, view: Option<u32>, public: PublicPart, out: &mut Effects) -> Result<Option<Proposal>, String> {
        let d = self.draft.as_mut().ok_or("no draft")?;
        if std::env::var_os("SSQ_PROOF_BUDGET").as_deref() == Some(std::ffi::OsStr::new("1")) {
            let private = !self.blind.is_empty() || public.sealed() || public.opens();
            let _ = d.write_proof_budget(&c.env, private, &mut std::io::stderr());
        }
        let (items, entries) = (d.items().len(), d.deposits());
        let made = self.rehearse(c, &public);
        #[cfg(debug_assertions)]
        let public = self.bends.map_or(public.clone(), |how| {
            let mut p = public.clone();
            how(&mut p);
            p
        });
        let shows = self.keys_with(c, &public)?;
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
        if !self.blind.is_empty() && self.blind_round != Some(round) {
            return Err(format!("stale lane-bound sealed orders for batch {}, round {round}", self.head.seq));
        }
        let named = by.map_or(digest, |slot| proposed_by(&digest, &self.me(), slot, view));
        let lane = c.com.lane(self.head.seq, round);
        let (blind, availability) =
            BlindBatch::new(lane, prev, pair, self.blind.values().cloned().collect(), self.reservations.clone(), named).map_err(why)?;
        let p = Proposal { round, blind, availability, public: public.into(), shows, polka: None, lock: None };
        (self.draft, self.since) = (None, None);
        self.blind.clear();
        self.blind_round = None;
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
        for w in self.unmade(out) {
            match entry {
                Some(_) => self.queue.push_back(w),
                None => out.extend(tell(w.req_id, Err(format!("no batch can be made now: {why}")))),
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
        self.queue.extend(again);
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
    fn launch(&mut self, c: &mut Common, wal: &mut Wal, p: Proposal, waiting: Vec<Waiting>) -> Result<Effects, String> {
        let public = PublicPart::from_bytes(p.public.as_slice())?;
        let f = Self::flight(c, p, public, None, waiting)?;
        let p = &f.p;
        let first = if p.lock.is_some() { p.locked(f.sealed.is_some())? } else { p.msg(&c.com.lane(p.blind.lane.seq, p.round))? };
        // A member that was away needs the lock before, or it cannot check this batch.
        let before = self.last.as_ref().filter(|_| p.lock.is_none()).map(|(b, l)| Self::release_msg(b, l, None)).transpose()?;
        let mut out: Effects = before.into_iter().chain([first]).map(|m| to_all(BroadcastTarget::AllCommittee, m)).collect();
        for o in p.blind.ticketed() {
            out.extend(self.fetch(c, p.blind.lane.seq, p.blind.lane.round, o.ticket));
        }
        self.keep_keys(c, &p.shows);
        // One from the log that was locked before this node stopped: what it has sealed is in no other batch, whether or not the log had that as well.
        let sealed = (f.p.lock.is_some() && f.public.sealed()).then(|| {
            (f.public.summed(), f.public.open_tickets.iter().map(|n| tickets::place(*n)).collect())
        });
        let seq = f.p.blind.lane.seq;
        c.clear_sealed_replies();
        self.flight = Some(f);
        if let Some((orders, tickets)) = sealed {
            self.are_spent(wal, seq, orders, tickets)?;
        }
        out.extend(self.drive_tibe(c)?);
        Ok(out)
    }

    fn flight(c: &Common, p: Proposal, public: PublicPart, block: Option<Block>, waiting: Vec<Waiting>) -> Result<Flight, String> {
        let polkas = p.polka.iter().map(|q| (q.ballot.lane.round, q.clone())).collect();
        let sealed = Sealed::of(c, p.blind.lane.seq, p.public.as_slice(), &public)?;
        let tibe = (c.tibe.is_some() && p.blind.slotted().next().is_some()).then(|| TibeFlight::new(p.blind.lane.seq));
        let lock_stakes = if c.chain.is_some() && sealed.is_none() {
            p.lock.as_ref().and_then(|lock| {
                let w = c.weighed_then(p.blind.lane.seq)?;
                prover_market::lock_stakes(&w, lock.votes.iter().map(|(tick, _)| tick.member)).ok()
            })
        } else {
            None
        };
        Ok(Flight { root: p.blind.root(), lock_stakes, payees: c.roster.clone(), p, public, round_ms: c.now_ms, sent_ms: c.now_ms, tally: Tally { polkas, ..Tally::default() }, block, releases: BTreeMap::new(), slot_keys: BTreeMap::new(), tibe, sealed, paid: None, paid_ms: None, waiting })
    }

    /// What shows the members the lock of `b`. With the batch's public part where it has something sealed: by it they give what opens that.
    fn release_msg(b: &BlindBatch, lock: &BlindCert, public: Option<wire::PayloadBytes>) -> Result<WireMsg, String> {
        Ok(WireMsg::RequestTicketRelease { batch_wire_hex: hex::encode(encode_blind_batch(b)), lock_cert_hex: hex::encode(encode_blind_cert(lock)?), public_hex: public })
    }

    /// Send again what was not answered, and begin another round when this one had its time.
    ///
    /// A quorum's prevotes carry the same batch into the next round.
    /// Otherwise a missed list can require a new batch, in a fresh lane.
    fn press(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let mut out = self.try_open(c, wal)?;
        let Some(f) = &self.flight else { return Ok(out) };
        if c.now_ms.saturating_sub(f.sent_ms) < c.retry_ms() {
            return Ok(out);
        }
        let over = f.p.lock.is_none() && c.now_ms >= f.round_ms + c.round_ms && f.p.round + 1 < c.manifest.max_rounds;
        if over && f.tally.polkas.is_empty() && f.p.polka.is_none() {
            // The members refuse a batch that leaves out a list of theirs, or an entry that they could open. What this node learned since it made the batch goes into another.
            let lacks_list = self.lists.counts().contains_key(&self.head.seq) && self.lists.check(&mut c.env, Some(&self.head), self.head.seq, &f.public).is_err();
            // A plain proposal can still be refused for an entry a member has long been
            // able to open. Resend it while the keys are missing. Spend the last fresh
            // round only when we can change the openings. The logged round survives restart.
            let save_last = self.turn.is_none() && f.p.round + 2 == c.manifest.max_rounds
                && u64::from(f.p.round) >= super::forced::BARE_FROM && f.public.items.is_empty() && !f.public.sealed();
            if lacks_list || !self.head.sealed.is_empty() && (!save_last || c.replace_for_openings(&self.head, &f.public)) {
                let f = self.flight.take().expect("an unsealed proposal");
                self.replacement = Some((self.head.seq, f.p.round + 1));
                self.offered.1.clear();
                self.made = None;
                self.reservations = f.p.blind.next;
                // The public actions survive a WAL restart even though RPC
                // waiters do not. A ciphertext signed for the old lane cannot move.
                if f.waiting.is_empty() {
                    self.queue.extend(f.public.items.into_iter().map(|i| Waits::new((None, i.action))));
                }
                for w in f.waiting {
                    self.unpromise(&w);
                    if w.item.is_none() {
                        out.extend(tell(w.req_id, Err("the sealed round ended without a quorum".into())));
                    } else if w.own.is_none() {
                        self.queue.push_back(Waits::again(w));
                    }
                }
                self.begin(c)?;
                out.extend(self.take_listed(c)?);
                return Ok(out);
            }
        }
        if let (true, Some(polka)) = (over, f.tally.polkas.last_key_value()) {
            let p = Proposal { round: f.p.round + 1, polka: Some(polka.1.clone()), ..f.p.clone() };
            self.log(c, wal, &p)?;
            let f = self.flight.as_mut().expect("a flight");
            (f.p, f.round_ms) = (p, c.now_ms);
        }
        let f = self.flight.as_mut().expect("a flight");
        f.sent_ms = c.now_ms;
        let late = self.turn.is_some() && f.p.lock.is_some() && c.now_ms >= f.round_ms + 2 * c.round_ms;
        if late && c.last_settled().is_some_and(|l| l >= self.head.seq) {
            out.extend(self.ask_state(c));
        }
        let f = self.flight.as_mut().expect("a flight");
        let all = |m| to_all(BroadcastTarget::AllCommittee, m);
        if f.p.lock.is_some() {
            // A public part with orders in it is megabytes: whoever gave all that it has to give is not sent it again.
            let (msg, asked) = (f.p.locked(f.sealed.is_some())?, f.sealed.as_ref().map(|s| (0..c.roster.len() as u32).filter(|i| !s.has(*i)).collect::<Vec<_>>()));
            match asked {
                Some(l) => out.extend(l.into_iter().map(|i| send(PeerId::Committee(i), msg.clone()))),
                None => out.push(all(msg)),
            }
            let tickets: Vec<Ticket> = f.sealed.iter().flat_map(|s| s.of.envelopes.iter().map(ticket_of)).collect();
            let l = f.p.blind.lane;
            for t in f.p.blind.tickets() {
                out.extend(self.fetch(c, l.seq, l.round, t));
            }
            // Another producer may have given a ticket of an envelope in it, and this one lack a member's key of that.
            for at in tickets {
                out.extend(self.ask_opening(c, at));
            }
            out.extend(self.drive_tibe(c)?);
            let mut rotate = false;
            if let Some(s) = self.flight.as_mut().and_then(|f| f.sealed.as_mut())
                && s.zero_leak_mode
                && s.of.sum.is_some()
                && s.zero_leak_cert.is_none()
            {
                if let (Some(coord), Some((roster, msg))) = (&s.zero_leak, &s.zero_leak_last_msg) {
                    if s.zero_leak_retries < 2 {
                        s.zero_leak_retries += 1;
                        let waiting: Vec<u16> = roster.iter().copied().filter(|&seat| !coord.has_reply(seat)).collect();
                        out.extend(waiting.into_iter().map(|seat| send(PeerId::Committee(u32::from(seat)), msg.clone())));
                    } else {
                        for &seat in roster {
                            if !coord.has_reply(seat) {
                                s.zero_leak_faulted.insert(seat);
                            }
                        }
                        s.zero_leak = None;
                        s.zero_leak_last_msg = None;
                        s.zero_leak_retries = 0;
                        rotate = true;
                    }
                } else if s.seal.is_some() {
                    rotate = true;
                }
            }
            if rotate {
                out.extend(self.try_open(c, wal)?);
            }
            return Ok(out);
        }
        // A member that was away needs the lock before, or it cannot check this batch.
        if let Some((b, l)) = &self.last {
            out.push(all(Self::release_msg(b, l, None)?));
        }
        out.push(all(f.p.msg(&c.com.lane(f.p.blind.lane.seq, f.p.round))?));
        c.clear_sealed_replies();
        for p in f.tally.polkas.values() {
            out.push(all(WireMsg::PolkaReached { polka_cert_hex: hex::encode(encode_blind_cert(p)?) }));
        }
        out.extend(self.drive_tibe(c)?);
        Ok(out)
    }

    // --- Many producers ---

    /// Draw in the slot that has begun, and make a block if it is won: on the tip this node holds, locked or not.
    fn in_turn(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let (Some(t), Some(k)) = (&mut self.turn, &c.chain) else { return Ok(vec![]) };
        if t.making.is_some() || !c.numbered(k.next_seq()) || c.l1.is_none() || k.first() > self.head.seq {
            return Ok(vec![]);
        }
        let mut out = vec![];
        if let Some(clock) = c.manifest.two_gear {
            let Some(number) = k.voting() else { return Ok(out) };
            if k.done() < number || self.head.seq < number { return Ok(out); }
            // Process recovery proposals (`offer.tip.is_some()`) before both the
            // L1 slot gate and the idle early return: replay signs no new slot and
            // an otherwise idle restarted leader may hold the report quorum proving
            // that a prior fast or lottery candidate must be replayed.
            if let Some(offer) = t.clock.offer(c, number, &self.key)
                && offer.tip.is_some()
                && t.asked.as_ref().is_none_or(|a| a.number != number || a.round < offer.view)
            {
                let round = offer.view;
                let root = offer.tip.expect("checked tip");
                // Replay the entire checked value, never regenerate the
                // body, take a new encryption lane, or sign another slot.
                let batch = k.any(&root).ok_or("missing view candidate")?.batch;
                t.proof = Some(super::wish::prove(c, number, round, root, offer.reports, &self.key)?);
                if let Some(p) = &offer.polka && let Some(k) = &mut c.chain {
                    let _ = k.prefer(p)?;
                }
                let polkas = offer.polka.into_iter().map(|p| (p.ballot.lane.round, p)).collect();
                let asked = Asked { number, round, block: root, batch, tally: Tally { polkas, ..Default::default() },
                    since_ms: c.now_ms, sent_ms: c.now_ms, sent: 0 };
                out.extend(self.ask(c, asked)?);
                return Ok(out);
            }
            let Some(slot) = k.slot(c.l1_slot) else { return Ok(out) };
            let growing = k.next_seq() > number;
            let pending = k.pending_fast().map(|b| (b.slot(), b.fast_view.unwrap()));
            // An unlocked payload is still work. Only the first block of
            // the suffix can carry it. An orphan empty suffix alone never
            // starts the lottery or keeps it running.
            let outstanding = growing && (k.empty_at(number).is_none()
                || !self.queue.is_empty() || !self.checking.is_empty()
                || c.l1.as_ref().is_some_and(|l| l.deposits_total_count > self.head.ledger.inbox));
            if !growing {
                self.drop_stale_blind(c, &mut out)?;
                if self.draft.is_some() {
                    out.extend(self.take_listed(c)?);
                }
            }
            let work = self.has_some(c);
            let pays = self.pays_its_way(c);
            // Nobody pays for what waits, and this producer has given the batches that it gives: the lottery makes this one, as often as it makes any.
            let given_out = !pays && pending.is_none() && self.purse.is_some_and(|p| p.left(c.now_ms).0 == 0);
            let k = c.chain.as_ref().expect("producer chain");
            let t = self.turn.as_mut().expect("producer turn");
            if !outstanding && pending.is_none() && !work && k.polka().is_none() && !growing {
                t.demand = None;
                return Ok(out);
            }
            // Who pays while a batch waits for the lottery does not wait with it.
            if t.demand.is_none_or(|d| d.0 != number) || t.given_out && !given_out {
                t.demand = Some((number, slot, c.now_ms));
            }
            t.given_out = given_out;
            let (_, began, _) = t.demand.unwrap();
            if !given_out || growing || k.polka().is_some() || pending.is_some() {
                out.extend(t.clock.demand(c, number, t.me, &self.key));
            }
            let fallback = began.saturating_add(if given_out { 0 } else { clock.stall_slots });
            let fresh_offer = t.clock.offer(c, number, &self.key)
                .filter(|offer| offer.tip.is_none() && t.asked.as_ref().is_none_or(|a| a.number != number || a.round < offer.view));
            if let Some(offer) = fresh_offer
                && let Some(view) = offer.view.checked_sub(1).and_then(|v| u32::try_from(v).ok())
            {
                let round = offer.view;
                let can_propose = !growing && work && !given_out && self.head.seq == number && self.flight.is_none()
                    && self.behind.len() < MOST_UNSETTLED && k.polka().is_none() && !t.draws.past(slot)
                    && slot > k.tip().summary.global_slot && pending.is_none_or(|(s, v)| s < slot && v < view)
                    && t.proposed.is_none_or(|was| was < (number, view)) && t.mine.is_none()
                    && k.of_number(number) < usize::from(c.manifest.max_rounds);
                if can_propose
                    && let Some(p) = self.prepare_block(c, wal, slot, Some(view), &mut out)?
                {
                    let body = Body { blind: p.blind, availability: p.availability, public: p.public, shows: p.shows };
                    let k = c.chain.as_mut().expect("producer chain");
                    let t = self.turn.as_mut().expect("producer turn");
                    t.draws.after(slot);
                    let b = k.fast_block(&self.key, slot, view, &body.blind, PublicPart::digest(&body.public));
                    match b {
                        Ok(block) => {
                            t.proposed = Some((number, view));
                            t.proof = Some(super::wish::prove(c, number, round, block.header.root(), offer.reports, &self.key)?);
                            if let Some(p) = &mut self.purse {
                                p.batch(c.now_ms, pays);
                            }
                            let waiting = std::mem::take(&mut self.waiting);
                            out.extend(self.broadcast_block(c, wal, block, Some(body), waiting)?);
                        }
                        Err(e) => {
                            let again = self.unmade(&mut out);
                            self.queue.extend(again);
                            out.push(alert("producer", e));
                        }
                    }
                    return Ok(out);
                }
            }
            if !growing && slot < fallback { return Ok(out); }
            // No back-drawing into the fast rounds. Once the first VRF
            // block is held, only VRF wins can add to the unlocked suffix.
            if !growing {
                self.turn.as_mut().expect("producer turn").draws.after(fallback.saturating_sub(1));
            }
        }
        let k = c.chain.as_ref().expect("producer chain");
        let t = self.turn.as_mut().expect("producer turn");
        if let Some(win) = k.draw(&mut t.draws, c.l1_slot) {
            out.extend(self.block_of(c, wal, win)?);
        }
        Ok(out)
    }

    /// Make the block of a slot that was won, with what was sent if the block before is locked and this node has opened it. What the batch has sealed is in it shut: the lock opens it.
    fn block_of(&mut self, c: &mut Common, wal: &mut Wal, win: Win) -> Result<Effects, String> {
        let mut out = vec![];
        if c.chain.as_ref().and_then(|k| k.polka()).is_some_and(|(_, b)| b.fast_view.is_some()) {
            // The lock may still be for the scheduled batch. Neither put
            // its sealed orders in a second batch nor discard its waiters.
            return self.forge(c, win, None);
        }
        if self.level(c) && self.turn.as_ref().is_some_and(|t| t.mine.is_some()) {
            let again = self.unmade(&mut out);
            self.queue.extend(again);
        }
        let p = self.prepare_block(c, wal, win.slot, None, &mut out)?;
        out.extend(self.forge(c, win, p)?);
        Ok(out)
    }

    /// Whether any `SealedGgEnvelope` sitting in the current draft can no
    /// longer be opened under the current stake weights (for instance, after an
    /// L1 conviction).
    fn has_unopenable_envelope(&self, c: &Common) -> bool {
        self.waiting.iter().any(|w| {
            envelope_of(&w.action).is_some_and(|e| {
                c.tickets.as_ref().is_none_or(|t| t.opening(&e).is_none())
                    || c.check_envelope_openable(self.head.seq, &e, false).is_err()
            })
        })
    }

    /// If `self.round(c)` advanced after a lane-bound sealed order entered
    /// `self.blind` (for example, a view-0 proposal arrived before view-1
    /// prepares a fresh block), or an L1 conviction invalidated an envelope
    /// already in `self.waiting`, rebuild the draft so stale or unopenable
    /// items are rejected cleanly with an error to their sender.
    fn drop_stale_blind(&mut self, c: &mut Common, out: &mut Effects) -> Result<(), String> {
        if (!self.blind.is_empty() && self.blind_round != Some(self.round(c))) || self.has_unopenable_envelope(c) {
            let again = self.unmade(out);
            self.queue.extend(again);
            out.extend(self.take(c)?);
        }
        Ok(())
    }

    fn prepare_block(&mut self, c: &mut Common, wal: &mut Wal, slot: u64, view: Option<u32>, out: &mut Effects) -> Result<Option<Proposal>, String> {
        // More blocks for this number than rounds: its orders would have the keys of another's.
        let rounds = c.chain.as_ref().is_some_and(|k| k.of_number(self.head.seq) < usize::from(c.manifest.max_rounds));
        let mut p = None;
        if self.level(c) && rounds && self.flight.is_none() && self.behind.len() < MOST_UNSETTLED {
            self.drop_stale_blind(c, out)?;
            // [`Self::follow`] has said what is wrong with a draft that cannot be made.
            out.extend(self.take(c).unwrap_or_default());
            if self.draft.is_some() {
                out.extend(self.take_listed(c)?);
            }
            let pending = self.checking.values().filter_map(|w| listed(&w.action).ok()).any(|e| self.offered.1.contains(&e.digest));
            // While a window's keys are on their way a batch without its entries gets no votes, and this slot has a block with nothing in it.
            if !pending && self.has_some(c) && !c.waits_for_keys(&self.head) {
                match self.inputs(c, Some(slot)) {
                    Ok(public) => p = self.close(c, Some(slot), view, public, out)?,
                    // The slot is made use of all the same.
                    Err(e) => out.push(alert("producer", format!("batch {} is not made: {e}", self.head.seq))),
                }
            }
            if p.is_some() {
                // A producer that starts again pays the orders of its own batch by its log, as one sequencer does.
                let waiting = std::mem::take(&mut self.waiting);
                let kept = self.keep_orders(wal, &waiting);
                self.waiting = waiting;
                kept?;
            }
        }
        Ok(p)
    }

    /// Whether a block that is made now would have something in it.
    fn has_some(&self, c: &Common) -> bool {
        self.restocks(c) || self.draft.as_ref().is_some_and(|d| !d.is_empty() || d.deposits() > 0) || !self.blind.is_empty()
            || !self.reservations.is_empty() || c.gifts_for(&self.head).next().is_some()
            || c.told.keys().any(|&(e, i)| !self.head.seats.has(e, i))
            || c.told_steps.values().any(|k| self.head.seats.takes_step(&c.env, self.head.seq, k))
            || c.told_windows.values().any(|k| self.head.seats.takes_window(&c.env, self.head.seq, k))
            || c.slabs_for(&self.head).next().is_some() || self.slot_plan(c).is_some()
            || self.head.agents.values().any(|a| a.agent.awaits().is_some_and(|w| w > self.head.ledger.slot))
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
                self.queue.extend(again);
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
        let Some(t) = &mut self.turn else { return Ok(vec![]) };
        let Some(m) = t.making.take_if(|m| (m.making.seq, m.making.slot()) == (seq, slot)) else { return Ok(vec![]) };
        let proof = match proof {
            Ok(p) => p,
            Err(e) => {
                for w in m.waiting {
                    self.unpromise(&w);
                    self.queue.push_back(Waits::again(w));
                }
                return Err(e);
            }
        };
        let k = c.chain.as_mut().ok_or("no chain")?;
        if let Err(e) = k.signs(slot) {
            // It signs no block that the disk does not know of. Who waits for this one waits for the next.
            for w in m.waiting {
                self.unpromise(&w);
                self.queue.push_back(Waits::again(w));
            }
            return Err(e);
        }
        let block = m.making.block(&c.env.instance, &self.key, proof);
        self.broadcast_block(c, wal, block, m.body, m.waiting)
    }

    /// Identical distribution, tally and WAL for both gears.
    fn broadcast_block(&mut self, c: &mut Common, wal: &mut Wal, block: Block, body: Option<Body>, waiting: Vec<Waiting>) -> Result<Effects, String> {
        let (seq, slot) = (block.seq, block.slot());
        let k = c.chain.as_mut().ok_or("no chain")?;
        let (root, taken) = (block.header.root(), k.consider(&block, c.l1_slot));
        if !k.has(&root) {
            // The chain went on from another block that was locked meanwhile. What waits for this one goes into the next. An empty one has nobody, and those who wait for the block before it, which may be
            // locked and not open yet, wait on.
            if let Some(b) = body {
                self.turn.as_mut().expect("a turn").mine = Some((seq, b.blind.root(), waiting));
            }
            let late = c.chain.as_ref().is_some_and(|k| seq < k.floor());
            let mut out = self.follow(c, wal)?;
            out.extend(taken.err().filter(|_| !late).map(|e| alert("producer", format!("its own block is not taken: {e}"))));
            return Ok(out);
        }
        if let Some(b) = body {
            self.turn.as_mut().expect("a turn").mine = Some((seq, b.blind.root(), waiting));
            c.keep_body(b)?;
            // Its own batch it need not check.
            let k = c.chain.as_mut().expect("a chain");
            k.vouch(&root);
            k.choose(c.l1_slot)?;
        }
        c.weigh()?;
        let blocks = WireMsg::ChainBlocks { blocks_hex: vec![hex::encode(block.to_bytes())], locks_hex: vec![], begins: false };
        let mut out: Effects = [BroadcastTarget::AllLightClients, BroadcastTarget::AllWatchtowers, BroadcastTarget::AllProvers].map(|t| to_all(t, blocks.clone())).into();
        let k = c.chain.as_ref().expect("a chain");
        // The members vote for what goes on from a quorum's prevotes when those came to a lock.
        let ask = (k.tip().root() == root || k.fast_ready(&block)) && k.polka().is_none()
            && (c.manifest.two_gear.is_none() || block.fast_view.is_some());
        match k.voting().filter(|_| ask) {
            Some(number) => {
                let a = Asked { number, round: block.fast_view.map_or(slot, |v| u64::from(v) + 1), block: root, batch: block.batch, tally: Tally::default(), since_ms: c.now_ms, sent_ms: c.now_ms, sent: 0 };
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
        let body = c.bodies.as_ref().and_then(|x| x.get(&b.batch)).map(|b| b.to_wire());
        Ok(WireMsg::ProposeBlock { number, round, block_hex: hex::encode(b.to_bytes()), body, polka_hex: polka.map(encode_blind_cert).transpose()?.map(hex::encode), proof: None })
    }

    /// Ask the members to vote.
    fn ask(&mut self, c: &Common, a: Asked) -> Result<Effects, String> {
        let polka = a.tally.polkas.range(..a.round).next_back().map(|p| p.1);
        let mut m = Self::call_msg(c, a.number, a.round, &a.block, polka)?;
        if let WireMsg::ProposeBlock { proof, .. } = &mut m && c.manifest.two_gear.is_some() {
            *proof = self.turn.as_ref().and_then(|t| t.proof.clone());
        }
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
        if c.manifest.two_gear.is_some() {
            if t.asked.as_ref().is_some_and(|a| k.voting() != Some(a.number)) {
                t.asked = None;
                t.proof = None;
            }
            // Certification can prune a proposal before we learn the lock.
            // Keep the request as the record of this view until a later view
            // or voting number supersedes it. Never substitute the current tip.
            if t.asked.as_ref().is_some_and(|a| k.done() > a.number && !k.has(&a.block)) {
                return Ok(vec![]);
            }
            // A member votes in the view that a quorum is in and in none before ([`super::wish::Clock::voting`]). A proposal is hundreds of kilobytes, and if the leader of each view that came to nothing went on
            // sending its own, they would fill the members' links, and every later view would come to nothing by that. The votes that still come in are counted.
            if t.asked.as_ref().is_some_and(|a| t.clock.has_left(c, a.number, a.round)) {
                return Ok(vec![]);
            }
            let Some(a) = t.asked.take_if(|a| c.now_ms.saturating_sub(a.sent_ms) >= c.retry_ms()) else { return Ok(vec![]) };
            return self.ask(c, Asked { sent_ms: c.now_ms, sent: a.sent.saturating_add(1), ..a });
        }
        let pending = k.pending_fast();
        let Some(number) = k.voting().filter(|n| *n < k.next_seq() || pending.is_some() || k.polka().is_some()) else {
            t.asked = None;
            return Ok(vec![]);
        };
        let (b, round, first) = match k.polka() {
            Some((p, b)) => (b, p.ballot.lane.round, Some(p)),
            None => {
                let tip = pending.or_else(|| k.blocks().last()).ok_or("a tip")?;
                (tip, tip.slot(), None)
            }
        };
        let timeout = c.manifest.two_gear.filter(|_| b.fast_view.is_some()).map_or(4 * c.round_ms, |g| g.fast_timeout_ms);
        let quiet = c.now_ms.saturating_sub(t.stirred_ms) >= timeout.saturating_mul(1 << t.again.min(5));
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
        let pending = k.pending_fast();
        let (tip, t) = (pending.map_or_else(|| k.tip().root(), |b| b.header.root()), self.turn.as_mut().expect("a turn"));
        if t.tip != tip {
            (t.tip, t.stirred_ms, t.again) = (tip, c.now_ms, 0);
        }
        let lost = |m: &(u64, Digest, Vec<Waiting>)| !k.holds(m.0, &m.1) && pending.is_none_or(|b| b.batch != m.1);
        if let Some(m) = t.mine.as_ref().filter(|m| lost(m)) {
            self.flow_limit.missed(m.2.iter().filter(|w| matches!(w.action, MempoolAction::FlowCurveOrder { .. })).count());
        }
        if t.mine.as_ref().is_some_and(lost) || !self.level(c) && self.draft.is_some()
            || !self.blind.is_empty() && self.blind_round != Some(self.round(c))
            || self.has_unopenable_envelope(c)
        {
            let waiting = self.unmade(&mut out);
            self.queue.extend(waiting);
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
                if t.asks_for(seq, c) {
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
                if t.asks_for(seq, c) {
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
            let parsed = PublicPart::from_bytes(&public)?;
            let waiting = self.answered(c, wal, &mut out, &blind, &parsed)?;
            let p = Proposal { round: blind.lane.round, blind, availability, public, shows, polka: None, lock: Some(lock) };
            self.keep_keys(c, &p.shows);
            let f = Self::flight(c, p, parsed, Some(block), waiting)?;
            self.remember_lock(c, &f)?;
            if !empty {
                out.push(to_all(BroadcastTarget::AllCommittee, f.p.locked(f.sealed.is_some())?));
            }
            self.flight = Some(f);
            out.extend(self.drive_tibe(c)?);
            out.extend(self.try_open(c, wal)?);
        }
        Ok(out)
    }

    /// The batch before this node's head, where L1 has settled it and its certificate never came here: this node was down when the members signed, or L1 was faster. Nothing waits for that certificate any
    /// more, but whoever reads the ledger from this node does: it answers out of certified states alone.
    fn unseen(&self, c: &Common) -> Option<u64> {
        let seq = self.head.seq.checked_sub(1)?;
        (self.behind.is_empty() && c.wants() <= seq && c.last_settled().is_some_and(|l| l >= seq)).then_some(seq)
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

    /// Whether this node cannot open the next batch, though it is locked: it is not on its chain, its body or its lock is not here,
    /// or its locked flight is already settled on L1.
    fn lost(&self, c: &Common) -> bool {
        self.flight.as_ref().is_some_and(|f| f.p.lock.is_some() && c.last_settled().is_some_and(|l| l >= f.p.blind.lane.seq))
            || self.flight.is_none()
                && c.chain.as_ref().is_some_and(|k| k.first() > self.head.seq || k.locked() > self.head.seq && (c.body_at(self.head.seq).is_none() || k.lock_of(self.head.seq).is_none()))
    }

    /// Who waits here for something in the batch that is locked next: it is answered by that. The rest goes into a later one.
    fn answered(&mut self, c: &mut Common, wal: &mut Wal, out: &mut Effects, blind: &BlindBatch, public: &PublicPart) -> Result<Vec<Waiting>, String> {
        let (seq, root) = (blind.lane.seq, blind.root());
        // What this batch has sealed its lock opens, whoever made it, and no other batch does.
        let orders = public.summed();
        let tickets = public.open_tickets.iter().map(|n| tickets::place(*n)).collect();
        self.are_spent(wal, seq, orders, tickets)?;
        if let Some((_, _, w)) = self.turn.as_mut().and_then(|t| t.mine.take_if(|m| (m.0, m.1) == (seq, root))) {
            self.flow_limit.locked(public.flow_items.len());
            return Ok(w);
        }
        let taken = flow_recovery::locked_items(&public.items);
        let mut waiting = vec![];
        let mut all = self.unmade(out);
        all.extend(std::mem::take(&mut self.queue));
        // Also one whose proofs are still being checked here: the batch has it, so they are good, and tried after this batch it would be refused for having run.
        all.extend(self.checking.extract_if(.., |_, w| taken(&w.action).is_some()).map(|(_, w)| w));
        for Waits { req_id, mut action, signed, .. } in all {
            let found = taken(&action);
            if found.is_some() {
                // The order may wait after this batch, and this node pay it in one of its own, also after it started again: whoever made the batch may be away by then.
                let order = matches!(action, MempoolAction::FlowCurveOrder { .. }).then(|| action.clone());
                if c.env.keep_cap(&mut action, self.head.ledger.slot + 1).is_ok()
                    && let Some(order) = order
                {
                    self.keep_order(wal, &order)?;
                }
            }
            let desk = desks(&action);
            let w = |item| Waiting { req_id, action: action.clone(), item, own: None, at_risk: 0, promised: false, desk, signed: signed.clone() };
            match (found, order_of(&action)) {
                (Some(i), _) => waiting.push(w(Some(i))),
                (None, Some(o)) if blind.orders.contains(&o) => waiting.push(w(None)),
                (None, Some(_)) => out.extend(tell(req_id, Err("the batch of its round is locked without it: seal it for the next".into()))),
                (None, None) => self.queue.push_back(Waits { signed, ..Waits::new((req_id, action)) }),
            }
        }
        Ok(waiting)
    }

    /// Take back what waits in the draft and in a block of this node that is not locked, for the next. What an order was sealed to is over when another block has its number, but it may still be in that one.
    fn unmade(&mut self, out: &mut Effects) -> Vec<Waits> {
        let mut all = std::mem::take(&mut self.waiting);
        all.extend(self.turn.as_mut().and_then(|t| t.mine.take()).into_iter().flat_map(|m| m.2));
        self.blind.clear();
        self.blind_round = None;
        (self.draft, self.since) = (None, None);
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
                again.push(Waits::again(w));
            }
        }
        again
    }

    /// Another producer asks for votes. The node has taken its block in.
    pub(super) fn hear(&mut self, c: &mut Common, from: PeerId, number: u64, polka: Option<&BlindCert>) -> Result<Effects, String> {
        let voting = c.chain.as_ref().and_then(|k| k.voting());
        if voting.is_none_or(|n| number > n) {
            // That one has a lock which this one lacks.
            return Ok(c.ask_chain_of(from, None).into_iter().collect());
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
            return Ok(c.ask_chain_of(from, None).into_iter().collect());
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
        if by.is_none() {
            self.pending.before_advance(wal, self.head.seq)?;
            self.remember_skipped(c, state.seq)?;
        }
        // What this node made and promised before is settled, or the batches after it would not be there. What it had begun to open is among what it has not seen.
        for (n, mut q) in std::mem::take(&mut self.behind) {
            out.extend(Self::let_go(c, n, &mut q)?);
        }
        let opening = self.flight.take().into_iter().flat_map(|f| f.waiting).map(Waits::again);
        let mut waiting: Vec<_> = opening.filter(|w| w.req_id.is_some()).collect();
        waiting.extend(self.unmade(&mut out));
        self.queue.extend(waiting);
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
        if let Some(journal) = &mut self.flow_evidence {
            journal.forget_before(seq)?;
        }
        out.extend(self.follow(c, wal)?);
        Ok(out)
    }

    /// Ask the others for what this node lacks of the chain: one after another while L1 or a lock is further, and all producers now and then in any case.
    fn catch_up(&mut self, c: &mut Common) -> Effects {
        let Some(t) = &mut self.turn else { return vec![] };
        let lacks = c.chain.as_ref().is_some_and(|k| k.lacks_from() < k.locked());
        if lacks || c.l1.as_ref().zip(c.chain.as_ref()).is_some_and(|(l, k)| l.seq > k.locked()) {
            // A quorum of the members has each lock, or there would be none after it.
            let (makers, n) = (c.chain.as_ref().map_or(1, |k| k.producer_keys().len()) as u64, c.roster.len() as u64);
            let i = t.turn_of % (makers + n);
            let to = if i < makers { PeerId::Producer(i as u32) } else { PeerId::Committee((i - makers) as u32) };
            let out = if to == PeerId::Producer(t.me) { None } else { c.ask_chain_of(to, None) };
            // Itself it need not ask.
            if out.is_some() || to == PeerId::Producer(t.me) {
                t.turn_of += 1;
            }
            return out.into_iter().collect();
        }
        if c.now_ms.saturating_sub(t.asked_ms) < 4 * c.round_ms {
            return vec![];
        }
        t.asked_ms = c.now_ms;
        c.ask_chain(None).map(|m| to_all(BroadcastTarget::AllProducers, m)).into_iter().collect()
    }

    /// A vote for the block that this node asks for: with a quorum's precommits it is locked, and all before it.
    fn on_block_vote(&mut self, c: &mut Common, wal: &mut Wal, v: Vote) -> Result<Effects, String> {
        let Some(t) = &mut self.turn else { return Ok(vec![]) };
        let Some(a) = t.asked.as_mut().filter(|a| a.number == v.ballot.lane.seq) else { return Ok(vec![]) };
        if c.manifest.two_gear.is_some() && v.ballot.lane.round != a.round { return Ok(vec![]); }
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
        c.weigh()?;
        t.asked = None;
        t.proof = None;
        // Only the first of the span has a body.
        let body = c.chain.as_ref().and_then(|k| k.block(number)).and_then(|f| c.bodies.as_ref()?.get(&f.batch)).filter(|_| b.seq == number).map(|b| b.to_wire());
        let msg = WireMsg::LockedBlock { lock_cert_hex: cert_hex, block_hex: hex::encode(b.to_bytes()), body };
        out.extend([BroadcastTarget::AllProducers, BroadcastTarget::AllCommittee, BroadcastTarget::AllLightClients, BroadcastTarget::AllWatchtowers, BroadcastTarget::AllProvers].map(|t| to_all(t, msg.clone())));
        out.push(NodeEffect::WsBroadcast(WsEvent::BlindBatchLocked { seq: b.seq, round: 0, blind_root_hex: hex::encode(b.batch), tickets: vec![] }));
        // The others have to hear of the lock, whatever is wrong with what goes on from it here.
        out.extend(self.follow(c, wal).unwrap_or_else(|e| vec![alert("producer", e)]));
        Ok(out)
    }

    // --- The lock ---

    fn on_vote(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, vote: &str) -> Result<Effects, String> {
        let wire = unhex("a vote", vote)?;
        let (v, layer) = wire::vote_and_layer(&wire).ok_or("not a vote")?;
        let (b, member) = (v.ballot, v.signed.member);
        if from != PeerId::Committee(member) {
            return Err("a vote of another member".into());
        }
        if self.turn.is_some() {
            return self.on_block_vote(c, wal, v);
        }
        let Some(f) = self.flight.as_mut().filter(|f| f.p.blind.lane.seq == b.lane.seq && f.p.lock.is_none()) else { return Ok(vec![]) };
        let root = f.root;
        // No member on the rules precommits in a round that this node has not begun, so nobody fills its memory with layers of those.
        if b.batch == root && b.lane.round <= u64::from(f.p.round) && let (Some(keys), Some(layer)) = (&c.round_keys, layer) {
            self.layers.take(keys, &b, member, layer);
        }
        let (cert, fault) = f.tally.take(c, v, &root);
        let mut out: Effects = fault.into_iter().collect();
        let Some(cert) = cert else { return Ok(out) };
        if b.phase == Phase::Prevote {
            out.push(to_all(BroadcastTarget::AllCommittee, WireMsg::PolkaReached { polka_cert_hex: hex::encode(encode_blind_cert(&cert)?) }));
            return Ok(out);
        }
        f.p.lock = Some(cert);
        let mut persist = || {
            let msg = f.p.locked(f.sealed.is_some())?;
            wal.append(&Self::record(c, &f.p)?).map_err(|e| e.to_string())?;
            Ok::<_, String>(msg)
        };
        let msg = persist().inspect_err(|_| f.p.lock = None)?;
        // The lock is in the log, so what its own precommits carried is opened, with nobody asked: the seeds of the lock's round alone, whatever round the batch's orders are sealed to. The members are
        // still shown the lock. By it they erase the number's keys, and whoever's layer was not good answers it as before.
        if let (Some(keys), Some(lock)) = (&c.round_keys, &f.p.lock) {
            let (tickets, slots) = self.layers.releases(keys, &c.com, c.slot_keys(f.p.blind.pair), &f.p.blind, lock);
            f.releases.extend(tickets.into_iter().map(|r| (r.member, r)));
            f.slot_keys.extend(slots.into_iter().map(|k| (k.member as u32, k)));
        }
        self.layers.forget_below(b.lane.seq + 1);
        // It is locked, so what it has sealed is opened, and is in no other batch. The time of its opening begins.
        f.round_ms = c.now_ms;
        let sealed = f.sealed.as_ref().map(|s| (s.of.orders.clone(), s.of.envelopes.iter().map(ticket_of).collect::<BTreeSet<_>>()));
        let locked = WsEvent::BlindBatchLocked {
            seq: b.lane.seq,
            round: f.p.round,
            blind_root_hex: hex::encode(root),
            tickets: f.p.blind.orders.iter().map(|o| o.ticket).collect(),
        };
        out.extend([to_all(BroadcastTarget::AllCommittee, msg), NodeEffect::WsBroadcast(locked)]);
        if let Some((orders, tickets)) = sealed {
            self.are_spent(wal, b.lane.seq, orders, tickets)?;
        }
        out.extend(self.drive_tibe(c)?);
        out.extend(self.try_open(c, wal)?);
        Ok(out)
    }

    /// A member's answer to a lock. Every one is judged, whatever its member's place in the roster: of the batch that is with the committee,
    /// however many answers it still needs, and of a batch that is open already. What a member signed and the lock did not ask of it is shown
    /// to whoever watches (`slots::convicts_release`). `gave`: what it gives of the batch's sum and envelopes, which its signature covers ([`slots::encode_opens`]).
    fn on_release(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, seq: u64, given: slots::Given, gave: Gave) -> Result<Effects, String> {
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
        let (release, keys) = match given.judge(&c.com, c.slot_keys(b.pair), b) {
            Ok(of) => of,
            Err(why) => {
                let detail = format!("member {} signed for batch {seq} what its lock does not ask of it ({why}): {}", given.member, hex::encode(given.to_bytes()));
                return Ok(vec![alert("committee_bad_release", detail)]);
            }
        };
        let Some(f) = self.flight.as_mut().filter(|_| needed) else { return Ok(vec![]) };
        f.releases.extend(release.map(|r| (r.member, r)));
        f.slot_keys.extend(keys.into_iter().map(|k| (k.1.member as u32, k.1)));
        // What it gave of the sum and the envelopes is judged by itself: its keys of the blind orders count whatever comes of that.
        let mut out = match &mut f.sealed {
            Some(s) if gave.seal.is_some() || gave.share.is_some() || gave.tickets.is_some() => {
                Self::counts(c, s, seq, given.member, gave).unwrap_or_else(|why| vec![alert("committee_bad_opening", format!("what member {} gave for batch {seq} opens nothing: {why}", given.member))])
            }
            _ => vec![],
        };
        out.extend(self.try_open(c, wal)?);
        Ok(out)
    }

    /// Open the locked batch when enough members have released it, and sequence it.
    fn try_open(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        self.remember_seal(c)?;
        let Some(f) = &self.flight else { return Ok(vec![]) };
        let lane = f.p.blind.lane;
        if self.stuck.is_some() || f.p.lock.is_none() || (f.p.blind.ticketed().next().is_some() && f.releases.len() < c.com.threshold) {
            return Ok(vec![]);
        }
        let batch_root = f.root;
        if let Some(s) = self.flight.as_mut().and_then(|f| f.sealed.as_mut()) {
            if s.seal.is_none() || !s.of.envelopes.is_empty() && !c.tickets.as_ref().is_some_and(|t| s.opening.ready(t, &self.columns, &s.of.envelopes)) {
                return Ok(vec![]);
            }
            if s.zero_leak_mode && s.of.sum.is_some() && s.zero_leak_cert.is_none() {
                if s.zero_leak.is_none() {
                    let pool = c.env.pool.as_ref().ok_or("no flow pool")?;
                    let key = pool.flow_key.as_ref().ok_or("no flow key")?;
                    let need = key.sharing_degree() + 1;
                    let num_seats = u16::try_from(key.num_seats()).map_err(|_| "flow seats out of range")?;
                    let Some((roster, slot_idx)) = s.next_zero_leak_attempt(&mut self.zero_leak_roster_slots, num_seats, need) else {
                        return Ok(vec![]);
                    };
                    let sum = s.of.sum.as_ref().expect("sum present");
                    let coord = ZeroLeakCoordinator::new(key.clone(), sum, lane.seq, batch_root, pool.ladder, !pool.shielded.on_l1(), roster.clone(), slot_idx)
                        .map_err(|e| format!("zero-leak coordinator init: {e:?}"))?;
                    let f_ref = self.flight.as_ref().expect("a flight");
                    let batch_root_hex = hex::encode(f_ref.root);
                    let batch_wire_hex = Some(hex::encode(wire::encode_blind_batch(&f_ref.p.blind)));
                    let lock_cert_hex = f_ref.p.lock.as_ref().map(wire::encode_blind_cert).transpose()?.map(hex::encode);
                    let public_hex = Some(f_ref.p.public.clone());
                    let msg = WireMsg::ZeroLeakClearingRound {
                        seq: lane.seq,
                        batch_root_hex,
                        roster: roster.clone(),
                        slot_idx,
                        round: 0,
                        incoming_hex: String::new(),
                        public_hex,
                        batch_wire_hex,
                        lock_cert_hex,
                    };
                    if let Some(s_mut) = self.flight.as_mut().and_then(|f| f.sealed.as_mut()) {
                        s_mut.zero_leak = Some(coord);
                        s_mut.zero_leak_retries = 0;
                        s_mut.zero_leak_last_msg = Some((roster.clone(), msg.clone()));
                    }
                    return Ok(roster.iter().map(|&seat| send(PeerId::Committee(u32::from(seat)), msg.clone())).collect());
                }
                return Ok(vec![]);
            }
        }
        let f = self.flight.as_ref().expect("a flight");
        let mut keys = BTreeMap::new();
        for o in f.p.blind.ticketed() {
            let Some(k) = self.all_keys(c, (lane.seq, lane.round, o.ticket)) else { return Ok(vec![]) };
            keys.insert(o.ticket, k);
        }
        let releases: Vec<TicketRelease> = f.releases.values().cloned().collect();
        let Ok(opened) = c.com.open(&f.p.blind, &|t| Ok(keys[&t].clone()), &releases) else { return Ok(vec![]) };
        let (mut part, mut slotted) = (None, vec![]);
        if f.p.blind.slotted().next().is_some() {
            if let Some(t) = &c.tibe {
                let Some(comb) = f.tibe.as_ref().and_then(|tf| tf.combined.as_ref()) else { return Ok(vec![]) };
                let p = t.part(&f.p.blind, &comb.key)?;
                slotted = t.read(&f.p.blind, &p)?;
                part = Some(hex::encode(p.encode()));
            } else {
                let Some(s) = c.slot_keys(f.p.blind.pair) else { return Ok(vec![]) };
                let keys: Vec<Release> = f.slot_keys.values().cloned().collect();
                let Some(p) = s.part(&f.p.blind, &keys)? else { return Ok(vec![]) };
                slotted = s.read(&f.p.blind, &p)?;
                part = Some(hex::encode(slots::encode_part(&p)));
            }
        }
        let f = self.flight.as_mut().expect("a flight");
        let public = &mut f.public;
        // What the lock opens: all of it, or the batch waits. With at most `f` members away the others' shares and keys are enough (Lean `LockOpens.shown_lock_opens`).
        if let Some(s) = &mut f.sealed {
            if s.of.sum.is_some() {
                if s.zero_leak_mode {
                    let Some(cert) = &s.zero_leak_cert else { return Ok(vec![]) };
                    public.flow_clearing_hex = Some(cert.to_bytes().into());
                    public.flow_shares_hex.clear();
                } else {
                    let prior = self.flow_evidence.as_ref().and_then(|j| j.members(lane.seq));
                    let Some(shares) = Self::opens_sum(c, s, lane.seq, prior)? else { return Ok(vec![]) };
                    public.flow_shares_hex = shares;
                }
            }
            if !s.of.envelopes.is_empty() {
                let t = c.tickets.as_ref().expect("a slab for every ticket");
                let one = |i: usize| {
                    let e = &s.of.envelopes[i];
                    let columns = self.columns.get(&ticket_of(e))?;
                    let given = || s.given.values().map(|r| &r[i]);
                    if t.needs_more(e, given()) {
                        return None;
                    }
                    let holds = t.open_from(e, columns.values(), given()).ok()?;
                    Some(holds.unwrap_or_default().into())
                };
                if !s.opening.open(&mut public.opened_ggm_hex, one) {
                    return Ok(vec![]);
                }
            }
            // Ask again only once the batch has opened, as on the first attempt.
            if f.paid_ms.is_some() && f.paid.is_none() && !Self::pays(c, s) {
                return Ok(self.ask_paid(c));
            }
            // Where the clearing is a function of the sum it is nobody's word.
            public.flow_paid_hex = f.paid.clone().filter(|_| c.env.keeps_caps());
        }
        // This private receipt cannot stand in for any admission, payment
        // or settlement proof. It never goes in the public part or a job.
        if !public.flow_items.is_empty() && c.env.custody_epoch().is_some() && flow_evidence::Journal::owner(&c.env) {
            let journal = self.flow_evidence.as_mut().ok_or("missing owner Flow evidence store")?;
            journal.check_opening(c, f, self.head.seq)?;
        }
        let public = &mut f.public;
        let (sealed, took) = (f.sealed.is_some(), c.now_ms.saturating_sub(f.round_ms));
        let blind = slots::unsealed(&f.p.blind, opened, slotted);
        c.keep_course(lane.seq, super::standing::Course::of(&f.root, &blind));
        // With nothing sealed in it, it is what was made when it was proposed.
        let a = match self.made.take().filter(|m| blind.is_empty() && !sealed && m.0 == public.locked_digest(f.p.public.as_slice()) && m.1.header.seq == lane.seq) {
            Some((_, a)) => a,
            None => {
                // What the lock opened may be a payment of a treasury. This node opens the batch when it can judge that as the members do, and not before.
                let lacks = c.env.lacks(&self.head.admitted)?;
                if !lacks.is_empty() {
                    if self.lacked_ms.is_some_and(|at| c.now_ms < at + c.retry_ms()) {
                        return Ok(vec![]);
                    }
                    self.lacked_ms = Some(c.now_ms);
                    let ask = |(f, k): &crate::book::Admission| WireMsg::FetchAdmission { floor_hex: hex::encode(f), circuit_hex: hex::encode(k) };
                    return Ok(lacks.iter().map(|x| to_all(BroadcastTarget::AllCommittee, ask(x))).collect());
                }
                let mut a = assemble(&mut c.env, &self.head, &public, &blind, true)?;
                // What another producer said of the payment, and nothing reads: the members sign no batch with that in it.
                if public.flow_paid_hex.is_some() && !a.flow_used && !a.flow_owed {
                    public.flow_paid_hex = None;
                    a = assemble(&mut c.env, &self.head, &public, &blind, true)?;
                }
                // How the orders of the flow curve are paid is of the batch, and everybody checks it there. Whoever has what pays them makes the same notes.
                if let Some(paid) = a.flow_paid.take() {
                    public.flow_paid_hex = Some(paid.into());
                    a = assemble(&mut c.env, &self.head, &public, &blind, true)?;
                }
                // The others opened it as well, and one that has what pays them says how. What was said and does not pay them is nobody's word any more.
                if a.flow_owed {
                    let was = self.flight.as_mut().and_then(|f| f.paid.take());
                    let mut out = self.ask_paid(c);
                    out.extend(was.map(|_| alert("flow_not_paid", format!("another producer said how the orders of batch {} are paid, and they are not by that", lane.seq))));
                    return Ok(out);
                }
                #[cfg(test)]
                if self.spoils_replay.is_some_and(|spoils| spoils(public)) {
                    a.after.opened_notes.insert([[0xA5; 32], [0x5A; 32]]);
                }
                if let Err(why) = a.provable(&mut c.env, &public).and_then(|()| a.replays(&mut c.env, &self.head, &public, &blind, c.manifest.whole_every)) {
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
        if sealed {
            self.opens = (self.opens.0 + 1, took);
        }
        self.sequence(c, wal, a, Opened { keys, releases, slot_part_hex: part })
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

    fn sequence(&mut self, c: &mut Common, wal: &mut Wal, a: Assembled, by: Opened) -> Result<Effects, String> {
        let (seq, digest) = (a.header.seq, digest_of(&a.header));
        self.pending.before_advance(wal, seq)?;
        let f = self.flight.as_ref().ok_or("no flight")?;
        let var = f.waiting.iter().filter(|w| w.promised).map(|w| w.at_risk).sum();
        let promised = f.waiting.iter().any(|w| w.promised);
        let p = Preconf { instance: c.env.instance, slot: a.header.tip.slot, seq, digest };
        let mine = f.block.as_ref().is_none_or(|b| b.producer == self.me());
        let (fee_events, held) = if mine { self.opening_fees(c, &a)? } else { (vec![], None) };
        // A batch is its maker's to promise.
        let signature = if mine { self.preconf(wal, p, var, promised)? } else { [0; 64] };
        let r = if mine { self.recorded[&seq].clone() } else { RecordedPreconf { preconf: p, signature, value_at_risk: 0, promised: false } };
        // What may fail comes first, the state's place on the disk among it. A batch that is let go of here and is not among those behind is forgotten, and another would be made in its round: it stays
        // in flight, and the next tick opens it again.
        let f = self.flight.as_ref().ok_or("no flight")?;
        let lock = f.p.lock.clone().ok_or("no lock")?;
        let (after, whole) = After::of(&a.after, c.manifest.whole_every);
        // The log goes on from this state once the batch is settled.
        if let (Some(b), Some(states)) = (whole, &mut c.states) {
            states.put(a.after.seq, &b)?;
        }
        let lock_cert_hex = hex::encode(encode_blind_cert(&lock)?);
        let ticket_keys = by.keys
            .iter()
            .map(|(t, l)| Ok((*t, l.iter().map(|k| encode_ticket_key(k).map(hex::encode)).collect::<Result<_, _>>()?)))
            .collect::<Result<_, String>>()?;
        let releases = by.releases.iter().map(|r| encode_ticket_release(r).map(hex::encode)).collect::<Result<_, _>>()?;
        let mut proofs = vec![];
        for p in &a.proofs {
            let mut w = BinWriter::new();
            wire::write_claim_proof(&mut w, p)?;
            proofs.push(hex::encode(w.finish()));
        }
        let release = Self::release_msg(&f.p.blind, &lock, None)?;
        // The ledger can progress even if an enclosing handler loses
        // every effect. Keep the complete allocation before that point.
        let fee_events = if mine && a.meter.refunds.values().any(|&n| n > 0) {
            self.pending.store(seq, digest, &fee_events, held)?
        } else { fee_events };
        // From here to where it is among those behind nothing fails.
        let f = self.flight.take().expect("a flight");
        // The batch names its public part as it was locked. What the lock opened of it is beside, in the same bytes that the script has.
        let shows = f.sealed.map_or_else(|| f.p.shows, |s| self.witnesses(s));
        let public = f.public;
        let public_hex = if public.opens() || public.flow_paid_hex.is_some() { public.to_bytes().into() } else { f.p.public };
        let sums = public.summed();
        let replies = Replies::assembled(&c.env.instance, &self.head, &public, &a);
        let updates = Replies::updates(&c.env.instance, seq, &public, &a.results, &a.withdrawn_orders(&public));
        // What waits after this batch, of what waited before and what came in it.
        self.window = resting_orders(
            std::mem::take(&mut self.window).into_iter().chain(public.items.into_iter().map(|i| i.action)),
            a.after.window.iter().map(|r| r.intent), &self.taken, &self.summed,
        );
        // An openable crowd that waits offers itself again in the next batch, whatever the price is.
        let window_crowds: Vec<_> = self.window.iter().filter_map(|a| match a {
            MempoolAction::FlowCurveOrder { crowd, .. } => Some(*crowd),
            _ => None,
        }).collect();
        if crate::inputs::flow_crowd_allows_any(&window_crowds) {
            self.tried = None;
        }
        // Those of the batches that are made again are not in the window yet.
        if self.resume.is_empty() {
            // And those of a batch that L1 has not settled: whoever starts again makes it once more.
            let mut keeps: BTreeSet<_> = self.window.iter().filter_map(intent_of).chain(sums.iter().copied()).collect();
            for q in self.behind.values() {
                keeps.extend(q.summed.iter().copied());
            }
            self.taken.retain(|n, _| keeps.contains(n));
        }
        let block = f.block;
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
            let refused = w.item.and_then(|i| replies.early_refusal(i, &a.results[i]))
                .filter(|_| !updates.covers(&c.env.instance, &w.action));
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
        let how = Sequencing {
            batch_wire_hex: hex::encode(encode_blind_batch(&f.p.blind)),
            lock_cert_hex,
            public_hex,
            ticket_keys,
            slot_part_hex: by.slot_part_hex,
            seal: shows.seal,
            tickets_hex: shows.tickets_hex,
            releases,
            after_hex: hex::encode(after.to_bytes()),
        };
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
            beside_hex: hex::encode(&a.data[a.tape.published().len()..]),
            claim_proofs_wire_hex: proofs,
            deposits_wire: a.deposits.iter().map(|d| (hex::encode(crate::book::as_taken(d).to_bytes()), d.amount)).collect(),
            exits_wire: a.exits.iter().map(|e| (hex::encode(e.crossing().to_bytes()), e.amount)).collect(),
        };
        let pre_state = self.head.ledger.commitment();
        // On the disk before anybody proves it. A batch that is made again after a restart says the same, and is heard once.
        out.extend(fee_events.into_iter().map(NodeEffect::Proofs));
        self.head = a.after.clone();
        // Where there are many producers the chain has it.
        self.last = Some((f.p.blind, lock)).filter(|_| self.turn.is_none());
        self.keys.retain(|k, _| k.0 > seq);
        if c.slots.is_some() || c.tibe.is_some() {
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
            pre_state,
            release,
            how: Arc::new(how),
            summed: sums,
            replies,
            updates,
            retries: vec![],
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
            closed: false,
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
        // A refusal leaves the first batch on L1's frontier. Deposits may now be overdue,
        // so reach must be able to join it to the batches that finish taking them in.
        let mut at = match self.sent.filter(|s| s.first == next && s.refused == 0) {
            Some(s) => roots::L1 { next: s.last + 1, busy_ms: settles.saturating_sub(c.now_ms.saturating_sub(s.since_ms)) },
            None => roots::L1 { next, busy_ms: 0 },
        };
        // And past those that others have said they settle.
        while let Some(last) = self.settlers.past(at.next) {
            at = roots::L1 { next: last + 1, busy_ms: at.busy_ms + settles };
        }
        at
    }

    /// Select once per vault prefix, after the previous proof lands. Keep
    /// an assigned job stable while newer batches arrive behind it.
    fn gather(&mut self, c: &Common, worker: bool) -> Result<Effects, String> {
        use super::joint::Joint;
        let Some(l) = c.l1.as_ref().filter(|l| !l.frozen && c.manifest.execution.custody_room()) else { return Ok(vec![]) };
        let first = l.seq;
        self.joint.take_if(|j| j.first != first);
        self.span_limit.take_if(|(n, _)| *n != first);
        // A helper proving committee steps cannot settle. Selecting on its
        // poll would freeze a partial prefix before a settlement worker asks.
        if !worker || self.lent.contains_key(&Task::Alone(first)) || !self.behind.contains_key(&first) {
            return Ok(vec![]);
        }
        let Some(quorum) = c.quorum_at(first)? else { return Ok(vec![]) };
        let retry = c.retry_ms().max(1);
        if let Some(j) = self.joint.take_if(|j| j.is_late(&quorum, c.now_ms, 4 * retry)) {
            self.span_limit = Some((first, j.shorter()));
        }
        if self.joint.is_none() {
            let shares = c.manifest.vault_shares();
            let limit = self.span_limit.map_or(quorum_seat::MAX_SPAN, |(_, max)| max);
            if limit < 2 { return Ok(vec![]) }
            let mut parts = vec![];
            let epoch = shares.numbers(shares.epoch_of(first));
            for (&n, q) in self.behind.range(first..epoch.end).take(limit) {
                let Some(s) = q.settles else { break };
                if n != first + parts.len() as u64 || q.cert.is_none() || !c.env.proves_claims() && !q.a.batch.claims().is_empty()
                    || q.until_ms.is_some_and(|at| at > c.now_ms) { break }
                parts.push(quorum_seat::Part::of(s, &q.a)?);
            }
            for len in (2..=parts.len()).rev() {
                // Direct rooms still concatenate advice. Keep their previous
                // search cost and signed sizes until they migrate.
                if !c.manifest.execution.custody_span() && !len.is_power_of_two() { continue }
                let batches = self.behind.range(first..).take(len).map(|(_, q)| &q.a.batch);
                if super::custody::fits(&c.manifest, batches)
                    && let Ok(j) = Joint::new(&shares, &c.env.inst, &parts[..len], c.now_ms)
                {
                    self.joint = Some(j);
                    break;
                }
            }
        }
        let Some(j) = self.joint.as_mut() else { return Ok(vec![]) };
        if j.approval(&quorum).is_some() { return Ok(vec![]) }
        Ok(j.asks(quorum.members.len() as u32, c.now_ms, retry).into_iter()
            .map(|(member, msg)| send(PeerId::Committee(member), msg)).collect())
    }

    /// What is to be proved here, without what is for the settlement of batches that others have said they settle.
    fn tasks(&mut self, c: &Common) -> Result<Vec<Task>, String> {
        let mut all = self.all_tasks(c)?;
        if !c.manifest.execution.custody_room() {
            all.retain(|t| matches!(t, Task::Committee(_)) || !self.settlers.have(t.first(), t.last()));
        }
        Ok(all)
    }

    /// What is to be proved, the first of it first: the committee signs nothing before its proof, so those come before what is for L1.
    fn all_tasks(&mut self, c: &Common) -> Result<Vec<Task>, String> {
        let (now, at) = (c.now_ms, self.at_l1(c));
        let mine = |q: &Sequenced| q.until_ms.is_none_or(|t| t <= now);
        let mut all: Vec<Task> = self.behind.iter().filter(|(_, q)| q.settled.is_none() && q.cert.is_none() && mine(q)).map(|b| Task::Committee(*b.0)).collect();
        if c.manifest.execution.custody_room() {
            if let Some(l1) = c.l1.as_ref().filter(|l| !l.frozen)
                && self.behind.get(&l1.seq).is_some_and(|q| mine(q) && q.cert.is_some())
            {
                if let Some(j) = &self.joint {
                    if c.quorum_at(j.first)?.is_some_and(|q| j.approval(&q).is_some()) {
                        all.insert(0, Task::Span { first: j.first, last: j.last });
                    }
                } else if self.approval(c, l1.seq).is_some() {
                    all.insert(0, Task::Alone(l1.seq));
                }
            }
            return Ok(all);
        }
        let Some(r) = &mut self.roots else { return Ok(all) };
        r.yields(|first, last| self.settlers.have(first, last));
        // Where one proof takes several batches, a batch is for a root only where that does not do.
        let direct = idle::Idle::direct(c, r.most()) > 1;
        if direct {
            r.direct = idle::Idle::direct(c, r.most());
            r.free(|n| self.behind.get(&n).is_some_and(|q| self.idle.leaves(n, q)));
            // Only the maker can use the time already spent by a peer to prove a
            // certified tail sooner. Leave groups and standby turns on their usual clock.
            let tail = self.behind.last_key_value().is_some_and(|(&n, q)| n == at.next && q.until_ms.is_none() && q.cert.is_some());
            let at = if tail { self.settlers.for_direct(at, now) } else { at };
            self.idle.plan(c, r, &self.behind, at, |t| self.lent.get(t).is_some_and(|l| l.own.is_some()), &mut all);
        }
        for (seq, q) in self.behind.iter().filter(|(n, q)| mine(q) && (!direct || self.idle.leaves(**n, q))) {
            if !r.has(*seq) {
                if q.a.proofs.iter().any(|p| matches!(p, Proof::Mosaic(_))) {
                    r.add_venues(*seq, q.a.header.epoch, q.told()?);
                } else {
                    r.add(*seq, q.a.header.epoch, q.told()?, q.inside().next().is_some());
                }
            }
        }
        // A stranger counts while it has a job: anybody can ask under any number of keys.
        let strangers = self.lent.values().filter(|l| l.beside.iter().any(|t| is_stranger(t.to))).count();
        let provers = (self.provers.values().filter(|t| now.saturating_sub(**t) < 2 * lease_ms(c)).count() + strangers) as u64;
        let ahead: u64 = self.lent.iter().filter(|l| l.1.is_lent()).map(|l| l.0).chain(all.iter().filter(|t| !self.lent.contains_key(t))).map(|t| r.pace.of(t)).sum();
        let busy: Vec<Task> = self.lent.iter().filter(|l| l.1.is_lent()).map(|l| *l.0).collect();
        let proved = |seq: u64| self.behind.get(&seq).is_none_or(|q| q.l1_proof.is_some());
        let overdue = !direct || self.idle.is_overdue();
        let takes = |ms: u64| {
            if !overdue {
                return at.next;
            }
            let asked = c.l1.as_ref().map_or(0, |l| l.asks(c.l1_slot + ms / LEAST_L1_SLOT_MS));
            self.behind.range(at.next..).find(|(_, q)| q.a.header.inbox >= asked).map_or_else(|| self.behind.last_key_value().map_or(at.next, |b| b.0 + 1), |b| *b.0)
        };
        all.extend(r.plan(now, at, provers, ahead, &busy, proved, takes));
        Ok(all)
    }

    /// The job that `t` is for a prover.
    fn job_of(&self, c: &Common, t: &Task) -> Option<ProverJob> {
        let (L1ExecutionKind::L1ZkProof { room, root, .. }, q) = (&c.manifest.execution, self.behind.get(&t.first())?);
        let ProverJob::OffchainStepBatch { job_id, tape_wire_hex, .. } = &q.job else { return None };
        let seq = t.first();
        let closing_key = match (t, &c.manifest.execution) {
            (Task::Child(_), L1ExecutionKind::L1ZkProof { closing, .. }) => closing.clone().filter(|_| self.roots.as_ref().is_some_and(|r| r.by_itself(seq))),
            _ => None,
        };
        let job_id = job_number(*job_id, t, closing_key.is_some());
        Some(match *t {
            Task::Committee(_) => q.job.clone(),
            Task::Alone(_) => ProverJob::L1TransparentSpan { job_id, first_seq: seq, last_seq: seq, room_name: room.clone(), tape_wire_hex: tape_wire_hex.clone() },
            Task::Span { first, last } => ProverJob::L1TransparentSpan {
                job_id,
                first_seq: first,
                last_seq: last,
                room_name: room.clone(),
                tape_wire_hex: self.idle.get(first, last)?.tape.clone(),
            },
            Task::Child(_) => {
                let inside = q.inside().map(|(at, p)| Some((at as u32, hex::encode(wire::encode_claim_proof(p).ok()?)))).collect::<Option<_>>()?;
                ProverJob::Child { job_id, seq, room_name: super::SPAN_ROOM.into(), tape_wire_hex: tape_wire_hex.clone(), inside, closing_key }
            }
            Task::Fold { first, mid, last } => {
                let Halves(of) = self.roots.as_ref()?.halves(t)?;
                let halves = of.map(|(told, child)| (wire::encode_told(told), child.to_bytes()));
                ProverJob::Fold { job_id, first_seq: first, mid_seq: mid, last_seq: last, halves }
            }
            Task::Root { first, last } => {
                let (told, child) = self.roots.as_ref()?.whole(t)?;
                let (told_hex, span_hex) = (hex::encode(wire::encode_told(told)), hex::encode(child.to_bytes()));
                ProverJob::Root { job_id, first_seq: first, last_seq: last, root_key: root.clone()?, told_hex, span_hex }
            }
        })
    }

    /// What the prover `id` does next: what it has a lease on, or another of the jobs that are to be done. With `within`, the first and the last batch, one of those between them, and that of just them if there is one.
    /// `beside`: it is at a long proof already, and asks only for one that a batch's members wait for. It gets that if no other of the network's own is idle, who would make it sooner.
    fn assign(&mut self, c: &Common, from: PeerId, id: u32, within: Option<(u64, u64)>, beside: bool) -> Result<Effects, String> {
        let now = c.now_ms;
        if !is_stranger(id) {
            self.provers.insert(id, now);
            if beside { self.at_long.insert(id); } else { self.at_long.remove(&id); }
        }
        let worker = id < crate::prove::OUTSIDE;
        let asks = self.gather(c, worker)?;
        let tasks = self.tasks(c)?;
        let (lease, alone) = (self.leases(c), self.alone(c));
        let custody = c.manifest.execution.custody_room();
        if !self.lent.is_empty() {
            // Mark through the existing index once, without scanning the task list for each lease.
            for task in &tasks {
                if let Some(l) = self.lent.get_mut(task) {
                    l.wanted = true;
                }
            }
            let owes = &mut self.owes;
            self.lent.retain(|t, l| {
                if !std::mem::take(&mut l.wanted) {
                    return false;
                }
                // Who proves for a custody vault settles as well, and two would both pay for that. Its lease ends when it says nothing more, and by nothing else.
                let settles = custody && matches!(t, Task::Alone(_) | Task::Span { .. });
                let kept = l.expire(now, lease(t)).or_else(|| if settles { None } else { l.frees(now, alone(t)) });
                if let Some((id, ms)) = kept {
                    *l.owed.entry(id).or_default() += owes.kept(id, ms);
                }
                true
            });
        }
        let idle = |p: u32, heard: u64| p != id && now.saturating_sub(heard) < c.retry_ms() && !self.at_long.contains(&p) && !self.lent.values().any(|l| l.has(p));
        let t = if beside && self.provers.iter().any(|(p, heard)| idle(*p, *heard)) { None } else {
            let (none, wanted) = (Lent::default(), |t: &&Task| within.is_none_or(|(a, b)| a <= t.first() && t.last() <= b) && (!beside || matches!(t, Task::Committee(_))));
            let lent = |t: &Task| self.lent.get(t).unwrap_or(&none);
            let may: Vec<Task> = tasks.iter().filter(wanted)
                .filter(|t| !(!worker && c.manifest.execution.custody_room() && matches!(t, Task::Alone(_) | Task::Span { .. })))
                .copied().collect();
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
        out.extend(asks);
        let Some(t) = t else {
            out.push(send(from, WireMsg::ProverJobAssigned { job: None }));
            return Ok(out);
        };
        let job = match t {
            Task::Alone(seq) if c.manifest.execution.custody_room() => {
                let q = self.behind.get(&seq).ok_or("no custody batch")?;
                let signed = self.approval(c, seq).ok_or("no committee approval")?;
                Some(super::custody::job(c, q.job.id() ^ 1, &[&q.a], signed, self.custody_prefix)?)
            }
            Task::Span { first, last } if c.manifest.execution.custody_room() => {
                let j = self.joint.as_ref().ok_or("no custody span")?;
                let quorum = c.quorum_at(first)?.ok_or("no custody committee")?;
                let approval = j.approval(&quorum).ok_or("no span approval")?;
                let batches: Vec<_> = self.behind.range(first..=last).map(|(_, q)| &q.a).collect();
                let job_id = self.behind[&first].job.id() ^ 1;
                match super::custody::job(c, job_id, &batches, (j.settles, approval), self.custody_prefix) {
                    Ok(job) => Some(job),
                    Err(e) => {
                        self.span_limit = Some((first, j.shorter()));
                        self.joint = None;
                        out.push(alert("custody_span", e));
                        out.push(send(from, WireMsg::ProverJobAssigned { job: None }));
                        return Ok(out);
                    }
                }
            }
            _ => self.job_of(c, &t),
        };
        // Who settles what it proves is never one of two.
        let settles = custody && matches!(t, Task::Alone(_) | Task::Span { .. });
        let beside = is_stranger(id) || self.owes.owes(id) && !settles;
        let until = now + if speaks(id) { self.words(c)(&t) } else { lease(&t) };
        self.lent.entry(t).or_default().lend(id, now, until, beside);
        out.push(send(from, WireMsg::ProverJobAssigned { job }));
        Ok(out)
    }

    /// For how long a job is given to a prover that says nothing more ([`roots::Pace::lease`]). Whoever has one that is over may still bring it.
    fn leases(&self, c: &Common) -> impl Fn(&Task) -> u64 + use<> {
        let (least, pace) = (lease_ms(c), self.roots.as_ref().map(|r| r.pace));
        move |t| pace.map_or(least, |p| p.lease(t, least))
    }

    /// The same for one that says every while that it is still at it ([`speaks`]): it is gone when it has said nothing for so long.
    fn words(&self, c: &Common) -> impl Fn(&Task) -> u64 + use<> {
        let (least, pace) = (lease_ms(c), self.roots.as_ref().map(|r| r.pace));
        move |t| pace.map_or(least, |p| p.word(t, least))
    }

    /// For how long one of the network's own has a job to itself, though it says that it is still at it. No prover says so of one proof for longer than [`LONGEST_PROOF_MS`].
    fn alone(&self, c: &Common) -> impl Fn(&Task) -> u64 + use<> {
        let (least, pace) = (LEASES_ALONE * lease_ms(c), self.roots.as_ref().map(|r| r.pace));
        move |t| pace.map_or(least, |p| p.alone(t, least, LONGEST_PROOF_MS))
    }

    /// The prover `id` is still at what it has a lease on, so the lease goes on.
    fn still_at(&mut self, c: &Common, id: u32) {
        let word = self.words(c);
        self.provers.insert(id, c.now_ms);
        self.lent.iter_mut().for_each(|(t, l)| l.renews(id, c.now_ms + word(t)));
    }

    /// The proof of `t` is here and good. What it took one of the network's own counts for the next, also when its time with the job was over; a stranger may have kept it for as long as it liked.
    fn proved(&mut self, c: &Common, t: &Task, by: u32) -> NodeEffect {
        let l = self.lent.remove(t).filter(|_| !is_stranger(by)).unwrap_or_default();
        if let Some(since) = l.since(by) {
            let took = c.now_ms.saturating_sub(since);
            // It was slow, and it was at it.
            let good_for = l.owed.get(&by).copied().unwrap_or(u64::from(took < self.alone(c)(t)));
            self.owes.brought(by, good_for);
            // Whoever began after it kept the job from nobody, however long it was at it. One that had it before may have.
            for (id, proofs) in l.owed.iter().filter(|(id, _)| **id != by && l.since(**id).is_some_and(|at| at >= since)) {
                self.owes.brought(*id, *proofs);
            }
            if let Some(r) = &mut self.roots {
                r.pace.proved(t, took);
            }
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
            Task::Alone(_) | Task::Span { .. } | Task::Root { .. } => " for L1",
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
                let bytes = unhex("a batch", &settled_wire_hex);
                let s = bytes.as_ref().map_err(Clone::clone).and_then(|b| decode_settled_step_batch(b).ok_or_else(|| "not a proved batch".to_string()));
                let ok = s.and_then(|s| {
                    if s.header != q.a.header {
                        return Err("a proof of another batch".into());
                    }
                    c.env.prepare(s.batch.claims.iter().zip(&s.claims.proofs))?;
                    let public = PublicPart::from_bytes(q.how.public_hex.as_slice())?;
                    // As the members checked it, though the next batches are made here already.
                    let proved = q.a.tape.published().len();
                    q.a.as_made(&mut c.env, &public, |env| s.verify_with_trailer(&env.world, &env.of, &q.a.place, q.a.inbox, &q.pre_state, proved))?;
                    checked::none_waits()?;
                    c.env.keep_admissions(&s.claims.proofs)
                });
                checked::none_waits()?;
                if let Err(e) = ok {
                    q.refused = Some((q.refused.as_ref().map_or(1, |r| r.0 + 1), e.clone()));
                    return Err(self.not_proved(c, &t, by, &e));
                }
                q.settled = Some(bytes?.into());
                let out = vec![self.proved(c, &t, by)];
                after_proofs(out, self.certify(seq, c))
            }
            ProverOutput::L1TransparentSpan { first_seq: first, last_seq: last, key_hex, proof_words, .. } => {
                // A batch may settle by a root of its own, and which of the two a proof is its key says.
                let of_roots = super::root_key().is_ok_and(|k| key_hex == hex::encode(crate::l1::sealed_key_digest(&k[0])));
                let L1ExecutionKind::L1ZkProof { closing, .. } = &c.manifest.execution;
                let closed = closing.as_ref() == Some(&key_hex);
                let root = self.roots.as_ref().filter(|_| of_roots).and_then(|r| r.wants_root(first, last));
                let t = if let Some(t) = root {
                    t
                } else if closed {
                    // What it was asked for as a child is here for L1 at once, unless something is folded with it by now.
                    if first != last || !self.roots.as_ref().is_some_and(|r| r.takes_closing(first)) {
                        return Ok(vec![]);
                    }
                    Task::Child(first)
                } else if first == last && !of_roots {
                    Task::Alone(first)
                } else if !of_roots && self.idle.get(first, last).is_some_and(|s| s.words.is_none()) {
                    Task::Span { first, last }
                } else {
                    return Ok(vec![]);
                };
                if matches!(t, Task::Alone(_)) && self.behind.get(&first).is_none_or(|q| q.l1_proof.is_some()) {
                    return Ok(vec![]);
                }
                let keys = if closed { super::closing_key()? } else if matches!(t, Task::Root { .. }) { super::root_key()? } else { super::vault_key(&c.manifest)? };
                let ours = hex::encode(crate::l1::sealed_key_digest(&keys[0]));
                let told = self.roots.as_ref().and_then(|r| r.says(&t));
                let good = if key_hex != ours {
                    Err(format!("it is under the key {key_hex}, and the vault's is {ours}"))
                } else if let Some(told) = &told {
                    self.takes(c, &keys, &proof_words, first, last, [&told.deposits, &told.exits])
                } else {
                    let tape = &self.behind[&first].a.tape;
                    let [deposits, exits] = self.idle.get(first, last).filter(|_| matches!(t, Task::Span { .. })).map_or([&tape.deposits, &tape.exits], |s| s.flows.each_ref());
                    self.takes(c, &keys, &proof_words, first, last, [deposits, exits])
                };
                checked::none_waits()?;
                if let Err(e) = good {
                    return Err(self.not_proved(c, &t, by, &e));
                }
                let out = vec![self.proved(c, &t, by)];
                match (&t, &mut self.roots) {
                    (Task::Root { .. }, Some(r)) => r.take_root(&t, proof_words),
                    (Task::Span { .. }, _) => self.idle.take(first, last, proof_words),
                    _ => {
                        let q = self.behind.get_mut(&first).ok_or("a batch")?;
                        (q.l1_proof, q.closed) = (Some(proof_words), closed);
                    }
                }
                if closed && let Some(r) = &mut self.roots {
                    r.closed(first);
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
            ProverOutput::Custody { .. } => Err("custody proofs go directly to the vault verifier".into()),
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

    /// Publish batch `seq` when a quorum has signed its header. Where the members vote for stake, wallets go by the stakes that the manifest's entry names and not by today's, so a quorum of those is
    /// waited for a while.
    fn signed(&mut self, c: &mut Common, seq: u64) -> Result<Effects, String> {
        let Some(q) = self.behind.get_mut(&seq).filter(|q| q.cert.is_none()) else { return Ok(vec![]) };
        let (quorum, stakes) = (c.com.roster.quorum as usize, c.manifest.stakes());
        if !c.com.reached(seq, &q.signatures.keys().copied().collect()) {
            return Ok(vec![]);
        }
        let since = *q.reached_ms.get_or_insert(c.now_ms);
        fn sum<'a>(mut of: impl Iterator<Item = &'a u64>) -> Option<u64> {
            of.try_fold(0u64, |n, s| n.checked_add(*s))
        }
        let enough = sum(q.signatures.keys().filter_map(|i| stakes.get(*i as usize))).zip(sum(stakes.iter())).is_some_and(|(s, t)| dsig_solana_wire::finality::quorum(s, t));
        if !stakes.is_empty() && !enough && c.now_ms < since + 2 * c.round_ms {
            return Ok(vec![]);
        }
        let most = if c.com.weights.is_some() { usize::MAX } else { quorum };
        let [cert, after_cert] = [0, 1].map(|n| Certificate { members: c.roster.clone(), stakes: stakes.clone(), signatures: q.signatures.iter().take(most).map(|(i, s)| (*i, s[n])).collect() });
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
        c.show(View { header: q.a.header, cert, availability: q.a.availability.clone(), state: Arc::new(q.a.after.clone()) });
        q.replies.publish(&self.swap_receipts);
        q.updates.publish(&self.swap_receipts);
        let mut out = q.tell_all();
        out.push(NodeEffect::WsBroadcast(WsEvent::BatchCertified {
            seq,
            post_state_hex: hex::encode(q.a.header.post_state),
            zoda_hex: hex::encode(q.a.header.zoda),
        }));
        // The others are asked for from the disk ([`Self::strip`]): as a message a batch has up to 32 MB.
        self.strips.insert(seq, msg);
        while self.strips.len() > STRIPS {
            self.strips.pop_first();
        }
        out.extend(self.certify(seq + 1, c)?);
        out.extend(self.push(c)?);
        Ok(out)
    }

    /// One of the last certified batches, from this node's disk.
    pub(super) fn kept(&self, seq: u64) -> Option<Strip> {
        self.published.get(seq)
    }

    /// The certified batch `seq` as it was published, also before this node last started.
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
        if let Some(s) = again.filter(|s| s.refused == 0) {
            out.extend(self.says_it_goes_on(c, first, s.last));
        }
        if again.is_some_and(|s| c.now_ms.saturating_sub(s.at_ms) < 4 * c.round_ms) {
            return Ok(out);
        }
        if let (Some(s), Some(r)) = (again.filter(|s| s.last > first && s.refused >= MOST_REFUSED), &mut self.roots) {
            self.idle.give_up(first);
            r.give_up(first);
            self.sent = None;
            out.push(NodeEffect::Proofs(prover_market::Event::GivenUp { first, last: s.last }));
            out.push(alert("root_refused", format!("L1 did not take the batches {first} to {} by one proof: they settle one by one", s.last)));
            return Ok(out);
        }
        out.extend(self.says_what_it_settles(c, first));
        // What it has begun it goes on with, whoever says that it settles it too.
        if again.is_none() && self.ahead.sent != Some(first) && self.is_left(c, first) {
            // Nothing waits for it, and what was said above is said.
            out.extend(self.prepare(c, first).unwrap_or_else(|e| vec![alert("settlement", format!("nothing is checked early: {e}"))]));
            return Ok(out);
        }
        let Some((action, last, proof)) = self.next_settlement(c, first)? else { return Ok(out) };
        let now = c.now_ms;
        self.sent = Some(again.filter(|s| s.last == last).map_or(Sent { first, last, since_ms: now, at_ms: now, refused: 0 }, |s| Sent { at_ms: now, ..s }));
        if let Some(task) = proof {
            out.push(NodeEffect::Proofs(prover_market::Event::Selected { task }));
        }
        // Whatever else L1 was checking for it, this comes in its place.
        self.ahead.sent.take_if(|s| *s != first);
        out.extend(self.says_it_begins(c, first, last));
        out.push(NodeEffect::SubmitL1(action));
        Ok(out)
    }

    /// Have L1 check the proof of what this producer settles next, while others settle what it waits for, from the batch `first` on. It settles nothing, nobody is paid for it, and the settlement that comes later is the same as
    /// without it, but for what it finds done.
    ///
    /// Not where waiting batches settle together ([`idle`]). L1 comes to the next ones sooner then, before as many have come to go with them. In the simulator, over eight sets of delays, a batch waited an eighth less, and a long
    /// queue cost a seventh more: more settlements, with fewer in each.
    fn prepare(&mut self, c: &Common, first: u64) -> Result<Effects, String> {
        if self.roots.as_ref().is_none_or(|r| idle::Idle::direct(c, r.most()) > 1) {
            return Ok(vec![]);
        }
        let maker = |seq| Some(c.chain.as_ref()?.position(&c.chain.as_ref()?.block(seq)?.producer)? as u32);
        let next = self.settlers.ahead(first, maker);
        let ready = self.ahead.ready(first, c.now_ms, |seq| next.is_some_and(|n| seq < n.0), |_| next.is_some());
        let Some((seq, last)) = next.filter(|n| ready == Some(n.0)) else { return Ok(vec![]) };
        // By the same choice as when L1 comes to it.
        let Some((action, ..)) = self.next_settlement(c, seq)?.filter(|a| a.1 == last) else { return Ok(vec![]) };
        let before: Vec<[u8; 32]> = self.behind.range(first..seq).map(|b| digest_of(&b.1.a.header)).collect();
        if before.len() as u64 != seq - first {
            return Ok(vec![]);
        }
        let Some(check) = action.prepare_after(before) else { return Ok(vec![]) };
        self.ahead.sent = Some(seq);
        let mut out = self.says_it_begins(c, seq, last);
        out.push(NodeEffect::SubmitL1(check));
        Ok(out)
    }

    /// Tell the other producers that L1 begins to check this one's proof of those batches.
    fn says_it_begins(&mut self, c: &Common, first: u64, last: u64) -> Effects {
        let says = self.turn.is_some() && !c.manifest.execution.custody_room() && self.settlers.says(first, last, true);
        says.then(|| to_all(BroadcastTarget::AllProducers, WireMsg::Settles { first, last, begun: true })).into_iter().collect()
    }

    /// Tell them so again, every while: whoever hears it leaves the batch to this one for longer. Not after L1 has refused it, for then another may try.
    fn says_it_goes_on(&mut self, c: &Common, first: u64, last: u64) -> Effects {
        let says = self.turn.is_some() && !c.manifest.execution.custody_room() && self.settlers.says_again(first, c.now_ms);
        says.then(|| to_all(BroadcastTarget::AllProducers, WireMsg::Settles { first, last, begun: true })).into_iter().collect()
    }

    /// Tell the other producers of each settlement from the batch `next` on that this one has the proof of, once.
    fn says_what_it_settles(&mut self, c: &Common, next: u64) -> Effects {
        if self.turn.is_none() || c.manifest.execution.custody_room() {
            return vec![];
        }
        let certified = |seq: u64| self.behind.get(&seq).and_then(|q| q.cert.as_ref()).is_some();
        let mut has = vec![];
        let mut seq = next;
        while let Some(q) = self.behind.get(&seq) {
            let span = self.idle.at(seq).filter(|s| s.words.is_some()).map(|s| s.last);
            let last = span.or_else(|| self.roots.as_ref()?.ready(seq).map(|r| r.last)).or_else(|| q.l1_proof.as_ref().map(|_| seq));
            // Not before it may begin itself: the others' time runs from the word on.
            let may = q.until_ms.is_none_or(|t| t <= c.now_ms);
            has.extend(last.filter(|l| may && certified(*l)).map(|l| (seq, l)));
            seq = last.unwrap_or(seq) + 1;
        }
        has.into_iter().filter(|(first, last)| self.settlers.says(*first, *last, false)).map(|(first, last)| to_all(BroadcastTarget::AllProducers, WireMsg::Settles { first, last, begun: false })).collect()
    }

    /// Whether the settlement that L1 waits for is left to another producer, which has said that it has the proof.
    fn is_left(&mut self, c: &Common, first: u64) -> bool {
        // The time of a word runs here alone, so also for a batch whose maker is not known here: nobody has it proved as long as the word stands.
        let maker = c.chain.as_ref().and_then(|k| k.position(&k.block(first)?.producer)).unwrap_or(0);
        let long = self.is_long(first, first);
        self.settlers.leaves(first, maker as u32, long, c.now_ms).is_some()
    }

    /// Whether L1 is shown proofs about private notes with those batches.
    fn is_long(&self, first: u64, last: u64) -> bool {
        self.behind.range(first..=last).any(|(_, q)| q.a.proofs.iter().any(|p| !matches!(p, Proof::Signed { .. })))
    }

    /// Use the same span selection for status and submission.
    fn direct_span(&self, c: &Common, first: u64, asks: u64) -> Option<(&idle::Span, bool)> {
        let s = self.idle.at(first)?;
        let warrant = |n: u64| self.behind.get(&n).and_then(|q| c.warrant(n, q.cert.as_ref()?));
        // Nobody waits for a run that cannot be sent yet, if the batch's own proof is there and L1 takes it by itself.
        let alone = self.behind.get(&first).is_some_and(|q| q.l1_proof.is_some() && asks <= q.a.header.inbox);
        let ready = s.words.is_some() && warrant(s.last).is_some() && c.now_ms >= s.due && self.behind.get(&s.last).is_some_and(|q| asks <= q.a.header.inbox);
        (ready || !alone).then_some((s, ready))
    }

    /// The action, last batch and exact prover task chosen for this settlement. `None` while something is still to be made. Anybody may settle a batch: its maker does, and the other
    /// producers when that takes too long.
    fn next_settlement(&self, c: &Common, first: u64) -> Result<Option<(L1Action, u64, Option<Task>)>, String> {
        // The custody prover submits its checked receipt. A legacy step proof cannot stand in for one.
        if c.manifest.execution.custody_room() {
            return Ok(None);
        }
        let warrant = |seq: u64| self.behind.get(&seq).and_then(|q| c.warrant(seq, q.cert.as_ref()?));
        let asks = c.l1.as_ref().map_or(0, |l| l.asks(c.l1_slot));
        if let Some((s, ready)) = self.direct_span(c, first, asks) {
            let last = s.last;
            let (true, Some(words), Some(cert), Some(q)) = (ready, &s.words, warrant(last), self.behind.get(&last)) else { return Ok(None) };
            let [vk_words, book_words] = super::vault_key(&c.manifest)?;
            let action = L1Action::SettleTrustlessProof {
                header: q.a.header,
                cert,
                between: self.behind.range(first..last).map(|b| digest_of(&b.1.a.header)).collect(),
                vk_words,
                book_words,
                proof_words: words.clone(),
                deposits: s.flows[0].clone(),
                exits: s.flows[1].clone(),
                shown: self.shown(c, first, last)?,
                keep: true,
            };
            return Ok(Some((action, last, Some(Task::Span { first, last }))));
        }
        let Some(q) = self.behind.get(&first).filter(|q| q.until_ms.is_none_or(|t| t <= c.now_ms)) else { return Ok(None) };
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
        #[cfg(feature = "node-tests")]
        if !c.env.proved {
            return Ok(Some((L1Action::SimulatedCheck { header, cert }, first, None)));
        }
        let Some(proof_words) = q.l1_proof.clone() else { return Ok(None) };
        let [vk_words, book_words] = if q.closed { super::closing_key()? } else { super::vault_key(&c.manifest)? };
        let (deposits, exits) = (q.a.tape.deposits.clone(), q.a.tape.exits.clone());
        let action = L1Action::SettleTrustlessProof { header, cert, between: vec![], vk_words, book_words, proof_words, deposits, exits, shown: self.shown(c, first, first)?, keep: true };
        Ok(Some((action, first, Some(Task::Alone(first)))))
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
        let (next, frozen) = (l1.seq, l1.frozen);
        self.pending.observe(next, self.head.seq)?;
        let submitted = self.sent.map(|s| s.first);
        let mut out = self.settled(c, wal)?;
        // What L1 checked early for a batch that another has settled is of no more use, and its rent comes back.
        let left = self.ahead.sent.take_if(|s| *s < next || frozen).is_some_and(|s| submitted != Some(s)) || left;
        if let Some(l) = c.l1.as_ref().filter(|l| l.inbox == l.deposits_total_count) {
            self.custody_prefix = (l.inbox, l.inbox_chain);
        }
        self.lent.retain(|t, _| t.first() >= next);
        self.wanted.retain(|t| t.first() >= next);
        out.extend(left.then_some(NodeEffect::SubmitL1(L1Action::Tidy)));
        self.drop_stale_blind(c, &mut out)?;
        out.extend(self.pending.ready(next, self.head.seq)?.into_iter().map(NodeEffect::Proofs));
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
        let mine = self.sent.is_some_and(|s| s.first < next && s.last + 1 == next);
        if let Some(r) = &mut self.roots {
            if let Some(s) = self.sent.take_if(|s| s.first < next).filter(|s| s.last + 1 == next) {
                let (ms, long) = (c.now_ms.saturating_sub(s.since_ms), self.behind.range(s.first..=s.last).any(|(_, q)| q.a.proofs.iter().any(|p| !matches!(p, Proof::Signed { .. }))));
                // What L1 had checked before says nothing of how long a settlement takes.
                if self.ahead.sent != Some(s.first) {
                    r.pace.settled(ms);
                    self.settlers.took(long, ms);
                }
            }
            self.idle.settled(next);
            r.settled(next);
        }
        self.settlers.settled(next);
        let mut out = vec![];
        if mine && self.turn.is_some() {
            out.push(to_all(BroadcastTarget::AllProducers, WireMsg::Settled { next }));
        }
        while let Some((&seq, q)) = self.behind.first_key_value().filter(|b| *b.0 < next) {
            if seq + 1 == next && trail != q.a.header.leaves(&HostKeccak256) {
                return Err(format!("L1 settled another batch at {seq}"));
            }
            let light = c.views.get(&seq);
            // The batch after the settled one names this one, so its lock is kept with the state. Where there are many producers the chain has it.
            let last = if self.turn.is_some() { None } else { Some(q.how.locked()?) };
            let (by, var) = (beside(&last, light)?, q.var);
            wal.append(&WalRecord::SequencerSettled { seq, post_state: q.a.header.post_state, released_var: var }).map_err(|e| e.to_string())?;
            let mut step = WalRecord::LedgerStep { seq, header_bytes: q.a.header.to_bytes(), script: q.a.script.to_bytes(), beside: by };
            let prefix = q.replies.append_to(&mut step);
            wal.append(&step).map_err(|e| e.to_string())?;
            let WalRecord::LedgerStep { beside: mut by, .. } = step else { unreachable!() };
            by.truncate(prefix);
            let (_, mut q) = self.behind.pop_first().expect("the first");
            if let Some(s) = q.settles.filter(|_| q.a.header.inbox > q.a.inbox) {
                self.custody_prefix = (s.statement.consumed_to, s.statement.consumed_inbox_chain);
            }
            out.extend(Self::let_go(c, seq, &mut q)?);
            // L1 can settle before this producer receives the certificate.
            if q.cert.is_none() {
                q.replies.publish(&self.swap_receipts);
                q.updates.publish(&self.swap_receipts);
            }
            if q.replies.any() {
                self.previous_sum = q.replies;
            }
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
            if let Some(journal) = &mut self.flow_evidence {
                journal.forget_before(seq.saturating_add(1))?;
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
        let mut base = WalRecord::LedgerBase { seq: from, whole, beside };
        self.previous_sum.append_to(&mut base);
        let mut kept = vec![base];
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
            let ((blind, lock), public) = (q.how.locked()?, q.how.public_hex.clone());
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
        if let PeerId::Committee(member) = from {
            self.heard.insert(member, c.now_ms);
        }
        match msg {
            WireMsg::Wish { word } if c.manifest.two_gear.is_some() => {
                if c.chain.as_ref().is_some_and(|k| word.number < k.locked()) {
                    return super::wish::decision(c, from, word.number);
                }
                super::wish::prefer_report(c, &word)?;
                Ok(self.turn.as_mut().map_or_else(Vec::new, |t| t.clock.hear(c, from, word)))
            }
            WireMsg::CastVote { vote_wire_hex } => self.on_vote(c, wal, from, &vote_wire_hex),
            WireMsg::TicketReleaseReply { member, seq, release_wire_hex, slot_key_hex, signature_hex, flow_share_hex, flow_proof_hex, tickets_hex, seal_vote_hex, .. } => {
                let bytes = |what, x: Option<String>| x.map(|x| unhex(what, &x)).transpose();
                let signature = decode_hex_exact("a signature", &signature_hex.ok_or("an answer to a lock without its member's signature")?)?;
                let gave = Gave { share: bytes("a share", flow_share_hex)?, proof: bytes("a share's proof", flow_proof_hex)?, tickets: bytes("tickets' keys", tickets_hex)?, seal: bytes("a signature of inputs", seal_vote_hex)? };
                let opens = slots::encode_opens(gave.share.as_deref(), gave.tickets.as_deref());
                self.on_release(c, wal, from, seq, slots::Given { member, release: bytes("a release", release_wire_hex)?, slot_keys: bytes("keys", slot_key_hex)?, opens, signature }, gave)
            }
            WireMsg::TicketKeyReply { member, key_wire_hex } => self.on_key(c, wal, from, member, &key_wire_hex),
            WireMsg::HeaderSignatureReply { member, seq, signature_hex, after_signature_hex, settlement_signature_hex, .. } => {
                let word = settlement_signature_hex.filter(|_| from == PeerId::Committee(member)).map_or(Ok(()), |s| self.on_word(c, member, seq, &s));
                let mut out = self.on_signature(c, from, member, seq, [&signature_hex, &after_signature_hex])?;
                out.extend(word.err().map(|e| alert("settlement_signature", e)));
                Ok(out)
            }
            WireMsg::SpanSigned { member, first, last, signature_hex } if from == PeerId::Committee(member) => {
                let Some(j) = self.joint.as_mut().filter(|j| (j.first, j.last) == (first, last)) else { return Ok(vec![]) };
                let quorum = c.quorum_at(j.first)?.ok_or("no committee of this span")?;
                let sig = unhex("span signature", &signature_hex)?;
                j.hears(&quorum, member, first, last, &sig)?;
                Ok(vec![])
            }
            WireMsg::PollProverJob { prover_id, within } if from == PeerId::Prover(prover_id) => self.assign(c, from, prover_id, within, false),
            WireMsg::PollBatchProof { prover_id } if from == PeerId::Prover(prover_id) => self.assign(c, from, prover_id, None, true),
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
            WireMsg::AdmissionReply { statement_words, zolean_cert_hex } => {
                let lacks = c.env.lacks(&self.head.admitted)?;
                if !lacks.is_empty() {
                    c.env.admit(&lacks, statement_words, unhex("a certificate", &zolean_cert_hex)?)?;
                }
                self.try_open(c, wal)
            }
            WireMsg::PolkaReached { polka_cert_hex } if self.turn.is_some() => {
                let mut out = self.hear_polka(c, from, &wire::decode_blind_cert(&unhex("a certificate", &polka_cert_hex)?).ok_or("not a certificate")?)?;
                out.extend(self.follow(c, wal)?);
                Ok(out)
            }
            WireMsg::GossipAction { action, signed } if matches!(from, PeerId::Producer(_)) && self.turn.is_some() => {
                if self.queue.len() < MOST_WAITING {
                    let signed = signed.filter(|_| is_paid(&action));
                    self.queue.push_back(Waits { signed, ..Waits::new((None, action)) });
                }
                self.take(c)
            }
            WireMsg::Settles { first, last, begun } => match from {
                PeerId::Producer(by) if self.turn.is_some() => {
                    self.settlers.hear(by, first, last, begun);
                    if begun {
                        self.settlers.hears_at_it(by, first, c.now_ms);
                    }
                    Ok(vec![])
                }
                _ => Err("a word about settling from somebody who makes no batches".into()),
            },
            WireMsg::Settled { next } => match from {
                PeerId::Producer(by) if self.turn.is_some() => Ok(self.settlers.looks(by, next).then_some(NodeEffect::LookAtL1).into_iter().collect()),
                _ => Err("a word about settling from somebody who makes no batches".into()),
            },
            WireMsg::FetchOpened { seq } => Ok(self.opened.get(&seq).map(|m| send(from, m.clone())).into_iter().collect()),
            WireMsg::InclusionList { list_hex, actions } => self.hear_list(c, &list_hex, actions),
            WireMsg::FetchFlowPaid { seq, batch_root_hex } if matches!(from, PeerId::Producer(_)) => self.say_paid(from, seq, &batch_root_hex),
            WireMsg::FlowPaidIs { seq, batch_root_hex, paid_hex } if matches!(from, PeerId::Producer(_)) => self.hear_paid(c, wal, seq, &batch_root_hex, paid_hex),
            WireMsg::FetchTicketColumn { slab, ticket, .. } => Ok(self.columns.get(&(slab, ticket)).into_iter().flat_map(|k| k.values()).map(|k| send(from, tickets::column_msg(k))).collect()),
            WireMsg::TicketColumn { slab, ticket, column_hex } => self.on_column(c, wal, from, (slab, ticket), &unhex("a ticket's key", &column_hex)?),
            WireMsg::SeatSilent { slab, ticket, seat, member, signature_hex } => self.on_silent(c, from, (slab, ticket), seat, member, &signature_hex),
            WireMsg::TicketLeased { slab, ticket, member, owner_hex, signature_hex, active_hex } => self.on_leased(c, from, (slab, ticket), member, &owner_hex, &signature_hex, active_hex.as_deref()),
            WireMsg::TibePrep { member, pool, package_hex } => self.on_tibe_prep(c, from, member, pool, &package_hex),
            WireMsg::TibeOmegaReply { seq, pool, omega_wire_hex } => self.on_tibe_omega(c, from, seq, pool, &omega_wire_hex),
            WireMsg::TibeEchoReply { seq, pool, echo_wire_hex } => self.on_tibe_echo(c, from, seq, pool, &echo_wire_hex),
            WireMsg::TibeZetaReply { seq, pool, zeta_wire_hex } => self.on_tibe_zeta(c, wal, from, seq, pool, &zeta_wire_hex),
            WireMsg::ZeroLeakClearingReply { seq, batch_root_hex, roster, slot_idx, member, round, payload_hex, signature_hex } => {
                self.on_zero_leak_reply(c, wal, from, seq, &batch_root_hex, &roster, slot_idx, member, round, &payload_hex, &signature_hex)
            }
            WireMsg::PublishDaStrip { seq, script_hex: Some(_), .. }
                if seq < self.head.seq && self.pending.wants(seq).is_some() => {
                let s = Strip::read(&msg)?;
                if s.header.seq != seq { return Err("wrong maker response number".into()); }
                let mut out: Effects = self.recover_fees(c, &s)?.into_iter().map(NodeEffect::Proofs).collect();
                out.push(NodeEffect::LookAtL1);
                Ok(out)
            }
            WireMsg::PublishDaStrip { seq, .. } if self.unseen(c) == Some(seq) => {
                let s = Strip::read(&msg)?;
                if s.header.post_state != self.head.ledger.commitment() {
                    return Err("another batch than the one that this node made".into());
                }
                c.check_strip(&s)?;
                self.published.put(&s, true)?;
                c.show(View { header: s.header, cert: s.cert, availability: s.availability, state: Arc::new(self.head.clone()) });
                Ok(vec![])
            }
            WireMsg::PublishDaStrip { .. } if self.turn.is_some() => {
                let s = Strip::read(&msg)?;
                let seq = s.header.seq;
                // What this node asked for, when it could not open the next batch.
                if seq >= self.head.seq && self.behind.is_empty() && self.lost(c) && c.chain.as_ref().is_some_and(|k| seq < k.locked()) {
                    c.check_strip(&s)?;
                    let mut out = c.begin_taking(&s, None)?;
                    if seq == self.head.seq && !c.is_taking() {
                        if s.script.is_some() {
                            let (state, meter, inside) = c.metered_again(&self.head, &s)?;
                            self.pending.before_advance(wal, seq)?;
                            out.extend(self.script_fees(c, &s, &state, &meter, inside)?.into_iter().map(NodeEffect::Proofs));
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
                let waits = self.behind.get(&seq).is_some_and(|q| q.cert.is_none() && q.a.header == s.header);
                // It may come before this node has opened that batch, and it comes once: it is kept for whoever asks this node, also after a restart.
                let lacks = !self.published.has(seq) && c.last_settled().is_none_or(|n| seq + KEPT as u64 > n);
                if !waits && !lacks {
                    return Ok(vec![]);
                }
                match c.check_strip(&s) {
                    Err(e) if waits => return Err(e),
                    Err(_) => return Ok(vec![]),
                    Ok(()) => self.published.put(&s, true)?,
                }
                if waits { self.on_cert(c, seq, s.cert, msg) } else { Ok(vec![]) }
            }
            WireMsg::PublishDaStrip { .. } | WireMsg::DaSampleReply { .. } => Ok(vec![]),
            _ => Err("not a message for the sequencer".into()),
        }
    }

    // --- Erasure-free adaptive lattice TIBE extraction driver (`Prep -> Lock -> ω -> WCert -> Echo -> ζ -> Comb`) ---

    fn drive_tibe(&self, c: &Common) -> Result<Effects, String> {
        let (Some(f), Some(tibe)) = (&self.flight, &c.tibe) else { return Ok(vec![]) };
        let Some(tf) = &f.tibe else { return Ok(vec![]) };
        if tf.combined.is_some() {
            return Ok(vec![]);
        }
        let n = c.roster.len() as u32;
        let seq = f.p.blind.lane.seq;
        let pool = tf.pool;
        if tf.prep_bundle.is_none() {
            let msg = WireMsg::TibePrepRequest { pool };
            return Ok((0..n).filter(|m| !tf.preps.contains_key(m)).map(|m| send(PeerId::Committee(m), msg.clone())).collect());
        }
        // Strict `Lock`-before-`ω` boundary: never ask for `ω`, `Echo`, or `ζ` before the batch lock exists.
        let Some(lock) = &f.p.lock else { return Ok(vec![]) };
        if tf.w_cert.is_none() {
            let prep_bundle = tf.prep_bundle.as_ref().expect("prep_bundle checked");
            let msg = WireMsg::TibeLockOmega {
                batch_wire_hex: hex::encode(encode_blind_batch(&f.p.blind)),
                lock_cert_hex: hex::encode(encode_blind_cert(lock)?),
                pool,
                prep_bundle_hex: hex::encode(prep_bundle),
            };
            return Ok((0..n).filter(|m| !tf.omegas.contains_key(m)).map(|m| send(PeerId::Committee(m), msg.clone())).collect());
        }
        if tf.echo_cert.is_none() {
            let (w_bytes, _) = tf.w_cert.as_ref().expect("w_cert checked");
            let msg = WireMsg::TibeCertW { seq, pool, w_cert_hex: hex::encode(w_bytes) };
            return Ok((0..n).filter(|m| !tf.echoes.contains_key(m)).map(|m| send(PeerId::Committee(m), msg.clone())).collect());
        }
        let echo_bytes = tf.echo_cert.as_ref().expect("echo_cert checked");
        let _ = tibe;
        let msg = WireMsg::TibeEchoCert { seq, pool, echo_cert_hex: hex::encode(echo_bytes) };
        Ok((0..n).filter(|m| !tf.zetas.contains_key(m)).map(|m| send(PeerId::Committee(m), msg.clone())).collect())
    }

    fn on_tibe_prep(&mut self, c: &Common, from: PeerId, member: u32, pool: u64, package_hex: &str) -> Result<Effects, String> {
        if from != PeerId::Committee(member) {
            return Err("tibe prep from another member".into());
        }
        let tibe = c.tibe.as_ref().ok_or("no lattice TIBE configured")?;
        let pkg = tibe::decode_prep_package(&unhex("tibe prep", package_hex)?).ok_or("malformed tibe prep package")?;
        if pkg.dealer != member as usize
            || pkg.pool != pool
            || pkg.key_commits.len() != tibe.setup.n
            || pkg.envelopes.len() != tibe.setup.n
        {
            return Err("tibe prep dealer, pool, or seat count mismatch".into());
        }
        let Some(tf) = self.flight.as_mut().and_then(|f| f.tibe.as_mut()).filter(|tf| tf.pool == pool) else {
            return Ok(vec![]);
        };
        if tf.prep_bundle.is_some() {
            return Ok(vec![]);
        }
        tf.preps.insert(member, pkg);
        let dealer_seats: usize = tf
            .preps
            .keys()
            .map(|&m| tibe.seating.seats.get(m as usize).copied().unwrap_or(0) as usize)
            .sum();
        if dealer_seats >= tibe.setup.prep_min_qualified() {
            let pkgs: Vec<_> = tf.preps.values().cloned().collect();
            tf.prep_bundle = Some(tibe::encode_prep_bundle(&pkgs));
            return self.drive_tibe(c);
        }
        Ok(vec![])
    }

    fn on_tibe_omega(&mut self, c: &Common, from: PeerId, seq: u64, pool: u64, omega_wire_hex: &str) -> Result<Effects, String> {
        let tibe = c.tibe.as_ref().ok_or("no lattice TIBE configured")?;
        let omega = SignedOmega::from_bytes(tibe.params(), &unhex("tibe omega", omega_wire_hex)?).ok_or("malformed tibe omega")?;
        if from != PeerId::Committee(omega.member) || omega.seq != seq || omega.pool != pool {
            return Err("tibe omega sender or seq/pool mismatch".into());
        }
        if !omega.verify(&c.roster, &tibe.seating, tibe.params()) {
            return Err("tibe omega invalid signature or seat ownership".into());
        }
        let Some(f) = self.flight.as_mut().filter(|f| f.p.blind.lane.seq == seq && f.p.lock.is_some()) else {
            return Ok(vec![]);
        };
        if omega.batch_root != f.root {
            return Err("tibe omega batch root mismatch".into());
        }
        let Some(tf) = f.tibe.as_mut().filter(|tf| tf.pool == pool) else {
            return Ok(vec![]);
        };
        if tf.w_cert.is_some() {
            return Ok(vec![]);
        }
        tf.omegas.insert(omega.member, omega);
        let shares: Vec<_> = tf.omegas.values().flat_map(|o| o.shares.iter().cloned()).collect();
        if shares.len() < tibe.setup.agree_min() {
            return Ok(vec![]);
        }
        let salt = TibeKeys::batch_tibe_id(&f.p.blind).batch_id;
        match tibe.certify_omega(&f.p.blind, pool, &shares, &salt) {
            Ok(cw) => {
                let mut out: Effects = cw
                    .off_seats
                    .iter()
                    .map(|&seat| {
                        let holder = tibe.seating.holder(seat as u32);
                        alert("committee_bad_release", format!("tibe seat {seat} (member {holder:?}) sent off-polynomial omega share at seq {seq}"))
                    })
                    .collect();
                let all_omegas: Vec<_> = tf.omegas.values().cloned().collect();
                tf.w_cert = Some((tibe::encode_w_cert(tibe.params(), &all_omegas), cw));
                out.extend(self.drive_tibe(c)?);
                Ok(out)
            }
            // Still collecting honest shares to outnumber a Byzantine seat.
            Err(_) => Ok(vec![]),
        }
    }

    fn on_tibe_echo(&mut self, c: &Common, from: PeerId, seq: u64, pool: u64, echo_wire_hex: &str) -> Result<Effects, String> {
        let tibe = c.tibe.as_ref().ok_or("no lattice TIBE configured")?;
        let echo = SignedEcho::from_bytes(&unhex("tibe echo", echo_wire_hex)?).ok_or("malformed tibe echo")?;
        if from != PeerId::Committee(echo.member) || echo.seq != seq || echo.pool != pool {
            return Err("tibe echo sender or seq/pool mismatch".into());
        }
        if !echo.verify(&c.roster) {
            return Err("tibe echo invalid signature".into());
        }
        let Some(f) = self.flight.as_mut().filter(|f| f.p.blind.lane.seq == seq && f.p.lock.is_some()) else {
            return Ok(vec![]);
        };
        let Some(tf) = f.tibe.as_mut().filter(|tf| tf.pool == pool) else {
            return Ok(vec![]);
        };
        let Some((_, cw)) = &tf.w_cert else {
            return Ok(vec![]);
        };
        if echo.batch_root != f.root || echo.w_digest != cw.w_digest {
            return Err("tibe echo batch root or challenge digest mismatch".into());
        }
        if tf.echo_cert.is_some() {
            return Ok(vec![]);
        }
        tf.echoes.insert(echo.member, echo);
        let seats: usize = tf.echoes.keys().map(|&m| tibe.seating.seats.get(m as usize).copied().unwrap_or(0) as usize).sum();
        if seats >= tibe.setup.threshold {
            let list: Vec<_> = tf.echoes.values().cloned().collect();
            tf.echo_cert = Some(tibe::encode_echo_cert(&list));
            return self.drive_tibe(c);
        }
        Ok(vec![])
    }

    fn on_tibe_zeta(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, seq: u64, pool: u64, zeta_wire_hex: &str) -> Result<Effects, String> {
        let tibe = c.tibe.clone().ok_or("no lattice TIBE configured")?;
        let zeta = SignedZeta::from_bytes(tibe.params(), &unhex("tibe zeta", zeta_wire_hex)?).ok_or("malformed tibe zeta")?;
        if from != PeerId::Committee(zeta.member) || zeta.seq != seq || zeta.pool != pool {
            return Err("tibe zeta sender or seq/pool mismatch".into());
        }
        if !zeta.verify(&c.roster, &tibe.seating, tibe.params()) {
            return Err("tibe zeta invalid signature or seat ownership".into());
        }
        let Some(f) = self.flight.as_mut().filter(|f| f.p.blind.lane.seq == seq && f.p.lock.is_some()) else {
            return Ok(vec![]);
        };
        let Some(tf) = f.tibe.as_mut().filter(|tf| tf.pool == pool) else {
            return Ok(vec![]);
        };
        let Some((_, cw)) = &tf.w_cert else {
            return Ok(vec![]);
        };
        if zeta.batch_root != f.root || zeta.w_digest != cw.w_digest {
            return Err("tibe zeta batch root or challenge digest mismatch".into());
        }
        if tf.combined.is_some() {
            return Ok(vec![]);
        }
        tf.zetas.insert(zeta.member, zeta);
        let shares: Vec<_> = tf.zetas.values().flat_map(|z| z.shares.iter().cloned()).collect();
        if shares.len() < tibe.setup.agree_min() {
            return Ok(vec![]);
        }
        let salt = TibeKeys::batch_tibe_id(&f.p.blind).batch_id;
        match tibe.combine_zeta(&f.p.blind, pool, &cw.w, &shares, &salt) {
            Ok(comb) => {
                let mut out: Effects = comb
                    .off_seats
                    .iter()
                    .map(|&seat| {
                        let holder = tibe.seating.holder(seat as u32);
                        alert("committee_bad_release", format!("tibe seat {seat} (member {holder:?}) sent off-polynomial zeta share at seq {seq}"))
                    })
                    .collect();
                tf.combined = Some(comb);
                out.extend(self.try_open(c, wal)?);
                Ok(out)
            }
            // Still collecting honest shares to outnumber a Byzantine seat.
            Err(_) => Ok(vec![]),
        }
    }
}

#[cfg(test)]
mod apart {
    use super::super::{ROUNDS, checked, judged};
    use super::first_bad;

    #[test]
    fn certified_wait_separates_stake_queue_and_proof_progress() {
        use super::{Task, certified_wait};
        let wait = |stake, required| certified_wait((7, 7), stake, 12, required, [
            Task::Committee(7), Task::Alone(8), Task::Child(7),
        ].into_iter());
        assert_eq!(wait(Some((false, Some(8))), 12), "waiting for the stake certificate after batch 7");
        for tip in [None, Some(7)] {
            assert_eq!(wait(Some((true, tip)), 12), "waiting to see the stake certificate after batch 7 on Solana");
        }
        let ready = Some((true, Some(8)));
        assert_eq!(wait(ready, 13), "the batch covers 12 queue entries and Solana requires 13");
        assert_eq!(wait(ready, 12), "a prover holds the child job for batch 7");
        assert_eq!(wait(None, 0), wait(ready, 12));
        let span = Task::Span { first: 7, last: 8 };
        assert_eq!(certified_wait((7, 8), ready, 13, 13, [span].into_iter()),
            "waiting to see the stake certificate after batch 8 on Solana");
        assert_eq!(certified_wait((7, 8), Some((true, Some(9))), 13, 13, [span].into_iter()),
            "a prover holds the span job for batches 7 through 8");
        assert_eq!(certified_wait((7, 7), None, 0, 0, [Task::Span { first: 6, last: 9 }].into_iter()),
            "a prover holds the span job for batches 6 through 9");
        assert_eq!(certified_wait((7, 7), None, 0, 0, [Task::Committee(7), Task::Alone(8)].into_iter()),
            "L1 has not settled it");
    }


    #[test]
    fn flow_limit_tracks_attempted_orders_and_ignores_other_batches() {
        let mut limit = super::FlowLimit::FULL;
        for (attempt, expected) in [(8, 4), (4, 3), (2, 3), (0, 3)] {
            limit.missed(attempt);
            assert_eq!(limit.0, expected);
            limit.locked(0);
            assert_eq!(limit.0, expected);
        }
        limit.locked(2);
        assert_eq!(limit.0, 6);
        limit.locked(4);
        assert_eq!(limit.0, 12);
    }

    #[test]
    fn certification_fanout_shares_wire_payloads() {
        use super::{Arc, Sequencing, WireMsg};
        let msg = WireMsg::CertifySettledBatch {
            at_instance_hex: "01".into(), at_epoch: 2, at_seq: 3, at_inbox_chain_hex: "04".into(), inbox: 5,
            pre_state_hex: "06".into(), settled_wire_hex: vec![7].into(),
            sequencing: Arc::new(Sequencing {
                batch_wire_hex: "08".into(), lock_cert_hex: "09".into(), public_hex: vec![0xab; 4096].into(),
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
            assert!(Arc::ptr_eq(sequencing, s) && std::ptr::eq(settled_wire_hex.as_slice(), x.as_slice()));
        }
        let WireMsg::CertifySettledBatch { sequencing: s, .. } = &mut copies[0] else { unreachable!() };
        Arc::make_mut(s).slot_part_hex = Some("12".into());
        assert!(sequencing.slot_part_hex.is_none());
        // A lock that opens nothing is shown as it always was, and one that does has the batch's public part.
        let shown = |public_hex| WireMsg::RequestTicketRelease { batch_wire_hex: "aa".into(), lock_cert_hex: "bb".into(), public_hex };
        assert_eq!(serde_json::to_string(&shown(None)).unwrap(), r#"{"type":"request_ticket_release","batch_wire_hex":"aa","lock_cert_hex":"bb"}"#);
        assert_eq!(serde_json::to_string(&shown(Some(vec![255].into()))).unwrap(), r#"{"type":"request_ticket_release","batch_wire_hex":"aa","lock_cert_hex":"bb","public_hex":"ff"}"#);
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
            change: None, keeper_cap_hex: None, crowd: panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::Private,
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
            let mut p = super::PublicPart { slot: 17, deposits: vec![vec![0xab; 64].into()], ..Default::default() };
            let expected = p.to_bytes();
            if mask & 1 != 0 { p.flow_shares_hex.push(vec![0xaa].into()); }
            if mask & 2 != 0 { p.flow_paid_hex = Some(vec![0xbb].into()); }
            if mask & 4 != 0 { p.opened_ggm_hex.push(vec![0xcc].into()); }
            assert_eq!(p.inputs(), expected);
            let mut original = p.clone();
            original.flow_shares_hex.clear();
            let mut view = p.with_items(&p.items);
            assert_eq!(view.to_bytes(), p.to_bytes());
            view.flow_shares_hex = &[];
            assert_eq!(view.to_bytes(), original.to_bytes());
            let mut received = p.to_bytes();
            received.push(b' ');
            let locked = p.locked_bytes(&received);
            assert_eq!(locked.as_ref(), if mask == 0 { &received[..] } else { &expected[..] });
            // What a batch names is its public part as it was locked, whatever was opened of it since.
            assert_eq!(super::PublicPart::locked(&p.to_bytes()).unwrap(), super::PublicPart::digest(&expected));
        }
    }

    #[test]
    fn ticket_columns_open_each_envelope_once() {
        use super::{MOST_COLUMNS, TicketOpenings};
        // The largest committee whose settlement fits, at the column cache
        // limit. Reversed ticket order and duplicate deliveries must cost
        // the same as the order in which the envelopes appear.
        const SEATS: usize = 35;
        for reverse in [false, true] {
            let ticket = |i: usize| ((i % 2) as u32, (i / 2) as u32);
            let mut work = TicketOpenings::new((0..MOST_COLUMNS).map(ticket));
            for i in 0..MOST_COLUMNS {
                work.watch(ticket(i), (0..SEATS).collect(), None);
            }
            let (mut opened, mut calls) = (vec![], 0);
            for j in 0..MOST_COLUMNS {
                let at = ticket(if reverse { MOST_COLUMNS - 1 - j } else { j });
                for seat in 1..=SEATS {
                    let ready = work.received(at, seat - 1, false);
                    assert_eq!(ready, j + 1 == MOST_COLUMNS && seat == SEATS);
                    if !ready {
                        assert!(!work.open(&mut opened, |_| panic!("another ticket still lacks columns")));
                    }
                }
            }
            let mut read = |i: usize| {
                calls += 1;
                Some(i.to_string())
            };
            assert!(work.open(&mut opened, &mut read));
            assert!(work.open(&mut opened, &mut read));
            assert_eq!(calls, MOST_COLUMNS);
            assert!(opened.iter().enumerate().all(|(i, s)| s == &i.to_string()));
        }

        // A cached ticket was evicted. After its columns return, only the
        // last envelope still needs a release. A tick or a duplicate cannot
        // cause the successful prefix to be decrypted again.
        let mut work = TicketOpenings::new([(7, 5), (7, 1), (9, 1)].into_iter());
        work.watch((7, 1), vec![1, 3], None);
        work.watch((7, 5), vec![1], None);
        work.watch((9, 1), vec![1], None);
        assert!(!work.received((7, 1), 1, false));
        assert!(!work.received((7, 1), 1, false));
        assert!(!work.received((7, 5), 1, false));
        assert!(!work.received((7, 1), 2, false));
        assert!(!work.received((9, 1), 1, false));
        assert!(!work.received((11, 1), 3, false));
        assert!(work.received((7, 1), 3, false));
        let mut opened = vec![];
        assert!(!work.open(&mut opened, |i| (i < 2).then(|| i.to_string())));
        assert_eq!(opened, ["0", "1"]);
        let releases = |b| [0, b, 2].map(|n| super::Release { member: 0, bytes: vec![n] });
        work.released(Some(&releases(1)), &releases(1));
        assert!(!work.open(&mut opened, |_| panic!("nothing changed")));
        work.released(None, &releases(1));
        assert!(work.open(&mut opened, |i| { assert_eq!(i, 2); Some("2".into()) }));
        assert_eq!(opened, ["0", "1", "2"]);
        work.released(Some(&releases(1)), &releases(3));
        assert!(work.open(&mut opened, |i| { assert_eq!(i, 1); Some("3".into()) }));
        assert_eq!(opened, ["0", "3", "2"]);
        work.watch((7, 1), vec![1, 3], None);
        work.invalidate(1);
        assert!(!work.received((7, 1), 3, false));
        assert!(work.received((7, 1), 1, false));
        assert!(work.open(&mut opened, |i| { assert_eq!(i, 1); Some("4".into()) }));
        assert_eq!(opened, ["0", "4", "2"]);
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
            assert_eq!(copies.get(), [0, 0, 0, 0, 0, 5, 6 + 6 * 5, 7 + 7 * 6 + 21 * 5][n]);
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
            if n == 7 {
                for (i, j) in (0..n).flat_map(|i| (i + 1..n).map(move |j| (i, j))) {
                    expected.push((0..n).filter(|k| ![i, j].contains(k)).collect());
                }
            }
            assert_eq!(calls, expected);
        }
        assert_eq!(super::opening_shares(shares[..5].iter(), 4, |_| true).unwrap(), shares[..5]);
        assert_eq!(super::opening_shares(shares.iter(), 4, |xs| !xs.contains(&3)).unwrap(), [0, 1, 2, 4, 5, 6]);
        // As many wrong ones as seven members bear, and one more than that.
        assert_eq!(super::opening_shares(shares.iter(), 4, |xs| !xs.contains(&0) && !xs.contains(&6)).unwrap(), [1, 2, 3, 4, 5]);
        assert!(super::opening_shares(shares.iter(), 4, |xs| [0, 2, 6].iter().all(|w| !xs.contains(w))).is_none());
        // Of many members it stops somewhere.
        let (mut calls, many) = (0, [(); 40]);
        assert!(super::opening_shares(many.iter(), 26, |_| { calls += 1; false }).is_none() && calls == super::MOST_TRIES);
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
                    l.lend(STRANGE + s, 0, 100, true);
                    if spoil {
                        l.passes(STRANGE + s, 100);
                    }
                }
                let honest = STRANGE + strangers;
                assert!(l.beside.len() <= KNOWN && l.passed.is_empty());
                l.lend(honest, 5, 105, true);
                l.lend(honest, 50, 505, true);
                assert!(l.of(honest).is_some_and(|t| t.until == 105), "asking again makes no lease longer");
                assert!(l.free_for(own) && l.free_for(named));
                l.lend(own, 0, 100, false);
                assert!(l.has(own) && !l.free_for(named), "one of the network's own has it, and no other of those starts beside it");
                // One of the network's own that lets its lease run out is passed over for a while.
                assert_eq!(l.expire(100, 100), Some((own, 100)));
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

    #[test]
    fn a_flight_reads_the_public_part_once() {
        use crate::book::{MOST_ITEMS, PUBLIC_READS, PublicItem};
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            committee_size: 35, fault_bound: 0, max_seqs: 2, max_rounds: 1, tickets: 0, ticket_bits: 0, pool: false,
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let mut node = NodeCore::open(&RoleConfig::load(&made.sequencer).unwrap(), &made.manifest).unwrap();
        let (c, Role::Sequencer(s)) = (&mut node.common, &mut node.of) else { unreachable!() };
        // Fill the item byte budget. This exercises delivery and WAL framing, not action execution.
        let item = |size| PublicItem::from(MempoolAction::Name { tx_hex: "a".repeat(size) });
        let size = MOST_ITEMS - serde_json::to_vec(&item(0)).unwrap().len();
        let public = PublicPart { slot: 1, items: vec![item(size)], ..Default::default() }.to_bytes();
        let lane = c.com.lane(0, 0);
        let (blind, availability) = BlindBatch::new(lane, [0; 50], 0, vec![], vec![], PublicPart::digest(&public)).unwrap();
        let p = Proposal { round: 0, blind, availability, public: public.into(), shows: Shows::default(), polka: None, lock: None };
        let ptr = p.public.as_slice().as_ptr();
        let logged = p.to_bytes().unwrap();
        let before = PUBLIC_READS.get();
        let out = s.launch(c, &mut node.wal, p, vec![]).unwrap();
        let Some(NodeEffect::Broadcast { msg: WireMsg::ProposeBlind { public_hex: Some(sent), .. }, .. }) = out.first() else { panic!("a proposal") };
        assert_eq!(sent.as_slice().as_ptr(), ptr);
        let f = s.flight.as_ref().unwrap();
        assert_eq!(f.public.to_bytes(), sent.as_slice());
        assert_eq!(Proposal::from_bytes(&logged).unwrap().to_bytes().unwrap(), logged);
        for _ in 0..c.roster.len() {
            let WireMsg::ProposeBlind { public_hex: Some(again), .. } = f.p.msg(&lane).unwrap() else { unreachable!() };
            assert_eq!(again.as_slice().as_ptr(), ptr);
        }
        assert_eq!(PUBLIC_READS.get() - before, 1);
    }

    #[test]
    fn a_certified_view_and_the_next_batch_share_one_snapshot() {
        use panzk_zkvm::solana_squared::batch::{Availability, publish};
        use panzk_zkvm::solana_squared::operator::Certificate;
        use dsig_solana_wire::bridge_vault::{Header, HEADER_BYTES};
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 2, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let mut node = NodeCore::open(&RoleConfig::load(&made.sequencer).unwrap(), &made.manifest).unwrap();
        let c = &mut node.common;
        let mut next = c.newest().clone();
        next.seq = 1;
        let data = b"one batch";
        c.show(super::View {
            state: next.into(),
            header: Header::from_bytes(&[0; HEADER_BYTES]),
            cert: Certificate { members: vec![], signatures: vec![], stakes: vec![] },
            availability: Availability::open_under(&[7; 50], data, &publish(data).unwrap().1).unwrap(),
        });
        assert_eq!(c.newest().seq, 1);
        assert!(std::ptr::eq(c.state(), c.newest()));
        assert_eq!(c.genesis.seq, 0);
    }

    #[test]
    fn a_refused_settlement_is_planned_again_from_its_first_batch() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 2, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.sequencer).unwrap() };
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        let (c, Role::Sequencer(s)) = (&node.common, &mut node.of) else { unreachable!() };
        s.roots = Some(Roots::new(64, lease_ms(c)));
        for last in [0, 1] {
            s.sent = Some(Sent { first: 0, last, since_ms: c.now_ms, at_ms: c.now_ms, refused: 0 });
            assert_eq!(s.at_l1(c).next, last + 1);
            s.on_refused(0, 1 - last);
            assert_eq!(s.at_l1(c).next, last + 1, "a refusal of a different span");
            s.on_refused(0, last);
            let at = s.at_l1(c);
            assert_eq!((at.next, at.busy_ms), (0, 0));
            assert_eq!(s.sent.unwrap().refused, 1, "keep the count for root fallback");
        }
    }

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
            s.lent.entry(t).or_default().lend(by, c.now_ms, c.now_ms + lease, is_stranger(by));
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
        use panzk_zkvm::solana_squared::economics::trace_bits;
        let (trace, all) = (trace_bits(2, 0), 10_000_000);
        let meter = crate::book::FeeMeter { data: 3_000, proving: trace, ..Default::default() };
        let of = |inside: u64, fees| {
            let (_, events) = prover_market::allocate::<u32>(0, fees, &meter, inside * PROOF_FEE, 5_000, [1; 32], &[[2; 32]], None).unwrap();
            events.iter().find_map(|e| match e {
                prover_market::Event::Collected { lamports, .. } => Some(*lamports),
                _ => None,
            }).unwrap_or(0)
        };
        assert_eq!([0, 1, 3].map(|n| of(n, all)), [0, 1, 3].map(|n| trace + n * PROOF_FEE));
        // The data first, and never more than there is.
        assert_eq!([0, 3_000, 3_001, 3_000 + trace + PROOF_FEE + 1].map(|f| of(1, f)), [0, 0, 1, trace + PROOF_FEE]);
    }

    /// The watchtowers hear of a member's signature of a locked batch's inputs when it comes with what the member gives, and once (both on `stake.so` and on `--vault checks`), and of nothing that is no
    /// member's signature of these inputs.
    #[test]
    fn whoever_opens_a_batch_tells_the_watchtowers_what_each_member_signed() {
        use ed25519_dalek::Signer as _;
        let dir = tempfile::tempdir().unwrap();
        for custody in [true, false] {
            // Each vault gets its own roster, keys and role files. Only the
            // custody manifest binds a first set of forced-entry windows.
            let mut options = KeygenOptions {
                max_seqs: 2, max_rounds: 1, ticket_bits: 0, custody,
                ..KeygenOptions::new(dir.path().join(if custody { "beside" } else { "own" }))
            };
            if custody {
                options.execution = L1ExecutionKind::in_room(format!("open:{}", hex::encode([0x77; 32])));
                options.batch_circuit = Some([3; 32]);
                options.escape_circuit = Some([4; 32]);
            }
            let made = generate_cluster_configs(&options).unwrap();
            let manifest = &made.manifest;
            assert_eq!(manifest.custody.is_some(), custody);
            assert_eq!(manifest.first_windows().unwrap().is_some(), custody);
            if custody {
                // Dropping the vault but retaining its windows is not a
                // valid way to construct the second network.
                let mixed = crate::config::NetworkManifest { custody: None, ..manifest.clone() };
                assert!(mixed.first_windows().is_err());
            }
            let cfg = RoleConfig::load(&made.sequencer).unwrap();
            let node = NodeCore::open(&cfg, manifest).unwrap();
            let c = &node.common;
            let seq = 1;
            let signed = batch_seal(&c.env.instance, seq, &PublicPart { slot: 1, deposits: vec![vec![0xab; 64].into()], ..Default::default() }.to_bytes()).unwrap();
            assert_eq!(signed.vault, crate::anchor::batch_domain(&c.env.instance));
            let of = Inputs { sum: None, orders: vec![], notes: vec![], envelopes: vec![] };
            let mut s = Sealed { opening: TicketOpenings::default(), of, signed, votes: SealVotes::default(), seal: None, told: BTreeSet::new(), shares: BTreeMap::new(), given: BTreeMap::new(), zero_leak_mode: false, sealed_voters: BTreeSet::new(), zero_leak: None, zero_leak_last_msg: None, zero_leak_cert: None, zero_leak_faulted: BTreeSet::new(), zero_leak_retries: 0 };
            let key = load_ed25519_signing_key(made.keys_dir.join("committee-1.ed25519.key")).unwrap();
            let vote = |of: &AnchorSeal| AnchorVote::Ed25519 { seat: 1, voter_pk: key.verifying_key().to_bytes(), sig: key.sign(&of.to_bytes()).to_bytes() };
            let gives = |s: &mut Sealed, from: u32, v: &AnchorVote| Sequencer::counts(c, s, seq, from, Gave { seal: Some(v.to_bytes()), ..Gave::default() });
            let heard = |out: Effects| -> Vec<WireMsg> {
                out.into_iter().filter_map(|e| if let NodeEffect::Broadcast { target: BroadcastTarget::AllWatchtowers, msg } = e { Some(msg) } else { None }).collect()
            };
            // Of other inputs, in another member's name, and with no signature at all.
            assert!(gives(&mut s, 1, &vote(&AnchorSeal { inputs_root: [9; 32], ..signed })).is_err());
            assert!(gives(&mut s, 2, &vote(&signed)).is_err());
            assert!(Sequencer::counts(c, &mut s, seq, 1, Gave::default()).is_err());
            assert!(s.told.is_empty());
            let first = heard(gives(&mut s, 1, &vote(&signed)).unwrap());
            assert!(heard(gives(&mut s, 1, &vote(&signed)).unwrap()).is_empty(), "each signature once");
            assert!(s.has(1) && !s.has(2));
            let expected = WireMsg::anchor_signed(&signed, &[(key.verifying_key().to_bytes(), key.sign(&signed.to_bytes()).to_bytes())]);
            assert_eq!(serde_json::to_value(&first).unwrap(), serde_json::to_value([expected]).unwrap(), "custody={custody}");
        }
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
        let public = &s.flight.as_ref().unwrap().public;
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

    /// A batch that passes the producer's own assembly and `provable` check but
    /// fails member replay (`replays`) is never proposed: `take_apart` refuses
    /// only the offending item and proposes the healthy items cleanly.
    #[test]
    fn producer_does_not_propose_a_batch_that_fails_member_replay() {
        let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so");
        let so = std::fs::read(std::env::var_os("SOLANA_SQUARED_SBF_SO").unwrap_or_else(|| built.into())).expect("solana_squared_sbf.so");
        let dir = tempfile::tempdir().unwrap();
        let options = KeygenOptions {
            max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false,
            execution: crate::config::L1ExecutionKind::in_room(crate::cli::ROOM),
            ..KeygenOptions::new(dir.path().join("net"))
        };
        let made = generate_cluster_configs(&options).unwrap();
        let l1 = bootstrap_l1(&made.manifest, &so, &made.keys_dir).unwrap();
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.sequencer).unwrap() };
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        assert!(node.common.env.venues);
        let Role::Sequencer(s) = &mut node.of else { panic!("a sequencer") };
        s.spoils_replay = Some(|p| p.items.iter().any(|i| matches!(i.action, MempoolAction::CreateAccount { number: 9, .. })));
        let seen = l1.observe_vault().unwrap();
        let at = seen.genesis + 10 * seen.slot_len;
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
        for (req_id, number) in [(1, 0), (2, 9), (3, 0)] {
            let action = MempoolAction::CreateAccount { vk: Keys::new([req_id as u8; 32]).vk(), commitment: [7, 0, 0, 0], number, signer_pubkey_hex: None };
            hear(node.handle(NodeIn::ClientRpc { req_id, req: RpcRequest::SubmitAction { action } }).unwrap());
        }
        let proposed = (1..20).any(|n| hear(node.handle(NodeIn::Tick { now_ms: n * 60_000, l1_slot: at }).unwrap()));
        assert!(proposed, "{:#?}", node.status());
        let [(2, RpcResponse::Err(why))] = &told[..] else { panic!("who was told what: {told:?}") };
        assert!(why.contains("member replay made different published data"), "{why}");
        let Role::Sequencer(s) = &node.of else { panic!("a sequencer") };
        assert_eq!(s.unprovable, 1);
        let public = &s.flight.as_ref().unwrap().public;
        assert_eq!(public.items.len(), 2);
        assert!(public.items.iter().all(|i| !matches!(i.action, MempoolAction::CreateAccount { number: 9, .. })));
    }

    /// Once a batch is locked, if post-lock assembly passes `provable` but diverges
    /// in an off-ledger side-state field (`opened_notes`), `try_open` refuses to
    /// certify it: it records `stuck`, emits `batch_unprovable`, and replies `Err`
    /// to waiting callers.
    #[test]
    fn locked_batch_that_fails_member_replay_sticks_instead_of_certifying() {
        let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so");
        let so = std::fs::read(std::env::var_os("SOLANA_SQUARED_SBF_SO").unwrap_or_else(|| built.into())).expect("solana_squared_sbf.so");
        let dir = tempfile::tempdir().unwrap();
        let options = KeygenOptions {
            max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false,
            execution: crate::config::L1ExecutionKind::in_room(crate::cli::ROOM),
            ..KeygenOptions::new(dir.path().join("net"))
        };
        let made = generate_cluster_configs(&options).unwrap();
        let l1 = bootstrap_l1(&made.manifest, &so, &made.keys_dir).unwrap();
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.sequencer).unwrap() };
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        let seen = l1.observe_vault().unwrap();
        let at = seen.genesis + 10 * seen.slot_len;
        node.handle(NodeIn::L1Observed(seen)).unwrap();
        let action = MempoolAction::CreateAccount { vk: Keys::new([0x51; 32]).vk(), commitment: [7, 0, 0, 0], number: 0, signer_pubkey_hex: None };
        node.handle(NodeIn::ClientRpc { req_id: 11, req: RpcRequest::SubmitAction { action } }).unwrap();
        let proposed = (1..20).any(|n| {
            node.handle(NodeIn::Tick { now_ms: n * 60_000, l1_slot: at }).unwrap()
                .iter().any(|e| matches!(e, NodeEffect::Broadcast { msg: WireMsg::ProposeBlind { .. }, .. }))
        });
        assert!(proposed);
        let Role::Sequencer(s) = &mut node.of else { panic!("a sequencer") };
        let f = s.flight.as_mut().expect("a flight");
        f.p.lock = Some(BlindCert {
            ballot: Ballot { lane: f.p.blind.lane.into(), phase: Phase::Precommit, batch: f.root },
            votes: vec![],
            seal: panzk_zkvm::solana_squared::blind_seq::Seal::Signed(vec![]),
        });
        s.made = None;
        s.spoils_replay = Some(|_| true);
        let out = s.try_open(&mut node.common, &mut node.wal).unwrap();
        assert!(out.iter().any(|e| matches!(
            e,
            NodeEffect::WsBroadcast(WsEvent::WatchtowerAlert { kind, detail })
                if kind == "batch_unprovable" && detail.contains("member replay made a different state (opened_notes)")
        )), "{out:?}");
        assert!(out.iter().any(|e| matches!(
            e,
            NodeEffect::RpcReply { req_id: 11, resp: RpcResponse::Err(why) }
                if why.contains("member replay made a different state (opened_notes)")
        )), "{out:?}");
        assert!(!out.iter().any(|e| matches!(
            e,
            NodeEffect::Broadcast { msg: WireMsg::CertifySettledBatch { .. }, .. }
        )), "{out:?}");
        let stuck = s.stuck.as_ref().expect("sequencer must record stuck");
        assert_eq!(stuck.seq, 0);
        assert!(stuck.why.contains("member replay made a different state (opened_notes)"), "{}", stuck.why);
        assert!(s.flight.as_ref().unwrap().waiting.is_empty());
    }

    /// Distinguishing tests for zero-leak threshold liveness and WAL mode isolation:
    /// 1. Rejected `AnchorVote`s in `Sequencer::counts` MUST NOT poison `sealed_voters`.
    /// 2. `Sealed::next_zero_leak_attempt` rotates cleanly past faulted/offline seats (`{0,1,2} -> {1,2,3}`)
    ///    and never reuses a consumed `(roster, slot_idx)`.
    /// 3. WAL `record_flow_share_once` distinguishes `b"ZLMODE01"` from legacy full-curve shares in both directions.
    #[test]
    fn zero_leak_voter_isolation_roster_rotation_and_wal_conflict_guard() {
        use ed25519_dalek::Signer as _;
        let dir = tempfile::tempdir().unwrap();
        let o = KeygenOptions {
            max_seqs: 2,
            max_rounds: 1,
            ticket_bits: 0,
            execution: L1ExecutionKind::in_room(crate::cli::ROOM),
            zero_leak_clearing: true,
            zero_leak_slots: 2,
            ..KeygenOptions::new(dir.path().join("net"))
        };
        let made = generate_cluster_configs(&o).unwrap();
        // Verify dealer-split 0600 per-seat stock files exist and have distinct contents.
        let mut stock_bytes = Vec::new();
        for i in 0..4 {
            let p = made.keys_dir.join(format!("committee-{i}.flow-zl.key"));
            let raw = std::fs::read(&p).expect("dealer stock written");
            let stock = ZeroLeakSeatStock::from_bytes(&raw).expect("valid stock");
            assert_eq!(stock.seat, i as u16);
            assert_eq!(stock.has_slot(&[1, 2, 3], 0), i != 0, "seat 0 must hold zero material for roster [1, 2, 3]");
            assert_eq!(stock.has_slot(&[0, 1, 2], 0), i != 3, "seat 3 must hold zero material for roster [0, 1, 2]");
            stock_bytes.push(raw);
        }
        assert_ne!(stock_bytes[0], stock_bytes[1]);

        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.sequencer).unwrap() };
        let node = NodeCore::open(&cfg, &made.manifest).unwrap();
        let c = &node.common;
        let seq = 1;
        let signed = batch_seal(&c.env.instance, seq, &PublicPart { slot: 1, ..Default::default() }.to_bytes()).unwrap();
        let of = Inputs { sum: None, orders: vec![], notes: vec![], envelopes: vec![] };
        let mut s = Sealed {
            opening: TicketOpenings::default(),
            of,
            signed,
            votes: SealVotes::default(),
            seal: None,
            told: BTreeSet::new(),
            shares: BTreeMap::new(),
            given: BTreeMap::new(),
            zero_leak_mode: true,
            sealed_voters: BTreeSet::new(),
            zero_leak: None,
            zero_leak_last_msg: None,
            zero_leak_cert: None,
            zero_leak_faulted: BTreeSet::new(),
            zero_leak_retries: 0,
        };
        let key0 = load_ed25519_signing_key(made.keys_dir.join("committee-0.ed25519.key")).unwrap();
        let bad_seal = AnchorSeal { inputs_root: [0x99; 32], ..signed };
        let bad_vote = AnchorVote::Ed25519 {
            seat: 0,
            voter_pk: key0.verifying_key().to_bytes(),
            sig: key0.sign(&bad_seal.to_bytes()).to_bytes(),
        };
        assert!(Sequencer::counts(c, &mut s, seq, 0, Gave { seal: Some(bad_vote.to_bytes()), ..Gave::default() }).is_err());
        assert!(!s.sealed_voters.contains(&0), "rejected vote MUST NOT enter sealed_voters");

        // All 4 honest seats vote -> roster rotation starts at [0, 1, 2] slot 0, then rotates past faulted seat 0 to [1, 2, 3] slot 0!
        for i in 0..4u16 {
            let k = load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap();
            let v = AnchorVote::Ed25519 { seat: i, voter_pk: k.verifying_key().to_bytes(), sig: k.sign(&signed.to_bytes()).to_bytes() };
            Sequencer::counts(c, &mut s, seq, u32::from(i), Gave { seal: Some(v.to_bytes()), ..Gave::default() }).unwrap();
        }
        assert_eq!(s.sealed_voters.len(), 4);
        // Only the three signers in the first input seal earn its share.
        let (wire, weights) = s.seal.as_ref().unwrap();
        assert_eq!(weights, &[1, 1, 1, 0]);
        let signed = wire.l1_anchor_signers().unwrap().unwrap();
        assert_eq!(signed.iter().map(|s| s.0).collect::<Vec<_>>(), [0, 1, 2]);
        let mut slots = BTreeMap::new();
        assert_eq!(s.next_zero_leak_attempt(&mut slots, 4, 3), Some((vec![0, 1, 2], 0)));
        s.zero_leak_faulted.insert(0);
        assert_eq!(s.next_zero_leak_attempt(&mut slots, 4, 3), Some((vec![1, 2, 3], 0)));
        assert_eq!(s.next_zero_leak_attempt(&mut slots, 4, 3), Some((vec![1, 2, 3], 1)));
        assert_eq!(s.next_zero_leak_attempt(&mut slots, 4, 3), Some((vec![1, 2, 3], 2)));

        // WAL mode-reservation check: pre-existing legacy share returns legacy bytes != b"ZLMODE01",
        // and pre-existing b"ZLMODE01" blocks legacy share release.
        let (mut wal, _records) = Wal::open(&dir.path().join("wal-mode-test")).unwrap();
        let mut replay = ReplayState::default();
        let venue = [0xAA; 32];
        let digest = [0xBB; 32];
        let orders = [[0xCC; 32]];
        let legacy = wal.record_flow_share_once(&mut replay, 10, venue, digest, &orders, || Ok(b"LEGACY_SHARE".to_vec())).unwrap();
        assert_eq!(legacy, b"LEGACY_SHARE");
        let zl_attempt = wal.record_flow_share_once(&mut replay, 10, venue, digest, &orders, || Ok(b"ZLMODE01".to_vec())).unwrap();
        assert_ne!(zl_attempt, b"ZLMODE01", "committee must detect pre-existing legacy WAL entry");

        let orders2 = [[0xDD; 32]];
        let zl_first = wal.record_flow_share_once(&mut replay, 11, venue, digest, &orders2, || Ok(b"ZLMODE01".to_vec())).unwrap();
        assert_eq!(zl_first, b"ZLMODE01");
        let legacy_after_zl = wal.record_flow_share_once(&mut replay, 11, venue, digest, &orders2, || Ok(b"LEGACY_SHARE".to_vec())).unwrap();
        assert_eq!(legacy_after_zl, b"ZLMODE01", "give_share must reject b\"ZLMODE01\" WAL entry");
    }

    /// Regression test: honest `[30, 25, 15]` (70 stake), silent `[20, 10]` (30 stake),
    /// `fast_timeout_ms = 600` (`3Δ` collection window = `150ms`). Persist a prevote certificate
    /// for block `X` across restart, give the idle scheduled leader an off-main-chain copy of `X`
    /// plus conflicting provisional lottery candidate `Y`, with `outstanding = false`, no pending
    /// fast block, no work, no local polka:
    /// 1) `clock.offer()` is absent at `entry + 149ms` and ready at `entry + 150ms`;
    /// 2) `in_turn()` at `+150ms` emits replay `ProposeBlock` for `X` with its `ViewProof`
    ///    (never a fresh or `Y` proposal), both when L1 slot is absent and when `next_seq == number`
    ///    with `pending_fast().is_none()` (where the old idle early return suppressed replay).
    #[test]
    fn idle_leader_replays_persisted_polka_at_3delta() {
        use crate::config::{TwoGear, load_ed25519_signing_key};
        use crate::core::wish;
        use crate::wire::{ViewReport, encode_blind_cert};
        use panzk_zkvm::solana_squared::blind_seq::{Ballot, Phase};

        let dir = tempfile::tempdir().unwrap();
        let mut made = generate_cluster_configs(&KeygenOptions {
            max_seqs: 4, max_rounds: 2, tickets: 0, ticket_bits: 0, pool: false,
            producers: vec![30, 25, 20, 15, 10], seats: 16, slot_len: 1, two_gear: true,
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        made.manifest.two_gear = Some(TwoGear { fast_timeout_ms: 600, stall_slots: 12 });

        let member_keys: Vec<SigningKey> = (0..5)
            .map(|i| load_ed25519_signing_key(RoleConfig::load(&made.committee[i]).unwrap().secret_key_file.unwrap()).unwrap())
            .collect();
        let prod_keys: Vec<SigningKey> = (0..5)
            .map(|i| load_ed25519_signing_key(RoleConfig::load(&made.producers[i]).unwrap().secret_key_file.unwrap()).unwrap())
            .collect();

        // Build fast block X (view 0 by Producer 0 at slot 1) + conflicting empty lottery Y (slot 2).
        let mut p0 = NodeCore::open(&RoleConfig { wal_dir: dir.path().join("wal-p0"), ..RoleConfig::load(&made.producers[0]).unwrap() }, &made.manifest).unwrap();
        p0.handle(NodeIn::L1Observed(wish::synth_l1(&p0.common, 10, 15))).unwrap();
        p0.common.weigh().unwrap();
        let public_x = PublicPart { slot: 1, prices: [1, 1, 1000], ..PublicPart::default() }.to_bytes();
        let digest_x = PublicPart::digest(&public_x);
        let (prev, pair) = p0.common.chain.as_ref().unwrap().before(0).unwrap();
        let (blind_x, avail_x) = BlindBatch::new(
            p0.common.com.lane(0, 0), prev, pair, vec![], vec![],
            proposed_by(&digest_x, &prod_keys[0].verifying_key().to_bytes(), 1, Some(0)),
        ).unwrap();
        let block_x = p0.common.chain.as_mut().unwrap().fast_block(&prod_keys[0], 1, 0, &blind_x, digest_x).unwrap();
        let body_x = Body { blind: blind_x, availability: avail_x, public: public_x.into(), shows: Shows::default() };
        let block_y = p0.common.chain.as_ref().unwrap().unproved(&prod_keys[1], 2, [7; 4], None).unwrap();
        assert_ne!(block_x.header.root(), block_y.header.root());

        // Sign a 70-stake prevote certificate for X from honest [A=30 (0), B=25 (1), D=15 (3)].
        let c_nodes: Vec<NodeCore> = [0usize, 1, 3].into_iter().map(|i| {
            let cfg = RoleConfig { wal_dir: dir.path().join(format!("wal-c{i}")), ..RoleConfig::load(&made.committee[i]).unwrap() };
            let mut n = NodeCore::open(&cfg, &made.manifest).unwrap();
            n.handle(NodeIn::L1Observed(wish::synth_l1(&n.common, 10, 15))).unwrap();
            n.common.weigh().unwrap();
            n
        }).collect();
        let ballot_x = Ballot { lane: p0.common.com.round(0, 1), phase: Phase::Prevote, batch: block_x.batch };
        let votes_x: Vec<_> = c_nodes.iter().flat_map(|n| {
            let Role::Committee(s) = &n.of else { panic!() };
            s.sign_ballot(0, ballot_x)
        }).collect();
        let polka_x = BlindCert::gather(&p0.common.com, ballot_x, &votes_x).unwrap();
        let polka_x_hex = hex::encode(encode_blind_cert(&polka_x).unwrap());

        // Persist the prevote certificate for X in committee-0's WAL and restart committee-0.
        {
            let cfg0 = RoleConfig { wal_dir: dir.path().join("wal-c0-restart"), ..RoleConfig::load(&made.committee[0]).unwrap() };
            let mut n0 = NodeCore::open(&cfg0, &made.manifest).unwrap();
            n0.handle(NodeIn::L1Observed(wish::synth_l1(&n0.common, 10, 15))).unwrap();
            n0.common.weigh().unwrap();
            n0.common.take_one(PeerId::Producer(0), &block_x, Some(body_x.to_wire()), None).unwrap();
            let rec = WalRecord::ViewCertificate { number: 0, round: 1, phase: Phase::Prevote, cert: encode_blind_cert(&polka_x).unwrap() };
            n0.wal.append(&rec).unwrap();
            drop(n0);
            let mut reopened = NodeCore::open(&cfg0, &made.manifest).unwrap();
            reopened.handle(NodeIn::L1Observed(wish::synth_l1(&reopened.common, 10, 15))).unwrap();
            reopened.common.weigh().unwrap();
            reopened.common.take_one(PeerId::Producer(0), &block_x, Some(body_x.to_wire()), None).unwrap();
            let Role::Committee(s0) = &mut reopened.of else { panic!() };
            s0.recover_view(&mut reopened.common, &mut reopened.wal).unwrap();
            assert_eq!(reopened.common.chain.as_ref().unwrap().polka().unwrap().1.header.root(), block_x.header.root());
        }

        // Case 1: Scheduled leader for view 2 (Producer 1) has off-main-chain X + conflicting
        // provisional lottery Y on chain (pending_fast == None, local polka == None, no work,
        // outstanding == false) AND no L1 slot available (`c.l1_slot < genesis`).
        {
            let cfg1 = RoleConfig { wal_dir: dir.path().join("wal-p1-case1"), ..RoleConfig::load(&made.producers[1]).unwrap() };
            let mut p1 = NodeCore::open(&cfg1, &made.manifest).unwrap();
            p1.handle(NodeIn::L1Observed(wish::synth_l1(&p1.common, 10, 15))).unwrap();
            p1.common.weigh().unwrap();
            p1.common.take_one(PeerId::Producer(0), &block_x, Some(body_x.to_wire()), None).unwrap();
            p1.common.chain.as_mut().unwrap().told(&block_y, 15).unwrap();
            p1.common.now_ms = 1_000;
            // Verify preconditions: conflicting Y on main chain, no local polka, no pending fast, no work.
            assert_eq!(p1.common.chain.as_ref().unwrap().tip().root(), block_y.header.root());
            assert!(p1.common.chain.as_ref().unwrap().polka().is_none());
            assert!(p1.common.chain.as_ref().unwrap().pending_fast().is_none());
            let Role::Sequencer(seq1) = &mut p1.of else { panic!() };
            assert!(!seq1.has_some(&p1.common));
            // Deliver 70-stake view-2 reports from honest [0, 1, 3]; member 0 carries polka_x.
            for (m, prior) in [(0u32, Some((block_x.header.root(), polka_x_hex.clone()))), (1, None), (3, None)] {
                let w = wish::sign_word(&p1.common, 0, m, 2, Some(ViewReport { tip: block_y.header.root(), prior }), &member_keys[m as usize]);
                seq1.turn.as_mut().unwrap().clock.hear(&p1.common, PeerId::Committee(m), w);
            }
            // Absent at entry + 149ms, ready at entry + 150ms.
            p1.common.now_ms = 1_149;
            assert!(seq1.turn.as_ref().unwrap().clock.offer(&p1.common, 0, &seq1.key).is_none());
            p1.common.now_ms = 1_150;
            let offer = seq1.turn.as_ref().unwrap().clock.offer(&p1.common, 0, &seq1.key).expect("offer at +150ms");
            assert_eq!(offer.tip, Some(block_x.header.root()));
            // Remove L1 slot availability (`l1_slot < genesis` => `k.slot(l1_slot) == None`): replay must still emit!
            p1.common.l1_slot = 5;
            assert!(p1.common.chain.as_ref().unwrap().slot(p1.common.l1_slot).is_none());
            let out = seq1.in_turn(&mut p1.common, &mut p1.wal).unwrap();
            let proposed = out.iter().find_map(|e| match e {
                NodeEffect::Broadcast { msg: WireMsg::ProposeBlock { number, round, block_hex, polka_hex, proof, .. }, .. } => {
                    Some((*number, *round, block_hex.clone(), polka_hex.clone(), proof.clone()))
                }
                _ => None,
            }).expect("idle leader must emit replay ProposeBlock for X");
            assert_eq!((proposed.0, proposed.1), (0, 2));
            let decoded = Common::block_of(&proposed.2).unwrap();
            assert_eq!(decoded.header.root(), block_x.header.root(), "must replay X, never fresh or Y");
            assert!(proposed.3.is_some(), "replay must carry X's polka");
            let proof = proposed.4.expect("replay must carry ViewProof");
            wish::verify_offer(&p1.common, 0, 2, &decoded, Some(&polka_x), &proof).unwrap();

            // A retained side block remains the exact value to replay,
            // even with another candidate on the current chain.
            let first = out.iter().find_map(|e| match e {
                NodeEffect::Broadcast { target: BroadcastTarget::AllCommittee, msg: m @ WireMsg::ProposeBlock { .. } } =>
                    Some(serde_json::to_vec(m).unwrap()),
                _ => None,
            }).unwrap();
            let wait = p1.common.retry_ms();
            p1.common.now_ms += wait;
            let again = seq1.call(&p1.common).unwrap();
            assert!(matches!(again.as_slice(), [NodeEffect::Broadcast { target: BroadcastTarget::AllCommittee, msg }]
                if serde_json::to_vec(msg).unwrap() == first));

            // A certificate for Y can arrive before its lock. X leaves the
            // index while the voting number stays at zero. The old request
            // cannot be sent or turned into a request for Y in the same view.
            let k = p1.common.chain.as_mut().unwrap();
            assert!(k.has(&block_x.header.root()));
            assert_eq!(k.tip().root(), block_y.header.root());
            k.certify(0, k.signed_digest(&block_y)).unwrap();
            assert_eq!((k.voting(), k.done(), k.floor()), (Some(0), 1, 1));
            assert!(!k.has(&block_x.header.root()) && k.has(&block_y.header.root()));
            for _ in 0..2 {
                p1.common.now_ms += wait;
                let retry = seq1.call(&p1.common).expect("no retry of a superseded proposal");
                assert!(retry.is_empty());
                let turn = seq1.turn.as_ref().unwrap();
                let previous = turn.asked.as_ref().unwrap();
                assert_eq!((previous.number, previous.round, previous.block, previous.sent), (0, 2, block_x.header.root(), 1));
                assert_eq!(turn.proof.as_ref().unwrap().signature_hex, proof.signature_hex);
            }
            // A first attempt to send a missing value still reports the error.
            assert!(Sequencer::call_msg(&p1.common, 0, 2, &block_x.header.root(), None).is_err());
            // The fixture retained only Y's header. An indexed block whose
            // file is missing is different from a pruned proposal.
            assert!(p1.common.chain.as_ref().unwrap().whole(&block_y.header.root()).is_none());
            assert!(Sequencer::call_msg(&p1.common, 0, 2, &block_y.header.root(), None).is_err());
        }

        // Case 2: Exact idle-early-return gate (`next_seq == 0`, `outstanding == false`,
        // `pending_fast().is_none()`, `!work`, `polka().is_none()`, L1 slot available).
        // Use a non-empty off-main-chain lottery candidate X_lot in `k.side` with a valid 70-stake polka.
        {
            let cfg2 = RoleConfig { wal_dir: dir.path().join("wal-p1-case2"), ..RoleConfig::load(&made.producers[1]).unwrap() };
            let mut p1 = NodeCore::open(&cfg2, &made.manifest).unwrap();
            p1.handle(NodeIn::L1Observed(wish::synth_l1(&p1.common, 10, 15))).unwrap();
            p1.common.weigh().unwrap();
            let public_xl = PublicPart { slot: 3, prices: [1, 1, 1000], ..PublicPart::default() }.to_bytes();
            let digest_xl = PublicPart::digest(&public_xl);
            let (blind_xl, avail_xl) = BlindBatch::new(
                p1.common.com.lane(0, 0), prev, pair, vec![], vec![],
                proposed_by(&digest_xl, &prod_keys[0].verifying_key().to_bytes(), 3, None),
            ).unwrap();
            let x_lot = p1.common.chain.as_ref().unwrap().unproved(&prod_keys[0], 3, [9; 4], Some((blind_xl.root(), blind_xl.next_pair()))).unwrap();
            let x_lot = Block { public: digest_xl, ..x_lot };
            let body_xl = Body { blind: blind_xl, availability: avail_xl, public: public_xl.into(), shows: Shows::default() };
            let ballot_xl = Ballot { lane: p1.common.com.round(0, 1), phase: Phase::Prevote, batch: x_lot.batch };
            let votes_xl: Vec<_> = c_nodes.iter().flat_map(|n| {
                let Role::Committee(s) = &n.of else { panic!() };
                s.sign_ballot(0, ballot_xl)
            }).collect();
            let polka_xl = BlindCert::gather(&p1.common.com, ballot_xl, &votes_xl).unwrap();
            let polka_xl_hex = hex::encode(encode_blind_cert(&polka_xl).unwrap());

            // Keep X_lot off main chain (`told` leaves it in `side` until body vouches, then `next_seq` stays 0
            // if we don't promote or we keep `x_lot` in `side` with `next_seq == 0`).
            p1.common.chain.as_mut().unwrap().told(&x_lot, 15).unwrap();
            p1.common.chain.as_ref().unwrap().keep_side(&x_lot).unwrap();
            p1.common.keep_body(body_xl).unwrap();
            p1.common.chain.as_mut().unwrap().vouch(&x_lot.header.root());
            // Verify exact idle preconditions: next_seq == 0, pending_fast == None, polka == None, no work, L1 slot available!
            assert_eq!(p1.common.chain.as_ref().unwrap().next_seq(), 0);
            assert!(p1.common.chain.as_ref().unwrap().pending_fast().is_none());
            assert!(p1.common.chain.as_ref().unwrap().polka().is_none());
            assert!(p1.common.chain.as_ref().unwrap().slot(p1.common.l1_slot).is_some());
            p1.common.now_ms = 2_000;
            let parent_root = p1.common.chain.as_ref().unwrap().tip().root();
            let Role::Sequencer(seq1) = &mut p1.of else { panic!() };
            assert!(!seq1.has_some(&p1.common));
            for (m, prior) in [(0u32, Some((x_lot.header.root(), polka_xl_hex))), (1, None), (3, None)] {
                let w = wish::sign_word(&p1.common, 0, m, 2, Some(ViewReport { tip: parent_root, prior }), &member_keys[m as usize]);
                seq1.turn.as_mut().unwrap().clock.hear(&p1.common, PeerId::Committee(m), w);
            }
            p1.common.now_ms = 2_149;
            assert!(seq1.turn.as_ref().unwrap().clock.offer(&p1.common, 0, &seq1.key).is_none());
            p1.common.now_ms = 2_150;
            let offer = seq1.turn.as_ref().unwrap().clock.offer(&p1.common, 0, &seq1.key).expect("offer at +150ms");
            assert_eq!(offer.tip, Some(x_lot.header.root()));
            let out = seq1.in_turn(&mut p1.common, &mut p1.wal).unwrap();
            let proposed = out.iter().find_map(|e| match e {
                NodeEffect::Broadcast { msg: WireMsg::ProposeBlock { number, round, block_hex, polka_hex, proof, .. }, .. } => {
                    Some((*number, *round, block_hex.clone(), polka_hex.clone(), proof.clone()))
                }
                _ => None,
            }).expect("idle leader at next_seq==number must emit replay ProposeBlock");
            assert_eq!((proposed.0, proposed.1), (0, 2));
            let decoded = Common::block_of(&proposed.2).unwrap();
            assert_eq!(decoded.header.root(), x_lot.header.root());
            assert!(proposed.3.is_some());
            wish::verify_offer(&p1.common, 0, 2, &decoded, Some(&polka_xl), &proposed.4.unwrap()).unwrap();

            // It sends that again for as long as the quorum is in its view, and no more once the quorum wished for the next.
            let sends = |out: Effects| out.iter().any(|e| matches!(e, NodeEffect::Broadcast { msg: WireMsg::ProposeBlock { .. }, .. }));
            p1.common.now_ms += p1.common.retry_ms();
            assert!(sends(seq1.call(&p1.common).unwrap()));
            let next: Vec<_> = [0u32, 1, 3].into_iter().map(|m| wish::sign_word(&p1.common, 0, m, 3, None, &member_keys[m as usize])).collect();
            for w in next {
                seq1.turn.as_mut().unwrap().clock.hear(&p1.common, PeerId::Committee(w.member), w);
            }
            p1.common.now_ms += p1.common.retry_ms();
            assert!(!sends(seq1.call(&p1.common).unwrap()), "the proposal of a view that the quorum has left is sent again");
        }
    }

    /// View-1 fresh `prepare_block` must never pack view-0 lane-bound slotted orders
    /// left in `self.blind` after a view-0 block advances `self.round(c)` from 0 to 1.
    #[test]
    fn view_one_fresh_prepare_block_drops_view_zero_slotted_orders() {
        use crate::book::PLAIN;
        use crate::config::load_ed25519_signing_key;
        use crate::l1::L1DepositWire;
        use crate::slots::{Asks, Payer, SlotSender};
        use panzk_zkvm::solana_squared::{
            VkAccount,
            blind_seq::Payload,
            economics::Prices,
            evidence::VkDesc,
            step::{Ledger, claims::{key_of, vk_of}, wide},
        };

        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            max_seqs: 4, max_rounds: 4, tickets: 0, ticket_bits: 0, pool: false,
            producers: vec![30, 25, 20, 15, 10], seats: 5, slot_orders: true, slot_len: 1, two_gear: true,
            no_lattice_tibe: true, ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let prod0_key = load_ed25519_signing_key(RoleConfig::load(&made.producers[0]).unwrap().secret_key_file.unwrap()).unwrap();
        let payer = SigningKey::from_bytes(&[42; 32]);
        let payer_pk = payer.verifying_key().to_bytes();

        let mut manifest = made.manifest.clone();
        let mut accounts: Vec<(Root, Account)> =
            manifest.genesis_ledger().unwrap().accounts().map(|(k, a)| (*k, a.clone())).collect();
        accounts.push((
            key_of(&payer_pk),
            Account::Vk(VkAccount {
                vk: wide(&vk_of(&VkDesc::Signer(payer_pk))),
                floor: None,
                commitment: wide(&PLAIN),
                port: vec![(0, 0)],
                nonce: 0,
            }),
        ));
        manifest.genesis_ledger_hex = hex::encode(Ledger::genesis(accounts, &[]).unwrap().to_snapshot_bytes());

        // Open Producer 1 with a funded payer deposit so `sealed()` accepts a round-0 slotted order.
        let mut p1 = NodeCore::open(
            &RoleConfig { wal_dir: dir.path().join("wal-p1"), ..RoleConfig::load(&made.producers[1]).unwrap() },
            &manifest,
        ).unwrap();
        let mut l1 = crate::core::wish::synth_l1(&p1.common, 10, 15);
        let dep = panzk_zkvm::solana_squared::Deposit::value(500_000_000, solana_key(&payer_pk));
        l1.deposits_total_count = 1;
        l1.pending_deposits.push(L1DepositWire {
            index: 0, asset: dep.asset, amount: dep.amount, to_hex: hex::encode(dep.to),
            back_pubkey: [0; 32], kind: dep.kind, brings_hex: String::new(), since: 10,
            mint: [0; 32], decimals: 0, custody_kind: None, chain: [0; 32],
        });
        p1.handle(NodeIn::L1Observed(l1)).unwrap();
        p1.common.weigh().unwrap();

        let Role::Sequencer(seq1) = &mut p1.of else { panic!() };
        assert_eq!(seq1.round(&p1.common), 0);
        seq1.begin(&mut p1.common).unwrap();
        let columns = seq1.slot_columns(&p1.common).unwrap();
        let sender = SlotSender::new(&manifest).unwrap();
        let draft_ledger = seq1.draft.as_ref().unwrap().ledger();
        let acc_key = account_of(draft_ledger, &payer_pk);
        let acc_vk = draft_ledger.get(&acc_key).unwrap().as_vk().unwrap();
        let com = narrow(&acc_vk.commitment).unwrap();
        let sealed = sender.seal(&columns, &payer_pk, &Payload { message: b"v0".to_vec(), signatures: vec![] }.to_bytes()).unwrap();
        let lane0 = sealed.0;
        assert_eq!(lane0.round, 0);
        let asks = Asks { bits: 10, tip: 0, prices: Prices { byte: seq1.prices.byte, bit: seq1.prices.bit, margin: seq1.prices.margin } };
        let order = sender.order(&p1.common.env.inst, &Payer { key: &payer, account: acc_key, commitment: com, nonce: acc_vk.nonce, slot: draft_ledger.slot }, &asks, sealed).unwrap();
        let action = MempoolAction::SubmitBlindOrder { lane_hex: hex::encode(lane0.bytes()), order_wire_hex: hex::encode(order.to_bytes()) };
        // A different order for the same lane reaches this producer for the first time in view 1.
        let late = sender.seal(&columns, &payer_pk, &Payload { message: b"late".to_vec(), signatures: vec![] }.to_bytes()).unwrap();
        let late = sender.order(&p1.common.env.inst, &Payer { key: &payer, account: acc_key, commitment: com, nonce: acc_vk.nonce, slot: draft_ledger.slot }, &asks, late).unwrap();
        let stale = MempoolAction::SubmitBlindOrder { lane_hex: hex::encode(lane0.bytes()), order_wire_hex: hex::encode(late.to_bytes()) };
        let admission = seq1.submit(&mut p1.common, 77, action).unwrap();
        assert!(admission.iter().any(|e| matches!(e, NodeEffect::Broadcast { msg: WireMsg::GossipAction { .. }, .. })));
        assert!(!admission.iter().any(|e| matches!(e, NodeEffect::RpcReply { req_id: 77, .. })));
        assert_eq!(seq1.blind.len(), 1);
        assert_eq!(seq1.blind_round, Some(0));

        // Now Producer 0's view-0 fast block arrives at Producer 1 -> `of_number(0)` becomes 1 -> `round()` becomes 1!
        let public_v0 = PublicPart { slot: 1, prices: [1, 1, 1000], ..PublicPart::default() }.to_bytes();
        let digest_v0 = PublicPart::digest(&public_v0);
        let (prev, pair) = p1.common.chain.as_ref().unwrap().before(0).unwrap();
        let (blind_v0, avail_v0) = BlindBatch::new(
            p1.common.com.lane(0, 0), prev, pair, vec![], vec![],
            proposed_by(&digest_v0, &prod0_key.verifying_key().to_bytes(), 1, Some(0)),
        ).unwrap();
        let block_v0 = p1.common.chain.as_mut().unwrap().fast_block(&prod0_key, 1, 0, &blind_v0, digest_v0).unwrap();
        let body_v0 = Body { blind: blind_v0, availability: avail_v0, public: public_v0.into(), shows: Shows::default() };
        p1.common.take_one(PeerId::Producer(0), &block_v0, Some(body_v0.to_wire()), None).unwrap();

        let Role::Sequencer(seq1) = &mut p1.of else { panic!() };
        assert_eq!(seq1.round(&p1.common), 1);

        // This order never left the producer. It can refuse it outright.
        let refused = seq1.submit(&mut p1.common, 78, stale).unwrap();
        assert!(refused.iter().any(|e| matches!(e, NodeEffect::RpcReply { req_id: 78, resp: RpcResponse::Err(msg) }
            if msg.contains("round 1") && !msg.starts_with(MAY_HAVE_RUN))), "{refused:?}");
        assert!(!refused.iter().any(|e| matches!(e, NodeEffect::Broadcast { msg: WireMsg::GossipAction { .. }, .. })));

        // View 1 must drop the stale order. The view change cannot rule out its inclusion by another producer.
        let mut out = vec![];
        let prop = seq1.prepare_block(&mut p1.common, &mut p1.wal, 2, Some(1), &mut out).unwrap()
            .expect("deposit still yields a fresh view-1 proposal");
        assert_eq!(prop.round, 1);
        assert_eq!(prop.blind.lane.round, 1);
        assert!(prop.blind.orders.is_empty(), "view-1 fresh proposal must not pack view-0 slotted orders");
        assert!(seq1.blind.is_empty() && seq1.blind_round.is_none());
        assert!(out.iter().any(|e| matches!(e, NodeEffect::RpcReply { req_id: 77, resp: RpcResponse::Err(msg) }
            if msg.contains("round 1") && msg.starts_with(MAY_HAVE_RUN))), "unexpected receipt: {out:?}");
    }
}
