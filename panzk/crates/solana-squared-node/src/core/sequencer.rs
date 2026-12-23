// SPDX-License-Identifier: AGPL-3.0-or-later
//! The sequencer and its desk.
//!
//! One batch is with the committee at a time ([`Flight`]); those it locked wait for their proofs, their certificates and L1 behind it
//! ([`Sequenced`]), and the next is taken in meanwhile. A bond that is fully at risk stops the promises and not the batches.
//!
//! A proposal is in the log before anybody sees it, with its public part. After a restart each batch that L1 has not settled is proposed
//! again as it was, the members answer as they did, and it opens to the same header. So the promise that is in the log is the one it would
//! make.
//!
//! **Many producers** ([`Turn`], [`super::producers`]). Then each node of this role takes actions and passes them on to the others, and proposes a batch
//! in a slot that it wins. When a batch is locked, whoever's it is, every producer opens it and has the same state after it ([`Sequencer::adopt`]). Its
//! maker promises it, has it proved, certified and settled. Another producer does that when the maker does not in time: they all have what it takes.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use dsig_solana_wire::samasika::Preconf;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::batch::Availability;
use panzk_zkvm::solana_squared::blind_seq::{Ballot, Lane, MOST_SLOT_ORDERS, Phase, Reservation, SealedOrder, Vote};
use panzk_zkvm::solana_squared::economics::{Answer, Desk, Prices, Risk};
use panzk_zkvm::solana_squared::operator::Bond;
use panzk_zkvm::solana_squared::slot_encrypt::Release;
use pqtr_sched::{PublishedTicketKey, TicketRelease};
use serde_json::to_value;

use super::producers::{Draws, Making, Wins, made_by, patience};
use super::{
    BlindBatch, BlindCert, Block, BroadcastTarget, Certificate, Common, DeskState, Effects, Hash, KEPT, L1Action, NodeEffect, PeerId, ProverJob, ProverOutput, ReplayState,
    RoleConfig, RpcResponse, SlotProof, Strip, Value, View, Wal, WalRecord, WireMsg, WsEvent, alert, cert_message, decode_hex_exact, digest_of, digest50_framed, json, keep,
    lane_of_hex, send, signed_by, strip_message, to_all, unhex, why,
};
use crate::book::{Assembled, CLAIMLESS, Draft, Entry, PublicItem, PublicPart, account_of, assemble, blind_fee, blind_fee_message};
use crate::config::{L1ExecutionKind, load_ed25519_signing_key};
use crate::l1::RUN_SHOWN;
use crate::slots::{self, slot_fees};
use crate::l1_proof::{self, Claimed, Words};
use crate::wal::RecordedPreconf;
use crate::wire::{
    self, BinReader, BinWriter, MempoolAction, PreconfReceipt, Sequencing, decode_settled_step_batch, decode_ticket_key, decode_vote,
    encode_blind_batch, encode_blind_cert, encode_ticket_key, encode_ticket_release,
};
use panzk_zkvm::solana_squared::step::narrow;
use panzk_zkvm::solana_squared::Account;

/// Batches sequenced and not settled, at most.
const MOST_UNSETTLED: usize = KEPT;
/// The longest that batches waiting for L1 keep the next one open.
const MOST_GATHERED_MS: u64 = 30_000;
/// Requests that wait for the next draft, at most.
const MOST_WAITING: usize = 4_096;
/// L1's deposits a batch takes, at most.
const MOST_DEPOSITS: usize = 64;
/// Checkpoints before the log is cut.
const CHECKPOINTS: u32 = 16;

/// How long a prover has for a job before another gets it. One that let a lease run out, or sent something else than a proof, is passed over for
/// that batch for as long again.
pub(super) fn lease_ms(c: &Common) -> u64 {
    (20 * c.round_ms).max(30_000)
}

/// Whether an action is answered with the desk's JSON when its batch is certified.
fn desks(a: &MempoolAction) -> bool {
    matches!(
        a,
        MempoolAction::ShieldedFaucet { .. } | MempoolAction::ShieldedSwap { .. } | MempoolAction::ShieldedExit { .. } | MempoolAction::ShieldedRenew { .. }
    )
}

/// The note of a swap's intent, as its spend names it.
fn intent_of(a: &MempoolAction) -> Option<Hash> {
    let MempoolAction::ShieldedSwap { spend_wire_hex, .. } = a else { return None };
    // The root, two nullifiers, and the first note it makes (`Spend::to_bytes`).
    decode_hex_exact("an intent", spend_wire_hex.get(192..256)?).ok()
}

/// Whoever waits for a batch.
#[derive(Clone, Debug)]
struct Waiting {
    /// `None`: another producer passed it on.
    req_id: Option<u64>,
    action: MempoolAction,
    /// Its item in the public part; `None` for a blind order.
    item: Option<usize>,
    at_risk: u64,
    promised: bool,
    /// Answered with the desk's JSON when the batch is certified.
    desk: bool,
}

/// A batch as it was proposed: what the log has of it.
#[derive(Clone)]
pub struct Proposal {
    pub round: u8,
    pub blind: BlindBatch,
    pub availability: Availability,
    pub public: Vec<u8>,
    /// The prevotes by which a batch of an earlier round may be voted on.
    pub polka: Option<BlindCert>,
    /// Its block, where there are many producers.
    pub block: Option<Block>,
    /// Its lock, once there is one. It is in the log before any member is asked for its keys: a member that gave them votes no more, so
    /// a lock that was lost then might never be gathered again.
    pub lock: Option<BlindCert>,
}

impl Proposal {
    pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
        let mut w = BinWriter::new();
        w.u8(self.round);
        w.bytes(&encode_blind_batch(&self.blind));
        w.bytes(&wire::encode_availability(&self.availability));
        w.bytes(&self.public);
        let polka = self.polka.as_ref().map(encode_blind_cert).transpose()?;
        w.opt(polka.as_ref(), |w, p| w.bytes(p));
        let lock = self.lock.as_ref().map(encode_blind_cert).transpose()?;
        w.opt(lock.as_ref(), |w, p| w.bytes(p));
        w.opt(self.block.as_ref(), |w, b| w.bytes(&b.to_bytes()));
        Ok(w.finish())
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        const MOST: usize = 32 << 20;
        let mut r = BinReader::new(b);
        let p = Proposal {
            round: r.u8()?,
            blind: wire::decode_blind_batch(r.slice(MOST)?)?,
            availability: wire::decode_availability(r.slice(MOST)?)?,
            public: r.vec(MOST)?,
            polka: r.opt(|r| wire::decode_blind_cert(r.slice(MOST)?))?,
            lock: r.opt(|r| wire::decode_blind_cert(r.slice(MOST)?))?,
            block: r.opt(|r| Block::from_bytes(r.slice(MOST)?))?,
        };
        r.is_empty().then_some(p)
    }

    pub(super) fn msg(&self, lane: &Lane, wins: Option<&Wins>) -> Result<WireMsg, String> {
        Ok(WireMsg::ProposeBlind {
            lane_hex: hex::encode(lane.bytes()),
            batch_wire_hex: hex::encode(encode_blind_batch(&self.blind)),
            availability_wire_hex: hex::encode(wire::encode_availability(&self.availability)),
            valid_polka_hex: self.polka.as_ref().map(encode_blind_cert).transpose()?.map(hex::encode),
            block_hex: self.block_hex(),
            public_hex: self.block.as_ref().map(|_| hex::encode(&self.public)),
            // The first round needs none.
            earlier_hex: self.block.as_ref().zip(wins).filter(|_| lane.round > 0).map_or(vec![], |(b, w)| w.beside(b)),
        })
    }

    fn block_hex(&self) -> Option<String> {
        self.block.as_ref().map(|b| hex::encode(b.to_bytes()))
    }

    /// What asks the members for their keys, and the other producers to follow. `lock` is of this batch.
    fn locked(&self) -> Result<(WireMsg, Option<WireMsg>), String> {
        let lock = self.lock.as_ref().ok_or("no lock")?;
        let (batch_wire_hex, lock_cert_hex) = (hex::encode(encode_blind_batch(&self.blind)), hex::encode(encode_blind_cert(lock)?));
        let others = self.block_hex().map(|block_hex| WireMsg::LockedBatch {
            batch_wire_hex: batch_wire_hex.clone(),
            lock_cert_hex: lock_cert_hex.clone(),
            public_hex: hex::encode(&self.public),
            block_hex,
        });
        Ok((WireMsg::RequestTicketRelease { batch_wire_hex, lock_cert_hex, block_hex: self.block_hex() }, others))
    }
}

/// A producer's side of the slots.
struct Turn {
    draws: Draws,
    /// The round that this node's next batch of the number `head.seq` is for, and the orders it takes are sealed to: as many as it knows blocks for it.
    round: u8,
    wins: Wins,
    /// The proposals for that number that this node knows, and when each came: the others', and one of its own from before a restart. One that a quorum
    /// prevoted is proposed again by whoever wins a slot.
    heard: Vec<(Proposal, u64)>,
    /// The last round that a proposal for that number was heard or made for, and when something new was heard of it.
    top: Option<u8>,
    stirred_ms: u64,
    /// A slot was won, and its block is being proved.
    making: Option<(Making, Proposal, Vec<Waiting>)>,
    /// The last batches locked, and all that are not final, for a producer that was away: whoever has a third of the stake has to take them one after another
    /// before any more is certified. They are in `dir` too, one a file.
    locked: BTreeMap<u64, WireMsg>,
    dir: std::path::PathBuf,
    /// When this one last asked for them.
    asked_ms: u64,
    /// For a producer that was away for longer than the others keep locked batches: the number of a later batch whose state it asked for, and that state.
    /// With the batch itself it goes on from there.
    ahead: Option<(u64, Option<DeskState>)>,
}

/// The batch that is with the committee.
struct Flight {
    p: Proposal,
    round_ms: u64,
    sent_ms: u64,
    votes: BTreeMap<(u8, Phase, u32), Vote>,
    polkas: BTreeMap<u8, BlindCert>,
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

/// A batch that is locked and opened, on its way to L1.
struct Sequenced {
    a: Assembled,
    /// L1's opening of the ledger before it.
    opening: Vec<u8>,
    /// The state before it, as the members name it.
    pre_state: [u8; 50],
    release: WireMsg,
    how: Sequencing,
    var: u64,
    waiting: Vec<Waiting>,
    job: ProverJob,
    /// Who has a lease on its job, and until when.
    assigned: Option<(u32, u64)>,
    /// Another producer's batch, whose maker sees to it until then.
    until_ms: Option<u64>,
    /// Provers that are passed over for its job, and until when.
    passed: BTreeMap<u32, u64>,
    settled: Option<String>,
    signatures: BTreeMap<u32, [u8; 64]>,
    /// Since when a quorum has signed.
    reached_ms: Option<u64>,
    cert: Option<Certificate>,
    sent_ms: u64,
    /// Its proof for L1, where the vault asks for one: the job, and the action it makes.
    l1_proof: Option<(Vec<u64>, Vec<u64>, Vec<u64>)>,
    l1_ms: Option<u64>,
}

pub(super) struct Sequencer {
    key: SigningKey,
    risk: Risk,
    prices: Prices,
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
    reservations: Vec<Reservation>,
    blind: BTreeMap<u32, SealedOrder>,
    queue: VecDeque<(Option<u64>, MempoolAction)>,
    flight: Option<Flight>,
    behind: BTreeMap<u64, Sequenced>,
    keys: BTreeMap<(u64, u8, u32), BTreeMap<u32, PublishedTicketKey>>,
    /// Who waits for the members' keys of a ticket.
    key_asks: Vec<(u64, u64, u8, u32)>,
    keys_ms: u64,
    strips: BTreeMap<u64, WireMsg>,
    checkpoints: u32,
    /// Where there are many producers.
    turn: Option<Turn>,
    /// The batches that the log has a proposal of, until it is known whether what is on L1 of a settlement is one of theirs.
    begun: Option<BTreeSet<u64>>,
}

/// The locked batches in `dir`.
fn kept_locked(dir: &std::path::Path) -> Result<BTreeMap<u64, WireMsg>, String> {
    let bad = |e: std::io::Error| format!("{}: {e}", dir.display());
    std::fs::create_dir_all(dir).map_err(bad)?;
    let mut all = BTreeMap::new();
    for e in std::fs::read_dir(dir).map_err(bad)? {
        let at = e.map_err(bad)?.path();
        // One that does not read was being written when the node went down. The others have it.
        let read = || Some((at.file_name()?.to_str()?.parse().ok()?, serde_json::from_slice(&std::fs::read(&at).ok()?).ok()?));
        all.extend(read());
    }
    Ok(all)
}

/// Whether `p` is a quorum's prevotes for `b`.
fn prevoted(c: &Common, p: &BlindCert, b: &BlindBatch) -> bool {
    p.ballot.phase == Phase::Prevote && p.ballot.batch == b.root() && c.com.certified(p).is_ok()
}

/// The opening of a blind batch's ciphertexts, which whoever has the batch makes again.
fn opening_of(b: &BlindBatch) -> Result<Availability, String> {
    let m = b.matrix();
    let coded = panzk_zkvm::solana_squared::batch::publish(&m).map_err(why)?.1;
    Availability::open_under(&b.root(), &m, &coded).map_err(why)
}

/// What a checkpoint has: the state, the batch before with its lock, and the last certified header for wallets.
fn checkpoint(state: &DeskState, last: &Option<(BlindBatch, BlindCert)>, view: Option<&View>) -> Result<Vec<u8>, String> {
    let mut w = BinWriter::new();
    w.bytes(&state.to_bytes());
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

/// A checkpoint's state, the batch before with its lock, and the header, certificate and opening for wallets.
type Restored = (DeskState, Option<(BlindBatch, BlindCert)>, Option<(super::Header, Certificate, Availability)>);

fn restored(c: &Common, b: &[u8]) -> Result<Restored, String> {
    const MOST: usize = 128 << 20;
    let mut r = BinReader::new(b);
    let mut read = || {
        let state = r.vec(MOST)?;
        let last = r.opt(|r| Some((wire::decode_blind_batch(r.slice(MOST)?)?, wire::decode_blind_cert(r.slice(MOST)?)?)))?;
        let light = r.opt(|r| {
            let h = super::Header::from_bytes(&r.fixed()?);
            Some((h, wire::read_op_cert(r)?, wire::decode_availability(r.slice(MOST)?)?))
        })?;
        r.is_empty().then_some((state, last, light))
    };
    let (state, last, light) = read().ok_or("a checkpoint that does not read")?;
    Ok((DeskState::from_bytes(&c.env, &state)?, last, light))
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

impl Sequencer {
    pub(super) fn open(c: &mut Common, cfg: &RoleConfig, key: SigningKey, replay: ReplayState) -> Result<Self, String> {
        let me = key.verifying_key().to_bytes();
        let mut turn = None;
        match (&c.chain, cfg.producer_index) {
            (None, _) if me != c.operator()? => return Err("the key is not the operator's".into()),
            (None, _) => {}
            (Some(k), i) => {
                i.filter(|i| k.producers.keys().is_ok_and(|l| l.get(*i as usize) == Some(&me))).ok_or("the key is not the producer's in the manifest")?;
                let mut draws = Draws::new(&key);
                let dir = cfg.wal_dir.join("locked");
                k.signed()?.into_iter().for_each(|slot| draws.after(slot));
                let wins = Wins::open(k, cfg.wal_dir.join("wins"))?;
                turn = Some(Turn { draws, round: wins.rounds().min(usize::from(u8::MAX)) as u8, wins, heard: vec![], top: None, stirred_ms: 0, making: None, locked: kept_locked(&dir)?, dir, asked_ms: 0, ahead: None });
            }
        }
        // The faucet's key is beside the operator's.
        if let (Some(p), Some(dir)) = (&c.env.pool, cfg.secret_key_file.as_ref().and_then(|f| f.parent())) {
            let faucet = load_ed25519_signing_key(dir.join("faucet.key")).ok();
            c.env.faucet = faucet.filter(|k| k.verifying_key().to_bytes() == p.faucet);
        }
        let (mut head, mut last) = (c.genesis.clone(), None);
        if let Some((_, _, _, b)) = &replay.latest_checkpoint {
            let light;
            (head, last, light) = restored(c, b)?;
            if let Some((header, cert, availability)) = light {
                if header.post_state == head.ledger.commitment() {
                    c.show(View { header, cert, availability, state: head.clone() });
                }
            }
        }
        let mut resume = BTreeMap::new();
        for ((seq, _), (_, b)) in replay.sequencer_proposals.range((head.seq, 0)..) {
            // The last round of a number has the certificate of the ones before.
            let p = Proposal::from_bytes(b).ok_or("a proposal in the log that does not read")?;
            if let (Some(t), Some(b)) = (&mut turn, p.block.as_ref().filter(|b| b.producer == me)) {
                // It signs one block a slot, also when it does not know what became of that one.
                t.draws.after(b.slot());
            }
            match &mut turn {
                // The members may be locked on it, and then nobody else may have it.
                Some(t) if p.lock.is_none() => t.heard.extend((*seq == head.seq).then_some((p, 0))),
                _ => drop(resume.insert(*seq, p)),
            }
        }
        let begun = replay.sequencer_proposals.range((head.seq, 0)..).map(|p| p.0.0).collect();
        // What is promised from the checkpoint on is made again and let go of when L1 is seen to have it, also where the log has the
        // settlement and lost the checkpoint after it. So it all counts now.
        let open = replay.sequencer_preconfs.range(head.seq..).filter(|p| p.1.promised).map(|p| u128::from(p.1.value_at_risk)).sum();
        Ok(Sequencer {
            key,
            risk: cfg.risk.into(),
            prices: cfg.prices.as_prices(),
            desk: None,
            open,
            head,
            last,
            resume,
            recorded: replay.sequencer_preconfs,
            draft: None,
            since: None,
            waiting: vec![],
            window: vec![],
            tried: None,
            reservations: vec![],
            blind: BTreeMap::new(),
            queue: VecDeque::new(),
            flight: None,
            behind: BTreeMap::new(),
            keys: BTreeMap::new(),
            key_asks: vec![],
            keys_ms: 0,
            strips: BTreeMap::new(),
            checkpoints: 0,
            turn,
            begun: Some(begun),
        })
    }

    pub(super) fn head(&self) -> &DeskState {
        &self.head
    }

    pub(super) fn covered(&self) -> (bool, u128) {
        (self.desk.is_none_or(|d| d.covered()), self.open)
    }

    /// The root of the batch before the next, and the pair of keys that the next one's orders under slot encryption are sealed to.
    fn prev(&self) -> [u8; 50] {
        self.last.as_ref().map_or([0; 50], |l| l.0.root())
    }

    fn me(&self) -> [u8; 32] {
        self.key.verifying_key().to_bytes()
    }

    fn round(&self) -> u8 {
        self.turn.as_ref().map_or(0, |t| t.round)
    }

    /// Whether an order that is sealed now may still be in the batch that is being made: none is with the committee, as far as this node knows.
    fn open_round(&self, c: &Common) -> bool {
        let heard = self.turn.iter().flat_map(|t| &t.heard).any(|h| h.1 > 0 && c.now_ms < h.1 + 2 * c.round_ms);
        self.flight.is_none() && !heard && self.turn.as_ref().is_none_or(|t| t.making.is_none())
    }

    fn pair(&self) -> u32 {
        self.last.as_ref().map_or(0, |l| l.0.next_pair())
    }

    /// What such an order is sealed with, for the batch that is being made. While one is with the committee nobody knows what the next follows.
    pub(super) fn slot_columns(&self, c: &Common) -> Result<Value, String> {
        let s = c.slots.as_ref().ok_or("this network takes no orders under slot encryption")?;
        if !self.open_round(c) {
            return Err("a batch is with the committee: ask again when it is locked".into());
        }
        s.columns(&c.com.lane(self.head.seq, self.round()), &self.prev(), self.pair())
    }

    /// The number of the batch that takes what is sent now.
    fn next_seq(&self) -> u64 {
        self.head.seq + u64::from(self.flight.is_some())
    }

    pub(super) fn status(&self, c: &Common) -> Value {
        let next = self.next_seq();
        json!({
            "next_seq": next, "next_slot": self.head.ledger.slot + 1 + (next - self.head.seq), "reservation_seq": next + 1,
            "tickets": self.last.as_ref().filter(|_| self.flight.is_none()).map(|l| l.0.next.iter().map(|r| hex::encode(r.payer)).collect::<Vec<_>>()),
            "round": self.flight.as_ref().map(|f| f.p.round), "unsettled": self.behind.len(), "waiting": self.queue.len(),
            "slot_orders": c.slots.as_ref().filter(|_| self.open_round(c)).map(|s| json!({
                "lane_hex": hex::encode(c.com.lane(self.head.seq, self.round()).bytes()), "anchor_hex": hex::encode(self.prev()), "pair": self.pair(),
                "pairs": s.com.rules().pairs, "key_set_bytes": s.key_set(), "sealed_across_rounds": s.seals_twins(),
            })),
            "prices": { "byte": self.prices.byte, "bit": self.prices.bit, "margin": self.prices.margin },
            "promised_lamports": self.open.to_string(), "load_bps": self.load(),
            "headroom_lamports": self.desk.map_or(0, |d| d.headroom()).to_string(),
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

    pub(super) fn submit(&mut self, c: &mut Common, req_id: u64, a: MempoolAction) -> Result<Effects, String> {
        if self.queue.len() >= MOST_WAITING {
            return Ok(vec![reply(req_id, Err("the desk is full: try again".into()))]);
        }
        let mut out = vec![];
        // The faucet's payments are made by whoever has its key. All else goes to every producer.
        if self.turn.is_some() && !matches!(a, MempoolAction::ReserveBlindTicket { .. } | MempoolAction::ShieldedFaucet { .. }) {
            out.push(to_all(BroadcastTarget::AllProducers, WireMsg::GossipAction { action: a.clone() }));
        }
        self.queue.push_back((Some(req_id), a));
        out.extend(self.take(c)?);
        Ok(out)
    }

    /// Take what waits into the draft. While a batch is with the committee nobody knows the state after it, and requests wait.
    fn take(&mut self, c: &mut Common) -> Result<Effects, String> {
        let mut out = vec![];
        if self.flight.is_some() || self.turn.as_ref().is_some_and(|t| t.making.is_some()) || self.resume.contains_key(&self.head.seq) {
            return Ok(out);
        }
        self.begin(c)?;
        while let Some((req_id, a)) = self.queue.pop_front() {
            let r = match &a {
                MempoolAction::ReserveBlindTicket { payer_hex, signature_hex } => self.reserve(c, payer_hex, signature_hex).map(Some),
                MempoolAction::SubmitBlindOrder { .. } => self.sealed(c, req_id, a.clone()).map(|()| None),
                _ => self.act(c, req_id, a.clone()).map(|()| None),
            };
            match r {
                Ok(None) => {}
                Ok(Some(v)) => out.extend(tell(req_id, Ok(v))),
                Err(e) => out.extend(tell(req_id, Err(e))),
            }
        }
        Ok(out)
    }

    /// See to it that there is a draft, and that one with nothing in it has L1's latest deposits.
    fn begin(&mut self, c: &mut Common) -> Result<(), String> {
        let first = self.head.ledger.inbox;
        let queue = c.l1.iter().flat_map(|l| &l.pending_deposits).filter(|d| d.index >= first).take(MOST_DEPOSITS);
        let mut entries: Vec<Entry> = queue.enumerate().take_while(|(i, d)| d.index == first + *i as u64).map(|(_, d)| d.to_entry()).collect::<Result<_, _>>()?;
        let idle = self.waiting.is_empty() && self.blind.is_empty();
        if self.draft.as_ref().is_some_and(|d| !idle || d.deposits() >= entries.len()) {
            return Ok(());
        }
        loop {
            match Draft::new(&mut c.env, &self.head, &entries) {
                Ok(d) => {
                    self.draft = Some(d);
                    let pool = self.head.pool.map(|p| [p.lamports, p.tokens]);
                    if self.window.is_empty() || self.tried == pool {
                        return Ok(());
                    }
                    // The price is another than when these intents were offered last. A batch is made for them alone if it reaches one.
                    self.put_window(c)?;
                    if !self.draft.as_ref().is_some_and(|d| d.clears(&c.env)) {
                        self.waiting.retain(|w| w.req_id.is_some());
                        self.draft = Some(Draft::new(&mut c.env, &self.head, &entries)?);
                        self.tried = pool;
                    }
                    return Ok(());
                }
                // Fewer refunds fit a batch than it takes deposits.
                Err(e) if entries.is_empty() => return Err(e),
                Err(_) => drop(entries.pop()),
            }
        }
    }

    /// Offer the intents that wait to the draft. It is done before anything that trades: a clearing that does not name them says so.
    fn put_window(&mut self, c: &mut Common) -> Result<(), String> {
        let draft = self.draft.as_mut().ok_or("no draft")?;
        for action in &self.window {
            let of = intent_of(action);
            if self.waiting.iter().any(|w| intent_of(&w.action) == of) {
                continue;
            }
            let item = draft.items().len();
            draft.offer(&mut c.env, PublicItem { action: action.clone(), seed_hex: None })?;
            self.waiting.push(Waiting { req_id: None, action: action.clone(), item: Some(item), at_risk: 0, promised: false, desk: true });
        }
        Ok(())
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
        if self.reservations.len() >= 1 << c.com.bits {
            return Err("no tickets left".into());
        }
        self.reservations.push(r);
        Ok(json!({ "seq": seq, "ticket": self.reservations.len() - 1 }))
    }

    fn sealed(&mut self, c: &mut Common, req_id: Option<u64>, action: MempoolAction) -> Result<(), String> {
        let MempoolAction::SubmitBlindOrder { lane_hex: lane, order_wire_hex: order } = &action else { return Err("not a sealed order".into()) };
        // The payer's signature is one of the claims.
        if c.env.claimless {
            return Err(CLAIMLESS.into());
        }
        let (want, prev, pair) = (c.com.lane(self.head.seq, self.round()), self.prev(), self.pair());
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
        self.waiting.push(Waiting { req_id, action, item: None, at_risk: fee, promised, desk: false });
        Ok(())
    }

    fn act(&mut self, c: &mut Common, req_id: Option<u64>, action: MempoolAction) -> Result<(), String> {
        let desk = desks(&action);
        if matches!(action, MempoolAction::ShieldedSwap { .. } | MempoolAction::FissionOrder { .. }) {
            self.put_window(c)?;
        }
        let draft = self.draft.as_mut().ok_or("no draft")?;
        let item = draft.items().len();
        let seed_hex = match &action {
            MempoolAction::ShieldedFaucet { .. } if c.env.faucet.is_none() => return Err("this node has no faucet".into()),
            MempoolAction::ShieldedFaucet { .. } => {
                let at = [self.head.seq, item as u64].map(u64::to_le_bytes);
                Some(hex::encode(c.env.seed(b"faucet", &[at.as_flattened(), &self.head.ledger.commitment()])))
            }
            _ => None,
        };
        let at_risk = draft.at_risk(&action);
        draft.offer(&mut c.env, PublicItem { action: action.clone(), seed_hex })?;
        let promised = self.promise(at_risk);
        self.waiting.push(Waiting { req_id, action, item: Some(item), at_risk, promised, desk });
        Ok(())
    }

    // --- The members' ticket keys ---

    pub(super) fn ticket_keys(&mut self, c: &Common, req_id: u64, seq: u64, round: u8, ticket: u32) -> Effects {
        if ticket >> c.com.bits != 0 || seq >= c.manifest.max_seqs_per_epoch || round >= c.manifest.max_rounds {
            return vec![reply(req_id, Err("no such ticket".into()))];
        }
        if self.key_asks.len() >= MOST_WAITING {
            return vec![reply(req_id, Err("too many ask for keys: try again".into()))];
        }
        self.key_asks.push((req_id, seq, round, ticket));
        let mut out = self.answer_keys(c);
        if self.key_asks.iter().any(|a| a.0 == req_id) {
            out.extend(self.fetch(c, seq, round, ticket));
        }
        out
    }

    fn fetch(&self, c: &Common, seq: u64, round: u8, ticket: u32) -> Effects {
        let have = self.keys.get(&(seq, round, ticket));
        let missing = (0..c.roster.len() as u32).filter(|i| have.is_none_or(|h| !h.contains_key(i)));
        let lane_hex = hex::encode(c.com.lane(seq, round).bytes());
        missing.map(|i| send(PeerId::Committee(i), WireMsg::FetchTicketKey { lane_hex: lane_hex.clone(), ticket })).collect()
    }

    fn all_keys(&self, c: &Common, at: (u64, u8, u32)) -> Option<Vec<PublishedTicketKey>> {
        self.keys.get(&at).filter(|k| k.len() == c.roster.len()).map(|k| k.values().cloned().collect())
    }

    fn answer_keys(&mut self, c: &Common) -> Effects {
        let mut out = vec![];
        for ask in std::mem::take(&mut self.key_asks) {
            let (req_id, seq, round, ticket) = ask;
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
        let mut out = vec![];
        if c.now_ms.saturating_sub(self.keys_ms) >= c.retry_ms() {
            self.keys_ms = c.now_ms;
            for (_, seq, round, ticket) in self.key_asks.clone() {
                out.extend(self.fetch(c, seq, round, ticket));
            }
        }
        if c.l1.as_ref().is_some_and(|l| l.frozen) {
            return Ok(out);
        }
        if self.flight.is_none() {
            if let Some(p) = self.resume.remove(&self.head.seq) {
                out.extend(self.launch(c, p, vec![])?);
            } else {
                out.extend(self.take(c)?);
                if self.turn.is_some() {
                    out.extend(self.in_turn(c)?);
                } else if self.due(c) {
                    let p = self.close(c, None)?;
                    let waiting = std::mem::take(&mut self.waiting);
                    self.log(c, wal, &p)?;
                    out.extend(self.launch(c, p, waiting)?);
                }
            }
        } else {
            out.extend(self.press(c, wal)?);
            out.extend(self.in_turn(c)?);
        }
        if !self.resume.contains_key(&self.head.seq) {
            out.extend(self.rally(c)?);
        }
        out.extend(self.push(c)?);
        Ok(out)
    }

    /// Whether to close the draft now: a while after the first request, and when the holders of tickets have used them or had a round's
    /// time to; and one with nothing to do settles an empty batch
    /// when L1 has waited for half of the time after which the vault may be wound out. A batch is the block of a slot, so there is one a slot.
    fn due(&mut self, c: &Common) -> bool {
        let Some(d) = &self.draft else { return false };
        let some = !d.is_empty() || !self.reservations.is_empty() || !self.blind.is_empty();
        let quiet = c.l1.as_ref().is_some_and(|l| {
            let half = l.lease_slots.saturating_add(l.wind_slots) / 2;
            l.wind_slots != 0 && self.behind.is_empty() && l.seq == self.head.seq && c.l1_slot >= l.last_settled_slot.saturating_add(half)
        });
        let late = self.behind.len() >= MOST_UNSETTLED || self.head.seq >= c.manifest.max_seqs_per_epoch;
        if late || !(some || quiet) || Self::slot(c).is_none_or(|now| now <= self.head.tip.slot) {
            return false;
        }
        let age = c.now_ms - *self.since.get_or_insert(c.now_ms);
        let holders = self.last.as_ref().map_or(0, |l| l.0.next.len());
        // While L1 is behind, a batch more only waits there: the more that do, the longer this one takes in what comes.
        let gather = c.gather_ms.saturating_mul(1 + self.behind.len() as u64).min(MOST_GATHERED_MS.max(c.gather_ms));
        age >= if holders > self.blind.len() { c.round_ms.max(gather) } else { gather }
    }

    /// The ledger's slot, by L1's clock.
    fn slot(c: &Common) -> Option<u64> {
        c.l1.as_ref()?.slot_at(c.l1_slot)
    }

    /// Make the draft the next batch, in the slot that `by` won where there are many producers. Who waits for it stays in `waiting`.
    fn close(&mut self, c: &mut Common, by: Option<u64>) -> Result<Proposal, String> {
        let d = self.draft.as_ref().ok_or("no draft")?;
        let n = d.deposits();
        let deposits = c.l1.iter().flat_map(|l| &l.pending_deposits).filter(|x| x.index >= self.head.ledger.inbox).take(n);
        let public = PublicPart {
            slot: by.or_else(|| Self::slot(c)).ok_or("the ledger has not begun")?,
            inbox: self.head.ledger.inbox,
            deposits: deposits.map(|x| Ok(hex::encode(x.to_entry()?.to_bytes()))).collect::<Result<_, String>>()?,
            items: d.items().to_vec(),
            prices: [self.prices.byte, self.prices.bit, self.prices.margin],
        }
        .to_bytes();
        let (round, digest) = (self.round(), PublicPart::digest(&public));
        let named = by.map_or(digest, |slot| made_by(&digest, &self.me(), slot));
        let lane = c.com.lane(self.head.seq, round);
        let (blind, availability) =
            BlindBatch::new(lane, self.prev(), self.pair(), self.blind.values().cloned().collect(), self.reservations.clone(), named).map_err(why)?;
        let p = Proposal { round, blind, availability, public, polka: None, lock: None, block: None };
        (self.draft, self.since) = (None, None);
        self.blind.clear();
        self.reservations.clear();
        Ok(p)
    }

    fn log(&self, c: &Common, wal: &mut Wal, p: &Proposal) -> Result<(), String> {
        wal.append(&Self::record(c, p)?).map_err(|e| e.to_string())?;
        Ok(())
    }

    /// Send a proposal that is in the log.
    fn launch(&mut self, c: &Common, p: Proposal, waiting: Vec<Waiting>) -> Result<Effects, String> {
        let lane = c.com.lane(p.blind.lane.seq, p.round);
        let first = if p.lock.is_some() { p.locked()?.0 } else { p.msg(&lane, self.turn.as_ref().map(|t| &t.wins))? };
        if let Some(t) = self.turn.as_mut().filter(|_| p.lock.is_none()) {
            t.top = t.top.max(Some(p.round));
        }
        // A member that was away needs the lock before, or it cannot check this batch.
        let before = self.last.as_ref().filter(|_| p.lock.is_none()).map(|(b, l)| Self::release_msg(b, l, c.chain.as_ref().and_then(|k| k.block(b.lane.seq)))).transpose()?;
        let others = (p.block.is_some() && p.lock.is_none()).then(|| to_all(BroadcastTarget::AllProducers, first.clone()));
        let mut out: Effects = before.into_iter().chain([first]).map(|m| to_all(BroadcastTarget::AllCommittee, m)).chain(others).collect();
        for o in p.blind.ticketed() {
            out.extend(self.fetch(c, p.blind.lane.seq, p.blind.lane.round, o.ticket));
        }
        let polkas = p.polka.iter().map(|q| (q.ballot.lane.round, q.clone())).collect();
        self.flight = Some(Flight { p, round_ms: c.now_ms, sent_ms: c.now_ms, votes: BTreeMap::new(), polkas, releases: BTreeMap::new(), slot_keys: BTreeMap::new(), waiting });
        Ok(out)
    }

    fn release_msg(b: &BlindBatch, lock: &BlindCert, block: Option<&Block>) -> Result<WireMsg, String> {
        let block_hex = block.map(|b| hex::encode(b.to_bytes()));
        Ok(WireMsg::RequestTicketRelease { batch_wire_hex: hex::encode(encode_blind_batch(b)), lock_cert_hex: hex::encode(encode_blind_cert(lock)?), block_hex })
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
        // Where there are many producers, after all rounds that others have made proposals for: a member that has voted in one of those precommits none before it any more.
        let (round, wait) = self.turn.as_ref().map_or((f.p.round + 1, 1), |t| (Self::next_round(t).max(f.p.round.saturating_add(1)), patience(f.p.round)));
        let over = f.p.lock.is_none() && c.now_ms >= f.round_ms + c.round_ms * wait && round < c.manifest.max_rounds;
        // A batch that no quorum prevoted is still to be voted on in the round it has.
        let of = f.polkas.last_key_value();
        if let (true, Some(polka)) = (over, of) {
            let p = Proposal { round, polka: Some(polka.1.clone()), ..f.p.clone() };
            self.log(c, wal, &p)?;
            let f = self.flight.as_mut().expect("a flight");
            (f.p, f.round_ms) = (p, c.now_ms);
            if let Some(t) = &mut self.turn {
                t.top = t.top.max(Some(round));
            }
        }
        let f = self.flight.as_mut().expect("a flight");
        f.sent_ms = c.now_ms;
        let all = |m| to_all(BroadcastTarget::AllCommittee, m);
        if f.p.lock.is_some() {
            out.push(all(f.p.locked()?.0));
            let l = f.p.blind.lane;
            for t in f.p.blind.tickets() {
                out.extend(self.fetch(c, l.seq, l.round, t));
            }
            return Ok(out);
        }
        // A member that was away needs the lock before, or it cannot check this batch.
        if let Some((b, l)) = &self.last {
            let block = c.chain.as_ref().and_then(|k| k.block(b.lane.seq));
            out.push(all(Self::release_msg(b, l, block)?));
        }
        out.push(all(f.p.msg(&c.com.lane(f.p.blind.lane.seq, f.p.round), self.turn.as_ref().map(|t| &t.wins))?));
        for p in f.polkas.values() {
            out.push(all(WireMsg::PolkaReached { polka_cert_hex: hex::encode(encode_blind_cert(p)?) }));
        }
        Ok(out)
    }

    // --- Many producers ---

    /// Draw in the slot that has begun, and make a block if it is won.
    ///
    /// It is for the round after the last that was heard of, and takes the actions of one of its own that came to nothing.
    fn in_turn(&mut self, c: &mut Common) -> Result<Effects, String> {
        let mut out = self.catch_up(c);
        let seq = self.head.seq;
        let (Some(t), Some(k)) = (&mut self.turn, &c.chain) else { return Ok(out) };
        let locked = self.flight.as_ref().is_some_and(|f| f.p.lock.is_some() || !f.polkas.is_empty());
        let full = self.behind.len() >= MOST_UNSETTLED || seq >= c.manifest.max_seqs_per_epoch;
        if locked || full || t.making.is_some() || k.next_seq() != seq || c.l1.is_none() || self.resume.contains_key(&seq) {
            return Ok(out);
        }
        let Some(win) = k.draw(&mut t.draws, c.l1_slot) else { return Ok(out) };
        // A batch that a quorum prevoted may be locked for somebody: that one goes on, and no other ([`Self::rally`]).
        if t.round >= c.manifest.max_rounds || t.heard.iter().any(|h| h.0.polka.is_some()) {
            return Ok(out);
        }
        // While no quorum is there a new round is not begun for every slot that is won, or none would be left when it is back.
        if win.slot < t.wins.next_slot() {
            return Ok(out);
        }
        let waiting = self.unmade(&mut out);
        self.queue.extend(waiting);
        out.extend(self.take(c)?);
        let (slot, me) = (win.slot, self.me());
        let p = self.close(c, Some(slot))?;
        let making = c.chain.as_ref().expect("a chain").make(win, p.blind.root(), PublicPart::digest(&p.public), &me)?;
        let waiting = std::mem::take(&mut self.waiting);
        let effect = NodeEffect::ProveSlot(Box::new(making.clone()));
        self.turn.as_mut().expect("a turn").making = Some((making, p, waiting));
        out.push(effect);
        Ok(out)
    }

    /// The round after all that this node knows of.
    fn next_round(t: &Turn) -> u8 {
        t.round.max(t.top.map_or(0, |r| r.saturating_add(1)))
    }

    /// Go on with what is known, whoever made it, when nothing has come of it for a while: its maker may be gone. That is the batch with a quorum's latest prevotes, in a new
    /// round: some member may be locked on it, and the others vote for no other then. Where there are no such prevotes it is the last proposal, in its own round: the members that vote for
    /// it now may be a quorum with those that did before.
    fn rally(&mut self, c: &Common) -> Result<Effects, String> {
        let Some(t) = self.turn.as_ref().filter(|t| t.making.is_none()) else { return Ok(vec![]) };
        let (at, own) = match &self.flight {
            Some(f) if f.p.lock.is_some() => return Ok(vec![]),
            f => (f.as_ref().map(|f| f.p.round), f.as_ref().and_then(|f| f.polkas.last_key_value()).map(|p| *p.0)),
        };
        if c.now_ms < t.stirred_ms + 4 * c.round_ms * patience(t.top.unwrap_or(0)) {
            return Ok(vec![]);
        }
        let of = |p: &Proposal| p.polka.as_ref().map(|q| q.ballot.lane.round);
        let all = || t.heard.iter().map(|h| &h.0).filter(|p| p.blind.lane.seq == self.head.seq);
        let p = match all().filter(|p| of(p).is_some() && of(p) > own).max_by_key(|p| of(p)) {
            Some(p) => Proposal { round: Self::next_round(t), ..p.clone() },
            None if own.is_some() => return Ok(vec![]),
            None => match all().max_by_key(|p| p.round).filter(|p| at.is_none_or(|r| p.round > r)) {
                Some(p) => p.clone(),
                None => return Ok(vec![]),
            },
        };
        if p.round >= c.manifest.max_rounds {
            return Ok(vec![]);
        }
        let (mut out, mine) = (vec![], self.flight.as_ref().map(|f| Proposal { polka: f.polkas.last_key_value().map(|q| q.1.clone()), ..f.p.clone() }));
        let waiting = self.unmade(&mut out);
        self.queue.extend(waiting);
        if let Some(t) = &mut self.turn {
            t.stirred_ms = c.now_ms;
            t.heard.extend(mine.map(|p| (p, c.now_ms)));
        }
        out.extend(self.launch(c, p, vec![])?);
        Ok(out)
    }

    /// The block of a slot this node won has its proof: log it and send it.
    pub(super) fn on_slot_proved(&mut self, c: &mut Common, wal: &mut Wal, seq: u64, slot: u64, proof: Result<SlotProof, String>) -> Result<Effects, String> {
        let Some(t) = &mut self.turn else { return Ok(vec![]) };
        if t.making.as_ref().is_none_or(|m| (m.0.seq, m.0.slot()) != (seq, slot)) {
            return Ok(vec![]);
        }
        let (making, mut p, waiting) = t.making.take().expect("a block being made");
        let proof = match proof {
            Ok(p) => p,
            Err(e) => {
                self.queue.extend(waiting.into_iter().map(|w| (w.req_id, w.action)));
                return Err(e);
            }
        };
        c.chain.as_ref().ok_or("no chain")?.signs(slot)?;
        let block = making.block(&c.env.instance, &self.key, proof);
        let round = self.round();
        self.won(c, &block)?;
        p.block = Some(block);
        // Its orders are sealed to the round it was made for. If another block has come since, the members have room for both.
        debug_assert!(p.round <= round);
        self.log(c, wal, &p)?;
        self.launch(c, p, waiting)
    }

    /// A block for the number this node is at, by whoever: the next round is after it.
    fn won(&mut self, c: &Common, b: &Block) -> Result<(), String> {
        if let (Some(t), Some(k)) = (&mut self.turn, &c.chain) {
            t.wins.add(k, b, c.l1_slot)?;
            t.round = t.wins.rounds().min(usize::from(u8::MAX)) as u8;
        }
        Ok(())
    }

    /// Take back what waits in batches of this node that are not locked, for the next. An order that was sealed to another round than the next is lost, and
    /// its sender is told.
    fn unmade(&mut self, out: &mut Effects) -> Vec<(Option<u64>, MempoolAction)> {
        let mut all = std::mem::take(&mut self.waiting);
        all.extend(self.turn.as_mut().and_then(|t| t.making.take()).into_iter().flat_map(|m| m.2));
        all.extend(self.flight.take_if(|f| f.p.lock.is_none()).into_iter().flat_map(|f| f.waiting));
        self.blind.clear();
        (self.draft, self.since) = (None, None);
        let mut again = vec![];
        for w in all {
            if w.promised {
                self.open = self.open.saturating_sub(u128::from(w.at_risk));
                self.desk.iter_mut().for_each(|d| d.settled(w.at_risk));
            }
            let lost = match &w.action {
                MempoolAction::SubmitBlindOrder { lane_hex, .. } => lane_of_hex(lane_hex).map_or(true, |l| (l.seq, l.round) != (self.head.seq, self.round())),
                _ => false,
            };
            if lost {
                out.extend(tell(w.req_id, Err("the round this was sealed to is over, and nobody can open it: seal it for the next".into())));
            } else if w.req_id.is_some() || intent_of(&w.action).is_none_or(|i| self.window.iter().all(|a| intent_of(a) != Some(i))) {
                again.push((w.req_id, w.action));
            }
        }
        again
    }

    /// The next batch is for a later round than the draft: orders that were sealed to the one before are lost.
    fn reseal(&mut self, c: &mut Common) -> Result<Effects, String> {
        let mut out = vec![];
        if self.flight.is_none() && self.turn.as_ref().is_some_and(|t| t.making.is_none()) {
            let waiting = self.unmade(&mut out);
            self.queue.extend(waiting);
            out.extend(self.take(c)?);
        }
        Ok(out)
    }

    /// Another producer's proposal, for the number this node is at: noted, and checked by the members.
    fn hear(&mut self, c: &Common, msg: WireMsg) -> Result<Effects, String> {
        let WireMsg::ProposeBlind { lane_hex, batch_wire_hex, availability_wire_hex, valid_polka_hex, block_hex: Some(block), public_hex: Some(public), earlier_hex } = msg else {
            return Err("a proposal without its block".into());
        };
        const MOST: usize = 8;
        let lane = lane_of_hex(&lane_hex)?;
        if lane.seq != self.head.seq {
            return Ok(vec![]);
        }
        let blind = wire::decode_blind_batch(&unhex("a batch", &batch_wire_hex)?).ok_or("not a batch")?;
        let block = Block::from_bytes(&unhex("a block", &block)?).filter(|b| b.names(&blind)).ok_or("not the batch's block")?;
        let availability = wire::decode_availability(&unhex("an opening", &availability_wire_hex)?).ok_or("not an opening")?;
        let polka = valid_polka_hex.map(|p| wire::decode_blind_cert(&unhex("a certificate", &p)?).ok_or("not a certificate".to_string())).transpose()?;
        if polka.as_ref().is_some_and(|p| !prevoted(c, p, &blind)) {
            return Err("not the batch's prevotes".into());
        }
        for b in earlier_hex.iter().take(usize::from(u8::MAX)) {
            self.won(c, &Block::from_bytes(&unhex("a block", b)?).ok_or("not a block")?)?;
        }
        self.won(c, &block)?;
        let Some(t) = &mut self.turn else { return Ok(vec![]) };
        if t.top < Some(lane.round) {
            (t.top, t.stirred_ms) = (Some(lane.round), c.now_ms);
        }
        let of = |p: &Proposal| p.polka.as_ref().map(|q| q.ballot.lane.round);
        let p = Proposal { round: lane.round, blind, availability, public: unhex("a public part", &public)?, polka, block: Some(block), lock: None };
        // The same batch in a later round is one proposal.
        match t.heard.iter_mut().find(|h| h.0.blind.root() == p.blind.root()) {
            Some(h) if h.0.round < p.round || of(&h.0) < of(&p) => {
                let polka = if of(&h.0) > of(&p) { h.0.polka.take() } else { p.polka.clone() };
                *h = (Proposal { round: p.round.max(h.0.round), polka, ..p }, c.now_ms);
            }
            Some(_) => {}
            None => {
                if t.heard.len() >= MOST {
                    // Of those that no quorum prevoted, the oldest round.
                    let old = (0..t.heard.len()).filter(|i| t.heard[*i].0.polka.is_none()).min_by_key(|i| t.heard[*i].0.round);
                    t.heard.remove(old.ok_or("more batches prevoted than a number can have")?);
                }
                t.heard.push((p, c.now_ms));
            }
        }
        Ok(vec![])
    }

    fn hear_polka(&mut self, c: &Common, cert: &str) -> Result<Effects, String> {
        let p = wire::decode_blind_cert(&unhex("a certificate", cert)?).ok_or("not a certificate")?;
        let Some(t) = &mut self.turn else { return Ok(vec![]) };
        for (h, _) in &mut t.heard {
            if prevoted(c, &p, &h.blind) && h.polka.as_ref().is_none_or(|was| was.ballot.lane.round < p.ballot.lane.round) {
                h.polka = Some(p.clone());
                t.stirred_ms = c.now_ms;
            }
        }
        Ok(vec![])
    }

    /// Follow a locked batch of the number this node is at, whoever made it.
    fn adopt(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, [batch, lock, public, block]: [&str; 4]) -> Result<Effects, String> {
        let blind = wire::decode_blind_batch(&unhex("a batch", batch)?).ok_or("not a batch")?;
        let seq = blind.lane.seq;
        if self.turn.is_none() || seq < self.head.seq || self.flight.as_ref().is_some_and(|f| f.p.lock.is_some()) {
            return Ok(vec![]);
        }
        let (at, Some(t)) = (self.head.seq, &mut self.turn) else { return Ok(vec![]) };
        if seq > at && !t.ahead.as_ref().is_some_and(|a| a.0 == seq && a.1.is_some()) {
            // The others have the last ones, up to this.
            if seq < at + KEPT as u64 {
                return Ok(vec![send(from, WireMsg::FetchLocked { seq: at })]);
            }
            // It begins again only at a block that is final. With no certificate of this one it asks for its own next batch again after a while.
            if let Some(ask) = c.uncertified(seq) {
                return Ok(vec![send(from, ask)]);
            }
            t.ahead = Some((seq, None));
            return Ok(vec![to_all(BroadcastTarget::AllCommittee, WireMsg::SampleDa { seq, include_full_data: true })]);
        }
        let lock = wire::decode_blind_cert(&unhex("a certificate", lock)?).ok_or("not a certificate")?;
        let (block, public) = (Block::from_bytes(&unhex("a block", block)?).ok_or("not a block")?, unhex("a public part", public)?);
        if let Some(state) = self.turn.as_mut().filter(|_| seq > at).and_then(|t| t.ahead.take()).and_then(|a| a.1) {
            return self.jump(c, wal, state, blind, lock, block);
        }
        c.com.locks(&lock, &blind).map_err(why)?;
        if !block.names(&blind) || block.public != PublicPart::digest(&public) || (blind.prev, blind.pair) != (self.prev(), self.pair()) {
            return Err("a locked batch with another's parts".into());
        }
        // With its proof, or this node could show the block to nobody who comes late.
        c.chain.as_ref().ok_or("no chain")?.check(&block, c.l1_slot)?;
        // Who waits here for something in this batch is answered by it. The rest goes into the next.
        let items = PublicPart::from_bytes(&public)?.items;
        let of = |a: &MempoolAction| serde_json::to_vec(a).unwrap_or_default();
        let taken: BTreeMap<Vec<u8>, usize> = items.iter().enumerate().map(|(i, x)| (of(&x.action), i)).collect();
        let (mut out, mut waiting) = (vec![], vec![]);
        let round = self.round();
        // An order is in the batch or lost, whatever round this node was at.
        if let Some(t) = &mut self.turn {
            t.round = blind.lane.round;
        }
        let mut all = self.unmade(&mut out);
        all.extend(std::mem::take(&mut self.queue));
        for (req_id, action) in all {
            let desk = desks(&action);
            let w = |item| Waiting { req_id, action: action.clone(), item, at_risk: 0, promised: false, desk };
            match (taken.get(&of(&action)), order_of(&action)) {
                (Some(i), _) => waiting.push(w(Some(*i))),
                (None, Some(o)) if blind.orders.contains(&o) => waiting.push(w(None)),
                (None, Some(_)) => out.extend(tell(req_id, Err("the batch of its round is locked without it: seal it for the next".into()))),
                (None, None) => self.queue.push_back((req_id, action)),
            }
        }
        if let Some(t) = &mut self.turn {
            t.round = round;
        }
        let availability = opening_of(&blind)?;
        let p = Proposal { round: lock.ballot.lane.round, blind, availability, public, polka: None, lock: Some(lock), block: Some(block) };
        self.log(c, wal, &p)?;
        out.extend(self.launch(c, p, waiting)?);
        Ok(out)
    }

    /// Go on from `state`, which the committee certified, after the locked batch `blind`: the batches between are gone for this node.
    fn jump(&mut self, c: &mut Common, wal: &mut Wal, state: DeskState, blind: BlindBatch, lock: BlindCert, block: Block) -> Result<Effects, String> {
        if !block.names(&blind) {
            return Err("the block of another batch".into());
        }
        let mut out = vec![];
        let waiting = self.unmade(&mut out);
        self.queue.extend(waiting);
        if let Some(k) = c.chain.as_mut().filter(|k| k.next_seq() <= block.seq) {
            if k.lock(block.clone()).is_err() {
                k.anchor(block)?;
            }
        }
        // The stake certified the block. Its lock is for the members that come late, who check it too.
        c.weigh();
        let (seq, inbox, inbox_chain, last) = (state.seq, state.ledger.inbox, state.inbox_chain, Some((blind, lock)));
        let ledger_snapshot = checkpoint(&state, &last, None)?;
        // What this node made and promised before is settled, or the batches after it would not be there.
        self.behind.clear();
        self.resume.clear();
        (self.head, self.last, self.open) = (state, last, 0);
        self.cut(c, wal, seq, WalRecord::LedgerCheckpoint { seq, inbox, inbox_chain, ledger_snapshot })?;
        out.extend(self.take(c)?);
        Ok(out)
    }

    /// The last batch that is locked and final, for a node that asks for blocks from `first` on, which nobody can show any more.
    pub(super) fn last_locked(&self, c: &Common, first: u64) -> Option<WireMsg> {
        let done = c.chain.as_ref()?.done();
        self.turn.as_ref()?.locked.range(..done).next_back().filter(|l| *l.0 > first).map(|l| l.1.clone())
    }

    /// Keep a locked batch, and let go of what nobody asks for any more.
    fn keep_locked(&mut self, c: &Common, seq: u64, m: WireMsg) -> Result<(), String> {
        let (Some(t), Some(k)) = (&mut self.turn, &c.chain) else { return Ok(()) };
        let to = t.dir.join(seq.to_string());
        let (new, bytes) = (t.dir.join("new"), serde_json::to_vec(&m).map_err(why)?);
        std::fs::write(&new, bytes).and_then(|()| std::fs::rename(&new, &to)).map_err(|e| format!("{}: {e}", to.display()))?;
        t.locked.insert(seq, m);
        while t.locked.len() > KEPT && t.locked.first_key_value().is_some_and(|l| *l.0 < k.done()) {
            if let Some((seq, _)) = t.locked.pop_first() {
                // One that stays is a file more.
                let _ = std::fs::remove_file(t.dir.join(seq.to_string()));
            }
        }
        Ok(())
    }

    /// Ask for the locked batches this node has not seen, when L1 or the others are further.
    fn catch_up(&mut self, c: &Common) -> Effects {
        let (seq, Some(t)) = (self.head.seq, &mut self.turn) else { return vec![] };
        let behind = c.l1.as_ref().is_some_and(|l| l.seq > seq) || c.chain.as_ref().is_some_and(|k| k.next_seq() > seq);
        let quiet = c.now_ms.saturating_sub(t.asked_ms) >= if behind { c.retry_ms() } else { 4 * c.round_ms };
        if !quiet || self.flight.as_ref().is_some_and(|f| f.p.lock.is_some()) {
            return vec![];
        }
        t.asked_ms = c.now_ms;
        vec![to_all(BroadcastTarget::AllProducers, WireMsg::FetchLocked { seq })]
    }

    // --- The lock ---

    fn on_vote(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, vote: &str) -> Result<Effects, String> {
        let v = decode_vote(&unhex("a vote", vote)?).ok_or("not a vote")?;
        let (b, member) = (v.ballot, v.signed.member);
        if from != PeerId::Committee(member) {
            return Err("a vote of another member".into());
        }
        let mut out = vec![];
        let Some(f) = self.flight.as_mut().filter(|f| f.p.blind.lane.seq == b.lane.seq) else { return Ok(vec![]) };
        let root = f.p.blind.root();
        let at = (b.lane.round, b.phase, member);
        if let Some(was) = f.votes.get(&at) {
            let Some(m) = c.com.convicts_votes(was, &v) else { return Ok(vec![]) };
            out.push(alert("committee_double_vote", format!("member {m} voted for two batches at {}, round {}", b.lane.seq, b.lane.round)));
            if b.batch != root {
                return Ok(out);
            }
        }
        // Its vote for this batch counts, whatever else it voted for.
        f.votes.insert(at, v);
        if b.batch != root || b.lane != c.com.lane(b.lane.seq, b.lane.round) {
            return Ok(out);
        }
        let votes: Vec<Vote> = f.votes.range((b.lane.round, b.phase, 0)..=(b.lane.round, b.phase, u32::MAX)).map(|v| v.1.clone()).collect();
        if !c.com.reached(b.lane.seq, &votes.iter().filter(|v| v.ballot == b).map(|v| v.signed.member).collect()) {
            return Ok(out);
        }
        let done = match b.phase {
            Phase::Prevote => f.polkas.contains_key(&b.lane.round),
            Phase::Precommit => f.p.lock.is_some(),
        };
        // Votes with a bad signature are left out, so a quorum of entries may be none yet.
        let Some(cert) = (!done).then(|| BlindCert::gather(&c.com, Ballot { ..b }, &votes).ok()).flatten() else { return Ok(out) };
        match b.phase {
            Phase::Prevote => {
                let msg = WireMsg::PolkaReached { polka_cert_hex: hex::encode(encode_blind_cert(&cert)?) };
                f.polkas.insert(b.lane.round, cert);
                if f.p.block.is_some() {
                    out.push(to_all(BroadcastTarget::AllProducers, msg.clone()));
                }
                out.push(to_all(BroadcastTarget::AllCommittee, msg));
                Ok(out)
            }
            Phase::Precommit => {
                let p = Proposal { lock: Some(cert), ..f.p.clone() };
                let (msg, others) = p.locked()?;
                out.extend(others.map(|m| to_all(BroadcastTarget::AllProducers, m)));
                wal.append(&Self::record(c, &p)?).map_err(|e| e.to_string())?;
                f.p = p;
                let locked = WsEvent::BlindBatchLocked {
                    seq: b.lane.seq,
                    round: b.lane.round,
                    blind_root_hex: hex::encode(root),
                    tickets: f.p.blind.orders.iter().map(|o| o.ticket).collect(),
                };
                out.extend([to_all(BroadcastTarget::AllCommittee, msg), NodeEffect::WsBroadcast(locked)]);
                out.extend(self.try_open(c, wal)?);
                Ok(out)
            }
        }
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
        if f.p.lock.is_none() || (f.p.blind.ticketed().next().is_some() && f.releases.len() < c.com.threshold) {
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
        let public = PublicPart::from_bytes(&f.p.public)?;
        let a = assemble(&mut c.env, &self.head, &public, &blind, true)?;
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
        let f = self.flight.as_ref().ok_or("no flight")?;
        let var = f.waiting.iter().filter(|w| w.promised).map(|w| w.at_risk).sum();
        let promised = f.waiting.iter().any(|w| w.promised);
        let p = Preconf { instance: c.env.instance, slot: a.header.tip.slot, seq, digest };
        let mine = f.p.block.as_ref().is_none_or(|b| b.producer == self.me());
        if let (Some(k), Some(b)) = (&mut c.chain, &f.p.block) {
            k.lock(b.clone())?;
        }
        // A batch is its maker's to promise.
        let signature = if mine { self.preconf(wal, p, var, promised)? } else { [0; 64] };
        // It is promised. From here nothing fails but by a defect.
        let r = if mine { self.recorded[&seq].clone() } else { RecordedPreconf { preconf: p, signature, value_at_risk: 0, promised: false } };
        let f = self.flight.take().expect("a flight");
        let (_, others) = f.p.locked()?;
        // What waits after this batch, of what waited before and what came in it.
        let before = std::mem::take(&mut self.window).into_iter();
        let all: Vec<MempoolAction> = before.chain(PublicPart::from_bytes(&f.p.public)?.items.into_iter().map(|i| i.action)).filter(|x| intent_of(x).is_some()).collect();
        self.window = a.after.window.iter().filter_map(|r| all.iter().find(|x| intent_of(x) == Some(r.intent)).cloned()).collect();
        let block = f.p.block.clone();
        let block_hex = f.p.block_hex();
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
        let how = Sequencing {
            batch_wire_hex: hex::encode(encode_blind_batch(&f.p.blind)),
            lock_cert_hex: hex::encode(encode_blind_cert(&lock)?),
            public_hex: hex::encode(&f.p.public),
            ticket_keys: by.keys
                .iter()
                .map(|(t, l)| Ok((*t, l.iter().map(|k| encode_ticket_key(k).map(hex::encode)).collect::<Result<_, _>>()?)))
                .collect::<Result<_, String>>()?,
            slot_part_hex: by.slot_part_hex,
            block_hex,
            releases: by.releases.iter().map(|r| encode_ticket_release(r).map(hex::encode)).collect::<Result<_, _>>()?,
            after_hex: hex::encode(a.after.to_bytes()),
        };
        let notes = &a.after.leaves;
        let mut proofs = vec![];
        for (i, p) in a.proofs.iter().enumerate() {
            let mut w = BinWriter::new();
            wire::write_claim_proof(&mut w, p, &notes[..a.notes_at.get(&i).copied().unwrap_or(0)])?;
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
            pre_ledger_snapshot_hex: hex::encode(self.head.ledger.to_snapshot_bytes()),
            tape_wire_hex: hex::encode(wire::encode_proving_tape(&a.tape)),
            claim_proofs_wire_hex: proofs,
            deposits_wire: a.deposits.iter().map(|d| (hex::encode(d.to_bytes()), d.amount)).collect(),
            exits_wire: a.exits.iter().map(|e| (hex::encode(e.crossing().to_bytes()), e.amount)).collect(),
        };
        let release = Self::release_msg(&f.p.blind, &lock, f.p.block.as_ref())?;
        let (opening, pre_state) = (self.head.ledger.l1_opening(), self.head.ledger.commitment());
        self.head = a.after.clone();
        self.last = Some((f.p.blind, lock));
        self.keys.retain(|k, _| k.0 > seq);
        let mut locked = None;
        if let (Some(t), Some(m)) = (&mut self.turn, others) {
            t.round = 0;
            t.wins.clear();
            t.heard.clear();
            (t.top, t.stirred_ms) = (None, c.now_ms);
            locked = Some(m);
            // The blocks, for those that follow the chain without the batches.
            let blocks_hex = how.block_hex.iter().cloned().collect::<Vec<_>>();
            for to in [BroadcastTarget::AllLightClients, BroadcastTarget::AllWatchtowers].iter().filter(|_| mine) {
                out.push(to_all(*to, WireMsg::ChainBlocks { blocks_hex: blocks_hex.clone() }));
            }
        }
        if let (Some(m), Some(b)) = (locked, block) {
            self.keep_locked(c, seq, m)?;
            // This node has the lock and has made the header, so it says so with its stake.
            out.extend(c.opened(&b, &a.header));
        }
        self.behind.insert(seq, Sequenced {
            a,
            opening,
            pre_state,
            release,
            how,
            var: r.value_at_risk * u64::from(r.promised),
            waiting,
            job,
            assigned: None,
            until_ms: (!mine).then(|| c.now_ms + standby_ms(c)),
            passed: BTreeMap::new(),
            settled: None,
            signatures: BTreeMap::new(),
            reached_ms: None,
            cert: None,
            sent_ms: c.now_ms,
            l1_proof: None,
            l1_ms: None,
        });
        // L1 may have it already, when this is a batch from before a restart.
        out.extend(self.settled(c, wal)?);
        out.extend(self.take(c)?);
        Ok(out)
    }

    // --- Proofs ---

    /// The job of `q` that nobody does: its proof for the committee, and then for L1 where the vault wants one.
    fn job_of(q: &Sequenced, execution: &L1ExecutionKind) -> Option<ProverJob> {
        if q.settled.is_none() && q.cert.is_none() {
            return Some(q.job.clone());
        }
        let L1ExecutionKind::L1ZkProof { room, .. } = execution else { return None };
        let ProverJob::OffchainStepBatch { job_id, seq, tape_wire_hex, .. } = &q.job else { return None };
        (q.cert.is_some() && q.l1_proof.is_none()).then(|| ProverJob::L1TransparentSpan {
            job_id: *job_id ^ 1,
            first_seq: *seq,
            last_seq: *seq,
            room_name: room.clone(),
            tape_wire_hex: tape_wire_hex.clone(),
        })
    }

    fn assign(&mut self, c: &Common, from: PeerId, id: u32) -> Effects {
        let (now, lease) = (c.now_ms, lease_ms(c));
        let job = self.behind.values_mut().find_map(|q| {
            if let Some((p, until)) = q.assigned.filter(|a| a.1 <= now) {
                q.assigned = None;
                q.passed.insert(p, until + lease);
            }
            let may = match q.assigned {
                // It lost what it had, and its lease goes on as it was.
                Some((p, _)) => p == id,
                None => q.passed.get(&id).is_none_or(|until| *until <= now),
            };
            let job = Self::job_of(q, &c.manifest.execution).filter(|_| may && q.until_ms.is_none_or(|t| t <= now))?;
            q.assigned = q.assigned.or(Some((id, now + lease)));
            Some(job)
        });
        vec![send(from, WireMsg::ProverJobAssigned { job })]
    }

    /// What the prover `by` sent for `q` is not its proof.
    fn passes(q: &mut Sequenced, c: &Common, by: u32) {
        q.assigned = q.assigned.filter(|a| a.0 != by);
        q.passed.insert(by, c.now_ms + lease_ms(c));
    }

    pub(super) fn on_output(&mut self, c: &mut Common, by: u32, o: ProverOutput) -> Result<Effects, String> {
        match o {
            ProverOutput::OffchainStepBatch { seq, settled_wire_hex, .. } => {
                let Some(q) = self.behind.get_mut(&seq).filter(|q| q.settled.is_none()) else { return Ok(vec![]) };
                // A prover is not trusted: what it sends is checked here as the members check it.
                let s = unhex("a batch", &settled_wire_hex).and_then(|b| decode_settled_step_batch(&b).ok_or_else(|| "not a proved batch".into()));
                let ok = s.and_then(|s| {
                    if s.header != q.a.header {
                        return Err("a proof of another batch".into());
                    }
                    c.env.prepare(s.batch.claims.iter().zip(&s.claims.proofs))?;
                    s.verify(&c.env.world, &c.env.of, &q.a.place, q.a.inbox, &q.pre_state)?;
                    c.env.keep_admissions(&s.claims.proofs)
                });
                if let Err(e) = ok {
                    Self::passes(q, c, by);
                    return Err(format!("prover {by}'s batch {seq}: {e}"));
                }
                (q.assigned, q.settled) = (None, Some(settled_wire_hex));
                q.passed.clear();
                self.certify(seq, c)
            }
            ProverOutput::L1TransparentSpan { first_seq, vk_words, book_words, proof_words, .. } => {
                let Some(q) = self.behind.get_mut(&first_seq).filter(|q| q.l1_proof.is_none()) else { return Ok(vec![]) };
                let shown = c.shown(&q.a.tape.claims, &q.a.proofs)?;
                let of = Claimed {
                    header: &q.a.header,
                    place: &q.a.place,
                    inbox: q.a.inbox,
                    deposits: &q.a.tape.deposits,
                    exits: &q.a.tape.exits,
                    shown: shown.as_ref(),
                };
                if let Err(e) = l1_proof::check(&c.manifest, Words { key: &vk_words, book: &book_words, proof: &proof_words }, &of) {
                    Self::passes(q, c, by);
                    return Err(format!("prover {by}'s proof of batch {first_seq} for L1: {e}"));
                }
                (q.assigned, q.l1_proof, q.l1_ms) = (None, Some((vk_words, book_words, proof_words)), None);
                self.push(c)
            }
            ProverOutput::PermissionlessSettledOnL1 { .. } => Ok(vec![]),
        }
    }

    // --- The certificate ---

    /// Ask the members that have not signed for their signatures, when the batch is proved and the one before is certified.
    fn certify(&mut self, seq: u64, c: &Common) -> Result<Effects, String> {
        let ready = seq.checked_sub(1).and_then(|s| self.behind.get(&s)).is_none_or(|b| b.cert.is_some());
        let Some(q) = self.behind.get_mut(&seq).filter(|q| ready && q.cert.is_none()) else { return Ok(vec![]) };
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
        let missing = (0..c.roster.len() as u32).filter(|i| !q.signatures.contains_key(i));
        Ok(missing.map(|i| send(PeerId::Committee(i), msg.clone())).collect())
    }

    fn on_signature(&mut self, c: &mut Common, from: PeerId, member: u32, seq: u64, signature: &str) -> Result<Effects, String> {
        let Some(q) = self.behind.get_mut(&seq).filter(|q| q.cert.is_none()) else { return Ok(vec![]) };
        let s = decode_hex_exact("a signature", signature)?;
        let key = c.roster.get(member as usize).ok_or("no such member")?;
        if from != PeerId::Committee(member) || !signed_by(key, &cert_message(&digest_of(&q.a.header)), &s) {
            return Err("not the member's signature of this header".into());
        }
        q.signatures.insert(member, s);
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
        let cert = Certificate { members: c.roster.clone(), signatures: q.signatures.iter().take(most).map(|(i, s)| (*i, *s)).collect() };
        // Publish it.
        let operator_sig = self.key.sign(&strip_message(&q.a.header, &q.a.data, &q.a.availability)).to_bytes();
        let strip = Strip {
            header: q.a.header,
            cert: cert.clone(),
            data: q.a.data.clone(),
            availability: q.a.availability.clone(),
            operator_sig,
            state: Some(q.a.after.to_bytes()),
            shown: c.shown(&q.a.tape.claims, &q.a.proofs)?,
        };
        let msg = strip.to_msg(Some(&q.a.after));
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
        q.cert = Some(cert.clone());
        c.show(View { header: q.a.header, cert, availability: q.a.availability.clone(), state: q.a.after.clone() });
        let mut out = vec![];
        for w in std::mem::take(&mut q.waiting) {
            let told = w.item.map_or(Ok(Value::Null), |i| q.a.results[i].clone());
            out.extend(tell(w.req_id, told));
        }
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

    /// Ask again for signatures that did not come, and submit the batch that L1 waits for.
    fn push(&mut self, c: &mut Common) -> Result<Effects, String> {
        let mut out = vec![];
        let late = self.behind.iter().find(|(_, q)| q.cert.is_none()).filter(|(_, q)| q.settled.is_some() && c.now_ms.saturating_sub(q.sent_ms) >= c.retry_ms());
        if let Some((seq, q)) = late.map(|(s, q)| (*s, q.release.clone())) {
            // What a member that was away lacks: the batch before with its state, and this one's lock.
            let before = seq.checked_sub(1).and_then(|s| self.strips.get(&s)).cloned();
            let missing: Vec<u32> = (0..c.roster.len() as u32).filter(|i| !self.behind[&seq].signatures.contains_key(i)).collect();
            for i in missing {
                out.extend(before.iter().cloned().chain([q.clone()]).map(|m| send(PeerId::Committee(i), m)));
            }
            out.extend(self.certify(seq, c)?);
        }
        if let Some(seq) = self.behind.iter().find(|(_, q)| q.cert.is_none()).filter(|(_, q)| q.reached_ms.is_some()).map(|q| *q.0) {
            out.extend(self.signed(c, seq)?);
        }
        out.extend(c.show_l1(self.me(), standby_ms(c))?);
        let Some(l1) = c.l1.as_ref().filter(|l| !l.frozen) else { return Ok(out) };
        // Anybody may settle it. Its maker does, and the other producers when that takes too long.
        let Some(q) = self.behind.get_mut(&l1.seq).filter(|q| q.until_ms.is_none_or(|t| t <= c.now_ms)) else { return Ok(out) };
        let Some(cert) = q.cert.as_ref().and_then(|x| c.warrant(l1.seq, x)) else { return Ok(out) };
        if q.l1_ms.is_some_and(|t| c.now_ms.saturating_sub(t) < 4 * c.round_ms) {
            return Ok(out);
        }
        let header = q.a.header;
        let action = match &c.manifest.execution {
            L1ExecutionKind::CommitteeFastPath => L1Action::SettleBatch { header, cert },
            L1ExecutionKind::StepLedgerRun => {
                let items = q.a.batch.l1_items(RUN_SHOWN).ok_or("a batch with a claim that L1 has nobody to check")?;
                L1Action::SettleLedgerRun { header, cert, opening: q.opening.clone(), items }
            }
            L1ExecutionKind::L1ZkProof { .. } => {
                let Some((vk_words, book_words, proof_words)) = q.l1_proof.clone() else { return Ok(out) };
                let (deposits, exits) = (q.a.tape.deposits.clone(), q.a.tape.exits.clone());
                let shown = c.shown(&q.a.tape.claims, &q.a.proofs)?;
                L1Action::SettleTrustlessProof { header, cert, vk_words, book_words, proof_words, deposits, exits, shown }
            }
        };
        q.l1_ms = Some(c.now_ms);
        out.push(NodeEffect::SubmitL1(action));
        Ok(out)
    }

    // --- L1 ---

    pub(super) fn on_l1(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let l1 = c.l1.as_ref().ok_or("no observation")?;
        // What L1 says of a stake is of the client's own: a producer promises against no other's.
        let bond = if l1.frozen || l1.convicted || l1.staker != self.me() { Bond { bonded: 0, unbonding: 0 } } else { Bond { bonded: l1.bonded, unbonding: l1.unbonding } };
        self.desk = Desk::restore(self.risk, bond, self.open, 0);
        // A batch from before a restart that L1 still waits for goes on in the account of its work. With none, whatever is there is of a settlement
        // that ended without its last steps. The batch may have been proposed again since the start, before L1 answered.
        let left = self.begun.take().is_some_and(|b| !b.contains(&l1.seq));
        let mut out = self.settled(c, wal)?;
        out.extend(left.then_some(NodeEffect::SubmitL1(L1Action::Tidy)));
        out.extend(self.push(c)?);
        Ok(out)
    }

    /// Let go of the batches L1 has settled: their promises are kept, and the log need not go behind them.
    fn settled(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let Some(l1) = c.l1.clone() else { return Ok(vec![]) };
        while let Some((&seq, q)) = self.behind.first_key_value().filter(|b| *b.0 < l1.seq) {
            if seq + 1 == l1.seq && l1.last_batch != digest_of(&q.a.header) {
                return Err(format!("L1 settled another batch at {seq}"));
            }
            let light = c.views.get(&seq);
            let after = &q.a.after;
            // The batch after the settled one names this one, so its lock is kept with the state.
            let blind = wire::decode_blind_batch(&unhex("a batch", &q.how.batch_wire_hex)?).ok_or("a batch")?;
            let lock = wire::decode_blind_cert(&unhex("a certificate", &q.how.lock_cert_hex)?).ok_or("a certificate")?;
            let state = checkpoint(after, &Some((blind, lock)), light)?;
            let (inbox, inbox_chain, var) = (after.ledger.inbox, after.inbox_chain, q.var);
            wal.append(&WalRecord::SequencerSettled { seq, post_state: q.a.header.post_state, released_var: var }).map_err(|e| e.to_string())?;
            wal.append(&WalRecord::LedgerCheckpoint { seq: seq + 1, inbox, inbox_chain, ledger_snapshot: state.clone() }).map_err(|e| e.to_string())?;
            self.behind.pop_first();
            self.open = self.open.saturating_sub(u128::from(var));
            if let Some(d) = &mut self.desk {
                d.settled(var);
            }
            self.checkpoints += 1;
            if self.checkpoints >= CHECKPOINTS {
                self.cut(c, wal, seq + 1, WalRecord::LedgerCheckpoint { seq: seq + 1, inbox, inbox_chain, ledger_snapshot: state })?;
            }
        }
        Ok(vec![])
    }

    /// Begin the log at the checkpoint `at`: the state before batch `from`, and all that was proposed and promised from there on. This
    /// sequencer never goes behind its checkpoint, so it signs nothing at an earlier number again.
    fn cut(&mut self, c: &Common, wal: &mut Wal, from: u64, at: WalRecord) -> Result<(), String> {
        let mut kept = vec![at];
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
        // Every proposal since is one of the batches behind, the one in flight, or still to be made again.
        for q in self.behind.range(from..).map(|b| b.1) {
            let blind = wire::decode_blind_batch(&unhex("a batch", &q.how.batch_wire_hex)?).ok_or("a batch")?;
            let availability = opening_of(&blind)?;
            let lock = wire::decode_blind_cert(&unhex("a certificate", &q.how.lock_cert_hex)?).ok_or("a certificate")?;
            let public = unhex("a public part", &q.how.public_hex)?;
            let p = Proposal { round: lock.ballot.lane.round, blind, availability, public, polka: None, lock: Some(lock), block: q.how.block_hex.as_ref().and_then(|b| Block::from_bytes(&hex::decode(b).ok()?)) };
            kept.push(Self::record(c, &p)?);
        }
        for p in self.flight.iter().map(|f| &f.p).chain(self.resume.values()) {
            kept.push(Self::record(c, p)?);
        }
        wal.compact(&kept).map_err(|e| e.to_string())?;
        self.recorded = self.recorded.split_off(&from);
        self.checkpoints = 0;
        Ok(())
    }

    fn record(c: &Common, p: &Proposal) -> Result<WalRecord, String> {
        let lane_bytes = c.com.lane(p.blind.lane.seq, p.round).bytes();
        Ok(WalRecord::SequencerProposal { lane_bytes, blind_root: p.blind.root(), batch_wire: p.to_bytes()? })
    }

    pub(super) fn on_msg(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, msg: WireMsg) -> Result<Effects, String> {
        match msg {
            WireMsg::CastVote { vote_wire_hex } => self.on_vote(c, wal, from, &vote_wire_hex),
            WireMsg::TicketReleaseReply { member, seq, release_wire_hex, slot_key_hex, signature_hex, .. } => {
                let bytes = |what, x: Option<String>| x.map(|x| unhex(what, &x)).transpose();
                let signature = decode_hex_exact("a signature", &signature_hex.ok_or("an answer to a lock without its member's signature")?)?;
                self.on_release(c, wal, from, seq, slots::Given { member, release: bytes("a release", release_wire_hex)?, slot_keys: bytes("keys", slot_key_hex)?, signature })
            }
            WireMsg::TicketKeyReply { member, key_wire_hex } => self.on_key(c, wal, from, member, &key_wire_hex),
            WireMsg::HeaderSignatureReply { member, seq, signature_hex, .. } => self.on_signature(c, from, member, seq, &signature_hex),
            WireMsg::PollProverJob { prover_id } if from == PeerId::Prover(prover_id) => Ok(self.assign(c, from, prover_id)),
            WireMsg::SubmitProverOutput { output } => match from {
                PeerId::Prover(by) => self.on_output(c, by, output),
                _ => Err("proofs come from provers".into()),
            },
            WireMsg::SampleDa { seq, .. } => Ok(self.strips.get(&seq).map(|m| send(from, m.clone())).into_iter().collect()),
            WireMsg::FetchAdmission { floor_hex, circuit_hex } => c.admission(from, &floor_hex, &circuit_hex),
            WireMsg::ProposeBlind { .. } if self.turn.is_some() => self.hear(c, msg),
            WireMsg::PolkaReached { polka_cert_hex } if self.turn.is_some() => self.hear_polka(c, &polka_cert_hex),
            WireMsg::RoundTaken { seq, block_hex: Some(b) } if seq == self.head.seq => {
                self.won(c, &Block::from_bytes(&unhex("a block", &b)?).ok_or("not a block")?)?;
                self.reseal(c)
            }
            WireMsg::RoundTaken { .. } => Ok(vec![]),
            WireMsg::GossipAction { action } if matches!(from, PeerId::Producer(_)) && self.turn.is_some() => {
                if self.queue.len() < MOST_WAITING {
                    self.queue.push_back((None, action));
                }
                self.take(c)
            }
            WireMsg::LockedBatch { batch_wire_hex, lock_cert_hex, public_hex, block_hex } => self.adopt(c, wal, from, [&batch_wire_hex, &lock_cert_hex, &public_hex, &block_hex]),
            // The one asked for, or the last, when that one is long gone here.
            WireMsg::FetchLocked { seq } => {
                let m = self.turn.as_ref().and_then(|t| t.locked.get(&seq)).cloned().or_else(|| self.last_locked(c, seq));
                Ok(m.map(|m| send(from, m)).into_iter().collect())
            }
            WireMsg::PublishDaStrip { .. } if self.turn.is_some() => {
                let s = Strip::read(&msg)?;
                let seq = s.header.seq;
                if let (Some((_, got)), Some(state)) = (self.turn.as_mut().and_then(|t| t.ahead.as_mut()).filter(|a| a.0 == seq && a.1.is_none()), &s.state) {
                    c.check_strip(&s)?;
                    *got = Some(c.state_of(&s.header, state)?);
                    return Ok(vec![to_all(BroadcastTarget::AllProducers, WireMsg::FetchLocked { seq })]);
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

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use crate::config::RoleConfig;
    use crate::core::NodeCore;
    use crate::wal::{Wal, WalRecord};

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
}
