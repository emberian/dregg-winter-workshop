// SPDX-License-Identifier: AGPL-3.0-or-later
//! The sequencer and its desk.
//!
//! One batch is with the committee at a time ([`Flight`]); those it locked wait for their proofs, their certificates and L1 behind it
//! ([`Sequenced`]), and the next is taken in meanwhile. A bond that is fully at risk stops the promises and not the batches.
//!
//! A proposal is in the log before anybody sees it, with its public part. After a restart each batch that L1 has not settled is proposed
//! again as it was, the members answer as they did, and it opens to the same header. So the promise that is in the log is the one it would
//! make.

use std::collections::{BTreeMap, VecDeque};

use dsig_solana_wire::samasika::Preconf;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::batch::Availability;
use panzk_zkvm::solana_squared::blind_seq::{Ballot, Lane, Phase, Reservation, SealedOrder, Vote};
use panzk_zkvm::solana_squared::economics::{Answer, Desk, Prices, Risk};
use panzk_zkvm::solana_squared::operator::Bond;
use pqtr_sched::{PublishedTicketKey, TicketRelease};
use serde_json::to_value;

use super::{
    BlindBatch, BlindCert, BroadcastTarget, Certificate, Common, DeskState, Effects, KEPT, L1Action, NodeEffect, PeerId, ProverJob, ProverOutput, ReplayState,
    RoleConfig, RpcResponse, Strip, Value, View, Wal, WalRecord, WireMsg, WsEvent, alert, cert_message, decode_hex_exact, digest_of, digest50_framed, json, keep,
    lane_of_hex, send, signed_by, strip_message, to_all, unhex, why,
};
use crate::book::{Assembled, CLAIMLESS, Draft, Entry, PublicItem, PublicPart, assemble, blind_fee, blind_fee_message};
use crate::config::{L1ExecutionKind, load_ed25519_signing_key};
use crate::l1::RUN_PAIRS;
use crate::l1_proof::{self, Claimed, Words};
use crate::wal::RecordedPreconf;
use crate::wire::{
    self, BinReader, BinWriter, MempoolAction, PreconfReceipt, Sequencing, decode_settled_step_batch, decode_ticket_key, decode_ticket_release, decode_vote,
    encode_blind_batch, encode_blind_cert, encode_ticket_key, encode_ticket_release,
};
use panzk_zkvm::solana_squared::step::claims::key_of;
use panzk_zkvm::solana_squared::step::narrow;
use panzk_zkvm::solana_squared::Account;

/// Batches sequenced and not settled, at most.
const MOST_UNSETTLED: usize = KEPT;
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

/// Whoever waits for a batch.
#[derive(Clone, Debug)]
struct Waiting {
    req_id: u64,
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
        };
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
}

/// The batch that is with the committee.
struct Flight {
    p: Proposal,
    round_ms: u64,
    sent_ms: u64,
    votes: BTreeMap<(u8, Phase, u32), Vote>,
    polkas: BTreeMap<u8, BlindCert>,
    releases: BTreeMap<u32, TicketRelease>,
    waiting: Vec<Waiting>,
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
    /// Provers that are passed over for its job, and until when.
    passed: BTreeMap<u32, u64>,
    settled: Option<String>,
    signatures: BTreeMap<u32, [u8; 64]>,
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
    reservations: Vec<Reservation>,
    blind: BTreeMap<u32, SealedOrder>,
    queue: VecDeque<(u64, MempoolAction)>,
    flight: Option<Flight>,
    behind: BTreeMap<u64, Sequenced>,
    keys: BTreeMap<(u64, u8, u32), BTreeMap<u32, PublishedTicketKey>>,
    /// Who waits for the members' keys of a ticket.
    key_asks: Vec<(u64, u64, u8, u32)>,
    keys_ms: u64,
    strips: BTreeMap<u64, WireMsg>,
    checkpoints: u32,
    /// Whether it has looked for what it left on L1 before it was started.
    tidied: bool,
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

impl Sequencer {
    pub(super) fn open(c: &mut Common, cfg: &RoleConfig, key: SigningKey, replay: ReplayState) -> Result<Self, String> {
        if key.verifying_key().to_bytes() != c.operator()? {
            return Err("the key is not the operator's".into());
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
            resume.insert(*seq, Proposal::from_bytes(b).ok_or("a proposal in the log that does not read")?);
        }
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
            tidied: false,
        })
    }

    pub(super) fn head(&self) -> &DeskState {
        &self.head
    }

    pub(super) fn covered(&self) -> (bool, u128) {
        (self.desk.is_none_or(|d| d.covered()), self.open)
    }

    /// The number of the batch that takes what is sent now.
    fn next_seq(&self) -> u64 {
        self.head.seq + u64::from(self.flight.is_some())
    }

    pub(super) fn status(&self, _: &Common) -> Value {
        let next = self.next_seq();
        json!({
            "next_seq": next, "next_slot": self.head.ledger.slot + 1 + (next - self.head.seq), "reservation_seq": next + 1,
            "tickets": self.last.as_ref().filter(|_| self.flight.is_none()).map(|l| l.0.next.iter().map(|r| hex::encode(r.payer)).collect::<Vec<_>>()),
            "round": self.flight.as_ref().map(|f| f.p.round), "unsettled": self.behind.len(), "waiting": self.queue.len(),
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
        self.queue.push_back((req_id, a));
        self.take(c)
    }

    /// Take what waits into the draft. While a batch is with the committee nobody knows the state after it, and requests wait.
    fn take(&mut self, c: &mut Common) -> Result<Effects, String> {
        let mut out = vec![];
        if self.flight.is_some() || self.resume.contains_key(&self.head.seq) {
            return Ok(out);
        }
        self.begin(c)?;
        while let Some((req_id, a)) = self.queue.pop_front() {
            let r = match &a {
                MempoolAction::ReserveBlindTicket { payer_hex, signature_hex } => self.reserve(c, payer_hex, signature_hex).map(Some),
                MempoolAction::SubmitBlindOrder { lane_hex, order_wire_hex } => self.sealed(c, req_id, lane_hex, order_wire_hex).map(|()| None),
                _ => self.act(c, req_id, a.clone()).map(|()| None),
            };
            match r {
                Ok(None) => {}
                Ok(Some(v)) => out.push(reply(req_id, Ok(v))),
                Err(e) => out.push(reply(req_id, Err(e))),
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
                    return Ok(());
                }
                // Fewer refunds fit a batch than it takes deposits.
                Err(e) if entries.is_empty() => return Err(e),
                Err(_) => drop(entries.pop()),
            }
        }
    }

    fn reserve(&mut self, c: &Common, payer: &str, signature: &str) -> Result<Value, String> {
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

    fn sealed(&mut self, c: &mut Common, req_id: u64, lane: &str, order: &str) -> Result<(), String> {
        // The payer's signature is one of the claims.
        if c.env.claimless {
            return Err(CLAIMLESS.into());
        }
        let want = c.com.lane(self.head.seq, 0);
        if lane_of_hex(lane)? != want {
            return Err(format!("not the lane of batch {}, round 0", want.seq));
        }
        let raw = unhex("an order", order)?;
        let mut r = BinReader::new(&raw);
        let o = wire::read_sealed_order(&mut r).filter(|_| r.is_empty()).ok_or("not a sealed order")?;
        if self.blind.contains_key(&o.ticket) {
            return Err("the ticket has its order".into());
        }
        let holders: Vec<_> = self.last.iter().flat_map(|l| &l.0.next).map(|r| r.payer).collect();
        // The members' own check, on a batch of this order alone.
        let (alone, a) = BlindBatch::new(want, [0; 50], vec![o.clone()], vec![], [0; 50]).map_err(why)?;
        alone.check(&c.com, &[0; 50], &holders, &a).map_err(why)?;
        let fee = blind_fee(&self.prices, o.ciphertext.len(), o.bits, o.tip).ok_or("an amount")?;
        let draft = self.draft.as_mut().ok_or("no draft")?;
        let key = key_of(&o.payer);
        let v = draft.ledger().get(&key).and_then(Account::as_vk).ok_or("the payer has no account")?;
        let com = narrow(&v.commitment).ok_or("a commitment")?;
        if blind_fee_message(&c.env.inst, &o.payer, &com, v.nonce, draft.ledger().slot, &o.ciphertext, fee) != o.fee {
            return Err(format!("the fee is not of {fee} lamports, slot {} and nonce {}", draft.ledger().slot, v.nonce));
        }
        if panzk_zkvm::solana_squared::net(&v.port, panzk_zkvm::solana_squared::NATIVE) < i128::from(fee) {
            return Err("more than the account has".into());
        }
        draft.hold(key)?;
        self.blind.insert(o.ticket, o);
        let promised = self.promise(fee);
        self.waiting.push(Waiting { req_id, item: None, at_risk: fee, promised, desk: false });
        Ok(())
    }

    fn act(&mut self, c: &mut Common, req_id: u64, action: MempoolAction) -> Result<(), String> {
        let desk = matches!(action, MempoolAction::ShieldedFaucet { .. } | MempoolAction::ShieldedSwap { .. } | MempoolAction::ShieldedExit { .. });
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
        draft.offer(&mut c.env, PublicItem { action, seed_hex })?;
        let promised = self.promise(at_risk);
        self.waiting.push(Waiting { req_id, item: Some(item), at_risk, promised, desk });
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
            .chain(self.flight.iter().flat_map(|f| f.p.blind.orders.iter().map(|o| (f.p.blind.lane.seq, f.p.blind.lane.round, o.ticket))))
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
                if self.due(c) {
                    out.extend(self.close(c, wal)?);
                }
            }
        } else {
            out.extend(self.press(c, wal)?);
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
        age >= if holders > self.blind.len() { c.round_ms } else { 2 * c.poll_ms }
    }

    /// The ledger's slot, by L1's clock.
    fn slot(c: &Common) -> Option<u64> {
        c.l1.as_ref()?.slot_at(c.l1_slot)
    }

    fn close(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let d = self.draft.as_ref().ok_or("no draft")?;
        let n = d.deposits();
        let deposits = c.l1.iter().flat_map(|l| &l.pending_deposits).filter(|x| x.index >= self.head.ledger.inbox).take(n);
        let public = PublicPart {
            slot: Self::slot(c).ok_or("the ledger has not begun")?,
            deposits: deposits.map(|x| Ok(hex::encode(x.to_entry()?.to_bytes()))).collect::<Result<_, String>>()?,
            items: d.items().to_vec(),
            prices: [self.prices.byte, self.prices.bit, self.prices.margin],
        }
        .to_bytes();
        let prev = self.last.as_ref().map_or([0; 50], |l| l.0.root());
        let lane = c.com.lane(self.head.seq, 0);
        let (blind, availability) =
            BlindBatch::new(lane, prev, self.blind.values().cloned().collect(), self.reservations.clone(), PublicPart::digest(&public)).map_err(why)?;
        let p = Proposal { round: 0, blind, availability, public, polka: None, lock: None };
        self.log(c, wal, &p)?;
        (self.draft, self.since) = (None, None);
        self.blind.clear();
        self.reservations.clear();
        let waiting = std::mem::take(&mut self.waiting);
        self.launch(c, p, waiting)
    }

    fn log(&self, c: &Common, wal: &mut Wal, p: &Proposal) -> Result<(), String> {
        wal.append(&Self::record(c, p)?).map_err(|e| e.to_string())?;
        Ok(())
    }

    /// Send a proposal that is in the log.
    fn launch(&mut self, c: &Common, p: Proposal, waiting: Vec<Waiting>) -> Result<Effects, String> {
        let lane = c.com.lane(p.blind.lane.seq, p.round);
        let first = p.lock.as_ref().map_or_else(|| p.msg(&lane), |l| Self::release_msg(&p.blind, l))?;
        // A member that was away needs the lock before, or it cannot check this batch.
        let before = self.last.as_ref().filter(|_| p.lock.is_none()).map(|(b, l)| Self::release_msg(b, l)).transpose()?;
        let mut out: Effects = before.into_iter().chain([first]).map(|m| to_all(BroadcastTarget::AllCommittee, m)).collect();
        for o in &p.blind.orders {
            out.extend(self.fetch(c, p.blind.lane.seq, p.blind.lane.round, o.ticket));
        }
        let polkas = p.polka.iter().map(|q| (q.ballot.lane.round, q.clone())).collect();
        self.flight = Some(Flight { p, round_ms: c.now_ms, sent_ms: c.now_ms, votes: BTreeMap::new(), polkas, releases: BTreeMap::new(), waiting });
        Ok(out)
    }

    fn release_msg(b: &BlindBatch, lock: &BlindCert) -> Result<WireMsg, String> {
        Ok(WireMsg::RequestTicketRelease { batch_wire_hex: hex::encode(encode_blind_batch(b)), lock_cert_hex: hex::encode(encode_blind_cert(lock)?) })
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
        let round = f.p.round + 1;
        let over = f.p.lock.is_none() && c.now_ms >= f.round_ms + c.round_ms && round < c.manifest.max_rounds;
        if let (true, Some(polka)) = (over, f.polkas.last_key_value()) {
            let p = Proposal { round, polka: Some(polka.1.clone()), ..f.p.clone() };
            self.log(c, wal, &p)?;
            let f = self.flight.as_mut().expect("a flight");
            (f.p, f.round_ms) = (p, c.now_ms);
        }
        let f = self.flight.as_mut().expect("a flight");
        f.sent_ms = c.now_ms;
        let all = |m| to_all(BroadcastTarget::AllCommittee, m);
        if let Some(lock) = &f.p.lock {
            out.push(all(Self::release_msg(&f.p.blind, lock)?));
            for o in f.p.blind.orders.clone() {
                let l = self.flight.as_ref().expect("a flight").p.blind.lane;
                out.extend(self.fetch(c, l.seq, l.round, o.ticket));
            }
            return Ok(out);
        }
        // A member that was away needs the lock before, or it cannot check this batch.
        if let Some((b, l)) = &self.last {
            out.push(all(Self::release_msg(b, l)?));
        }
        out.push(all(f.p.msg(&c.com.lane(f.p.blind.lane.seq, f.p.round))?));
        for p in f.polkas.values() {
            out.push(all(WireMsg::PolkaReached { polka_cert_hex: hex::encode(encode_blind_cert(p)?) }));
        }
        Ok(out)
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
        if votes.iter().filter(|v| v.ballot == b).count() < c.com.roster.quorum as usize {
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
                out.push(to_all(BroadcastTarget::AllCommittee, msg));
                Ok(out)
            }
            Phase::Precommit => {
                let msg = Self::release_msg(&f.p.blind, &cert)?;
                let p = Proposal { lock: Some(cert), ..f.p.clone() };
                wal.append(&Self::record(c, &p)?).map_err(|e| e.to_string())?;
                f.p = p;
                let locked = WsEvent::BlindBatchLocked {
                    seq: b.lane.seq,
                    round: b.lane.round,
                    blind_root_hex: hex::encode(root),
                    tickets: f.p.blind.tickets(),
                };
                out.extend([to_all(BroadcastTarget::AllCommittee, msg), NodeEffect::WsBroadcast(locked)]);
                out.extend(self.try_open(c, wal)?);
                Ok(out)
            }
        }
    }

    fn on_release(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, seq: u64, r: Option<&str>) -> Result<Effects, String> {
        let (Some(f), Some(r)) = (self.flight.as_mut().filter(|f| f.p.blind.lane.seq == seq), r) else { return Ok(vec![]) };
        let r = decode_ticket_release(&unhex("a release", r)?).ok_or("not a release")?;
        if from != PeerId::Committee(r.member) || !c.com.release_ok(&f.p.blind, &r) {
            return Err("not the release the lock asks for".into());
        }
        f.releases.insert(r.member, r);
        self.try_open(c, wal)
    }

    /// Open the locked batch when enough members have released it, and sequence it.
    fn try_open(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let Some(f) = &self.flight else { return Ok(vec![]) };
        let lane = f.p.blind.lane;
        if f.p.lock.is_none() || (!f.p.blind.orders.is_empty() && f.releases.len() < c.com.threshold) {
            return Ok(vec![]);
        }
        let mut keys = BTreeMap::new();
        for o in &f.p.blind.orders {
            let Some(k) = self.all_keys(c, (lane.seq, lane.round, o.ticket)) else { return Ok(vec![]) };
            keys.insert(o.ticket, k);
        }
        let releases: Vec<TicketRelease> = f.releases.values().cloned().collect();
        let Ok(opened) = c.com.open(&f.p.blind, &|t| Ok(keys[&t].clone()), &releases) else { return Ok(vec![]) };
        let blind: Vec<_> = f.p.blind.orders.iter().cloned().zip(opened).collect();
        let public = PublicPart::from_bytes(&f.p.public)?;
        let a = assemble(&mut c.env, &self.head, &public, &blind, true)?;
        self.sequence(c, wal, a, keys, releases)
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

    fn sequence(&mut self, c: &mut Common, wal: &mut Wal, a: Assembled, keys: BTreeMap<u32, Vec<PublishedTicketKey>>, releases: Vec<TicketRelease>) -> Result<Effects, String> {
        let (seq, digest) = (a.header.seq, digest_of(&a.header));
        let f = self.flight.as_ref().ok_or("no flight")?;
        let var = f.waiting.iter().filter(|w| w.promised).map(|w| w.at_risk).sum();
        let promised = f.waiting.iter().any(|w| w.promised);
        let p = Preconf { instance: c.env.instance, slot: a.header.tip.slot, seq, digest };
        let signature = self.preconf(wal, p, var, promised)?;
        // It is promised. From here nothing fails but by a defect.
        let r = self.recorded[&seq].clone();
        let f = self.flight.take().expect("a flight");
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
                out.push(reply(w.req_id, Err(e)));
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
                out.push(reply(w.req_id, to_value(&receipt).map_err(why)));
                out.push(NodeEffect::WsBroadcast(WsEvent::PreconfIssued(receipt)));
            }
        }
        let how = Sequencing {
            batch_wire_hex: hex::encode(encode_blind_batch(&f.p.blind)),
            lock_cert_hex: hex::encode(encode_blind_cert(&lock)?),
            public_hex: hex::encode(&f.p.public),
            ticket_keys: keys
                .iter()
                .map(|(t, l)| Ok((*t, l.iter().map(|k| encode_ticket_key(k).map(hex::encode)).collect::<Result<_, _>>()?)))
                .collect::<Result<_, String>>()?,
            releases: releases.iter().map(|r| encode_ticket_release(r).map(hex::encode)).collect::<Result<_, _>>()?,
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
        let release = Self::release_msg(&f.p.blind, &lock)?;
        let (opening, pre_state) = (self.head.ledger.l1_opening(), self.head.ledger.commitment());
        self.head = a.after.clone();
        self.last = Some((f.p.blind, lock));
        self.keys.retain(|k, _| k.0 > seq);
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
            passed: BTreeMap::new(),
            settled: None,
            signatures: BTreeMap::new(),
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
        if q.settled.is_none() {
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
            let job = Self::job_of(q, &c.manifest.execution).filter(|_| may)?;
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
                let of = Claimed {
                    header: &q.a.header,
                    place: &q.a.place,
                    inbox: q.a.inbox,
                    deposits: &q.a.tape.deposits,
                    exits: &q.a.tape.exits,
                    leaves_claims: !q.a.tape.claims.is_empty(),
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
        let Some(settled) = &q.settled else { return Ok(vec![]) };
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
        let quorum = c.com.roster.quorum as usize;
        if q.signatures.len() < quorum {
            return Ok(vec![]);
        }
        let cert = Certificate { members: c.roster.clone(), signatures: q.signatures.iter().take(quorum).map(|(i, s)| (*i, *s)).collect() };
        q.cert = Some(cert.clone());
        // Publish it.
        let operator_sig = self.key.sign(&strip_message(&q.a.header, &q.a.data, &q.a.availability)).to_bytes();
        let strip = Strip {
            header: q.a.header,
            cert: cert.clone(),
            data: q.a.data.clone(),
            availability: q.a.availability.clone(),
            operator_sig,
            state: Some(q.a.after.to_bytes()),
        };
        let msg = strip.to_msg(Some(&q.a.after));
        c.show(View { header: q.a.header, cert, availability: q.a.availability.clone(), state: q.a.after.clone() });
        let mut out: Effects = [BroadcastTarget::AllCommittee, BroadcastTarget::AllLightClients, BroadcastTarget::AllWatchtowers, BroadcastTarget::AllProvers]
            .map(|t| to_all(t, msg.clone()))
            .into();
        for w in std::mem::take(&mut q.waiting) {
            let told = w.item.map_or(Ok(Value::Null), |i| q.a.results[i].clone());
            out.push(reply(w.req_id, told));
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
        let Some(l1) = c.l1.as_ref().filter(|l| !l.frozen) else { return Ok(out) };
        let Some(q) = self.behind.get_mut(&l1.seq) else { return Ok(out) };
        let Some(cert) = q.cert.clone() else { return Ok(out) };
        if q.l1_ms.is_some_and(|t| c.now_ms.saturating_sub(t) < 4 * c.round_ms) {
            return Ok(out);
        }
        let header = q.a.header;
        let action = match &c.manifest.execution {
            L1ExecutionKind::CommitteeFastPath => L1Action::SettleBatch { header, cert },
            L1ExecutionKind::StepLedgerRun => {
                let items = q.a.batch.l1_items(RUN_PAIRS).ok_or("a batch with a claim that L1 has nobody to check")?;
                L1Action::SettleLedgerRun { header, cert, opening: q.opening.clone(), items }
            }
            L1ExecutionKind::L1ZkProof { .. } => {
                let Some((vk_words, book_words, proof_words)) = q.l1_proof.clone() else { return Ok(out) };
                let (deposits, exits) = (q.a.tape.deposits.clone(), q.a.tape.exits.clone());
                L1Action::SettleTrustlessProof { header, cert, vk_words, book_words, proof_words, deposits, exits }
            }
        };
        q.l1_ms = Some(c.now_ms);
        out.push(NodeEffect::SubmitL1(action));
        Ok(out)
    }

    // --- L1 ---

    pub(super) fn on_l1(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let l1 = c.l1.as_ref().ok_or("no observation")?;
        let bond = if l1.frozen || l1.convicted { Bond { bonded: 0, unbonding: 0 } } else { Bond { bonded: l1.bonded, unbonding: l1.unbonding } };
        self.desk = Desk::restore(self.risk, bond, self.open, 0);
        // A batch from before a restart that L1 still waits for goes on in the account of its work. With none, whatever is there is of a settlement
        // that ended without its last steps.
        let left = !std::mem::replace(&mut self.tidied, true) && !self.resume.contains_key(&l1.seq);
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
            let availability = Availability::open_under(&blind.root(), &blind.matrix(), &panzk_zkvm::solana_squared::batch::publish(&blind.matrix()).map_err(why)?.1);
            let lock = wire::decode_blind_cert(&unhex("a certificate", &q.how.lock_cert_hex)?).ok_or("a certificate")?;
            let public = unhex("a public part", &q.how.public_hex)?;
            let p = Proposal { round: lock.ballot.lane.round, blind, availability: availability.map_err(why)?, public, polka: None, lock: Some(lock) };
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
            WireMsg::TicketReleaseReply { seq, release_wire_hex, .. } => self.on_release(c, wal, from, seq, release_wire_hex.as_deref()),
            WireMsg::TicketKeyReply { member, key_wire_hex } => self.on_key(c, wal, from, member, &key_wire_hex),
            WireMsg::HeaderSignatureReply { member, seq, signature_hex, .. } => self.on_signature(c, from, member, seq, &signature_hex),
            WireMsg::PollProverJob { prover_id } if from == PeerId::Prover(prover_id) => Ok(self.assign(c, from, prover_id)),
            WireMsg::SubmitProverOutput { output } => match from {
                PeerId::Prover(by) => self.on_output(c, by, output),
                _ => Err("proofs come from provers".into()),
            },
            WireMsg::SampleDa { seq, .. } => Ok(self.strips.get(&seq).map(|m| send(from, m.clone())).into_iter().collect()),
            WireMsg::FetchAdmission { floor_hex, circuit_hex } => c.admission(from, &floor_hex, &circuit_hex),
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
