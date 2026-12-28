// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scenarios ([`super::scenario`]) of one sequencer with its committee.
//!
//!     SOLANA_SQUARED_SBF_SO=solana_squared_sbf.so CHAOS_SEEDS=0..200 cargo test -p solana-squared-node --test chaos_netsim storm::sweep -- --ignored --nocapture

use std::sync::OnceLock;

use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::flow_curve::FlowSide;
use panzk_zkvm::solana_squared::shielded_amm::{Owned, note_asset};
use solana_squared_node::book::{PublicPart, intent_of};
use dsig_solana_wire::wind_out;
use panzk_zkvm::solana_squared::step::l1_claims::escape_message;
use solana_squared_node::core::MAY_HAVE_RUN;
use solana_squared_node::wire::ShieldedRecordWire;

use super::scenario::{self, Came, Family, Kind, MOST, Receipts, Scenario, Sealed, Step, Told, UNIT, Way, World, Hands, Wrong};
use super::trader::{Trader, asks_ticket};
use super::*;

// --- What becomes of messages, transactions and clocks ---

impl Sim {
    /// L1 as node `p` sees it.
    pub(super) fn seen(&self, p: PeerId) -> L1VaultSnapshot {
        self.weather.seen(p).unwrap_or_else(|| self.vault())
    }

    /// Node `p` sends L1 a transaction.
    pub(super) fn submits(&mut self, p: PeerId, a: L1Action) {
        match self.weather.way(|n| self.rng.below(n)) {
            Way::Lost => self.acts.push((p, name(p, &a), Err("lost".into()))),
            Way::Lands { late: 0, answered } => self.lands(p, &a, answered),
            Way::Lands { late, answered } => self.at(self.now + SLOT * late, Event::Lands(p, a, answered)),
        }
    }

    /// Node `p` goes down for `ms`, if it is up.
    pub(super) fn falls(&mut self, p: PeerId, torn: bool, ms: u64) {
        if self.nodes[&p].is_some() {
            self.down(p, torn);
            self.at(self.now + ms, Event::Up(p));
        }
    }

    fn is_up(&self, p: PeerId) -> bool {
        self.nodes.get(&p).is_some_and(Option::is_some)
    }

    /// Whether those are up, and reach each other, without whom no batch is made and settled: the sequencer, a quorum and a prover. A member that does not follow the protocol is as good as
    /// down for that: the network goes on with as many of them as it bears, and with one more that is away it need not.
    pub(super) fn could_go_on(&self) -> bool {
        let meets = |p: &PeerId| self.is_up(*p) && !self.wrong.contains_key(p) && !self.weather.keeps(*p) && !self.weather.parts(*p, SEQ) && !self.weather.parts(SEQ, *p);
        let there = |of: fn(&PeerId) -> bool| self.nodes.keys().filter(|p| of(p) && meets(p)).count();
        // Who was away when one committee handed over to the next may have no vote in it for a while.
        let need = if self.c.manifest.first_epoch_seqs.is_some() { self.c.manifest.members.len() } else { self.com.roster.quorum as usize };
        self.is_up(SEQ) && there(|p| matches!(p, PeerId::Committee(_))) >= need && there(|p| matches!(p, PeerId::Prover(_))) >= 1
    }
}

// --- What users did ---

/// Which users do what. The last ones have their turn when the storm is over.
const PAYERS: std::ops::Range<usize> = 0..12;
const TRADERS: std::ops::Range<usize> = 12..14;
const SEALERS: std::ops::Range<usize> = 14..18;
const ENVELOPES: std::ops::Range<usize> = 18..22;
const AFTER: std::ops::Range<usize> = 22..24;

/// A request, and the life of the sequencer that it was sent in.
#[derive(Clone, Copy)]
struct Asked {
    id: u64,
    life: u64,
}

struct Payment {
    user: usize,
    number: usize,
    action: MempoolAction,
    asked: Vec<Asked>,
    /// It names a slot that was over.
    stale: bool,
    sealed: bool,
}

/// An order that is sealed to a ticket.
struct Blind {
    user: usize,
    number: usize,
    fee: u64,
    asked: Asked,
}

/// People with private notes where no step asks for more of them, and how often one looks at what became of its order.
const PEOPLE: usize = 4;
const LOOKS: u64 = 500;
/// What somebody hears who sends an order again that was in a sum.
const SUMMED: &str = "in a sum that was opened";
/// Slots that an order of theirs is good for that says no time: longer than any scenario takes to come to it.
const LASTS: u64 = 3_000;

/// Somebody with private notes, who has one order out at a time, and the first request for a note of the faucet's.
struct Person {
    of: Trader,
    funded: Option<Asked>,
}

/// An order of the flow curve.
struct Offer {
    who: usize,
    action: MempoolAction,
    intent: [u8; 32],
    note: Owned,
    nullifiers: [[u8; 32]; 2],
    sell: bool,
    asked: Asked,
    /// How long it has waited beside another while nothing was in the way of a batch.
    waited: u64,
    /// The last of the ledger's slots that it is good in.
    until: u64,
    over: bool,
    /// It ran out with nothing done, and its note is to be its owner's as before.
    expired: bool,
}

/// What a user is at that takes several steps.
enum Doing {
    Reserves,
    Keys { seq: u64, ticket: u32 },
    Ticket,
}

pub(super) struct Storm {
    s: Sim,
    of: Scenario,
    /// When the sequencer last started.
    life: u64,
    paid: Vec<Payment>,
    blind: Vec<Blind>,
    trades: Vec<(usize, Asked)>,
    doing: Vec<(usize, Doing, Asked)>,
    people: Vec<Person>,
    again: scenario::ReadAgain,
    /// Who wants to offer something as soon as it can: which side, and for how many slots.
    wants: Vec<(usize, bool, u64)>,
    offers: Vec<Offer>,
    /// The records of notes that everybody has read, in the life of the sequencer that they are of.
    read: (u64, usize),
    /// The most batches that a state had which they read. A sequencer that starts again shows an older one until the members are there with whom it makes the batches since again: it says nothing of an order.
    newest: u64,
    /// The slowest that somebody was, and what bad weather adds to every bound: transactions that L1 never has and messages that are lost are sent again after some rounds.
    slowest: u64,
    rough: u64,
    /// When something was last in the way of a batch or of its settlement, and whether the vault's window has run out.
    trouble: u64,
    over: bool,
    /// The provers that were up, and what each node last said of L1, in which life.
    provers: BTreeSet<PeerId>,
    views: BTreeMap<PeerId, (u64, u64, u64)>,
    given: BTreeMap<usize, u64>,
    /// Each deposit's number in L1's queue, whose it is and its lamports.
    queued: Vec<(u64, usize, u64)>,
    /// How long each request for a ticket has waited while nothing was in the way of a batch.
    tickets: BTreeMap<u64, u64>,
    told: Told,
    receipts: Receipts,
    /// Since when nothing is in anybody's way, and how many batches L1 had then.
    calm: Option<(u64, u64)>,
    /// Rivals that wait for a member to come back, and when the network was last looked at.
    rivals: Vec<u64>,
    looked: u64,
    /// Since when L1 has the number and the entries that it has, or the network could not go on.
    moved: u64,
    at: (u64, u64),
}

/// A cluster of each kind: one whose L1 is told that a proof is good, and one that makes and checks each.
#[derive(Default)]
pub(super) struct Made([[OnceLock<Arc<Cluster>>; 5]; 2]);

impl Made {
    fn of(&self, kind: Kind, proved: bool) -> Arc<Cluster> {
        let (n, of, first, most) = match kind {
            Kind::Seven => (1, (7, 2), None, 96),
            Kind::SevenHandOver => (4, (7, 2), Some(6), 90),
            Kind::HandsOver => (2, (4, 1), Some(3), 4),
            Kind::Purse => (3, (4, 1), None, 192),
            _ => (0, (4, 1), None, 192),
        };
        let options = |o: &mut KeygenOptions| (o.first_epoch, o.max_seqs, o.lease_slots) = (first, most, kind.lease());
        let make = || {
            let mut c = cluster_with(of, options, |_| ());
            Arc::get_mut(&mut c).expect("nobody else has it").prove = proved;
            c
        };
        self.0[usize::from(proved)][n].get_or_init(make).clone()
    }
}

impl Storm {
    fn count(&mut self, what: &'static str) {
        *self.told.entry(what).or_default() += 1;
    }

    /// The numbers of a user's payments and orders go on from one to the next. `None`: it has made as many as can be told apart.
    fn number(&self, user: usize) -> Option<usize> {
        let n = self.paid.iter().filter(|p| p.user == user).count() + self.blind.iter().filter(|b| b.user == user).count();
        (n < MOST).then_some(n)
    }

    fn ask(&mut self, req: RpcRequest) -> Asked {
        Asked { life: self.life, id: self.s.ask(SEQ, req) }
    }

    fn submit(&mut self, action: MempoolAction) -> Asked {
        self.ask(RpcRequest::SubmitAction { action })
    }

    /// The answer; `None` as long as there may be one.
    fn answer(&self, a: Asked) -> Option<Result<Value, String>> {
        self.s.replies.get(&a.id).cloned().or_else(|| (a.life != self.life).then(|| Err("the sequencer went down".into())))
    }

    fn waits(&self, a: &Asked) -> bool {
        self.answer(*a).is_none()
    }

    fn came(&self, asked: &[Asked]) -> Came {
        Came::of(&asked.iter().map(|a| self.s.replies.get(&a.id)).collect::<Vec<_>>())
    }

    /// Payments of `user` that the sequencer still has: the next one is signed for the nonce after them.
    fn ahead(&self, user: usize) -> u64 {
        self.paid.iter().filter(|p| p.user == user && p.asked.iter().any(|a| self.waits(a))).count() as u64
    }

    fn pay(&mut self, user: usize, stale: bool) {
        let Some(number) = self.number(user) else { return };
        let (slot, later) = (self.s.slot(), self.ahead(user));
        let slot = if stale { slot.saturating_sub(1 + self.s.rng.below(3)) } else { slot };
        let action = self.s.pay_in(slot, &super::user(user), recipient(0x20 + user as u8), UNIT << number, later);
        let asked = vec![self.submit(action.clone())];
        self.paid.push(Payment { user, number, action, asked, stale, sealed: false });
        self.count(if stale { "stale" } else { "payments" });
    }

    fn idle(&self, user: usize) -> bool {
        self.doing.iter().all(|d| d.0 != user) && self.blind.iter().filter(|b| b.user == user).all(|b| !self.waits(&b.asked)) && self.ahead(user) == 0
    }

    /// The committee of the epoch that is open, as somebody makes it who has the state.
    fn committee(&self) -> Committee {
        let (c, head) = (&self.s.c, self.s.sequencer().unwrap().head().unwrap());
        let held = self.s.vault().roster.to_handoff().unwrap();
        let mut com = Committee::without_keys(held, &c.manifest.member_pubkeys().unwrap(), c.manifest.ticket_bits).unwrap();
        head.seats.of(held.epoch).for_each(|(i, r, in_time)| com.register(i, &r, in_time).unwrap());
        com
    }

    fn seal(&mut self, user: usize, seq: u64, ticket: u32, keys: &Value) {
        let (Some(number), u) = (self.number(user), super::user(user)) else { return };
        // The committee that has the number may not be on L1 yet; whoever wants to seal to it waits.
        if self.s.vault().roster.to_handoff().unwrap().epoch != self.s.c.manifest.shares().epoch_of(seq) {
            return self.count("orders too early for their epoch");
        }
        // Whoever has a vote in a later epoch is in the state.
        let later = (self.s.c.manifest.shares().epoch_of(seq) > 0).then(|| self.committee());
        let first = later.map(|com| std::mem::replace(&mut self.s.com, com));
        let lane = self.s.com.lane(seq, 0);
        let pay = self.s.pay(&u, recipient(0x20 + user as u8), UNIT << number, 1);
        let o = self.s.seal(&u, lane, ticket, keys, &blind_payload(&pay));
        if let Some(com) = first {
            self.s.com = com;
        }
        let prices = &self.s.sequencer().unwrap().status()["prices"];
        let p = |k: &str| prices[k].as_u64().unwrap();
        let fee = blind_fee(&Prices { byte: p("byte"), bit: p("bit"), margin: p("margin") }, o.ciphertext.len(), o.bits, o.tip).unwrap();
        let asked = self.submit(Sim::order_action(&lane, &o));
        self.blind.push(Blind { user, number, fee, asked });
        self.count("sealed orders");
    }

    /// Go on with what `user` is at, now that the answer is there.
    fn go_on(&mut self, user: usize, doing: Doing, asked: Asked, got: Value) {
        let open = self.s.open();
        match doing {
            Doing::Reserves => {
                let (seq, ticket) = (got["seq"].as_u64().unwrap(), got["ticket"].as_u64().unwrap() as u32);
                if open.is_none_or(|o| o < seq) {
                    // The batch of the ticket is not open yet.
                    self.doing.push((user, Doing::Reserves, asked));
                    return;
                }
                let mine = hex::encode(address(&super::user(user)));
                let holds = self.s.sequencer().unwrap().status()["tickets"].as_array().is_some_and(|l| l.get(ticket as usize).is_some_and(|x| x.as_str() == Some(&mine)));
                // Also when the sequencer went down since it said yes.
                assert!(open != Some(seq) || holds, "user {user} was given ticket {ticket} of batch {seq}, and it is not the user's");
                if open == Some(seq) {
                    let a = self.ask(RpcRequest::GetTicketKeys { seq, round: 0, ticket });
                    self.doing.push((user, Doing::Keys { seq, ticket }, a));
                }
            }
            Doing::Keys { seq, ticket } => {
                if open == Some(seq) {
                    self.seal(user, seq, ticket, &got);
                }
            }
            Doing::Ticket => {
                let Some(number) = self.number(user) else { return };
                if got["slab"]["slab"] != 0 {
                    self.count("tickets of a later slab");
                }
                let pay = self.s.pay(&super::user(user), recipient(0x20 + user as u8), UNIT << number, 0);
                let (_, action) = self.s.enclose(&got, &serde_json::to_vec(&pay).unwrap());
                let asked = vec![self.submit(action.clone())];
                self.paid.push(Payment { user, number, action, asked, stale: false, sealed: true });
                self.count("envelopes");
            }
        }
    }

    fn go_down(&mut self, who: &[PeerId], torn: bool, after: u64, ms: u64) {
        for p in who {
            self.s.at(self.s.now + after, Event::Down(*p, torn, ms));
        }
        self.count(if who.len() == self.s.nodes.len() { "everybody down" } else if who.len() > 1 { "several down" } else { "one down" });
    }

    /// Show one of the members `of` another batch for a round that it has voted in. One that has not may vote for it, and the round would be lost: whoever has the sequencer's key can stop its network, and no more.
    fn rival(&mut self, n: u64, of: impl Fn(u32) -> bool) -> bool {
        let Some((&(seq, round), first)) = self.s.audit.proposals.last_key_value() else { return false };
        let lane = Lane { round, ..first.lane };
        let voted: BTreeSet<u32> = self.s.audit.votes.iter().filter(|v| v.ballot.lane == lane.into() && v.ballot.phase == Phase::Prevote).map(|v| v.signed.member).collect();
        let honest: Vec<u32> = voted.into_iter().filter(|m| of(*m) && *m < self.s.com.roster.committee_size - self.of.corrupt && self.s.is_up(PeerId::Committee(*m))).collect();
        if honest.is_empty() || self.s.vault().seq > seq {
            return false;
        }
        let (b, open) = BlindBatch::new(lane, first.prev, first.pair, vec![], vec![], [9; 50]).unwrap();
        let msg = WireMsg::ProposeBlind {
            lane_hex: hex::encode(b.lane.bytes()),
            batch_wire_hex: hex::encode(encode_blind_batch(&b)),
            availability_wire_hex: hex::encode(solana_squared_node::wire::encode_availability(&open)),
            valid_polka_hex: None,
            public_hex: None,
        };
        let to = PeerId::Committee(honest[n as usize % honest.len()]);
        // It checks a batch by the one before, whose lock everybody has.
        if let Some((b, l)) = self.s.audit.locks.iter().find(|l| l.0.lane.seq + 1 == seq) {
            let before = WireMsg::RequestTicketRelease { batch_wire_hex: hex::encode(encode_blind_batch(b)), lock_cert_hex: hex::encode(encode_blind_cert(l).unwrap()), public_hex: None };
            self.s.feed(to, NodeIn::Net { from: SEQ, msg: before });
        }
        self.s.feed(to, NodeIn::Net { from: SEQ, msg });
        self.count("rival batches");
        true
    }

    // --- Private orders ---

    /// Have everybody look at the ledger as a wallet does: which notes are theirs, what is spent, and what waits.
    fn looks(&mut self) {
        if !self.s.is_up(SEQ) {
            return;
        }
        // Whoever will want to offer something has notes for it from the start.
        if self.s.now >= LOOKS && self.people.iter().all(|p| p.funded.is_none()) && self.s.sequencer().is_some_and(|q| q.head().is_some_and(|h| h.seq > 0)) {
            let who = |t: &(u64, Step)| match &t.1 {
                Step::Order { user, .. } => *user as usize % PEOPLE..*user as usize % PEOPLE + 1,
                Step::Rush(n) => 0..*n as usize,
                _ => 0..0,
            };
            let who: BTreeSet<usize> = self.of.steps.iter().flat_map(who).collect();
            who.into_iter().for_each(|i| self.fund(i));
        }
        if self.wants.is_empty() && self.offers.iter().all(|o| o.over) {
            return;
        }
        if self.read.0 != self.life {
            self.read = (self.life, 0);
        }
        let a = self.ask(RpcRequest::GetDeskStateSince { leaves: 0, spent: 0, records: self.read.1 });
        let Some(Ok(v)) = self.s.replies.remove(&a.id) else { return };
        let text = |x: &Value| x.as_str().unwrap_or_default().to_string();
        let list = |x: &Value| x.as_array().cloned().unwrap_or_default();
        let records: Vec<ShieldedRecordWire> = list(&v["of"]["records"])
            .iter()
            .map(|r| ShieldedRecordWire { commitment_hex: text(&r["commitment"]), leaf_index: 0, ciphertext_hex: text(&r["ciphertext"]), body_hex: text(&r["body"]), sealed_hex: r["sealed"].as_str().map(str::to_string) })
            .collect();
        self.read.1 += records.len();
        let q = self.s.nodes[&SEQ].as_ref().unwrap();
        self.people.iter_mut().for_each(|p| p.of.look(q, &records));
        let batches: u64 = text(&v["batches"]).parse().unwrap();
        if batches < self.newest {
            return;
        }
        self.newest = batches;
        let spent: BTreeSet<String> = list(&v["of"]["spent"]).iter().map(text).collect();
        let window: BTreeMap<String, bool> = list(&v["window"]).iter().map(|w| (text(&w["intent"]), w["shut"].is_string())).collect();
        let opened: BTreeSet<[String; 2]> = list(&v["openedNotes"]).chunks_exact(2).map(|p| [text(&p[0]), text(&p[1])]).collect();
        self.follow(&spent, &window, &opened);
        self.offer();
    }

    /// What became of each order that is not over. A good one is in a batch that opens its sum, or its owner is told why it is in none; and that does not take for ever, however slow the members are.
    /// Nobody is told that an order was opened and lost: it is in a locked batch that opens its sum, or it waits, or it ran out and spent nothing.
    /// An order that waited alone keeps its first reply, that it waits. When a later sum of it opens without a match, the certified state has it in no window and its two nullifiers among `opened`,
    /// which is what its owner's wallet reads.
    fn follow(&mut self, spent: &BTreeSet<String>, window: &BTreeMap<String, bool>, opened: &BTreeSet<[String; 2]>) {
        let slot = self.s.sequencer().and_then(|q| q.head()).map_or(0, |h| h.ledger.slot);
        let mut waits = vec![];
        for i in 0..self.offers.len() {
            let (o, answer) = (&self.offers[i], self.answer(self.offers[i].asked));
            if o.over {
                continue;
            }
            let (intent, lost) = (hex::encode(o.intent), o.asked.life != self.life && !self.s.replies.contains_key(&o.asked.id));
            let told = !window.contains_key(&intent) && opened.contains(&o.nullifiers.map(hex::encode));
            let end = if o.nullifiers.iter().any(|n| spent.contains(&hex::encode(n))) {
                Some("private orders paid")
            } else if let Some(sum) = self.opened(&o.intent).filter(|_| told || window.get(&intent) == Some(&true) || matches!(&answer, Some(Ok(v)) if v["waits"] == false) || matches!(&answer, Some(Err(e)) if e.contains(SUMMED))).filter(|sum| !self.offers.iter().any(|x| x.sell != o.sell && sum.contains(&x.intent)) || answer.as_ref().is_some_and(Result::is_ok)) {
                // What people read is certified, and that comes after the opening. Until then the order waits.
                // Every buyer here takes a higher price than any seller asks for.
                assert!(!self.offers.iter().any(|x| x.sell != o.sell && sum.contains(&x.intent)), "a private order was in a sum with one of the other side that takes its price, and it is not paid: its owner heard {answer:?}");
                Some("private orders that met no price")
            } else {
                match &answer {
                    None => None,
                    _ if window.get(&intent) == Some(&true) => Some("private orders shut, and their owners were told"),
                    _ if window.contains_key(&intent) => None,
                    Some(Err(e)) if lost || e.starts_with(MAY_HAVE_RUN) => {
                        // Whoever has no answer sends the same again.
                        let action = o.action.clone();
                        self.offers[i].asked = self.submit(action);
                        self.count("private orders sent again");
                        None
                    }
                    // Whoever lost the answer and sent it again hears so, and that it is paid is certified a moment later.
                    Some(Err(e)) if e.contains(SUMMED) && self.opened(&o.intent).is_some() => None,
                    Some(Err(e)) if e.contains(SUMMED) => Some("private orders shut, and their owners were told"),
                    Some(Err(e)) => {
                        if std::env::var_os("CHAOS_LOG").is_some() {
                            println!("{:>7} an order is refused: {e}", self.s.now);
                        }
                        Some("private orders refused")
                    }
                    Some(Ok(v)) if v["waits"] == false => Some("private orders that met no price"),
                    // No batch of a later slot takes it.
                    Some(Ok(_)) if slot > o.until => Some("private orders that ran out"),
                    // It is in a batch that is locked, and that opens when enough members give.
                    Some(Ok(_)) => None,
                }
            };
            match end {
                Some(name) => {
                    let o = &mut self.offers[i];
                    (o.over, o.expired) = (true, name == "private orders that ran out");
                    if std::env::var_os("CHAOS_LOG").is_some() {
                        println!("{:>7} {name}: {} of person {}, and its owner heard {answer:?}", self.s.now, if o.sell { "to sell" } else { "to buy" }, o.who);
                    }
                    assert!(!name.contains("shut"), "a private order was opened, and no batch has it: its owner heard {answer:?}");
                    if name == "private orders paid" {
                        let used = o.note.note.commitment();
                        self.people[o.who].of.notes.retain(|n| n.note.commitment() != used);
                    }
                    self.count(name);
                }
                None => waits.push(i),
            }
        }
        // One alone is in no sum. Two are, as soon as a batch is made.
        if waits.len() < 2 || !self.fair() {
            return;
        }
        let most = 60_000 + 30 * self.slowest + self.rough;
        for i in waits {
            self.offers[i].waited += LOOKS;
            assert!(self.offers[i].waited <= most, "an order waits beside another for {most} ms in which nothing was in the way of a batch, and nobody told its owner why{}", self.report());
        }
    }

    /// The orders of the sum that `intent` is in, if a batch opened one.
    fn opened(&self, intent: &[u8; 32]) -> Option<BTreeSet<[u8; 32]>> {
        self.s.audit.publics.values().find_map(|p| {
            let p = PublicPart::from_bytes(&hex::decode(p).unwrap()).unwrap();
            let of: BTreeSet<_> = p.flow_items.iter().filter_map(|i| intent_of(&p.items[*i as usize].action)).collect();
            (!p.flow_shares_hex.is_empty() && of.contains(intent)).then_some(of)
        })
    }

    fn fund(&mut self, who: usize) {
        let to = self.people[who].of.address();
        self.people[who].funded = Some(self.submit(MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(to.0) }));
        self.count("notes asked for");
    }

    /// Whoever wants to offer something and has nothing out does, or asks the faucet for something first.
    fn offer(&mut self) {
        for (who, sell, lasts) in std::mem::take(&mut self.wants) {
            if self.offers.iter().any(|o| o.who == who && !o.over) {
                self.count("private orders that nobody made: one is out");
                continue;
            }
            let lasts = if lasts == 0 { LASTS } else { lasts };
            // One lot at least, and a price that most of the others meet.
            let (side, gives, amount, tick) = if sell { (FlowSide::Sell, super::trader::usd(self.s.sequencer().unwrap()), 200_000_000, 50) } else { (FlowSide::Buy, NATIVE, SOL, 80) };
            let note = self.people[who].of.notes.iter().filter(|o| o.note.asset_id == note_asset(gives) && o.note.amount >= amount).max_by_key(|o| o.note.amount).copied();
            let Some(note) = note else {
                if self.people[who].funded.is_none_or(|a| !self.waits(&a)) {
                    self.fund(who);
                }
                self.wants.push((who, sell, lasts));
                continue;
            };
            let (action, _, nullifiers) = self.people[who].of.offer_of(self.s.nodes[&SEQ].as_ref().unwrap(), side, &note, amount, tick, lasts);
            let (intent, until) = (intent_of(&action).unwrap(), self.s.slot() + lasts);
            let asked = self.submit(action.clone());
            self.offers.push(Offer { who, action, intent, note, nullifiers, sell, asked, waited: 0, until, over: false, expired: false });
            self.count("private orders");
        }
    }

    /// An order that ran out with nothing done has spent nothing: its owner spends the note again. Whoever made another order of the same note since has shown as much.
    fn ran_out(&mut self) {
        for i in 0..self.offers.len() {
            let (who, note, expired) = (self.offers[i].who, self.offers[i].note, self.offers[i].expired);
            let used = move |n: &Owned| n.note.commitment() == note.note.commitment();
            if !expired || self.offers[i + 1..].iter().any(|l| l.who == who && used(&l.note)) || !self.people[who].of.notes.iter().any(used) {
                continue;
            }
            let mut ran = None;
            for _ in 0..5 {
                let action = self.people[who].of.renew(self.s.nodes[&SEQ].as_ref().unwrap(), &note);
                let a = self.submit(action);
                self.rests("with a note of an order that ran out");
                ran = self.answer(a);
                // One that is made for a batch that closed meanwhile is refused.
                if matches!(ran, Some(Ok(_))) {
                    break;
                }
            }
            assert!(matches!(ran, Some(Ok(_))), "a private order ran out in no batch, and its owner cannot spend the note again: {ran:?}");
            self.people[who].of.notes.retain(|n| !used(n));
            self.count("notes of orders that ran out, spent again");
        }
    }

    /// Whether a quorum, the sequencer and a prover are up and reach each other. That somebody is slow, that messages and transactions are lost, or that a prover is gone is no excuse: it takes longer.
    fn fair(&self) -> bool {
        self.s.could_go_on() && !self.is_over()
    }

    /// No node goes back behind what it saw of L1.
    fn sees(&mut self) {
        for (p, n) in self.s.nodes.iter().filter_map(|(p, n)| Some((*p, n.as_ref()?))) {
            let (v, born) = (n.status(), self.s.weather.born[&p]);
            let now = (born, v["l1_slot"].as_u64().unwrap_or(0), v["l1_seq"].as_u64().unwrap_or(0));
            let was = self.views.insert(p, now).filter(|w| w.0 == born).unwrap_or(now);
            assert!(now.1 >= was.1 && now.2 >= was.2, "{p:?} saw L1 at slot {} with {} batches, and then at slot {} with {}", was.1, was.2, now.1, now.2);
        }
    }

    /// Requests that the sequencer still has.
    fn waiting(&self) -> usize {
        let asked = self.paid.iter().flat_map(|p| &p.asked).chain(self.blind.iter().map(|b| &b.asked)).chain(self.trades.iter().map(|t| &t.1));
        asked.chain(self.offers.iter().map(|o| &o.asked)).chain(self.people.iter().filter_map(|p| p.funded.as_ref())).filter(|a| self.waits(a)).count()
    }

    /// What is not done yet of what the network owes; `None` when it is all done.
    fn owes(&self) -> Option<String> {
        let (v, Some(q)) = (self.s.vault(), self.s.sequencer()) else { return Some("the sequencer is down".into()) };
        if v.inbox < v.deposits_total_count {
            return Some(format!("{} entries of L1's queue wait", v.deposits_total_count - v.inbox));
        }
        let (made, next) = (q.head().unwrap().seq, self.s.status("next_seq").unwrap());
        if (made, next) != (v.seq, v.seq) {
            return Some(format!("batch {next} is open and L1 waits for {}", v.seq));
        }
        let waiting = self.waiting();
        if waiting > 0 {
            return Some(format!("{waiting} requests have no answer"));
        }
        // A ticket that is reserved has a batch made for it, which nobody's answer waits for.
        if !self.doing.is_empty() {
            return Some(format!("{} users are at something", self.doing.len()));
        }
        let orders = self.offers.iter().filter(|o| !o.over).count();
        if orders > 1 {
            return Some(format!("{orders} private orders wait, and each could be in a sum with another"));
        }
        // Members too: whoever comes back has to have what was certified while it was away.
        let sees = self.s.nodes.keys().filter(|p| matches!(p, PeerId::Committee(_) | PeerId::LightClient(_)));
        let late: Vec<_> = sees.filter(|p| self.s.nodes[p].as_ref().and_then(|n| n.view()).is_none_or(|w| w.header.seq + 1 != v.seq)).collect();
        (!late.is_empty() && v.seq > 0).then(|| format!("{late:?} have not the batch before {}", v.seq))
    }

    /// The longest that nothing comes to L1 while something is owed that could: a prover that is gone has its job for a lease of 20 rounds, 30 seconds at the least; the committee takes `max_rounds` rounds for a batch
    /// that it does not lock at once; and the settlement is sent again after four. Three times each, for a batch that waits for the one before it and for a hand-over between the two.
    fn lease(&self) -> u64 {
        let round = 1_500;
        3 * ((20 * round).max(30_000) + (u64::from(self.s.c.manifest.max_rounds) + 4) * round) + 30 * self.slowest + self.rough
    }

    /// How long after the calm batch `seq` is on L1 and with everybody, `had` batches after it began. Once: a job that a prover has who went down is another's after 20 rounds, 30 seconds at the least, and a
    /// settlement that was lost is sent again after four. For each batch: a round to lock it, one until the members are asked again for their signatures, one until whoever was away asks for what it lacks. For each
    /// hand-over: the 20 rounds that the last batch of an epoch waits for a member's keys, and four for the entry on L1.
    fn due(&self, had: u64, seq: u64) -> u64 {
        let (round, shares) = (1_500, self.s.c.manifest.shares());
        let hands = shares.epoch_of(seq + 1) - shares.epoch_of(had.min(seq));
        // Whoever leaves with the next job it is given may be given that in the calm.
        let leaves = self.of.steps.iter().filter(|t| matches!(t.1, Step::Gone(_))).count() as u64;
        (1 + leaves) * (20 * round).max(30_000) + 4 * round + (seq + 1).saturating_sub(had) * (3 * round + 12 * self.slowest) + hands * 24 * round + 20 * self.slowest
    }

    /// Hold every receipt to its time.
    fn receive(&mut self) {
        for a in self.paid.iter().flat_map(|p| &p.asked).chain(self.trades.iter().map(|t| &t.1)).chain(self.blind.iter().map(|b| &b.asked)) {
            if let Some(answer) = self.s.replies.get(&a.id) {
                self.receipts.note(a.id, answer, self.s.now);
            }
        }
        let has = |p: &PeerId| self.s.nodes[p].as_ref().and_then(|n| n.view()).map_or(0, |v| v.header.seq + 1);
        let shows = self.s.nodes.keys().filter(|p| matches!(p, PeerId::Committee(_) | PeerId::LightClient(_)) && self.s.is_up(**p));
        let everywhere = shows.map(has).min().unwrap_or(0).min(self.s.vault().seq);
        let (mut told, mut receipts) = (std::mem::take(&mut self.told), std::mem::take(&mut self.receipts));
        let had = self.calm.map_or(0, |c| c.1);
        receipts.hold(self.s.now, self.calm.map(|c| c.0), everywhere, SLOT, |seq| self.due(had, seq), &mut told);
        (self.told, self.receipts) = (told, receipts);
    }

    /// Whether the vault is stopped for good by its window.
    fn is_over(&self) -> bool {
        let v = self.s.vault();
        // What the first batch that L1 has not settled leaves behind, by the state after it: the sequencer has that of the last one.
        let made = self.s.sequencer().and_then(|q| q.head()).filter(|h| h.seq > v.seq).map(|_| v.seq);
        let inbox = made.and_then(|seq| self.s.audit.publics.get(&seq)).map(|p| PublicPart::from_bytes(&hex::decode(p).unwrap()).unwrap()).map(|p| p.inbox + p.deposits.len() as u64);
        scenario::is_over(&v, inbox)
    }

    fn report(&self) -> String {
        let of = |p: &PeerId| self.s.nodes[p].as_ref().map_or("down".into(), |n| n.status().to_string());
        self.s.nodes.keys().map(|p| format!("\n{p:?}: {}", of(p))).collect()
    }

    fn moves(&mut self) {
        let v = self.s.vault();
        if self.at != (v.seq, v.inbox) {
            (self.at, self.moved) = ((v.seq, v.inbox), self.s.now);
        }
    }

    /// Wait until nothing is owed, and is not for some ticks: a sequencer that has just started goes on with what its log has at its first. L1 has something new at least once a lease until then, and
    /// no more batches come than one for each thing that is owed, and three for whoever still has a ticket to get and to use: a request that no batch can take is told so.
    fn rests(&mut self, when: &str) {
        let (mut still, mut moved, mut at) = (0, self.s.now, (0, 0));
        let (v, made) = (self.s.vault(), self.s.status("next_seq").unwrap_or(0) + 1);
        let most = made.max(v.seq) + v.deposits_total_count - v.inbox + (self.waiting() + 3 * self.doing.len() + 6 * self.offers.iter().filter(|o| !o.over).count()) as u64 + 8;
        while still < 4 && !self.over {
            let (what, v) = (self.owes(), self.s.vault());
            still = if what.is_none() { still + 1 } else { 0 };
            if at != (v.seq, v.inbox) {
                (at, moved) = ((v.seq, v.inbox), self.s.now);
            }
            assert!(what.is_none() || self.s.now - moved <= self.lease(), "{when} nothing came to L1 for a lease, and {what:?}{}", self.report());
            assert!(v.seq <= most, "{when} there are {} batches, of {most} at the most, and {what:?}{}", v.seq, self.report());
            self.s.run(TICK);
            self.watch();
        }
    }

    fn spent(&self, user: usize) -> (u64, u64) {
        let a = self.s.account(&super::user(user));
        let had = 100 * SOL + self.given.get(&user).copied().unwrap_or(0);
        let has = u64::try_from(net(&a.port, 0)).unwrap();
        (a.nonce, had.checked_sub(has).unwrap_or_else(|| panic!("user {user} has {has} lamports and was given {had}")))
    }

    /// More members than the network bears are gone. What is certified settles, and no batch comes after that. The watchtower freezes the vault when its time is over, and then each account of the last
    /// settled state leaves by its own key: with all that it has there to the lamport, once, and what L1's queue still has goes back to whoever sent it.
    fn everybody_leaves(mut self) -> Told {
        let (n, m) = (self.s.com.roster.committee_size, self.s.c.manifest.clone());
        for p in (0..=self.of.kind.bears()).map(|i| PeerId::Committee(n - 1 - i)) {
            self.s.leaves.insert(p);
            self.s.down(p, false);
        }
        self.s.run(self.lease());
        let v = self.s.vault();
        self.s.run(30_000);
        assert_eq!((self.s.vault().seq, v.frozen), (v.seq, false), "a batch without a quorum, or a vault that is frozen before its time");
        self.s.l1.warp_slots(m.lease_slots + m.wind_slots + 1).unwrap();
        self.s.run(5_000);
        assert!(self.s.vault().frozen, "the watchtower does not freeze a vault whose committee is gone: {:?}", self.s.acts.iter().rev().take(5).collect::<Vec<_>>());
        // Whoever leaves asks a node for its account, and in a frozen vault each node shows the state that L1 ended in, where it has that. The sequencer may be ahead of it.
        let has = |n: &NodeCore| n.view().map(|w| w.state.ledger.clone()).filter(|l| l.commitment()[..] == v.state[..]);
        // Where L1 settled no batch that state is the genesis, which the network's manifest says.
        let begun = || m.genesis_ledger().ok().filter(|l| v.seq == 0 && l.commitment()[..] == v.state[..]);
        let last = self.s.nodes.values().flatten().find_map(has).or_else(begun).expect("nobody has the last settled state, and nobody can leave without it");
        let (l1, vault, mut out) = (&self.s.l1, m.vault_address().unwrap(), 0);
        for i in 0..USERS {
            let (u, home) = (super::user(i), [0xC0 + i as u8; 32]);
            let (pk, key) = (address(&u), key_of(&address(&u)));
            let Some(has) = last.get(&key).map(|a| u64::try_from(net(&a.as_vk().unwrap().port, 0)).unwrap()).filter(|l| *l > 0) else { continue };
            let leave = |to: [u8; 32], by: &SigningKey| {
                let message = escape_message(&vault, &key, &to).to_vec();
                l1.execute_action(&L1Action::EscapeAccount {
                    key: dsig_solana_wire::ledger_run::bytes(&key), recipient: to, escape_data: last.escape(&key, wind_out::SIGNER).unwrap(), onetime_consent_run: None,
                    ed25519_consent: Some(((address(by), by.sign(&message).to_bytes(), message), vec![])),
                })
            };
            assert!(leave([0xBF; 32], &super::user((i + 1) % USERS)).is_err(), "somebody else's key took user {i}'s {has} lamports");
            leave(home, &u).unwrap_or_else(|e| panic!("user {i} has {has} lamports in the last settled state and cannot leave: {e}"));
            assert_eq!(l1.balance(&home).unwrap(), has, "user {i} left with something else than it had: {}", hex::encode(pk));
            assert!(leave(home, &u).is_err(), "user {i} left twice");
            out += has;
            *self.told.entry("accounts that left a dead network").or_default() += 1;
        }
        // All that the queue still has, what everybody began with too, goes back to the address that its record names, and each time the vault has that much less.
        let left = l1.observe_vault().unwrap();
        assert_eq!(left.pending_deposits.len() as u64, left.deposits_total_count - left.inbox, "a deposit in L1's queue without its record");
        for d in &left.pending_deposits {
            // What takes less than an account's rent goes to one that is there.
            l1.airdrop(&d.back_pubkey, 1_000_000).unwrap();
            let (had, held) = (l1.balance(&d.back_pubkey).unwrap(), l1.observe_vault().unwrap().vault_lamports);
            l1.execute_action(&L1Action::ReclaimDeposit { index: d.index, recipient: d.back_pubkey }).unwrap_or_else(|e| panic!("deposit {} that no batch took does not go back: {e}", d.index));
            assert_eq!(l1.observe_vault().unwrap().vault_lamports, held - d.amount, "deposit {} took something else out of the vault", d.index);
            // Only the storm's own deposits name an address that pays for nothing else.
            if let Some(q) = self.queued.iter().find(|q| q.0 == d.index) {
                assert_eq!((d.amount, l1.balance(&d.back_pubkey).unwrap()), (q.2, had + q.2), "a deposit of user {} that no batch took does not go back", q.1);
            }
            *self.told.entry("deposits that went back").or_default() += 1;
        }
        assert_eq!(l1.observe_vault().unwrap().escaped, out);
        let done = |k: &str| self.told.get(k).copied().unwrap_or(0);
        assert!(done("accounts that left a dead network") + done("deposits that went back") >= USERS as _, "not everybody got out what they brought: {:?}", self.told);
        self.signed();
        self.told
    }

    fn accounts(&mut self) {
        for user in PAYERS.chain(ENVELOPES).chain(AFTER) {
            let (nonce, spent) = self.spent(user);
            let ran = scenario::ran(user, nonce, spent);
            let mine: Vec<_> = self.paid.iter().filter(|p| p.user == user).collect();
            assert!(ran.iter().all(|n| mine.iter().any(|p| p.number == *n)), "user {user} never made payments {ran:?}");
            for p in &mine {
                let (came, did) = (self.came(&p.asked), ran.contains(&p.number));
                // Whoever sends the same again hears that it was used.
                let yes = p.asked.iter().filter(|a| matches!(self.s.replies.get(&a.id), Some(Ok(_)))).count();
                assert!(yes <= 1, "payment {} of user {user} was taken {yes} times: {:?}", p.number, p.asked.iter().map(|a| self.s.replies.get(&a.id)).collect::<Vec<_>>());
                let ok = match came {
                    Came::Ran => did || p.sealed,
                    Came::Refused => !did,
                    Came::Open => true,
                };
                assert!(ok && !(p.stale && did), "payment {} of user {user} {}: {came:?}, stale {}, {:?}", p.number, if did { "ran" } else { "did not run" }, p.stale, p.asked.iter().map(|a| self.s.replies.get(&a.id)).collect::<Vec<_>>());
            }
            let of = |sealed: bool| mine.iter().filter(|p| p.sealed == sealed && ran.contains(&p.number)).count() as u64;
            let (open, sealed) = (of(false), of(true));
            *self.told.entry("payments that ran").or_default() += open;
            *self.told.entry("envelopes that ran").or_default() += sealed;
        }
        for user in SEALERS {
            let (nonce, spent) = self.spent(user);
            let all: Vec<Sealed> = self.blind.iter().filter(|b| b.user == user).map(|b| Sealed { came: self.came(&[b.asked]), number: b.number, fees: vec![b.fee] }).collect();
            *self.told.entry("orders that ran").or_default() += scenario::orders(user, nonce, spent, &all);
        }
        for user in TRADERS {
            let nonce = self.s.account_at(&super::trader(&super::user(user)).1).nonce;
            let of = |c: Came| self.trades.iter().filter(|t| t.0 == user && self.came(&[t.1]) == c).count() as u64;
            let (ran, open) = (of(Came::Ran), of(Came::Open));
            assert!((ran..=ran + open).contains(&nonce), "user {user} has receipts of {ran} trades and {open} are open, and its account moved {nonce} times");
            *self.told.entry("trades that ran").or_default() += nonce;
        }
    }

    /// What every honest node signed, whichever epoch it was of. The auditor has the keys of the first alone, but it knows who sent what.
    fn signed(&self) {
        let (a, shares) = (&self.s.audit, self.s.c.manifest.shares());
        let honest = self.s.com.roster.committee_size - self.of.corrupt;
        a.honest_are_clean(&self.s.com, self.of.corrupt, self.s.c.manifest.ticket_bits);
        let mut votes = BTreeMap::new();
        for v in a.votes.iter().filter(|v| v.signed.member < honest) {
            let was = votes.insert((v.ballot.lane, v.ballot.phase, v.signed.member), v.ballot.batch);
            assert!(was.is_none_or(|b| b == v.ballot.batch), "member {} voted for two batches at {}", v.signed.member, v.ballot.lane.seq);
        }
        for ((m, seq), h) in a.headers.iter().filter(|h| h.0.0 < honest) {
            let h = Header::from_bytes(h.first().unwrap()[..].try_into().unwrap());
            assert_eq!((h.seq, h.epoch), (*seq, shares.epoch_of(*seq)), "what member {m} signed");
        }
        for (m, seq, r) in a.releases.iter().filter(|r| r.0 < honest) {
            let Some((b, _)) = a.locks.iter().find(|l| l.0.lane.seq == *seq) else { continue };
            for t in (0..1 << self.s.com.bits).filter(|t| r.covers(*t)) {
                assert!(b.tickets().contains(&t), "member {m} gave its keys of ticket {t} of batch {seq}, which has no order under it");
            }
        }
        // Nobody who keeps to the protocol gives a share of a sum or a key of an envelope but for a batch that is locked.
        let early: Vec<_> = a.early.iter().filter(|g| g.0 < honest).collect();
        assert!(early.is_empty(), "members gave what opens batches that no lock was shown of: {early:?}");
        // A ticket that is used once is, and an order is in one sum.
        let (mut opened, mut summed) = (BTreeMap::new(), BTreeMap::new());
        for (seq, public) in &a.publics {
            let p = PublicPart::from_bytes(&hex::decode(public).unwrap()).unwrap();
            for i in p.flow_items.iter().filter(|_| !p.flow_shares_hex.is_empty()) {
                assert_eq!(summed.insert(intent_of(&p.items[*i as usize].action), *seq), None, "an order's sum is opened in batch {seq} again");
                for note in solana_squared_node::book::spent_nullifiers(&p.items[*i as usize].action) {
                    assert_eq!(summed.insert(Some(note), *seq), None, "a note is in the sum of batch {seq}, and in an earlier one by another order");
                }
            }
            for t in p.open_tickets {
                assert_eq!(opened.insert(t, *seq), None, "ticket {t} is opened in batch {seq} again");
            }
        }
    }
}

impl World for Storm {
    type Made = Made;

    fn begin(of: &Scenario, made: &Made) -> Self {
        let c = made.of(of.kind, of.proved);
        let purse = (of.kind == Kind::Purse).then_some(PurseToml { burst: 2, every_ms: 6_000, settle_lamports: 1_000_000 });
        let mut s = Sim::with_purse(&c, of.seed, of.corrupt, Some(worth(&c, 1_000 * SOL)), purse);
        s.weather.drift = Some(of.drift.iter().copied().collect());
        s.wrong = of.wrong.iter().copied().collect();
        for i in of.wrong.iter().filter_map(|w| if let (PeerId::Committee(i), Wrong::Bends) = w { Some(*i) } else { None }) {
            let key = load_ed25519_signing_key(c.key(&format!("committee-{i}.ed25519.key"))).unwrap();
            s.hands.insert(PeerId::Committee(i), Hands::new(key, std::fs::read(c.key(&format!("committee-{i}.flow.key"))).ok()));
        }
        let people = of.steps.iter().filter_map(|t| if let Step::Rush(n) = t.1 { Some(n as usize) } else { None }).max().unwrap_or(0).max(PEOPLE);
        Storm {
            s, of: of.clone(), life: 0, paid: vec![], blind: vec![], trades: vec![], doing: vec![], people: (0..people).map(|i| Person { of: Trader::new(i as u8), funded: None }).collect(), again: Default::default(), wants: vec![], offers: vec![], read: (0, 0), newest: 0, slowest: 0, rough: 0, trouble: 0, over: false, provers: BTreeSet::new(), views: BTreeMap::new(), given: BTreeMap::new(), queued: vec![], tickets: BTreeMap::new(), told: Told::new(), receipts: Receipts::default(), calm: None, rivals: vec![], looked: 0, moved: 0, at: (0, 0),
        }
    }

    fn now(&self) -> u64 {
        self.s.now
    }

    fn pass(&mut self, ms: u64) {
        self.s.run(ms);
        self.s.weather.now = self.s.now;
    }

    fn does(&mut self, step: &Step) {
        let one = |of: std::ops::Range<usize>, n: u64| of.start + n as usize % of.len();
        // Users see the ledger at the sequencer, and wait while there is none.
        let ledger = self.s.sequencer().is_some_and(|q| q.head().is_some_and(|h| h.ledger.get(&key_of(&address(&super::user(0)))).is_some()));
        match step {
            Step::Pay(_) | Step::Stale(_) | Step::Again(_) | Step::Trade { .. } | Step::Blind(_) | Step::Envelope(_) | Step::Order { .. } | Step::Rush(_) if !ledger => self.count("nobody to ask"),
            Step::Pay(u) => self.pay(one(PAYERS, *u), false),
            Step::Stale(u) => self.pay(one(PAYERS, *u), true),
            Step::Again(n) => {
                if !self.paid.is_empty() {
                    // Every other time something whose ticket was opened, if there is any: that is to be good once.
                    let sealed: Vec<usize> = (0..self.paid.len()).filter(|i| self.paid[*i].sealed && n % 2 == 0).collect();
                    let n = *n as usize / 2;
                    let n = if sealed.is_empty() { n % self.paid.len() } else { sealed[n % sealed.len()] };
                    let a = self.submit(self.paid[n].action.clone());
                    self.paid[n].asked.push(a);
                    self.count("sent again");
                }
            }
            Step::Trade { user, sell } => {
                let user = one(TRADERS, *user);
                if self.trades.iter().all(|t| t.0 != user || !self.waits(&t.1)) {
                    let a = self.submit(self.s.trade(&super::user(user), *sell, SOL / 10));
                    self.trades.push((user, a));
                    self.count("trades");
                }
            }
            Step::Blind(u) => {
                let user = one(SEALERS, *u);
                if self.idle(user) && self.number(user).is_some_and(|n| n < 6) {
                    let id = self.s.reserve(&super::user(user));
                    self.doing.push((user, Doing::Reserves, Asked { id, life: self.life }));
                }
            }
            Step::Envelope(u) => {
                let user = one(ENVELOPES, *u);
                if self.idle(user) {
                    let a = self.ask(asks_ticket());
                    self.doing.push((user, Doing::Ticket, a));
                }
            }
            Step::Order { user, sell, lasts } => self.wants.push((*user as usize % PEOPLE, *sell, *lasts)),
            Step::Rush(n) => {
                self.wants.extend((0..*n as usize).map(|i| (i, i % 2 == 1, 0)));
                self.count("rushes of private orders");
            }
            Step::Deposit { user, lamports } => {
                let user = one(PAYERS, *user);
                let index = self.s.vault().deposits_total_count;
                self.s.l1.deposit(*lamports, &solana_key(&address(&super::user(user))), Some([0xE0 + user as u8; 32])).unwrap();
                self.queued.push((index, user, *lamports));
                *self.given.entry(user).or_default() += lamports;
                self.count("deposits");
            }
            Step::Down { who, torn, after, ms } => self.go_down(who, *torn, *after, *ms),
            Step::Ticket(_) | Step::Everything(_) | Step::Listed { .. } => unreachable!("a step of the producers' scenarios"),
            Step::Gone(p) => {
                self.s.leaves.insert(*p);
                self.count("a prover gone for good");
            }
            Step::Dies { who, at, silent, torn, ms, with } => {
                let at = [Moment::Propose, Moment::Prevote, Moment::Precommit, Moment::Release, Moment::Promise, Moment::Header, Moment::Publish][*at as usize];
                self.s.crashes.push(Crash { who: *who, at, silent: *silent, torn: *torn, down: *ms, with: with.clone() });
            }
            Step::Rival(n) => {
                self.rival(*n, |_| true);
                self.rivals.push(*n);
            }
            Step::Net { delay, drop, double } => self.s.faults = Faults { delay: *delay, drop: *drop, double: *double },
            Step::Slow { .. } => {
                self.s.weather.takes(step);
                self.count("somebody is slow");
            }
            Step::Wall { .. } | Step::L1 { .. } | Step::Behind { .. } | Step::Reads(_) | Step::Keeps { .. } => {
                self.s.weather.takes(step);
                self.count("walls and L1");
            }
        }
    }

    fn watch(&mut self) {
        let read = self.again.look(self.s.nodes.iter().filter_map(|(p, n)| Some((*p, n.as_ref()?))));
        *self.told.entry("states read again").or_default() += read;
        self.s.weather.now = self.s.now;
        self.life = self.s.weather.born[&SEQ];
        if self.s.is_up(SEQ) {
            for (user, doing, a) in std::mem::take(&mut self.doing) {
                match self.answer(a) {
                    None => self.doing.push((user, doing, a)),
                    Some(Ok(v)) => self.go_on(user, doing, a, v),
                    Some(Err(_)) => {}
                }
            }
        }
        // Whoever asks for a ticket has one while a quorum is up, whoever is away.
        if self.fair() {
            let most = 60_000 + 30 * self.slowest + self.rough;
            for a in self.doing.iter().filter(|d| matches!(d.1, Doing::Ticket)).map(|d| d.2) {
                let waited = self.tickets.entry(a.id).or_default();
                *waited += scenario::TICK;
                assert!(*waited <= most, "somebody asks for a ticket and has none after {most} ms in which nothing was in the way of a batch{}", self.report());
            }
        }
        if let Some(n) = self.rivals.pop() {
            let back: BTreeSet<u32> = self.s.weather.born.iter().filter(|b| *b.1 > self.looked).filter_map(|b| if let PeerId::Committee(m) = b.0 { Some(*m) } else { None }).collect();
            if !self.rival(n, |m| back.contains(&m)) {
                self.rivals.push(n);
            }
        }
        self.looked = self.s.now;
        self.slowest = self.slowest.max(self.s.weather.slowest());
        if !self.s.weather.is_fair_to_l1() || self.s.faults.drop > 10 || self.s.faults.delay > 200 {
            self.rough = 90_000;
        }
        if self.s.now % LOOKS == 0 {
            // Nobody can make another batch in the place of one that L1 did not get in time, so a storm that kept it from L1 for a window ends there. A network that nothing was in the way of for as long
            // stopped by itself.
            if !self.over && self.is_over() {
                let peace = self.s.now - self.trouble;
                assert!(peace < self.s.c.manifest.lease_slots * SLOT, "L1's queue waited for longer than the vault's window, and nothing was in the way of it for {peace} ms{}", self.report());
                self.over = true;
            }
            self.sees();
            self.looks();
        }
        self.receive();
        self.moves();
        let v = self.s.vault();
        let owed = v.inbox < v.deposits_total_count || self.s.sequencer().and_then(|q| q.head()).is_some_and(|h| h.seq > v.seq);
        // As long as the network could go on, it does, whatever else is wrong with it. What a prover was at when it went down is another's when its lease is over: that time begins when it goes down.
        let up: BTreeSet<PeerId> = self.s.nodes.keys().copied().filter(|p| matches!(p, PeerId::Prover(_)) && self.s.is_up(*p)).collect();
        let fell = !self.provers.is_subset(&up);
        self.provers = up;
        if !owed || fell || !self.fair() {
            self.moved = self.s.now;
        }
        if fell || !self.s.could_go_on() || !self.s.weather.is_fair_to_l1() || self.s.faults.drop > 10 || self.s.weather.slowest() > 1_000 {
            self.trouble = self.s.now;
        }
        assert!(self.s.now - self.moved <= self.lease(), "with a quorum, a prover and the sequencer up nothing came to L1 for a lease{}", self.report());
    }

    fn judge(mut self) -> Told {
        self.s.faults = CALM;
        self.s.crashes.clear();
        self.s.weather.clears();
        let down: Vec<PeerId> = self.s.nodes.iter().filter(|n| n.1.is_none() && !self.s.leaves.contains(n.0)).map(|n| *n.0).collect();
        down.into_iter().for_each(|p| self.s.up(p));
        self.s.queue.retain(|_, e| !matches!(e, Event::Down(..)));
        self.watch();
        let calm = self.s.now;
        if self.of.ends {
            return self.everybody_leaves();
        }
        if self.is_over() {
            self.count("stopped by the window");
            self.signed();
            return self.told;
        }
        self.wants.clear();
        self.calm = Some((calm, self.s.vault().seq));
        self.rests("in the calm after the storm");
        // The window of a storm that kept L1's queue waiting may run out only now.
        if self.over {
            self.count("stopped by the window");
            self.signed();
            return self.told;
        }
        *self.told.entry("ms to rest").or_default() += self.s.now - calm;

        // It goes on.
        for user in AFTER {
            // A payment is signed for one batch. When that one closed meanwhile, a wallet signs for the next.
            for tries in 1.. {
                let (seq, made) = (self.s.vault().seq, self.s.sequencer().unwrap().head().unwrap().seq);
                self.pay(user, false);
                self.rests("after all was settled");
                let p = self.paid.last().unwrap();
                let (came, said) = (self.came(&p.asked), format!("{:?}", self.s.replies.get(&p.asked[0].id)));
                if came == Came::Refused && tries < 4 && said.contains("signature") && self.s.vault().seq > made {
                    self.count("signed for a batch that closed");
                    continue;
                }
                assert_eq!((came, self.s.vault().seq > seq), (Came::Ran, true), "a payment after all was settled: {said}");
                break;
            }
        }
        let v = self.s.vault();
        assert_eq!(self.s.sequencer().unwrap().head().unwrap().ledger.commitment()[..], v.state[..], "the sequencer has another state than L1");
        assert_eq!(self.s.wallet_check() + 1, v.seq, "what the light client has for wallets");
        self.accounts();
        self.signed();
        // The last batches are of later slots than all before them: what ran out by then is out of every state.
        self.looks();
        self.ran_out();
        let v = self.s.vault();

        assert!(self.s.acts.iter().all(|a| !a.1.starts_with("slash") && a.1 != "wind out"), "{:?}", self.s.acts);
        assert!(!v.convicted && !v.frozen && v.bonded == self.s.c.manifest.min_bond, "the bond is {}, convicted {}, frozen {}", v.bonded, v.convicted, v.frozen);
        let cheats: BTreeSet<u32> = (self.s.com.roster.committee_size - self.of.corrupt..self.s.com.roster.committee_size).collect();
        assert!(self.s.audit.double_voters(&self.s.com).is_subset(&cheats));
        let epoch = v.roster.to_handoff().unwrap().epoch;
        *self.told.entry("batches").or_default() += v.seq;
        *self.told.entry("hand-overs").or_default() += epoch;
        *self.told.entry("crashes in a message").or_default() += self.s.crashed.len() as u64;
        *self.told.entry("rescues").or_default() += self.s.acts.iter().filter(|a| a.1 == "rescue" && a.2.is_ok()).count() as u64;
        self.told
    }
}

/// One buy waits alone in its batch. Another buy comes later. Their sum opens without a seller, so neither note is spent, and the first owner's
/// request still says that it waits: the state tells it, by the order's leaving the window with its two nullifiers among the opened notes.
#[test]
fn a_resting_buy_hears_from_the_state_that_a_later_sum_had_no_seller() {
    let buy = |user| Step::Order { user, sell: false, lasts: 0 };
    let of = Scenario {
        seed: 9, kind: Kind::Four, corrupt: 0, wrong: vec![],
        drift: Kind::Four.nodes().into_iter().map(|p| (p, 0)).collect(),
        storm: 0, steps: vec![], ends: false, proved: false,
    };
    let mut w = Storm::begin(&of, &Made::default());
    let advance = |w: &mut Storm, until: fn(&Storm) -> bool| {
        let end = w.now() + 200_000;
        while !until(w) {
            assert!(w.now() < end, "orders at {} ms: {:?}", w.now(), w.told);
            w.pass(scenario::TICK);
            w.watch();
        }
    };
    let rests = |w: &Storm| w.offers.len() == 1 && matches!(w.answer(w.offers[0].asked), Some(Ok(v)) if v["waits"] == true);
    advance(&mut w, |w| w.s.sequencer().is_some_and(|q| q.head().is_some_and(|h| h.ledger.get(&key_of(&address(&super::user(0)))).is_some())));
    w.does(&buy(2));
    advance(&mut w, rests);
    assert_eq!(w.s.sequencer().unwrap().head().unwrap().window.iter().map(|r| r.intent).collect::<Vec<_>>(), [w.offers[0].intent]);
    w.does(&buy(0));
    advance(&mut w, |w| w.offers.len() == 2 && w.offers.iter().all(|o| o.over));
    let head = w.s.sequencer().unwrap().head().unwrap();
    assert!(head.window.is_empty());
    assert!(w.offers.iter().all(|o| head.opened_notes.contains(&o.nullifiers)));
    assert!(matches!(w.answer(w.offers[0].asked), Some(Ok(v)) if v["waits"] == true));
    assert_eq!(w.told.get("private orders that met no price"), Some(&2), "{:?}", w.told);
}

/// What failed once.
#[test]
fn what_failed_before() {
    scenario::drive::<Storm>(Family::Committee, scenario::kept(Family::Committee));
}

/// Scenarios that nobody has seen: others for every change of the code. One that fails goes into `kept.tsv` with what mends it.
#[test]
fn some_that_nobody_has_seen() {
    scenario::drive::<Storm>(Family::Committee, scenario::fresh(Family::Committee, 12));
}

#[test]
#[ignore = "a sweep: CHAOS_SEEDS=<first>..<past the last>"]
fn sweep() {
    scenario::drive::<Storm>(Family::Committee, scenario::asked(Family::Committee));
}
